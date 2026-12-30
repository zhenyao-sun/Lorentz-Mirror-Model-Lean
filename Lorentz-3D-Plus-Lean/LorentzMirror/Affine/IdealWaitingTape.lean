import LorentzMirror.Affine.AdaptiveAnswerLaw
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators unitInterval

namespace LorentzMirror.Affine

/-- A first success at index n uses n blank positions followed by one
marked position. -/
def successAt (n : ℕ) : Set (ℕ → Bool) :=
  {f | f n = true ∧ ∀ j < n, f j = false}

private theorem successAt_eq_box (n : ℕ) : successAt n = Set.pi (↑(Finset.range (n+1)) : Set ℕ)
      (fun j => if j = n then ({true} : Set Bool) else {false}) := by
  ext f
  simp only [successAt,Set.mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
  constructor
  · rintro ⟨hn,h⟩ j hj
    by_cases he : j = n
    · subst j
      simp [hn]
    · simpa [he] using h j (by omega)
  · intro h
    refine ⟨by simpa using h n (Nat.lt_succ_self n),fun j hj => ?_⟩
    simpa [hj.ne] using h j (by omega)

theorem successAt_measurable (n : ℕ) : MeasurableSet (successAt n) := by
  rw [successAt_eq_box]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable fun _ _ =>
    (Set.to_countable _).measurableSet

theorem successAt_mass (p : I) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)) (successAt n) =
      ENNReal.ofReal ((1 - (p : ℝ))^n * p) := by
  rw [successAt_eq_box,Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet),
    Finset.prod_range_succ]
  have hp : Ber(true,false,p) ({true} : Set Bool) = ENNReal.ofReal (p : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (Set.mem_singleton true) (by decide : false ∉ ({true} : Set Bool))]
    rw [← unitInterval.coe_toNNReal p,ENNReal.ofReal_coe_nnreal]
  have hq : Ber(true,false,p) ({false} : Set Bool) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)]
    rw [← show ((unitInterval.symm p : I) : ℝ) = 1 - (p : ℝ) from rfl,
      ← unitInterval.coe_toNNReal (unitInterval.symm p),ENNReal.ofReal_coe_nnreal]
  rw [ite_eq_left rfl,hp,ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.property.2) n),
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
  congr 1
  conv_rhs => rw [← Finset.card_range n,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_range.mp hj).ne,hq]

/-- Default to zero on the null event of a tape with no success. -/
noncomputable def firstSuccess (f : ℕ → Bool) : ℕ :=
  if h : ∃ n, f n = true then Nat.find h else 0

private theorem firstSuccess_mem_successAt {f : ℕ → Bool} (hf : ∃ n, f n = true) :
    f ∈ successAt (firstSuccess f) := by
  rw [firstSuccess,dite_eq_left hf]
  exact ⟨Nat.find_spec hf,fun j hj => Bool.eq_false_iff.mpr (Nat.find_min hf hj)⟩

theorem successAt_firstSuccess {f : ℕ → Bool} {n : ℕ} (h : f ∈ successAt n) :
    firstSuccess f = n := by
  have hf : ∃ j, f j = true := ⟨n,h.1⟩
  rw [firstSuccess,dite_eq_left hf]
  refine le_antisymm (Nat.find_min' hf h.1) (le_of_not_gt (fun hl => ?_))
  exact Bool.false_ne_true ((h.2 _ hl).symm.trans (Nat.find_spec hf))

private theorem successAt_pairwise : Pairwise (fun i j => Disjoint (successAt i) (successAt j)) := by
  intro n m hne
  exact Set.disjoint_left.2 fun z hn hm => hne ((successAt_firstSuccess hn).symm.trans (successAt_firstSuccess hm))

private theorem measurable_firstSuccess : Measurable firstSuccess := by
  apply measurable_to_countable'
  intro n
  let hit : Set (ℕ → Bool) := ⋃ j, successAt j
  have hm : MeasurableSet hit := MeasurableSet.iUnion successAt_measurable
  have he : firstSuccess ⁻¹' {n} = successAt n ∪ (if n = 0 then hitᶜ else ∅) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union]
    by_cases hf : ∃ j, f j = true
    · have hh : f ∈ hit := Set.mem_iUnion.2 ⟨firstSuccess f,firstSuccess_mem_successAt hf⟩
      constructor
      · intro hn
        exact Or.inl (hn ▸ firstSuccess_mem_successAt hf)
      · rintro (h | h)
        · exact successAt_firstSuccess h
        · split at h
          · exact (h hh).elim
          · cases h
    · have hh : f ∉ hit := by
        intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        exact hf ⟨i,hi.1⟩
      rw [firstSuccess,dite_eq_right hf]
      by_cases hn : n = 0
      · simp [hn,hh]
      · exact iff_of_false (Ne.symm hn) (by simpa [hn] using (fun (h : f ∈ successAt n) => hf ⟨n,h.1⟩))
  rw [he]
  exact (successAt_measurable n).union (by split; exact hm.compl; exact MeasurableSet.empty)

theorem ae_tape_has_success (p : I) (hp : p ≠ 0) :
    ∀ᵐ f ∂Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)), ∃ n, f n = true := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  let hit : Set (ℕ → Bool) := ⋃ j, successAt j
  have hm : MeasurableSet hit := MeasurableSet.iUnion successAt_measurable
  have hh : μ hit = 1 := by
    unfold hit
    rw [measure_iUnion successAt_pairwise successAt_measurable]
    simp_rw [show ∀ j, μ (successAt j) = geometricMeasure p {j} from
      fun j => (successAt_mass p j).trans (geometricMeasure_singleton hp j).symm]
    rw [← measure_iUnion (fun i j h => disjoint_singleton.2 h) measurableSet_singleton,
      show (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ by ext n; simp,measure_univ]
  have hnull : μ hitᶜ = 0 := by rw [measure_compl hm (measure_ne_top _ _),measure_univ,hh,tsub_self]
  have h : ∀ᵐ f ∂μ, f ∈ hit := by
    rw [ae_iff]
    exact hnull
  filter_upwards [h] with f hf
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i,hi.1⟩

/-- Each independent tape gives one geometric failure count. -/
theorem firstSuccess_law (p : I) (hp : p ≠ 0) :
    (Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))).map firstSuccess = geometricMeasure p := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  let hit : Set (ℕ → Bool) := ⋃ j, successAt j
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply measurable_firstSuccess (measurableSet_singleton n)]
  have he : firstSuccess ⁻¹' {n} ∩ hit = successAt n := by
    ext f
    constructor
    · rintro ⟨h,hh'⟩
      have hf : ∃ j, f j = true := by
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh'
        exact ⟨j,hj.1⟩
      have hn : firstSuccess f = n := h
      exact hn ▸ firstSuccess_mem_successAt hf
    · intro h
      exact ⟨successAt_firstSuccess h,Set.mem_iUnion.2 ⟨n,h⟩⟩
  change μ _ = _
  calc
    _ = μ (firstSuccess ⁻¹' {n} ∩ hit) := by
      apply measure_congr
      filter_upwards [ae_tape_has_success p hp] with f hf
      have h : f ∈ hit := Set.mem_iUnion.2 ⟨_,firstSuccess_mem_successAt hf⟩
      simp [h]
    _ = _ := by rw [he,successAt_mass,geometricMeasure_singleton hp]

/-- The untouched suffix after any deterministic number of reads has
the original law. -/
theorem shift_tape_law (p : I) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))).map (fun f k => f (n+k)) =
      Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  have hi : iIndepFun (fun i (f : ℕ → Bool) => f i) μ :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have hj := hi.precomp (g := fun k => n+k) (fun _ _ h => Nat.add_left_cancel h)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).1 hj]
  simp [μ,Measure.infinitePi_map_eval]

/-- A first success event is independent of the untouched suffix. -/
theorem successAt_independent_tail (p : I) (n : ℕ) (t : Set (ℕ → Bool)) (ht : MeasurableSet t) :
    let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
    μ (successAt n ∩ (fun f k => f (n+1+k)) ⁻¹' t) = μ (successAt n) * μ t := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  let pre := {j : ℕ | j < n+1}
  let post := {j : ℕ | n+1 ≤ j}
  have hdis : Disjoint pre post := Set.disjoint_left.2 (fun _ h₁ h₂ => Nat.not_lt_of_ge h₂ h₁)
  have hi : iIndepFun (fun i (f : ℕ → Bool) => f i) μ :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  let left (f : ℕ → Bool) (j : pre) := f j.val
  let right (f : ℕ → Bool) (j : post) := f j.val
  have h := hi.indepFun_set pre post hdis (fun _ => measurable_pi_apply _)
  let pattern (j : pre) : Bool := decide (j.val = n)
  let shift (f : post → Bool) (k : ℕ) := f ⟨n+1+k, by dsimp [post]; omega⟩
  have hm : Measurable shift := measurable_pi_iff.2 (fun k => measurable_pi_apply _)
  have hh := h.comp (measurable_id : Measurable (id : (pre → Bool) → (pre → Bool))) hm
  have hl : left ⁻¹' {pattern} = successAt n := by
    rw [successAt_eq_box]
    ext f
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro h j hj
      have he := congrFun h ⟨j,hj⟩
      change f j = decide (j = n) at he
      by_cases hn : j = n <;> simpa [hn] using he
    · intro h
      funext j
      have hs := h j.val j.property
      change f j.val = decide (j.val = n)
      by_cases hn : j.val = n <;> simpa [hn] using hs
  have hr : shift ∘ right = fun f k => f (n+1+k) := rfl
  have htail : μ ((shift ∘ right) ⁻¹' t) = μ t := by
    rw [← Measure.map_apply (hm.comp (measurable_pi_iff.2 (fun i => measurable_pi_apply i.val))) ht,
      hr,shift_tape_law]
  change IndepFun left (shift ∘ right) μ at hh
  have he := hh.measure_inter_preimage_eq_mul {pattern} t (measurableSet_singleton pattern) ht
  rw [hl,htail,hr] at he
  exact he

/-- Reveal the first waiting time and remove the inspected prefix. -/
noncomputable def splitWait (f : ℕ → Bool) : ℕ × (ℕ → Bool) :=
  (firstSuccess f,fun j => f (firstSuccess f + 1 + j))

theorem measurable_splitWait : Measurable splitWait := by
  apply measurable_firstSuccess.prodMk
  apply measurable_pi_iff.2
  intro k
  have h : Measurable (fun f => (f,firstSuccess f + 1 + k)) :=
    measurable_id.prodMk ((measurable_of_countable (fun n : ℕ => n+1+k)).comp measurable_firstSuccess)
  exact (measurable_read_at (A := Bool) (id : ℕ → ℕ) measurable_id).comp
    (measurable_swap.comp h)

/-- The tail after a random first success is still an independent
raw tape. Iterating this identity does not condition on geometric
success of the physical embedding. -/
theorem splitWait_law (p : I) (hp : p ≠ 0) :
    MeasurePreserving splitWait (Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)))
      ((geometricMeasure p).prod (Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)))) := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber(true,false,p))
  refine ⟨measurable_splitWait,?_⟩
  apply Measure.ext_prod
  intro a b ha hb
  rw [Measure.map_apply measurable_splitWait (ha.prod hb),Measure.prod_prod]
  let ev (n : a) := successAt n.val ∩ (fun f k => f (n.val+1+k)) ⁻¹' b
  have hmeas (n : a) : MeasurableSet (ev n) :=
    (successAt_measurable _).inter ((measurable_pi_iff.2 (fun _ => measurable_pi_apply _)) hb)
  have hdis : Pairwise (fun i j : a => Disjoint (ev i) (ev j)) := by
    intro i j hij
    exact (successAt_pairwise (fun he => hij (Subtype.ext he))).mono Set.inter_subset_left Set.inter_subset_left
  have hAE : splitWait ⁻¹' (a ×ˢ b) =ᵐ[μ] ⋃ n : a, ev n := by
    filter_upwards [ae_tape_has_success p hp] with f hf
    apply propext
    constructor
    · rintro ⟨h₁,h₂⟩
      exact Set.mem_iUnion.2 ⟨⟨firstSuccess f,h₁⟩,firstSuccess_mem_successAt hf,h₂⟩
    · intro h
      obtain ⟨n,hn,ht⟩ := Set.mem_iUnion.mp h
      have he := successAt_firstSuccess hn
      change firstSuccess f ∈ a ∧ (fun k => f (firstSuccess f + 1 + k)) ∈ b
      rw [he]
      exact ⟨n.property,ht⟩
  rw [measure_congr hAE,measure_iUnion hdis hmeas]
  simp_rw [show ∀ n : a, μ (ev n) = geometricMeasure p {n.val} * μ b from fun n => by
    change μ (successAt n.val ∩ (fun f k => f (n.val+1+k)) ⁻¹' b) = _
    rw [successAt_independent_tail p n.val b hb,successAt_mass,geometricMeasure_singleton hp]]
  calc
    _ = (∑' i : a, geometricMeasure p {i.val}) * μ b := ENNReal.tsum_mul_right
    _ = _ := by
      rw [← measure_iUnion (fun i j h => disjoint_singleton.2
        (fun he => h (Subtype.ext he))) (fun i : a => measurableSet_singleton i.val)]
      rw [show (⋃ i : a, ({i.val} : Set ℕ)) = a by ext n; simp]

/-- Parse consecutive waits from the same tape, restarting just after
each success. -/
noncomputable def waitingPrefix : (n : ℕ) → (ℕ → Bool) → (Fin n → ℕ)
  | 0, _ => Fin.elim0
  | n+1, f => Fin.cons (splitWait f).1 (waitingPrefix n (splitWait f).2)

/-- Consecutive adaptive geometric waits are mutually independent.
The unused suffix is discarded after extracting the last wait. -/
theorem waitingPrefix_law (p : I) (hp : p ≠ 0) (n : ℕ) :
    MeasurePreserving (waitingPrefix n) (Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)))
      (Measure.pi (fun _ : Fin n => geometricMeasure p)) := by
  induction n with
  | zero =>
    refine ⟨measurable_const,?_⟩
    dsimp only [waitingPrefix]
    rw [Measure.map_const,measure_univ,one_smul]
    apply Measure.ext_of_singleton
    intro f
    have he : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst f
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),Measure.pi_singleton]
    simp
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℕ) 0
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => geometricMeasure p) 0).symm
    have h := ((MeasurePreserving.id (geometricMeasure p)).prod ih).comp (splitWait_law p hp)
    have he : (⇑E.symm : ℕ × (Fin n → ℕ) → Fin (n+1) → ℕ) = fun x => Fin.cons x.1 x.2 := by
      funext x k
      cases k using Fin.cases <;> simp [E,MeasurableEquiv.piFinSuccAbove,Fin.succAbove_zero]
    have hh := hE.comp h
    change MeasurePreserving (E.symm ∘ _) _ _ at hh
    rw [he] at hh
    exact hh

/-- Across the two ideal trees one may index fresh ray tapes by a
disjoint sum. Their waiting times have the joint product geometric law. -/
theorem joint_waiting_law {L : Type*} (p : I) (hp : p ≠ 0) :
    (Measure.infinitePi (fun _ : L => Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)))).map
      (fun z l => firstSuccess (z l)) = Measure.infinitePi (fun _ : L => geometricMeasure p) := by
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_firstSuccess)]
  simp [firstSuccess_law p hp]

end LorentzMirror.Affine
