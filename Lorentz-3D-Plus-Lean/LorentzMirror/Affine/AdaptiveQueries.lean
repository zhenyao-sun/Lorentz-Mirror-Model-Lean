import LorentzMirror.Affine.FreshCoins
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.List.TakeDrop

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

namespace LorentzMirror.Affine.Adaptive

variable {S : Type*} [DecidableEq S]

/-- A query may depend on all the answers already seen. -/
abbrev Query (S : Type*) := List Bool → S

/-- Was the next physical site already queried in this transcript? -/
def repeated (query : Query S) (h : List Bool) : Prop :=
  ∃ j < h.length, query (h.take j) = query h

instance (query : Query S) (h : List Bool) : Decidable (repeated query h) :=
  decidable_of_iff (∃ j ∈ Finset.range h.length, query (h.take j) = query h)
    (by simp [repeated])

/-- Fresh sites read the real field. At a repeated site the ideal exploration
reads a new fictitious coin, indexed by the time of the query. -/
def source (query : Query S) (h : List Bool) : S ⊕ ℕ :=
  if repeated query h then .inr h.length else .inl (query h)

theorem source_ne_earlier (query : Query S) (h : List Bool) {j : ℕ}
    (hj : j < h.length) : source query (h.take j) ≠ source query h := by
  have hlen : (h.take j).length = j := by simp [List.length_take, Nat.min_eq_left hj.le]
  by_cases h₁ : repeated query (h.take j) <;> by_cases h₂ : repeated query h
  · simp [source, h₁, h₂, hlen, hj.ne]
  · simp [source, h₁, h₂]
  · simp [source, h₁, h₂]
  · simp only [source, ite_eq_right h₁, ite_eq_right h₂, Sum.inl.injEq]
    exact fun he => h₂ ⟨j, hj, Sum.inl.inj he⟩

/-- The replay uses actual site flags together with a separate tape. -/
def history (query : Query S) (field : S ⊕ ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => let h := history query field n; h ++ [field (source query h)]

@[simp] theorem length_history (query : Query S) (field : S ⊕ ℕ → Bool) (n : ℕ) :
    (history query field n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

/-- The next answer of the ideal adaptive exploration. -/
def answer (query : Query S) (field : S ⊕ ℕ → Bool) (n : ℕ) : Bool :=
  field (source query (history query field n))

theorem history_take (query : Query S) (field : S ⊕ ℕ → Bool) {j n : ℕ} (hj : j ≤ n) :
    (history query field n).take j = history query field j := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases hh : j ≤ n
    · have hl : j ≤ (history query field n).length := by simpa using hh
      rw [history, List.take_append_of_le_length hl, ih hh]
    · have h : j = n + 1 := by omega
      subst j
      exact List.take_of_length_le (by simp)

theorem history_get (query : Query S) (field : S ⊕ ℕ → Bool) {j n : ℕ} (hj : j < n) :
    (history query field n)[j]'(by simpa using hj) = answer query field j := by
  have hh := history_take query field (j := j + 1) (n := n) (by omega)
  have hget := List.getElem_of_eq hh (i := j) (by simp [hj])
  simpa [history, answer, List.getElem_append_right] using hget

def report (query : Query S) (h : List Bool) : Set (S ⊕ ℕ → Bool) :=
  {field | history query field h.length = h}

def readSources (query : Query S) (h : List Bool) : Finset (S ⊕ ℕ) :=
  (Finset.range h.length).image (fun j => source query (h.take j))

def sourceConstraint (query : Query S) (h : List Bool) (s : S ⊕ ℕ) : Set Bool :=
  {b | ∀ j : Fin h.length, source query (h.take j.val) = s → b = h[j.val]}

/-- Each reported adaptive history is an ordinary cylinder even though the
queried site may depend on earlier flags. -/
theorem report_eq_pi (query : Query S) (h : List Bool) :
    report query h = Set.pi (readSources query h : Set (S ⊕ ℕ)) (sourceConstraint query h) := by
  ext field
  constructor
  · intro hf s _ j hs
    have htake := history_take query field (j := j.val) (n := h.length) j.isLt.le
    have hbit := history_get query field j.isLt
    change history query field h.length = h at hf
    have hb : (history query field h.length)[j]'(by simp) = h[j.val] := by
      exact List.getElem_of_eq hf _
    rw [hf] at htake
    rw [← hs, htake]
    exact hbit.symm.trans hb
  · intro hf
    change history query field h.length = h
    have hprefix (j : ℕ) (hj : j ≤ h.length) : history query field j = h.take j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj' : j < h.length := by omega
        have hm : source query (h.take j) ∈ readSources query h :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj', rfl⟩
        have ha := hf _ hm ⟨j,hj'⟩ rfl
        rw [history, ih (by omega)]
        change h.take j ++ [field (source query (h.take j))] = _
        rw [ha, List.take_succ_eq_append_getElem hj']
    simpa using hprefix h.length le_rfl

theorem report_measurable (query : Query S) (h : List Bool) : MeasurableSet (report query h) := by
  rw [report_eq_pi]
  exact MeasurableSet.pi (readSources query h).countable_toSet
    (fun s _ => (sourceConstraint query h s).to_countable.measurableSet)

/-- For either value of the next answer the history cylinder factors from
that answer. This includes the case where the next coordinate is fictitious. -/
theorem report_fresh_atom (query : Query S) (h : List Bool) (b : Bool) (p : I) :
    let ν := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    ν (report query h ∩ {F | F (source query h) = b}) =
      ν (report query h) * Ber(true, false, p) {b} := by
  classical
  rw [report_eq_pi]
  let A := sourceConstraint query h
  let old := readSources query h
  let s := source query h
  let B := Function.update A s ({b} : Set Bool)
  have hs : s ∉ old := by
    rintro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    exact source_ne_earlier query h (Finset.mem_range.mp hj) he
  have he : Set.pi (old : Set (S ⊕ ℕ)) A ∩ {F | F s = b} =
      Set.pi (↑(insert s old) : Set (S ⊕ ℕ)) B := by
    ext F
    constructor
    · rintro ⟨hF, hb⟩ q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa [B] using hb
      · have hn : q ≠ s := fun h => hs (h ▸ hq)
        simpa [B, Function.update_of_ne hn] using hF q hq
    · intro hF
      refine ⟨fun q hq => ?_, ?_⟩
      · have hn : q ≠ s := fun h => hs (h ▸ hq)
        simpa [B, Function.update_of_ne hn] using hF q (Finset.mem_insert_of_mem hq)
      · simpa [B] using hF s (Finset.mem_insert_self s old)
  change Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
      (Set.pi (old : Set (S ⊕ ℕ)) A ∩ {F | F s = b}) = _
  rw [he, Measure.infinitePi_pi _ (fun q _ => (B q).to_countable.measurableSet),
    Measure.infinitePi_pi _ (fun q _ => (A q).to_countable.measurableSet),
    Finset.prod_insert hs, mul_comm]
  simp only [B, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hn : q ≠ s := fun h => hs (h ▸ hq)
  simp [B, Function.update_of_ne hn]

/-- Exact transcript law for the mixed real and fictitious tape. In
particular this constructs the iid ideal answers despite adaptive queries. -/
theorem history_probability (query : Query S) (h : List Bool) (p : I) :
    Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p)) (report query h) =
      (h.map (fun b => Ber(true, false, p) {b})).prod := by
  induction h using List.reverseRecOn with
  | nil => simp [report, history]
  | @append_singleton h b ih =>
    have he : report query (h ++ [b]) = report query h ∩ {F | F (source query h) = b} := by
      ext F
      simp only [report, Set.mem_inter_iff, Set.mem_ofPred_eq, List.length_append,
        List.length_singleton, history]
      constructor
      · intro hh
        have ht := congrArg (List.take h.length) hh
        have hf : history query F h.length = h := by
          simpa [List.take_append_of_le_length] using ht
        refine ⟨hf, ?_⟩
        rw [hf] at hh
        simpa using hh
      · rintro ⟨hf, hb⟩
        rw [hf, hb]
    rw [he, report_fresh_atom, ih]
    simp

/-- The number of repeated queries already made by the recorded prefix. -/
def previousRepeats (query : Query S) (h : List Bool) : ℕ :=
  ((Finset.range h.length).filter fun j => repeated query (h.take j)).card

theorem previousRepeats_append (query : Query S) (h : List Bool) (b : Bool) :
    previousRepeats query (h ++ [b]) =
      previousRepeats query h + if repeated query h then 1 else 0 := by
  have htake (j : ℕ) (hj : j = h.length ∨ j < h.length) :
      (h ++ [b]).take j = h.take j :=
    List.take_append_of_le_length (by omega)
  have heq : ((Finset.range (h.length + 1)).filter fun j => repeated query ((h ++ [b]).take j)) =
      ((Finset.range (h.length + 1)).filter fun j => repeated query (h.take j)) := by
    apply Finset.filter_congr
    intro j hj
    rw [htake j (by have := Finset.mem_range.mp hj; omega)]
  unfold previousRepeats
  rw [List.length_append, List.length_singleton, heq, Finset.range_add_one]
  by_cases hh : repeated query h
  · have hm : repeated query (h.take h.length) := by simpa using hh
    rw [Finset.filter_insert, if_pos hm, if_pos hh, Finset.card_insert_of_notMem]
    simp
  · have hm : ¬ repeated query (h.take h.length) := by simpa using hh
    rw [Finset.filter_insert, if_neg hm, if_neg hh, add_zero]

/-- A repeat ordinal is unique along each actual run. This allows charging
one Bernoulli atom for each repeated site tested, independently of the
number of fresh sites scanned in between. -/
theorem previousRepeats_strict_on_repeat (query : Query S) (F : S ⊕ ℕ → Bool)
    {n m : ℕ} (hnm : n < m) (hn : repeated query (history query F n)) :
    previousRepeats query (history query F n) < previousRepeats query (history query F m) := by
  have hc : Monotone (fun n => previousRepeats query (history query F n)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [history, previousRepeats_append]
    omega
  have hstep : previousRepeats query (history query F n) <
      previousRepeats query (history query F (n + 1)) := by
    rw [history, previousRepeats_append, if_pos hn]
    omega
  exact hstep.trans_le (hc (Nat.succ_le_of_lt hnm))

/-- Uniform probability charge for a specified repeat ordinal, with no
deterministic time horizon and no factor for the number of possible reports. -/
theorem repeat_ordinal_failure (query : Query S) (k : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ {F | ∃ n : ℕ, repeated query (history query F n) ∧
      previousRepeats query (history query F n) = k ∧ answer query F n = true} ≤
      ENNReal.ofReal (p : ℝ) := by
  classical
  let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
  let H := {h : List Bool // repeated query h ∧ previousRepeats query h = k}
  let ev (h : H) := report query h.val ∩ {F | F (source query h.val) = true}
  have hu : {F | ∃ n : ℕ, repeated query (history query F n) ∧
      previousRepeats query (history query F n) = k ∧ answer query F n = true} =
      ⋃ h : H, ev h := by
    ext F
    constructor
    · rintro ⟨n, hr, hk, ht⟩
      refine Set.mem_iUnion.mpr ⟨⟨history query F n, hr, hk⟩, ?_⟩
      refine ⟨?_, ht⟩
      change history query F (history query F n).length = history query F n
      rw [length_history]
    · intro hf
      obtain ⟨h, hh, ht⟩ := Set.mem_iUnion.mp hf
      have he : history query F h.val.length = h.val := hh
      refine ⟨h.val.length, by rw [he]; exact h.prop.1, by rw [he]; exact h.prop.2, ?_⟩
      change F (source query h.val) = true at ht
      simpa only [answer, he] using ht
  have hm (h : H) : MeasurableSet (report query h.val) := report_measurable query _
  have hd : Pairwise (fun h j : H => Disjoint (report query h.val) (report query j.val)) := by
    intro h j hne
    rw [Set.disjoint_left]
    intro F hF jF
    have hh : history query F h.val.length = h.val := hF
    have hj : history query F j.val.length = j.val := jF
    have hEq : h.val.length = j.val.length := by
      by_contra hN
      rcases lt_or_gt_of_ne hN with hLt | hLt
      · have hc := previousRepeats_strict_on_repeat query F hLt (by rw [hh]; exact h.prop.1)
        rw [hh, hj, h.prop.2, j.prop.2] at hc
        exact (lt_irrefl _ hc)
      · have hc := previousRepeats_strict_on_repeat query F hLt (by rw [hj]; exact j.prop.1)
        rw [hh, hj, h.prop.2, j.prop.2] at hc
        exact (lt_irrefl _ hc)
    apply hne
    exact Subtype.ext (hh.symm.trans (hEq ▸ hj))
  rw [hu]
  change μ (⋃ h : H, ev h) ≤ _
  calc
    _ ≤ ∑' h : H, μ (ev h) := measure_iUnion_le ev
    _ = (∑' h : H, μ (report query h.val)) * ENNReal.ofReal (p : ℝ) := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro h
      rw [report_fresh_atom query h.val true p]
      rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (Set.mem_singleton true) (by decide : false ∉ ({true} : Set Bool))]
      rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
      rw [← measure_iUnion hd hm]
      have hm1 := measure_mono (μ := μ) (Set.subset_univ (⋃ h : H, report query h.val))
      rw [measure_univ] at hm1
      calc
        _ ≤ 1 * ENNReal.ofReal (p : ℝ) := by gcongr
        _ = _ := one_mul _

/-- The loss for the first M repeated queries is at most M times the mark
probability. The result does not multiply by the search length. -/
theorem bounded_repeat_failure (query : Query S) (M : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ {F | ∃ n : ℕ, repeated query (history query F n) ∧
      previousRepeats query (history query F n) < M ∧ answer query F n = true} ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  let ev (k : Fin M) := {F : S ⊕ ℕ → Bool | ∃ n : ℕ, repeated query (history query F n) ∧
    previousRepeats query (history query F n) = k.val ∧ answer query F n = true}
  have hu : {F : S ⊕ ℕ → Bool | ∃ n : ℕ, repeated query (history query F n) ∧
      previousRepeats query (history query F n) < M ∧ answer query F n = true} =
      ⋃ k : Fin M, ev k := by
    ext F
    constructor
    · rintro ⟨n, hr, hk, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨_, hk⟩, ⟨n, hr, rfl, ht⟩⟩
    · intro hf
      obtain ⟨k, n, hr, hk, ht⟩ := Set.mem_iUnion.mp hf
      exact ⟨n, hr, hk.symm ▸ k.isLt, ht⟩
  rw [hu]
  let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
  calc
    _ ≤ ∑ k, μ (ev k) := measure_iUnion_fintype_le μ ev
    _ ≤ ∑ _ : Fin M, ENNReal.ofReal (p : ℝ) :=
      Finset.sum_le_sum fun k _ => repeat_ordinal_failure query k.val p
    _ = _ := by simp

/-- The real adaptive process always reads the physical flag, including
when a site is revisited. -/
def physicalHistory (query : Query S) (physical : S → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => let h := physicalHistory query physical n; h ++ [physical (query h)]

/-- Before the first incompatible fictitious coin, the physical and ideal
adaptive procedures have exactly the same history and query locations. -/
theorem physical_eq_history (query : Query S) (F : S ⊕ ℕ → Bool) (n : ℕ)
    (h : ∀ j < n, answer query F j = F (.inl (query (history query F j)))) :
    physicalHistory query (fun s => F (.inl s)) n = history query F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [physicalHistory, history, ih (fun j hj => h j (by omega))]
    exact congrArg (fun b => history query F n ++ [b]) (h n (by omega)).symm

/-- Geometrically certified repeated blank queries cost at most M p even
if the adaptive scan stops at its first discrepancy. The hypotheses in
the event describe the scan only at its first discrepancy. -/
theorem physical_history_failure_bound (query : Query S) (N M : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ {F | ∃ n < N,
      (∀ j < n, answer query F j = F (.inl (query (history query F j)))) ∧
      F (.inl (query (history query F n))) = false ∧
      previousRepeats query (history query F n) < M ∧
      physicalHistory query (fun s => F (.inl s)) (n + 1) ≠ history query F (n + 1)} ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  apply le_trans (measure_mono ?_) (bounded_repeat_failure query M p)
  rintro F ⟨n, _, hbefore, hblank, hcount, hdiff⟩
  have ha : answer query F n = true := by
    by_contra hn
    have hfalse : answer query F n = false := Bool.eq_false_iff.mpr hn
    apply hdiff
    exact physical_eq_history query F _ (fun j hj => by
      by_cases h : j = n
      · subst j
        exact hfalse.trans hblank.symm
      · exact hbefore j (by omega))
  have hr : repeated query (history query F n) := by
    by_contra hn
    unfold answer source at ha
    rw [ite_eq_right hn, hblank] at ha
    contradiction
  exact ⟨n, hr, hcount, ha⟩

/-- The endpoint atom for an ideal ray started after any fixed adaptive
history. The ray can be chosen from that history. -/
theorem ideal_first_mark_atom (query : Query S) (h : List Bool) (n : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ (report query (h ++ List.replicate n false ++ [true])) =
      μ (report query h) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ n *
        ENNReal.ofReal (p : ℝ) := by
  dsimp only
  rw [history_probability, history_probability]
  have ht : Ber(true, false, p) {true} = ENNReal.ofReal (p : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide : false ∉ ({true} : Set Bool))]
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  have hf : Ber(true, false, p) {false} = ↑(unitInterval.toNNReal (σ p)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by decide : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)]
  simp [ht, hf, mul_assoc]

end LorentzMirror.Affine.Adaptive
