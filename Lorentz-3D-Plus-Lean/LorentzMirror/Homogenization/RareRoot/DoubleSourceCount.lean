import LorentzMirror.Homogenization.RareRoot.AnnealedTerminalSigns
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

def doubleOutgoing (rank : State d → ℕ) (a c e : State d) : Set (State d → Bool) :=
  {bits | sharedPathForward rank bits (reverseState a) c = true ∧
    sharedPathForward rank bits a e = true}

theorem measurableSet_doubleOutgoing (rank : State d → ℕ) (a c e : State d) :
    MeasurableSet (doubleOutgoing rank a c e) := by
  have h (x y : State d) : Measurable (fun bits : State d → Bool => sharedPathForward rank bits x y) := by
    by_cases h : rank x < rank y
    · simpa [sharedPathForward,h] using (measurable_pi_apply x : Measurable fun f : State d → Bool => f x)
    · simpa [sharedPathForward,h,Function.comp_def] using
        (measurable_of_countable Bool.not).comp (measurable_pi_apply y : Measurable fun f : State d → Bool => f y)
  exact ((h _ _) (measurableSet_singleton true)).inter ((h _ _) (measurableSet_singleton true))

private theorem doubleOutgoing_test_indepFun (rank : State d → ℕ) (a c e b x y : State d)
    (h : Disjoint (trueExitSignKeys rank a c e) (trueExitSignKeys rank b x y)) :
    IndepFun (fun bits => decide (bits ∈ doubleOutgoing rank a c e))
      (fun bits => decide (bits ∈ doubleOutgoing rank b x y)) (commonSignLaw d) := by
  let A := trueExitSignKeys rank a c e
  let B := trueExitSignKeys rank b x y
  let read (S : Finset (State d)) (bits : State d → Bool) (k : S) := bits k.val
  let extend (S : Finset (State d)) (bits : S → Bool) (k : State d) :=
    if hk : k ∈ S then bits ⟨k,hk⟩ else false
  let test (a c e : State d) (bits : State d → Bool) := decide (bits ∈ doubleOutgoing rank a c e)
  have htest (r u v : State d) (bits : State d → Bool) :
      test r u v (extend (trueExitSignKeys rank r u v) (read _ bits)) = test r u v bits := by
    change decide (_ ∈ doubleOutgoing rank r u v) = decide (_ ∈ doubleOutgoing rank r u v)
    congr 1
    apply propext
    simp only [doubleOutgoing,mem_ofPred_eq,← outgoingBit_eq_iff]
    simp [extend,read,trueExitSignKeys]
  let F (bits : A → Bool) := test a c e (extend A bits)
  let G (bits : B → Bool) := test b x y (extend B bits)
  have hInd : iIndepFun (fun a (bits : State d → Bool) => bits a) (commonSignLaw d) :=
    iIndepFun_infinitePi (X := fun _ (v : Bool) => v) (fun _ => measurable_id)
  have hi : IndepFun (read A) (read B) (commonSignLaw d) :=
    hInd.indepFun_finset A B h (fun k => measurable_pi_apply k)
  have hF : F ∘ read A = test a c e := funext (htest a c e)
  have hG : G ∘ read B = test b x y := funext (htest b x y)
  rw [show (fun bits => decide (bits ∈ doubleOutgoing rank a c e)) = test a c e from rfl,
    show (fun bits => decide (bits ∈ doubleOutgoing rank b x y)) = test b x y from rfl,← hF,← hG]
  exact hi.comp (measurable_of_countable F) (measurable_of_countable G)

/-- The weighted number of double sources, centered by one for each
actual separating cut after multiplying the double-source indicator
by four. This is the physical frozen-window sign count in (33). -/
theorem frozenDoubleSourceCount_centered_sq_le
    (ω : Environment d) (cut : PhysicalBond d → Bool) (rank : State d → ℕ)
    (W : Finset (PhysicalBond d)) (a c e : PhysicalBond d → State d) (n m : PhysicalBond d → ℕ)
    (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (hc : ∀ r ∈ W, terminalReadout ω (infiniteKept cut) (a r) = some (n r,c r))
    (he : ∀ r ∈ W, terminalReadout ω (infiniteKept cut) (reverseState (a r)) = some (m r,e r))
    (hsep : ∀ r ∈ W, c r ≠ a r)
    (weight : PhysicalBond d → ℝ) (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    (∫ bits, (∑ r ∈ W, weight r *
      ((if bits ∈ doubleOutgoing rank (a r) (c r) (e r) then (4 : ℝ) else 0) - 1))^2
      ∂commonSignLaw d) ≤ 36 * (W.card : ℝ) := by
  let μ := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let event (r : PhysicalBond d) := doubleOutgoing rank (a r) (c r) (e r)
  let keys (r : PhysicalBond d) := trueExitSignKeys rank (a r) (c r) (e r)
  let X (r : PhysicalBond d) (bits : State d → Bool) :=
    weight r * ((event r).indicator (fun _ => (4 : ℝ)) bits - 1)
  have hnorm (r : PhysicalBond d) (hr : r ∈ W) (bits : State d → Bool) : ‖X r bits‖ ≤ 3 := by
    unfold X
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hit : bits ∈ event r
    · simp only [indicator_of_mem hit]
      norm_num
      nlinarith [hw r hr]
    · simp only [indicator_of_notMem hit]
      norm_num
      linarith [hw r hr]
  have hLp (r : PhysicalBond d) (hr : r ∈ W) : MemLp (X r) 2 μ := by
    have hm : Measurable (X r) := measurable_const.mul
      ((measurable_const.indicator (measurableSet_doubleOutgoing rank (a r) (c r) (e r))).sub_const 1)
    exact MemLp.of_bound hm.aestronglyMeasurable 3 (ae_of_all _ (hnorm r hr))
  have hmean (r : PhysicalBond d) (hr : r ∈ W) : (∫ bits, X r bits ∂μ) = 0 := by
    unfold X
    rw [integral_const_mul,integral_sub ((integrable_const _).indicator (measurableSet_doubleOutgoing _ _ _ _))
      (integrable_const _),integral_indicator (measurableSet_doubleOutgoing _ _ _ _),setIntegral_const,integral_const]
    have hp : μ (event r) = ((2 : ℝ≥0∞)⁻¹)^2 :=
      separatedRoot_twoOutgoing_signLaw ω cut rank (hc r hr) (he r hr) (hsep r hr)
    simp only [smul_eq_mul,Measure.real]
    change weight r * ((μ (event r)).toReal * 4 - (μ univ).toReal * 1) = 0
    rw [hp,measure_univ]
    norm_num
  have hCov (r t : PhysicalBond d) (hr : r ∈ W) (ht : t ∈ W) :
      cov[X r, X t; μ] ≤ if Disjoint (keys r) (keys t) then (0 : ℝ) else 9 := by
    split_ifs with h
    · let f (b : Bool) := weight r * ((if b then (4 : ℝ) else 0) - 1)
      let g (b : Bool) := weight t * ((if b then (4 : ℝ) else 0) - 1)
      have hf : f ∘ (fun bits => decide (bits ∈ event r)) = X r := by
        funext bits
        by_cases hit : bits ∈ event r <;> simp [f,X,hit]
      have hg : g ∘ (fun bits => decide (bits ∈ event t)) = X t := by
        funext bits
        by_cases hit : bits ∈ event t <;> simp [g,X,hit]
      have hi := (doubleOutgoing_test_indepFun rank (a r) (c r) (e r) (a t) (c t) (e t) h).comp
        (measurable_of_countable f) (measurable_of_countable g)
      rw [hf,hg] at hi
      exact (hi.covariance_eq_zero (hLp r hr) (hLp t ht)).le
    · rw [covariance_eq_sub (hLp r hr) (hLp t ht),hmean r hr,hmean t ht,zero_mul,sub_zero]
      calc
        _ ≤ ∫ _ : State d → Bool, (9 : ℝ) ∂μ := by
          apply integral_mono ((hLp r hr).integrable_mul (hLp t ht)) (integrable_const _)
          intro bits
          change X r bits * X t bits ≤ 9
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            simpa only [Real.norm_eq_abs,show (3 : ℝ) * 3 = 9 by norm_num] using
              mul_le_mul (hnorm r hr bits) (hnorm t ht bits) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
        _ = _ := by simp
  have hdep (r : PhysicalBond d) (hr : r ∈ W) :
      (W.filter fun t => ¬ Disjoint (keys r) (keys t)).card ≤ 4 := by
    refine (Finset.card_le_card (t := W.filter fun b => ∃ k,
      cutUsesTerminalBit ω cut rank k (physicalBond (a r)) ∧ cutUsesTerminalBit ω cut rank k b)
      ?_).trans (cutUsesTerminalBit_dependency_card_le_four _ _ _ (hc r hr) (he r hr) W)
    intro t ht
    obtain ⟨ht,hmeet⟩ := Finset.mem_filter.mp ht
    obtain ⟨k,hkr,hkt⟩ := Finset.not_disjoint_iff.mp hmeet
    have hk₁ := (cutUsesTerminalBit_eq_two_keys ω cut rank (hc r hr) (he r hr) k).mpr
      (by simpa only [keys,trueExitSignKeys,Finset.mem_insert,Finset.mem_singleton] using hkr)
    have hk₂ := (cutUsesTerminalBit_eq_two_keys ω cut rank (hc t ht) (he t ht) k).mpr
      (by simpa only [keys,trueExitSignKeys,Finset.mem_insert,Finset.mem_singleton] using hkt)
    exact Finset.mem_filter.mpr ⟨ht,k,hk₁,ha t ht ▸ hk₂⟩
  have hL : MemLp (fun bits => ∑ r ∈ W, X r bits) 2 μ := memLp_finsetSum _ (fun r hr => hLp r hr)
  have hsum : (∫ bits, ∑ r ∈ W, X r bits ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun r hr => (hLp r hr).integrable (by norm_num))]
    exact Finset.sum_eq_zero hmean
  change (∫ bits, (∑ r ∈ W, X r bits)^2 ∂μ) ≤ _
  rw [← show Var[fun bits => ∑ r ∈ W, X r bits; μ] = (∫ bits, (∑ r ∈ W, X r bits)^2 ∂μ) by
      rw [variance_eq_integral hL.aemeasurable,hsum]; simp only [sub_zero],
    variance_fun_sum' hLp]
  calc
    _ ≤ ∑ r ∈ W, ∑ t ∈ W, if Disjoint (keys r) (keys t) then (0 : ℝ) else 9 :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hCov r t hr ht
    _ ≤ ∑ _ ∈ W, (36 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← show (∑ t ∈ W.filter (fun t => ¬ Disjoint (keys r) (keys t)), (9 : ℝ)) =
          ∑ t ∈ W, if Disjoint (keys r) (keys t) then (0 : ℝ) else 9 by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by by_cases h : Disjoint (keys r) (keys t) <;> simp [h]]
      rw [Finset.sum_const,nsmul_eq_mul]
      have hd : ((W.filter fun t => ¬Disjoint (keys r) (keys t)).card : ℝ) ≤ 4 := by
        exact_mod_cast hdep r hr
      linarith
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- Given genuine physical readouts, the actual double-source
event is exactly the frozen pair of outgoing sign tests on a
separating root. -/
theorem doubleSourceEvent_iff_doubleOutgoing {z : CutSampleSpace d}
    (a : State d) (rank : State d → ℕ) (bits : State d → Bool) {n m : ℕ} {c e : State d}
    (hc : terminalReadout z.1 (infiniteKept z.2) a = some (n,c))
    (he : terminalReadout z.1 (infiniteKept z.2) (reverseState a) = some (m,e)) :
    (z,bits) ∈ doubleSourceEvent a rank ↔
      z ∈ separatedRootEvent a ∧ bits ∈ doubleOutgoing rank a c e := by
  change (_ ∧ ∃ _ _ _ _, _ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hs,n',m',c',e',hc',he',h₁,h₂⟩
    have hec : c' = c := congrArg Prod.snd (Option.some.inj (hc'.symm.trans hc))
    have hee : e' = e := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
    exact ⟨hs,hec ▸ h₁,hee ▸ h₂⟩
  · rintro ⟨hs,h₁,h₂⟩
    exact ⟨hs,n,m,c,e,hc,he,h₁,h₂⟩

/-- Centered sign-count error on the original matching, cut and
common-sign sample. -/
noncomputable def doubleSourceCountError (rank : State d → ℕ) (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ) (z : DoubleSourceSample d) : ℝ :=
  ∑ r ∈ W, weight r * ((doubleSourceEvent (a r) rank).indicator (fun _ => 4) z -
    (separatedRootEvent (a r)).indicator (fun _ => 1) z.1)

theorem doubleSourceCountError_memLp (p : ℝ) (rate : I)
    (rank : State d → ℕ) (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (weight : PhysicalBond d → ℝ) (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    MemLp (doubleSourceCountError rank W a weight) 2 (doubleSourceSampleLaw d p rate) := by
  let _ : IsProbabilityMeasure (doubleSourceSampleLaw d p rate) := by
    unfold doubleSourceSampleLaw cutSampleLaw commonSignLaw
    infer_instance
  have hM : Measurable (doubleSourceCountError rank W a weight) := by
    apply Finset.measurable_sum
    intro r _
    exact measurable_const.mul ((measurable_const.indicator (measurableSet_doubleSourceEvent _ _)).sub
      ((measurable_const.indicator (measurableSet_separatedRootEvent _)).comp measurable_fst))
  refine (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 ?_
  have hI : Integrable (fun z => (doubleSourceCountError rank W a weight z)^2)
      (doubleSourceSampleLaw d p rate) := by
    apply Integrable.of_bound (hM.pow_const 2).aestronglyMeasurable (((W.card : ℝ) * 5)^2)
    apply ae_of_all
    intro z
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold doubleSourceCountError
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ W, (5 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Real.norm_eq_abs,abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hw r hr)).trans ?_
        by_cases h₁ : z ∈ doubleSourceEvent (a r) rank <;>
          by_cases h₂ : z.1 ∈ separatedRootEvent (a r) <;> norm_num [h₁,h₂]
      _ = _ := by simp [nsmul_eq_mul]
  exact hI

/-- The original-law double-source count concentrates around the
separating cut count at variance scale rate times window size. -/
theorem doubleSourceCountError_sq_le (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (weight : PhysicalBond d → ℝ) (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    (∫ z, (doubleSourceCountError rank W a weight z)^2 ∂doubleSourceSampleLaw d p rate) ≤
      36 * ((W.card : ℝ) * (rate : ℝ)) := by
  let μ := cutSampleLaw d p rate
  let ν := commonSignLaw d
  let _ : IsProbabilityMeasure μ := by unfold μ cutSampleLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let f (z : DoubleSourceSample d) := (doubleSourceCountError rank W a weight z)^2
  have hI : Integrable f (μ.prod ν) :=
    (memLp_two_iff_integrable_sq (doubleSourceCountError_memLp p rate rank W a weight hw).aestronglyMeasurable).mp
      (doubleSourceCountError_memLp p rate rank W a weight hw)
  have hR (r : PhysicalBond d) : ∀ᵐ z ∂μ, z ∈ separatedRootEvent (a r) →
      ∃ n m c e, terminalReadout z.1 (infiniteKept z.2) (a r) = some (n,c) ∧
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m,e) ∧ c ≠ a r := by
    let E : Set (CutSampleSpace d) := {z | z ∈ separatedRootEvent (a r) →
      ∃ n m c e, terminalReadout z.1 (infiniteKept z.2) (a r) = some (n,c) ∧
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m,e) ∧ c ≠ a r}
    have hE : MeasurableSet E := by
      rw [show E = (separatedRootEvent (a r))ᶜ ∪
          ⋃ n : ℕ, ⋃ m : ℕ, ⋃ c : State d, ⋃ e : State d, ⋃ (_ : c ≠ a r),
            {z | terminalReadout z.1 (infiniteKept z.2) (a r) = some (n,c)} ∩
            {z | terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m,e)} by
        ext z
        simp only [E,mem_ofPred_eq,imp_iff_not_or,mem_union,mem_compl_iff,mem_iUnion,mem_inter_iff]
        constructor
        · rintro (h | ⟨n,m,c,e,hc,he,hn⟩)
          · exact Or.inl h
          · exact Or.inr ⟨n,m,c,e,hn,hc,he⟩
        · rintro (h | ⟨n,m,c,e,hn,hc,he⟩)
          · exact Or.inl h
          · exact Or.inr ⟨n,m,c,e,hc,he,hn⟩]
      exact (measurableSet_separatedRootEvent _).compl.union
        (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun c =>
          MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
            ((measurable_infiniteTerminalReadout _) (measurableSet_singleton _)).inter
              ((measurable_infiniteTerminalReadout _) (measurableSet_singleton _)))
    exact (Measure.ae_prod_iff_ae_ae hE).mpr (ae_of_all _ fun ω => by
      filter_upwards [separatedCutRoot_ae_iff_distinct_exit ω (a r) rate hpos,
        all_cut_terminals_have_traversal_ae ω rate hpos] with cut hsep hread
      intro hz
      obtain ⟨hcut,n,c,hc,hc'⟩ := hsep.mp hz
      obtain ⟨m,hm⟩ := hread (reverseState (a r)) (by rwa [physicalBond_reverseState])
      exact ⟨n,m,c,stateAt ω (reverseState (a r)) m,hc',
        terminalReadout_eq_some_iff.mpr ⟨hm,rfl⟩,hc⟩)
  have hB : ∀ᵐ z ∂μ, (∫ bits, f (z,bits) ∂ν) ≤ 36 * unforcedCutCount W z.2 := by
    filter_upwards [ae_all_iff.mpr hR] with z hz
    let C := W.filter fun r => z ∈ separatedRootEvent (a r)
    have hdata (r : PhysicalBond d) (hr : r ∈ C) := hz r (Finset.mem_filter.mp hr).2
    let n (r : PhysicalBond d) := terminalTime z.1 (infiniteKept z.2) (a r)
    let m (r : PhysicalBond d) := terminalTime z.1 (infiniteKept z.2) (reverseState (a r))
    let hc (r : PhysicalBond d) := frozenExitLabel (a r) z
    let he (r : PhysicalBond d) := frozenExitLabel (reverseState (a r)) z
    have hL (r : PhysicalBond d) (hr : r ∈ C) :
        terminalReadout z.1 (infiniteKept z.2) (a r) = some (n r,hc r) := by
      obtain ⟨n',_,c,_,h,_,_⟩ := hdata r hr
      unfold n hc terminalTime frozenExitLabel
      rw [h]
      rfl
    have hR' (r : PhysicalBond d) (hr : r ∈ C) :
        terminalReadout z.1 (infiniteKept z.2) (reverseState (a r)) = some (m r,he r) := by
      obtain ⟨_,m',_,e,_,h,_⟩ := hdata r hr
      unfold m he terminalTime frozenExitLabel
      rw [h]
      rfl
    have hsep (r : PhysicalBond d) (hr : r ∈ C) : hc r ≠ a r := by
      obtain ⟨_,_,c,_,h,_,hn⟩ := hdata r hr
      unfold hc frozenExitLabel
      rw [h]
      exact hn
    have hEq (bits : State d → Bool) : f (z,bits) =
        (∑ r ∈ C, weight r * ((if bits ∈ doubleOutgoing rank (a r) (hc r) (he r)
          then (4 : ℝ) else 0) - 1))^2 := by
      unfold f doubleSourceCountError C
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : z ∈ separatedRootEvent (a r)
      · have hr' : r ∈ C := Finset.mem_filter.mpr ⟨hr,h⟩
        have hh := doubleSourceEvent_iff_doubleOutgoing (a r) rank bits (hL r hr') (hR' r hr')
        have hh' : (z,bits) ∈ doubleSourceEvent (a r) rank ↔
            bits ∈ doubleOutgoing rank (a r) (hc r) (he r) := hh.trans (by simp [h])
        rw [indicator_apply,indicator_of_mem h,if_pos h,hh']
      · have hnot : (z,bits) ∉ doubleSourceEvent (a r) rank := fun hh => h hh.1
        simp [h,hnot]
    have hC : (C.card : ℝ) ≤ unforcedCutCount W z.2 := by
      have hs : C ⊆ W.filter (fun r => z.2 r = true) := by
        intro r hr
        obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hw,ha r hw ▸ hz.1⟩
      unfold unforcedCutCount cutBit
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Finset.card_le_card hs
    simp_rw [hEq]
    exact (frozenDoubleSourceCount_centered_sq_le z.1 z.2 rank C a hc he n m
      (fun r hr => ha r (Finset.mem_filter.mp hr).1) hL hR' hsep weight
      (fun r hr => hw r (Finset.mem_filter.mp hr).1)).trans (mul_le_mul_of_nonneg_left hC (by norm_num))
  have hμ : MeasurePreserving (Prod.snd : CutSampleSpace d → _) μ (latticeCutLaw d rate) :=
    measurePreserving_snd
  have hi : Integrable (fun z : CutSampleSpace d => 36 * unforcedCutCount W z.2) μ :=
    (hμ.integrable_comp_of_integrable
      ((unforcedCutCount_memLp W rate).integrable (by norm_num))).const_mul _
  change (∫ z, f z ∂μ.prod ν) ≤ _
  rw [integral_prod f hI]
  refine (integral_mono_ae hI.integral_prod_left hi hB).trans_eq ?_
  have hm : AEStronglyMeasurable (unforcedCutCount W) (μ.map Prod.snd) := by
    rw [hμ.map_eq]
    exact ((unforcedCutCount_memLp W rate).integrable (by norm_num)).aestronglyMeasurable
  have hmap := integral_map hμ.measurable.aemeasurable hm
  rw [hμ.map_eq] at hmap
  rw [integral_const_mul,← hmap,integral_unforcedCutCount]

end LorentzMirror.Homogenization
