import LorentzMirror.Homogenization.TerminalMassPhysicalErrors
import LorentzMirror.Homogenization.TerminalAnchorIntegrability

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem terminalMass_normIntegral_finsetSum_le {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (F : ι → Ω → ℂ)
    (hF : ∀ i ∈ S, Integrable (F i) μ) :
    (∫ z, ‖∑ i ∈ S, F i z‖ ∂μ) ≤ ∑ i ∈ S, ∫ z, ‖F i z‖ ∂μ := by
  rw [← integral_finsetSum _ (fun i hi => (hF i hi).norm)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ fun i hi => (hF i hi).norm)
    (ae_of_all _ fun z => norm_sum_le _ _)

/-- Signed smooth tests are handled by the same graph regression
on each of their two nonnegative parts. -/
theorem rootedTerminalPrediction_physicalHalf_signed_L1_tendsto
    (hb : 1 < b) (hd : 2 < d) (p : ℝ) (i : Fin d) (opposite both : Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (f : ℕ → PhysicalBond d → ℂ) (hf : ∀ k r, ‖f k r‖ ≤ 1)
    (φ : ℕ → PhysicalBond d → ℝ) (hφ : ∀ k r, |φ k r| ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let a (x : Site d) : State d := if opposite then reverseState (x,(i,true)) else (x,(i,true))
    Tendsto (fun k => ∫ s : RootedSignedSample b d,
      ‖((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
        terminalGraphSourceWeight rank both (φ k) (a x) s •
          (rootedAssignedPayoff (f k ∘ physicalBond) (a x) s -
            reportedWalkMean (a x) (f k ∘ physicalBond) (rootedGraphReport (B := B)
              L M K slope rank s))‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate a
  let μ k := rootedSignedLaw b d p (rate k)
  let gap (k : ℕ) (q : State d) (s : RootedSignedSample b d) :=
    rootedAssignedPayoff (f k ∘ physicalBond) q s -
      reportedWalkMean q (f k ∘ physicalBond) (rootedGraphReport (B := B) L M K slope rank s)
  let S (w : ℕ → PhysicalBond d → ℝ) (k : ℕ) (s : RootedSignedSample b d) :=
    ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
      terminalGraphSourceWeight rank both (w k) (a x) s • gap k (a x) s
  let pos k r := max (φ k r) 0
  let neg k r := max (-φ k r) 0
  have hpos (k : ℕ) (r : PhysicalBond d) : 0 ≤ pos k r ∧ pos k r ≤ 1 :=
    ⟨le_max_right _ _, max_le ((abs_le.mp (hφ k r)).2) zero_le_one⟩
  have hneg (k : ℕ) (r : PhysicalBond d) : 0 ≤ neg k r ∧ neg k r ≤ 1 :=
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (hφ k r)).1]) zero_le_one⟩
  have h₁ := rootedTerminalPrediction_physicalHalf_L1_tendsto (B := B) hb hd p i opposite both
    ε hε hle hlim l u hlu L M K slope rank hr f hf pos hpos
  have h₂ := rootedTerminalPrediction_physicalHalf_L1_tendsto (B := B) hb hd p i opposite both
    ε hε hle hlim l u hlu L M K slope rank hr f hf neg hneg
  have hint (k : ℕ) (w : ℕ → PhysicalBond d → ℝ) (hw : ∀ r, 0 ≤ w k r ∧ w k r ≤ 1) :
      Integrable (S w k) (μ k) := by
    have : IsProbabilityMeasure (μ k) := by
      unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
      infer_instance
    unfold S
    refine Integrable.smul (f := fun s => ∑ x ∈ terminalMassSites (ε k) l u,
      terminalGraphSourceWeight rank both (w k) (a x) s • gap k (a x) s)
      ((ε k)^(d-2)) ?_
    apply integrable_finsetSum
    intro x _
    let q := a x
    have hE (t : State d) : MeasurableSet {s : RootedSignedSample b d | rootedOutgoingCutSource rank t s} := by
      obtain ⟨A,hA,hpre⟩ := measurableSet_rootedOutgoingCutSource (B := B) (b := b) L M K slope rank t
      rw [← hpre]
      exact (measurable_rootedGraphReport (B := B) (b := b) L M K slope rank) hA
    have hW : Measurable (terminalGraphSourceWeight (b := b) rank both (w k) q) := by
      apply Measurable.ite _ measurable_const measurable_const
      cases both
      · simpa using hE q
      · simp only [true_implies]
        change MeasurableSet ({s | rootedOutgoingCutSource rank q s} ∩
          {s | rootedOutgoingCutSource rank (reverseState q) s})
        exact (hE q).inter (hE (reverseState q))
    have hMean := (measurable_reportedWalkMean q (f k ∘ physicalBond)).comp
      (measurable_rootedGraphReport (B := B) (b := b) L M K slope rank)
    have hg : Measurable (gap k q) := (measurable_rootedAssignedPayoff _ _).sub hMean
    refine Integrable.of_bound (hW.smul hg).aestronglyMeasurable 2 (ae_of_all _ fun s => ?_)
    have hw' : ‖terminalGraphSourceWeight rank both (w k) q s‖ ≤ 1 := by
      unfold terminalGraphSourceWeight
      split
      · exact by rw [Real.norm_of_nonneg (hw _).1]; exact (hw _).2
      · simp
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw').trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add
      (rootedAssignedPayoff_norm_le _ zero_le_one (fun a => hf k (physicalBond a)) q s)
      (reportedWalkMean_norm_le _ zero_le_one (fun a => hf k (physicalBond a)) q _)).trans_eq (by norm_num)
  have hsplit (k : ℕ) (s : RootedSignedSample b d) : S φ k s = S pos k s-S neg k s := by
    unfold S
    rw [← smul_sub,← Finset.sum_sub_distrib]
    apply congrArg ((ε k)^(d-2) • ·)
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_smul]
    congr 1
    unfold terminalGraphSourceWeight
    split
    · dsimp [pos,neg]
      by_cases h : 0 ≤ φ k (physicalBond (a x)) <;> simp [max_eq_left,max_eq_right,h] <;> linarith
    · simp
  change Tendsto (fun k => ∫ s, ‖S φ k s‖ ∂μ k) atTop (𝓝 0)
  have ht := h₁.add h₂
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  change _ ≤ (∫ s, ‖S pos k s‖ ∂μ k) + ∫ s, ‖S neg k s‖ ∂μ k
  rw [← integral_add (hint k pos (hpos k)).norm (hint k neg (hneg k)).norm]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hint k pos (hpos k)).norm.add (hint k neg (hneg k)).norm) ?_
  exact ae_of_all _ fun s => by simpa only [hsplit k s] using norm_sub_le (S pos k s) (S neg k s)

private theorem terminalMass_normIntegral_finsetSum_tendsto {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (S : Finset ι) (F : ℕ → ι → Ω → ℂ)
    (hi : ∀ k i, i ∈ S → Integrable (F k i) (μ k))
    (ht : ∀ i ∈ S, Tendsto (fun k => ∫ z, ‖F k i z‖ ∂μ k) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ‖∑ i ∈ S, F k i z‖ ∂μ k) atTop (𝓝 0) := by
  have hu := tendsto_finsetSum S ht
  simp only [Finset.sum_const_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun k => terminalMass_normIntegral_finsetSum_le (μ k) S (F k) (hi k))

private theorem terminalMass_normIntegral_add_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (F G : ℕ → Ω → ℂ)
    (hFi : ∀ k, Integrable (F k) (μ k)) (hGi : ∀ k, Integrable (G k) (μ k))
    (hF : Tendsto (fun k => ∫ z, ‖F k z‖ ∂μ k) atTop (𝓝 0))
    (hG : Tendsto (fun k => ∫ z, ‖G k z‖ ∂μ k) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ‖F k z + G k z‖ ∂μ k) atTop (𝓝 0) := by
  have h := hF.add hG
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  rw [← integral_add (hFi k).norm (hGi k).norm]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((hFi k).norm.add (hGi k).norm)
    (ae_of_all _ fun z => norm_add_le _ _)

/-- On the original signed law the physical sink-minus-source sum and
its double-source reduction have vanishing L¹ difference. The test can
have either sign, and the two graph-prediction weights are kept exact. -/
theorem rootedPhysicalTerminalBoxMass_sub_doubleSource_L1_tendsto
    (hb : 1 < b) (hd : 2 < d) (p : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (f : ℕ → PhysicalBond d → ℂ) (hf : ∀ k r, ‖f k r‖ ≤ 1)
    (φ : ℕ → PhysicalBond d → ℝ) (hφ : ∀ k r, |φ k r| ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let U k q s := reportedWalkMean q (f k ∘ physicalBond)
      (rootedGraphReport (B := B) (b := b) L M K slope rank s)
    Tendsto (fun k => ∫ s : RootedSignedSample b d,
      ‖rootedPhysicalTerminalBoxMass (ε k) l u rank (φ k) (f k) (U k) s -
        ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u, ∑ i : Fin d,
          rootedDoubleSourceMassSlot rank (x,(i,true)) (φ k) (f k) (U k) s‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate U
  let μ k := rootedSignedLaw b d p (rate k)
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  let value k r := φ k r • f k r
  let payoff k r t := φ k r • f k t
  have hbnd (k : ℕ) (r t : PhysicalBond d) : ‖payoff k r t‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ (hφ k r) (norm_nonneg _) (hf k t)
  let S (sink : Bool) (k : ℕ) (i : Fin d) (s : RootedSignedSample b d) :=
    ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
      terminalSignErrorAt sink rank (x,(i,true)) (value k (physicalBond (x,(i,true))))
        (payoff k (physicalBond (x,(i,true)))) (rootedDoubleSourceProjection s)
  let a (opposite : Bool) (x : Site d) (i : Fin d) : State d :=
    if opposite then reverseState (x,(i,true)) else (x,(i,true))
  let P (opposite both : Bool) (k : ℕ) (i : Fin d) (s : RootedSignedSample b d) :=
    ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u,
      let q := a opposite x i
      terminalGraphSourceWeight rank both (φ k) q s •
        (rootedAssignedPayoff (f k ∘ physicalBond) q s - U k q s)
  have hSI (sink : Bool) (k : ℕ) (i : Fin d) : Integrable (S sink k i) (μ k) := by
    haveI := hμ k
    unfold S
    refine Integrable.smul (f := fun s => ∑ x ∈ terminalMassSites (ε k) l u,
      terminalSignErrorAt sink rank (x,(i,true)) (value k (physicalBond (x,(i,true))))
        (payoff k (physicalBond (x,(i,true)))) (rootedDoubleSourceProjection s))
      ((ε k)^(d-2)) ?_
    refine integrable_finsetSum _ fun x _ => ?_
    let q : State d := (x,(i,true))
    let r := physicalBond q
    have hm := (measurable_terminalSignErrorAt sink rank q (value k r) (payoff k r)).comp
      (rootedDoubleSourceProjection_preserves (b := b) p (rate k)).measurable
    exact Integrable.of_bound hm.aestronglyMeasurable 24
      (ae_of_all _ fun s => norm_terminalSignErrorAt_le sink rank q _ (hbnd k r r) _ (hbnd k r)
        (rootedDoubleSourceProjection s))
  have hPI (opposite both : Bool) (k : ℕ) (i : Fin d) : Integrable (P opposite both k i) (μ k) := by
    haveI := hμ k
    unfold P
    refine Integrable.smul (f := fun s => ∑ x ∈ terminalMassSites (ε k) l u,
      let q := a opposite x i
      terminalGraphSourceWeight rank both (φ k) q s •
        (rootedAssignedPayoff (f k ∘ physicalBond) q s - U k q s))
      ((ε k)^(d-2)) ?_
    refine integrable_finsetSum _ fun x _ => ?_
    let q := a opposite x i
    have hE (t : State d) : MeasurableSet {s : RootedSignedSample b d | rootedOutgoingCutSource rank t s} := by
      obtain ⟨A,hA,hpre⟩ := measurableSet_rootedOutgoingCutSource (B := B) (b := b) L M K slope rank t
      rw [← hpre]
      exact (measurable_rootedGraphReport (B := B) (b := b) L M K slope rank) hA
    have hW : Measurable (terminalGraphSourceWeight (b := b) rank both (φ k) q) := by
      apply Measurable.ite _ measurable_const measurable_const
      cases both
      · simpa using hE q
      · simp only [true_implies]
        change MeasurableSet ({s | rootedOutgoingCutSource rank q s} ∩
          {s | rootedOutgoingCutSource rank (reverseState q) s})
        exact (hE q).inter (hE (reverseState q))
    have hMean := (measurable_reportedWalkMean q (f k ∘ physicalBond)).comp
      (measurable_rootedGraphReport (B := B) (b := b) L M K slope rank)
    have hm := hW.smul ((measurable_rootedAssignedPayoff (f k ∘ physicalBond) q).sub hMean)
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun s => ?_)
    have hw : ‖terminalGraphSourceWeight rank both (φ k) q s‖ ≤ 1 := by
      unfold terminalGraphSourceWeight
      split
      · exact hφ k _
      · simp
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add
      (rootedAssignedPayoff_norm_le _ zero_le_one (fun t => hf k (physicalBond t)) q s)
      (reportedWalkMean_norm_le _ zero_le_one (fun t => hf k (physicalBond t)) q _)).trans_eq (by norm_num)
  let A (o : Bool) (k : ℕ) (s : RootedSignedSample b d) := ∑ i, S o k i s
  let D (o w : Bool) (k : ℕ) (s : RootedSignedSample b d) := ∑ i, P o w k i s
  have hAI (o k) : Integrable (A o k) (μ k) := integrable_finsetSum _ fun i _ => hSI o k i
  have hDI (o w k) : Integrable (D o w k) (μ k) := integrable_finsetSum _ fun i _ => hPI o w k i
  have hA (o) : Tendsto (fun k => ∫ s, ‖A o k s‖ ∂μ k) atTop (𝓝 0) :=
    terminalMass_normIntegral_finsetSum_tendsto μ Finset.univ (S o) (fun k i _ => hSI o k i)
      (fun i _ => rootedTerminalSignError_direction_L1_tendsto hd p i o ε hε hle hlim l u hlu rank
        value (fun k r => hbnd k r r) payoff hbnd)
  have hD (o w) : Tendsto (fun k => ∫ s, ‖D o w k s‖ ∂μ k) atTop (𝓝 0) :=
    terminalMass_normIntegral_finsetSum_tendsto μ Finset.univ (P o w) (fun k i _ => hPI o w k i)
      (fun i _ => rootedTerminalPrediction_physicalHalf_signed_L1_tendsto hb hd p i o w
        ε hε hle hlim l u hlu L M K slope rank hr f hf φ hφ)
  let E₁ k s := A true k s + A false k s
  let E₂ k s := D false false k s + D true false k s
  let E₃ k s := D false true k s + D true true k s
  have hE₁ := terminalMass_normIntegral_add_tendsto μ _ _ (hAI true) (hAI false) (hA true) (hA false)
  have hE₂ := terminalMass_normIntegral_add_tendsto μ _ _ (hDI false false) (hDI true false)
    (hD false false) (hD true false)
  have hE₃ := terminalMass_normIntegral_add_tendsto μ _ _ (hDI false true) (hDI true true)
    (hD false true) (hD true true)
  have hEI₁ (k) : Integrable (E₁ k) (μ k) := (hAI true k).add (hAI false k)
  have hEI₂ (k) : Integrable (E₂ k) (μ k) := (hDI false false k).add (hDI true false k)
  have hEI₃ (k) : Integrable (E₃ k) (μ k) := (hDI false true k).add (hDI true true k)
  have hNeg : Tendsto (fun k => ∫ s, ‖(-2:ℝ) • E₃ k s‖ ∂μ k) atTop (𝓝 0) := by
    simp_rw [norm_smul,integral_const_mul]
    simpa only [mul_zero] using hE₃.const_mul ‖(-2:ℝ)‖
  have h := terminalMass_normIntegral_add_tendsto μ (fun k s => E₁ k s+E₂ k s)
    (fun k s => (-2:ℝ) • E₃ k s) (fun k => (hEI₁ k).add (hEI₂ k))
    (fun k => (hEI₃ k).smul (-2 : ℝ)) (terminalMass_normIntegral_add_tendsto μ E₁ E₂ hEI₁ hEI₂ hE₁ hE₂) hNeg
  refine h.congr fun k => integral_congr_ae ?_
  filter_upwards [rootedPhysicalTerminalBoxMass_reduction_ae p (ε k) (rate k)
    (show 0 < (rate k : ℝ) from pow_pos (hε k) 2) l u rank hr boxes hex (φ k) (f k) (U k)] with s hs
  rw [hs]
  congr 1
  have hcomm (F : Site d → Fin d → ℂ) :
      (∑ i : Fin d, ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u, F x i) =
        ((ε k)^(d-2) : ℝ) • ∑ x ∈ terminalMassSites (ε k) l u, ∑ i, F x i := by
    rw [← Finset.smul_sum,Finset.sum_comm]
  unfold E₁ E₂ E₃ A D S P
  simp only [a, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [hcomm]
  simp only [← smul_add, smul_comm (-2 : ℝ) ((ε k)^(d-2))]
  apply congrArg (((ε k)^(d-2) : ℝ) • ·)
  simp only [← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  simp only [neg_smul,sub_eq_add_neg]
  abel

end
end LorentzMirror.Homogenization
