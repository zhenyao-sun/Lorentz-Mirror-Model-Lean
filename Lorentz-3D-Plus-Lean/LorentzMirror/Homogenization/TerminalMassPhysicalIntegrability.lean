import LorentzMirror.Homogenization.TerminalMassMidpoint

open MeasureTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

theorem rootedPhysicalTerminalBoxMass_integrable (L M K h p : ℝ) (rate : I)
    (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (hφ : ∀ r, |φ r| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ 1) :
    Integrable (rootedPhysicalTerminalBoxMass (b := b) ε l u rank φ f
      (fun a s => reportedWalkMean a (f ∘ physicalBond)
        (rootedGraphReport (B := B) L M K h rank s))) (rootedSignedLaw b d p rate) := by
  have : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by
    unfold rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  let U (a : State d) (s : RootedSignedSample b d) :=
    reportedWalkMean a (f ∘ physicalBond) (rootedGraphReport (B := B) L M K h rank s)
  have hU (q : State d) : Measurable (U q) :=
    (measurable_reportedWalkMean q _).comp (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
  change Integrable ((ε^(d-2) : ℝ) • (fun s => ∑ x ∈ terminalMassSites ε l u,
    ∑ i : Fin d, rootedTerminalMassSlot rank (x,(i,true)) φ f U s)) _
  apply Integrable.smul
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro i _
  let a : State d := (x,(i,true))
  let V (q : State d) (s : RootedSignedSample b d) :=
    if rootedOutgoingCutSource rank q s then -U q s else f (physicalBond a)
  have hV (q : State d) : Measurable (V q) := by
    obtain ⟨E,hE,hEq⟩ := measurableSet_rootedOutgoingCutSource (B := B) (b := b) L M K h rank q
    have hme : MeasurableSet {s : RootedSignedSample b d | rootedOutgoingCutSource rank q s} := by
      rw [← hEq]
      exact (measurable_rootedGraphReport (B := B) (b := b) L M K h rank) hE
    exact (hU q).neg.ite hme measurable_const
  have hb (q : State d) (s : RootedSignedSample b d) : ‖V q s‖ ≤ 1 := by
    unfold V
    split
    · rw [norm_neg]
      exact reportedWalkMean_norm_le _ zero_le_one (fun t => hf (physicalBond t)) q _
    · exact hf _
  have hm : Measurable (fun s : RootedSignedSample b d => rootedTerminalMassSlot rank a φ f U s) :=
    ((measurable_const (a := φ (physicalBond a))).smul ((hV a).add (hV (reverseState a)))).ite
      (measurableSet_eq_fun ((measurable_pi_apply (physicalBond a)).comp
        (measurable_sampleCut.comp measurable_fst)) measurable_const) measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun s => ?_)
  unfold rootedTerminalMassSlot
  split
  · change ‖φ (physicalBond a) • (V a s + V (reverseState a) s)‖ ≤ 2
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _)).trans
      ((norm_add_le _ _).trans (by linarith [hb a s,hb (reverseState a) s]))
  · simp

theorem rootedDoubleSourceMidpointBoxMass_integrable
    (μ : Measure (RootedSignedSample b d)) [IsFiniteMeasure μ] (p : ℝ) (rate : I)
    (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (hφ : ∀ x, |φ x| ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (U : State d → RootedSignedSample b d → ℂ)
    (hU : ∀ q, Measurable (U q)) (hU₁ : ∀ q s, ‖U q s‖ ≤ 1) :
    Integrable ((ε^(d-2) : ℝ) • (fun s =>
      ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
      rootedDoubleSourceMassSlot rank (x,(i,true)) φ f U s)) μ := by
  apply Integrable.smul
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro i _
  let a : State d := (x,(i,true))
  let r := physicalBond a
  let g (s : RootedSignedSample b d) :=
    (2 * φ r) • (f r - U a s + (f r-U (reverseState a) s))
  have hg : Integrable g μ := by
    refine Integrable.of_bound ((measurable_const (a := 2 * φ r)).smul
      ((measurable_const.sub (hU a)).add (measurable_const.sub (hU (reverseState a))))).aestronglyMeasurable
      8 (ae_of_all _ fun s => ?_)
    change ‖(2*φ r) • (f r-U a s+(f r-U (reverseState a) s))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_two]
    have hb (q : State d) := norm_sub_le (f r) (U q s)
    refine (mul_le_mul (show 2 * |φ r| ≤ 2 by linarith [hφ r])
      ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num : (2:ℝ)*4 = 8)
    linarith [hb a,hb (reverseState a),hf r,hU₁ a s,hU₁ (reverseState a) s]
  exact hg.indicator (terminalMassPalmGate_measurableSet p rate rank a)

end
end LorentzMirror.Homogenization
