import LorentzMirror.Homogenization.PredictionClockMask
import LorentzMirror.Homogenization.RootedScoreProjection

open MeasureTheory ProbabilityTheory Set
open scoped Classical unitInterval Topology RealInnerProductSpace

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- This is the common payoff in the two graph regressions. It is
centered at the midpoint of the planted physical cut. -/
def predictionMidpointPhase (ξ : Space d) (a q : State d) : ℂ :=
  Complex.exp (↑(⟪ξ, bondMidpoint q - bondMidpoint a⟫) * Complex.I)

@[simp] theorem norm_predictionMidpointPhase (ξ : Space d) (a q : State d) :
    ‖predictionMidpointPhase ξ a q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem terminalReadout_eq_physicalClock
    (ω : Environment d) (a : State d) (c : PhysicalBond d → Bool) (past : Bool)
    (hc : c (physicalBond a) = true)
    (hpos : 0 < physicalClockDistance ω a c past) :
    let q := if past then reverseState a else a
    let n := physicalClockDistance ω a c past
    terminalReadout ω (infiniteKept c) q = some (n, stateAt ω q n) := by
  intro q n
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hfirst := physicalClockDistance_first_of_eq ω a c past j hj
  have hphysical (k : ℕ) :
      physicalBond (stateAt ω q (k+1)) =
        physicalBond (stateAtInt ω a (if past then -((k : ℤ)+1) else (k : ℤ)+1)) := by
    have he : ((k : ℤ)+1) = ((k+1 : ℕ) : ℤ) := by exact_mod_cast (rfl : k+1 = k+1)
    rw [he]
    cases past
    · rfl
    · change physicalBond (stateAtInt ω (reverseState a) (↑(k+1):ℤ)) =
        physicalBond (stateAtInt ω a (-(↑(k+1):ℤ)))
      have hinv := reverseState_stateAtInt ω a (-(↑(k+1):ℤ))
      rw [neg_neg] at hinv
      rw [← hinv, physicalBond_reverseState]
  apply terminalReadout_eq_some_iff.mpr
  refine ⟨⟨?_,hpos,?_,?_⟩,rfl⟩
  · have he : physicalBond q = physicalBond a := by cases past <;> simp [q]
    simp [physicalBond_mem_infiniteKept,he,hc]
  · rw [show n = j+1 from hj, physicalBond_mem_infiniteKept,hphysical j,hfirst.1]
    decide
  · intro k hk hkn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (physicalBond_mem_infiniteKept _ _).2 (by
      rw [hphysical l]; exact hfirst.2 l (by omega))

/-- On the actual orbit, the exit payoff for a source half is the
midpoint Fourier phase at its physical stopped clock. -/
theorem rootedAssignedPayoff_eq_physicalClockPhase
    (ξ : Space d) (a : State d) (past : Bool) (s : RootedSignedSample b d)
    (hc : sampleCut s.1 (physicalBond a) = true)
    (hp : 0 < physicalClockDistance (sampleMatching s.1) a (sampleCut s.1) past) :
    let n := physicalClockDistance (sampleMatching s.1) a (sampleCut s.1) past
    rootedAssignedPayoff (predictionMidpointPhase ξ a) (if past then a else reverseState a) s =
      predictionMidpointPhase ξ a
        (stateAtInt (sampleMatching s.1) a (if past then -(n : ℤ) else (n : ℤ))) := by
  intro n
  let ω := sampleMatching s.1
  have he := terminalReadout_eq_physicalClock ω a (sampleCut s.1) past hc hp
  have hs : reverseState (if past then a else reverseState a) = (if past then reverseState a else a) := by
    cases past <;> simp
  unfold rootedAssignedPayoff
  rw [hs, he]
  change predictionMidpointPhase ξ a (stateAt ω (if past then reverseState a else a) n) = _
  cases past
  · rfl
  · change predictionMidpointPhase ξ a (stateAtInt ω (reverseState a) (n : ℤ)) =
      predictionMidpointPhase ξ a (stateAtInt ω a (-(n : ℤ)))
    have h := reverseState_stateAtInt ω a (-(n : ℤ))
    rw [neg_neg] at h
    rw [← h]
    simp only [predictionMidpointPhase,bondMidpoint_reverse]

/-- On the exact escaping signed law the physical phase identity holds
almost surely for both independent cut clocks. -/
theorem predictionEscapingGate_ae_cut_and_clocksAt_pos
    (p : ℝ) (a : State d) (rate : I) (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (rank : State d → ℕ) (hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    let μ := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
    ∀ᵐ z ∂μ, sampleCut z.1 (physicalBond a) = true ∧ 0 < (read z).2.1 ∧ 0 < (read z).2.2 := by
  intro μ read
  let D := predictionEscapingGate (b := b) a rank
  let ρ := (expMeasure 1).map (exponentialCutSteps 1 rate)
  let E := ProbabilityTheory.cond (environmentLaw d p) {ω | Nonreturning ω a}
  have hread : Measurable read := (measurable_physicalClockReadoutAt a).comp measurable_predictionGeometry
  have hmap : μ.map read = E.prod (ρ.prod ρ) :=
    predictionEscapingGate_map_clocksAt (b := b) p a rate hr hr' rank hesc 1 zero_lt_one
  have hρ : ∀ᵐ k ∂ρ, 0 < k := by
    rw [ae_iff]
    change ρ {k | ¬ 0 < k} = 0
    rw [show {k : ℕ | ¬ 0 < k} = {0} by ext k; simp [Nat.pos_iff_ne_zero]]
    exact exponentialCutSteps_zero 1 rate zero_lt_one hr hr'
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_exponentialCutSteps 1 rate).aemeasurable).mpr inferInstance
  have hpρ : ∀ᵐ w : ℕ × ℕ ∂ρ.prod ρ, 0 < w.1 ∧ 0 < w.2 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae hρ).and
      (Measure.quasiMeasurePreserving_snd.ae hρ)
  have hpair : ∀ᵐ w ∂E.prod (ρ.prod ρ), 0 < w.2.1 ∧ 0 < w.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae hpρ
  have hpos : ∀ᵐ z ∂μ, 0 < (read z).2.1 ∧ 0 < (read z).2.2 :=
    (show MeasurePreserving read μ (E.prod (ρ.prod ρ)) from ⟨hread,hmap⟩).quasiMeasurePreserving.ae hpair
  have hD : MeasurableSet D :=
    (rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
      (measurableSet_escapingDoubleSource a rank)
  have hcut : ∀ᵐ z ∂μ, sampleCut z.1 (physicalBond a) = true := by
    apply Measure.ae_smul_measure _ _
    exact (ae_restrict_mem hD).mono fun z hz => hz.1.1.1
  exact hcut.and hpos

theorem predictionEscapingGate_ae_exitPhaseAt
    (p : ℝ) (a : State d) (rate : I) (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (rank : State d → ℕ) (hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (ξ : Space d) (past : Bool) :
    let μ := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
    ∀ᵐ z ∂μ,
      let n := if past then (read z).2.1 else (read z).2.2
      rootedAssignedPayoff (predictionMidpointPhase ξ a) (if past then a else reverseState a) z =
        predictionMidpointPhase ξ a (stateAtInt (read z).1 a (if past then -(n : ℤ) else (n : ℤ))) := by
  intro μ read
  filter_upwards [predictionEscapingGate_ae_cut_and_clocksAt_pos (b := b) p a rate hr hr' rank hesc]
    with z hz
  rcases hz with ⟨hc, hz⟩
  cases past
  · exact rootedAssignedPayoff_eq_physicalClockPhase ξ a false z hc hz.2
  · exact rootedAssignedPayoff_eq_physicalClockPhase ξ a true z hc hz.1

theorem predictionEscapingGate_ae_cut_and_clocks_pos
    (p : ℝ) (hd : 0 < d) (rate : I) (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (rank : State d → ℕ) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0) :
    let a := root hd
    let μ := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    ∀ᵐ z ∂μ, sampleCut z.1 (physicalBond a) = true ∧ 0 < (read z).2.1 ∧ 0 < (read z).2.2 :=
  predictionEscapingGate_ae_cut_and_clocksAt_pos p (root hd) rate hr hr' rank hesc

theorem predictionEscapingGate_ae_exitPhase
    (p : ℝ) (hd : 0 < d) (rate : I) (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (rank : State d → ℕ) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (ξ : Space d) (past : Bool) :
    let a := root hd
    let μ := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    ∀ᵐ z ∂μ,
      let n := if past then (read z).2.1 else (read z).2.2
      rootedAssignedPayoff (predictionMidpointPhase ξ a) (if past then a else reverseState a) z =
        predictionMidpointPhase ξ a (stateAtInt (read z).1 a (if past then -(n : ℤ) else (n : ℤ))) :=
  predictionEscapingGate_ae_exitPhaseAt p (root hd) rate hr hr' rank hesc ξ past

end
end LorentzMirror.Homogenization
