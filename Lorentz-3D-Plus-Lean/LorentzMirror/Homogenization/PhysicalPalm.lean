import LorentzMirror.Homogenization.PhysicalClockLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- The initial physical bond is cut and its uncut trajectory escapes. -/
def escapingCutRoot (a : State d) : Set (CutSampleSpace d) :=
  {ω : Environment d | Nonreturning ω a} ×ˢ
    {c : PhysicalBond d → Bool | c (physicalBond a) = true}

theorem measurableSet_escapingCutRoot (a : State d) : MeasurableSet (escapingCutRoot a) := by
  have h : Measurable (fun c : PhysicalBond d → Bool => c (physicalBond a)) :=
    measurable_pi_apply (physicalBond a)
  exact (measurableSet_nonreturning a).prod (h (measurableSet_singleton true))

theorem latticeCutLaw_root (a : State d) (rate : I) :
    latticeCutLaw d rate {c | c (physicalBond a) = true} = ENNReal.ofReal (rate : ℝ) := by
  simpa using
    cut_pattern_weight rate ∅ ({physicalBond a} : Finset (PhysicalBond d)) (by simp)

theorem escapingCutRoot_weight (p : ℝ) (rate : I) (a : State d) :
    cutSampleLaw d p rate (escapingCutRoot a) =
      environmentLaw d p {ω | Nonreturning ω a} * ENNReal.ofReal (rate : ℝ) := by
  unfold cutSampleLaw escapingCutRoot
  rw [Measure.prod_prod, latticeCutLaw_root]

/-- Under the actual root-cut and escape conditioning, the past and future
first-cut distances have the product geometric mass. Here m and n count
the uncut steps before the first cut on each side. -/
theorem twoClockEvent_on_escapingCutRoot (p : ℝ) (rate : I) (a : State d)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) (hr : 0 < (rate : ℝ))
    (m n : ℕ) :
    ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a)
      {z | z.2 ∈ twoClockEvent z.1 a m n} =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ (m + n) * (ENNReal.ofReal (rate : ℝ)) ^ 2 := by
  let ν := cutSampleLaw d p rate
  let A : Set (Environment d) := {ω | Nonreturning ω a}
  let r := ENNReal.ofReal (rate : ℝ)
  let q := ENNReal.ofReal (1 - (rate : ℝ))
  have he : escapingCutRoot a ∩ {z | z.2 ∈ twoClockEvent z.1 a m n} =
      {z | z.1 ∈ A ∧ z.2 ∈ twoClockEvent z.1 a m n} := by
    ext z
    change (Nonreturning z.1 a ∧ z.2 (physicalBond a) = true) ∧
      z.2 ∈ twoClockEvent z.1 a m n ↔ _
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  rw [cond_apply (measurableSet_escapingCutRoot a), he, escapingCutRoot_weight,
    twoClockEvent_frozen_joint p rate a m n (measurableSet_nonreturning a) (fun _ h => h)]
  change ((environmentLaw d p) A * r)⁻¹ *
    ((environmentLaw d p) A * (q ^ (m + n) * r ^ 3)) = q ^ (m + n) * r ^ 2
  have hn : environmentLaw d p A * r ≠ 0 := mul_ne_zero hp (ENNReal.ofReal_pos.mpr hr).ne'
  have hf : environmentLaw d p A * r ≠ ∞ :=
    (ENNReal.mul_lt_top (measure_lt_top (environmentLaw d p) A) ENNReal.ofReal_lt_top).ne
  have hfactor : environmentLaw d p A * (q ^ (m + n) * r ^ 3) =
      (environmentLaw d p A * r) * (q ^ (m + n) * r ^ 2) := by
    rw [pow_succ]
    ac_rfl
  rw [hfactor, ← mul_assoc, ENNReal.inv_mul_cancel hn hf, one_mul]

end LorentzMirror.Homogenization
