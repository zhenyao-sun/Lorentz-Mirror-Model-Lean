import LorentzMirror.Homogenization.RareRoot.SelectedRouteWindowReplay
import LorentzMirror.Homogenization.RareRoot.EscapeSpatialCount
import LorentzMirror.Foundation.Symmetry

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero b]

/-- The positive physical bond slots in one cell of side `B`. -/
abbrev CellRootCandidate (d B : ℕ) := (Fin d → Fin B) × Fin d

def cellRootCandidateState (a : CellRootCandidate d B) : State d :=
  ((fun j => (a.1 j).val),a.2,true)

private theorem cellRootCandidate_mass
    (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ)) (ref : Port d)
    (rank : State d → ℕ) (a : CellRootCandidate d B) :
    (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource (cellRootCandidateState a) rank) =
    ((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω (0,ref)}) *
      ENNReal.ofReal (rate : ℝ) := by
  let u := cellRootCandidateState a
  rw [(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
    (measurableSet_escapingDoubleSource u rank).nullMeasurableSet,
    escapingDoubleSource_mass p u rate hr rank]
  have hs : environmentLaw d p {ω | Nonreturning ω u} =
      environmentLaw d p {ω | Nonreturning ω (0,ref)} :=
    (nonreturning_mass_start_independent p u.1 u.2).trans
      (LatticeSymmetry.nonreturning_mass_direction_independent p u.2 ref)
  rw [hs]

/-- The exact total escaping two-source intensity per original
cell is `d B^d λ θ / 4`, including all offset and direction slots. -/
theorem escapingSignedPalm_cellIntensity
    (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ)) (ref : Port d)
    (rank : State d → ℕ) :
    (∑ a : CellRootCandidate d B, (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource (cellRootCandidateState a) rank)) =
      ((d * B^d : ℕ) : ℝ≥0∞) *
        (((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω (0,ref)}) *
          ENNReal.ofReal (rate : ℝ)) := by
  simp only [cellRootCandidate_mass p rate hr ref rank,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    Finset.prod_const,Nat.cast_mul,mul_comm (B^d)]

/-- Expand a nonnegative rooted charge over all actual candidate cuts
under the unconditioned signed law. On each candidate the coefficient
is precisely the common escaping-root mass, not a domination constant. -/
theorem escapingSignedPalm_cellCharge
    (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ)) (ref : Port d)
    (hθ : environmentLaw d p {ω | Nonreturning ω (0,ref)} ≠ 0)
    (rank : State d → ℕ) (f : CellRootCandidate d B → RootedSignedSample b d → ℝ≥0∞) :
    (∑ a : CellRootCandidate d B, ∫⁻ z, f a z
      ∂((rootedSignedLaw b d p rate).restrict
        (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource (cellRootCandidateState a) rank))) =
      (((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω (0,ref)}) *
        ENNReal.ofReal (rate : ℝ)) *
      ∑ a : CellRootCandidate d B, ∫⁻ z, f a z
        ∂escapingSignedPalm p rate (cellRootCandidateState a) rank := by
  let μ := rootedSignedLaw b d p rate
  let m := ((2 : ℝ≥0∞)⁻¹)^2 * (environmentLaw d p {ω | Nonreturning ω (0,ref)}) *
    ENNReal.ofReal (rate : ℝ)
  have hm : m ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hθ) (by simp [ENNReal.ofReal_eq_zero,not_le.mpr hr])
  have hfin : m ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) ENNReal.ofReal_ne_top
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource (cellRootCandidateState a) rank
  have he : μ E = m := cellRootCandidate_mass p rate hr ref rank a
  change (∫⁻ z, f a z ∂μ.restrict E) = m * (∫⁻ z, f a z ∂ProbabilityTheory.cond μ E)
  rw [ProbabilityTheory.cond,he,lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hm hfin,one_mul]

end LorentzMirror.Homogenization
