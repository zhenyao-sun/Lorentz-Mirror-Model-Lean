import LorentzMirror.Homogenization.CurrentWindow
import LorentzMirror.Homogenization.RootedCurrentClippingBudget

open LorentzMirror.Homogenization
open scoped Classical BigOperators Matrix unitInterval

namespace LorentzMirror.Moments.PositiveMomentReport

open Retention DirectedNetwork

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

local notation "Z" => PositiveMomentReport sites p selectCore

/-- The clipped coordinate-force heat polynomial and bounded current
on the actual physical report graph. -/
noncomputable def physicalClippedPolynomial (z : Z) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (F M : ℝ) (e : z.volume.Arrow z.environment z.core z.orientation) : ℝ :=
  clipIncidenceCurrent M (groundedPolynomialCurrent z.graph N coeff
    (fun x => clipIncidenceCurrent F (z.graph.incidence (z.displacement i) x)) e)

/-- Exact annealed window error in per-site normalization. The
right side uses the original physical labels and their actual
normalized diameter moment on the same finite reports. -/
theorem normalized_physical_windowError_sq (rate : I) (i : Fin d) (N R r : ℕ)
    (hR : 0 < R) (coeff : ℕ → ℝ) (F M : ℝ) (hM : 0 ≤ M) :
    (∑ z : Z, z.normalizedMass rate *
      ∑ e, (z.physicalClippedPolynomial i N coeff F M e -
        currentWindowDiscard z.graph N
          (physicalWindowLongArrows z.volume z.environment z.core z.signs R)
          (z.physicalClippedPolynomial i N coeff F M) e)^2) ≤
      ((∑ z : Z, z.normalizedMass rate * ∑ a : z.volume.PortAt × Bool,
        ((z.volume.dartJumpDiameter z.environment z.core (z.volume.sampleDartLabel a) + 1 : ℕ) : ℝ)^r) /
        (R : ℝ)^r) * (2 * ((2 * d : ℕ) : ℝ) + 1)^N * M^2 := by
  let A (z : Z) := ∑ a : z.volume.PortAt × Bool,
    ((z.volume.dartJumpDiameter z.environment z.core (z.volume.sampleDartLabel a) + 1 : ℕ) : ℝ)^r
  let C : ℝ := (2 * ((2 * d : ℕ) : ℝ) + 1)^N
  let ρ := (R : ℝ)^r
  have hpoint (z : Z) := physical_currentWindowDiscard_sq_le_dartMoments z.volume z.environment
    z.core z.signs N R r hR (z.physicalClippedPolynomial i N coeff F M) M (fun e => by
      rw [← sq_abs (z.physicalClippedPolynomial i N coeff F M e)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clipIncidenceCurrent_le hM _) 2)
  calc
    _ ≤ ∑ z : Z, z.normalizedMass rate * (A z / ρ * C * M^2) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (z.normalizedMass_nonneg rate)
    _ = _ := by
      change (∑ z : Z, z.normalizedMass rate * (A z / ρ * C * M^2)) =
        (∑ z : Z, z.normalizedMass rate * A z) / ρ * C * M^2
      simp only [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring

end LorentzMirror.Moments.PositiveMomentReport
