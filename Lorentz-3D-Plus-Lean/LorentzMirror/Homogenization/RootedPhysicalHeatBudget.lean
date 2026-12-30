import LorentzMirror.Moments.ReportHeatCurrent
import LorentzMirror.Homogenization.PhysicalResolventCurrent

open LorentzMirror.Retention
open scoped Classical BigOperators Matrix unitInterval

namespace LorentzMirror.Moments.PositiveMomentReport

open DirectedNetwork Homogenization

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

local notation "Z" => PositiveMomentReport sites p selectCore

/-- The normalized, physical squared heat estimate gives the
time-window error of the actual finite resolvent on those same
positive report graphs. The norm decays with exponent (-2/15). -/
theorem normalized_physical_heatTailL2 (rate : I) (i : Fin d) {A T₀ : ℝ} (hA : 0 ≤ A)
    (hT₀ : 1 ≤ T₀)
    (hheat : ∀ t > (1 : ℝ), (∑ z : Z, z.normalizedMass rate *
      ∑ e, (z.heatGradient i t e)^2) ≤ A * t^(-(34/15) : ℝ)) :
    (∑ z : Z, z.normalizedMass rate *
      ∑ e, (z.graph.gradient (zeroExtend (z.graph.heatTailPotential
        (z.graph.incidence (z.displacement i)) T₀)) e)^2)^(1/2 : ℝ) ≤
      A^(1/2 : ℝ) / (17/15 - 1) * T₀^(-(2/15) : ℝ) := by
  let G (z : Z) := z.graph
  let f (z : Z) := z.graph.incidence (z.displacement i)
  let m (z : Z) := z.normalizedMass rate
  have hg (z : Z) : (G z).ReachesGround :=
    z.volume.reachesGround z.environment z.core z.orientation
  have hr (v : ℝ) : |v|^(2 : ℝ) = v^2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [show (-(2/15) : ℝ) = 1 - 17/15 by norm_num]
  have htail := weighted_heatTailPotential_norm_le G hg f m (fun z => z.normalizedMass_nonneg rate)
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 17/15)
    (Real.rpow_nonneg hA (1/2 : ℝ)) (by linarith : 0 < T₀)
    (fun t ht => by
      simp only [hr]
      have h := hheat t (hT₀.trans_lt ht)
      have hsum : 0 ≤ ∑ z : Z, m z * ∑ e, (z.heatGradient i t e)^2 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (z.normalizedMass_nonneg rate)
          (Finset.sum_nonneg fun e _ => sq_nonneg _)
      have hs := Real.rpow_le_rpow hsum h (by norm_num : (0 : ℝ) ≤ 1/2)
      simpa only [heatGradient,G,f,Real.mul_rpow hA (Real.rpow_nonneg (by linarith : 0 ≤ t) _),
        ← Real.rpow_mul (by linarith : 0 ≤ t),
        show (-(34/15) : ℝ) * (1/2) = -(17/15) by norm_num] using hs)
  simpa only [hr] using htail

end LorentzMirror.Moments.PositiveMomentReport
