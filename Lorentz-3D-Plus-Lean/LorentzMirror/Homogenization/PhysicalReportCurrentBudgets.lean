import LorentzMirror.Homogenization.RootedPhysicalHeatBudget
import LorentzMirror.Homogenization.RootedCurrentClippingBudget
import LorentzMirror.Moments.FullBoxAnnealedHeat
import LorentzMirror.Moments.FullBoxSignedCovariance

open LorentzMirror.Retention
open scoped Classical ENNReal unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume DirectedNetwork

/-- The two errors used to approximate the actual grounded current have
uniform constants on the original signed full-box reports. Both use the
same uncut witness probability input and the same post-cut core. -/
theorem fullBox_physical_current_heat_and_clipping
    (n B b : ℕ) [NeZero B] (p : ℝ) (hp : 0 < density p)
    (hB : 6 ≤ B) (hb : 16 * (3^(n+3) + 2) ≤ b)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal * N)
    (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 0 < face → 16 * C * (10 * Q + 20) ≤ face →
    ∃ A Y : ℝ, 0 ≤ A ∧ 0 ≤ Y ∧
      ∀ (anchor : Site (n+3)) (top : ℕ) (rate : I) (i : Fin (n+3)),
        FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))) →
        let sites := cellSites anchor (B*b^top)
        let selectCore := fullBoxMomentCoreRule (B := B) (top := top) anchor
          (by have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3))); omega) L K M slope
        let Z := PositiveMomentReport sites p selectCore
        (∀ t ≥ (1 : ℝ),
          (∑ z : Z, z.normalizedMass rate * ∑ e,
            (z.graph.gradient (zeroExtend (z.graph.heatTailPotential
              (z.graph.incidence (z.displacement i)) t)) e)^2)^(1/2 : ℝ) ≤
            A * t^(-(2/15) : ℝ)) ∧
        (∑ z : Z, z.normalizedMass rate * ∑ e,
          |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ)) ≤ Y ∧
        (∀ m > (0 : ℝ), (∑ z : Z, z.normalizedMass rate * ∑ e,
            (z.graph.gradient (zeroExtend (z.correction i)) e -
              clipIncidenceCurrent m (z.graph.gradient (zeroExtend (z.correction i)) e))^2) ≤
            m^(-(1/8) : ℝ) * Y) := by
  intro face η Q C hη hface hcoercive
  have hb' : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  let P : ℝ := 8 * (L : ℝ) * (L+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^3 / slope^2
  let variance : ℝ := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * P)
  have hvariance : 0 ≤ variance := by dsimp [variance,P]; positivity
  obtain ⟨T,hT,htrace⟩ := normalizedFullBox_heatTrace_of_uncut_witness n B b hb' p L K M
    slope κ hκ hsmall hK hface hs transverse hne
  obtain ⟨R20,h20⟩ := normalizedFullBox_jumpPower_of_uncut_witness p hp hB hb
    (by omega : 0 < n+3) transverse hne L K M N hbudget slope c κ hc hκ hsmall hcost 20
  obtain ⟨R40,h40⟩ := normalizedFullBox_jumpPower_of_uncut_witness p hp hB hb
    (by omega : 0 < n+3) transverse hne L K M N hbudget slope c κ hc hκ hsmall hcost 40
  let dim : ℝ := ((n+3 : ℕ) : ℝ)
  let J := ((2 : ℝ)^19 * (2 * dim) * (2 * (2 * dim)^19)) * max R20 0
  let C40 := ((2 * variance)^20 * (2 * (2 * dim)^19)) * max R40 0
  let H := C40^(1/20 : ℝ) * T^(19/20 : ℝ)
  let Y := ((4 * dim + J)^(8/17 : ℝ) +
      H^(143/306 : ℝ) * J^(1/306 : ℝ) / (143/135 - 1))^(17/8 : ℝ)
  have hC40 : 0 ≤ C40 := by dsimp [C40]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hY : 0 ≤ Y := by dsimp [Y,J]; positivity
  refine ⟨H^(1/2 : ℝ) / (17/15 - 1), Y, by positivity, hY, ?_⟩
  intro anchor top rate i hw sites selectCore Z
  have hlow (t : ℝ) (ht : 1 < t) :
      (∑ z : Z, z.normalizedMass rate * ∑ e, |z.heatGradient i t e|^2) ≤
        H * t^(-(34/15) : ℝ) := by
    have ht' := zero_lt_one.trans ht
    have hcov := normalizedFullBox_signed_covariance n B b top hb' anchor p rate L K M slope
      hK hs transverse hne i ht' hη hface hcoercive
    exact PositiveMomentReport.normalized_heatGradient_sq_of_covariance_trace rate i
      hvariance hC40 hT
      (PositiveMomentReport.normalized_incidenceVariance_twentieth_le rate (by omega) i hvariance
        ((h40 anchor top rate i hw).trans (le_max_left R40 0)))
      ht' (htrace anchor top rate hw t ht') hcov
  have hhigh := PositiveMomentReport.normalized_correction_power_le rate (by omega) i
    (le_max_right R20 0) hH ((h20 anchor top rate i hw).trans (le_max_left _ _)) hlow
  have hY' : (∑ z : Z, z.normalizedMass rate * ∑ e,
      |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ)) ≤ Y := by
    simpa only [Y,J,dim] using hhigh
  exact ⟨fun t ht => PositiveMomentReport.normalized_physical_heatTailL2 rate i hH ht
    (fun t ht => by simpa only [sq_abs] using hlow t ht), hY',
    fun m hm => PositiveMomentReport.normalized_physical_clippingError_sq rate i hm hY'⟩

end LorentzMirror.Homogenization
