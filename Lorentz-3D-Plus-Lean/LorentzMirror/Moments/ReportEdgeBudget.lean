import LorentzMirror.Moments.ReportDurationBudget
import LorentzMirror.Moments.CenteredEdgeMoment
import LorentzMirror.Moments.HeatIntegralMoment

namespace LorentzMirror.Moments.PositiveMomentReport
open MeasureTheory Retention Homogenization DirectedNetwork
open scoped Classical BigOperators Matrix unitInterval

noncomputable section
variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

variable (z : PositiveMomentReport sites p selectCore)

def coord (j : Fin d) (x : z.volume.Interior z.environment z.core ⊕ z.volume.Terminal) : ℝ :=
  (x.elim (fun v => realSite v.val.val) z.volume.terminalPosition) j

def displacement (j : Fin d) := z.graph.gradient (z.coord j)

def correction (j : Fin d) :=
  z.graph.heatTailPotential (z.graph.incidence (z.displacement j)) 0

theorem grounded_correction (j : Fin d) :
    z.graph.grounded (z.correction j) = z.graph.incidence (z.displacement j) :=
  z.graph.grounded_heatTailPotential_zero z.ground _

def normalizedMass (rate : I) : ℝ := z.mass rate / sites.card

theorem normalizedMass_nonneg (rate : I) : 0 ≤ z.normalizedMass rate :=
  div_nonneg (z.mass_nonneg rate) (Nat.cast_nonneg _)

theorem sum_normalizedMass (rate : I) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate) = 1 / (sites.card : ℝ) := by
  simp only [normalizedMass, ← Finset.sum_div, sum_mass]

theorem normalized_arrow_count_le (rate : I) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
        Fintype.card (z.volume.Arrow z.environment z.core z.orientation)) ≤ 4 * d := by
  by_cases hv : (sites.card : ℝ) = 0
  · simp [normalizedMass,hv]
  have hcard (z : PositiveMomentReport sites p selectCore) :
      (Fintype.card (z.volume.Arrow z.environment z.core z.orientation) : ℝ) ≤
        4 * d * sites.card := by
    exact_mod_cast z.volume.arrow_count_le z.environment z.core z.orientation
  calc
    _ ≤ ∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * (4 * d * sites.card) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcard z) (z.normalizedMass_nonneg rate)
    _ = _ := by rw [← Finset.sum_mul, sum_normalizedMass]; field_simp

variable (rate : I)

private theorem abs_rpow_82_39_le (x : ℝ) :
    |x|^(82/39 : ℝ) ≤ 1 + |x|^(17/8 : ℝ) := by
  by_cases h : |x| ≤ 1
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem normalized_edge_power_le
    (a : ∀ z : PositiveMomentReport sites p selectCore, z.volume.Arrow z.environment z.core z.orientation → ℝ) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e, |a z e|^(82/39 : ℝ)) ≤
      4 * d + ∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e, |a z e|^(17/8 : ℝ) := by
  refine le_trans ?_ (add_le_add_left (normalized_arrow_count_le (p := p) (selectCore := selectCore) rate) _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (z.normalizedMass_nonneg rate)
  have h := Finset.sum_le_sum (s := Finset.univ) fun e _ => abs_rpow_82_39_le (a z e)
  simpa [Finset.sum_add_distrib] using h

/-- For the actual report graphs the two centered edge budgets follow
from the displacement and exact grounded-current (17/8) moments. -/
theorem normalized_centered_edge_powers_le (j : Fin d) {A Y : ℝ}
    (ha : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e, |z.displacement j e|^(17/8 : ℝ)) ≤ A)
    (hy : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e,
      |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ)) ≤ Y) :
    let K := ((2 : ℝ)^((82/39 : ℝ)-1))^2 * 2 * ((4 * d + A) + (4 * d + Y))
    ((∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e,
      |z.graph.outgoingCenter (z.displacement j) (z.correction j) e|^(82/39 : ℝ)) ≤ K) ∧
    ((∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ e,
      |z.graph.reverseNetwork.outgoingCenter (z.displacement j) (z.correction j) e|^(82/39 : ℝ)) ≤ K) := by
  intro K
  let C := ((2 : ℝ)^((82/39 : ℝ)-1))^2 * 2
  let a (z : PositiveMomentReport sites p selectCore) := ∑ e, |z.displacement j e|^(82/39 : ℝ)
  let q (z : PositiveMomentReport sites p selectCore) := ∑ e, |z.graph.gradient (zeroExtend (z.correction j)) e|^(82/39 : ℝ)
  have hsum : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * (C * (a z + q z))) ≤ K := by
    change _ ≤ C * ((4 * d + A) + (4 * d + Y))
    have he (z : PositiveMomentReport sites p selectCore) :
        z.normalizedMass rate * (C * (a z + q z)) =
          C * (z.normalizedMass rate * a z) + C * (z.normalizedMass rate * q z) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (add_le_add ((normalized_edge_power_le rate (fun z => z.displacement j)).trans (add_le_add_right ha _))
        ((normalized_edge_power_le rate
          (fun z => z.graph.gradient (zeroExtend (z.correction j)))).trans (add_le_add_right hy _)))
      (show 0 ≤ C by dsimp [C]; positivity)
  constructor <;> refine le_trans ?_ hsum
  · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (z.graph.outgoingCenter_rpow_le (z.graph.reachesSink_of_balanced z.balanced z.ground)
        (z.displacement j) (z.correction j) (82/39) (by norm_num)) (z.normalizedMass_nonneg rate)
  · apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (z.normalizedMass_nonneg rate)
    exact z.graph.reverse_outgoingCenter_rpow_le
      (z.graph.incomingWalk_reachesSink z.balanced z.ground)
      (z.displacement j) (z.correction j) (82/39) (by norm_num)

/-- The same normalized all-ones moment controls the forward and reverse
stopped durations with the required reciprocal cut rate. -/
theorem normalized_duration_le {U : ℝ} (hv : 0 < sites.card)
    (hr : 0 < (rate : ℝ))
    (hU : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ x, z.onesPotential x) ≤ U / (rate : ℝ))
    (n : ℕ) :
    let B := (4 * (d : ℝ) + 4 * (d : ℝ)^2 * U) / (rate : ℝ)
    ((∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ q : z.graph.SourceTape n,
      z.graph.sourceTapeWeight q * (z.graph.sourceContinuationLength q : ℝ)^2) ≤ B) ∧
    ((∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * ∑ q : z.graph.reverseNetwork.SourceTape n,
      z.graph.reverseNetwork.sourceTapeWeight q *
        (z.graph.reverseNetwork.sourceContinuationLength q : ℝ)^2) ≤ B) := by
  intro B
  have hv' : 0 < (sites.card : ℝ) := by exact_mod_cast hv
  have hscale (f : PositiveMomentReport sites p selectCore → ℝ) :
      (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate * f z) = (∑ z : PositiveMomentReport sites p selectCore, z.mass rate * f z) / sites.card := by
    simp only [normalizedMass, div_mul_eq_mul_div, Finset.sum_div]
  have hun := annealed_duration_le (sites := sites) (p := p) (selectCore := selectCore) rate n
  dsimp only at hun
  have hB : (4 * (d : ℝ) * sites.card + 4 * (d : ℝ)^2 *
      ∑ z : PositiveMomentReport sites p selectCore, z.mass rate * ∑ x, z.onesPotential x) / sites.card ≤ B := by
    rw [add_div, mul_div_cancel_right₀ _ hv'.ne', mul_div_assoc, ← hscale]
    have hd : (4 * (d : ℝ)) ≤ (4 * (d : ℝ)) / (rate : ℝ) := by
      apply (le_div_iff₀ hr).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left rate.property.2 (by positivity : 0 ≤ 4 * (d : ℝ))
    change _ ≤ (4 * (d : ℝ) + 4 * (d : ℝ)^2 * U) / (rate : ℝ)
    rw [add_div,mul_div_assoc (4 * (d : ℝ)^2) U]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hU (by positivity))
  constructor
  · rw [hscale]
    exact (div_le_div_of_nonneg_right hun.1 hv'.le).trans hB
  · rw [hscale]
    exact (div_le_div_of_nonneg_right hun.2 hv'.le).trans hB

end
end LorentzMirror.Moments.PositiveMomentReport
