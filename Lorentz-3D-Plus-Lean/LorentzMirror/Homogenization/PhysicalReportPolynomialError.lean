import LorentzMirror.Homogenization.RootedCurrentClippingBudget
import LorentzMirror.Moments.ReportJumpTransfer

open LorentzMirror.Retention
open scoped Classical unitInterval Matrix BigOperators

namespace LorentzMirror.Moments.PositiveMomentReport

open DirectedNetwork LorentzMirror.Homogenization

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

local notation "Z" => PositiveMomentReport sites p selectCore

/-- The force input of the heat polynomial is bounded in the same
normalization by twice the physical degree bound times the edge moment. -/
theorem normalized_report_coordinate_force_sq (hd : 0 < d) (rate : I) (i : Fin d)
    {R : ℝ} (hR : (∑ z : Z, z.normalizedMass rate * ∑ e, (z.displacement i e)^2) ≤ R) :
    (∑ z : Z, z.normalizedMass rate * ∑ x, (z.graph.incidence (z.displacement i) x)^2) ≤
      4 * d * R := by
  have hpoint (z : Z) :
      (∑ x, (z.graph.incidence (z.displacement i) x)^2) ≤ 4 * d * ∑ e, (z.displacement i e)^2 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdeg (x : z.volume.Interior z.environment z.core) :
        z.graph.outDegree x + z.graph.inDegree x ≤ 2 * (d : ℝ) := by
      rw [← z.balanced x]
      have hx := z.volume.orientationFromSigns_outDegree_le z.environment z.core z.signs x
      change z.graph.outDegree x ≤ d at hx
      linarith
    have h := z.graph.incidence_rpow_mass_le (z.displacement i) (2*d) 2 (by linarith)
      (by norm_num) hdeg
    norm_num [Real.rpow_two,sq_abs,mul_assoc] at h ⊢
    exact h.trans_eq (by ring)
  calc
    _ ≤ ∑ z : Z, z.normalizedMass rate * ((4*d) * ∑ e, (z.displacement i e)^2) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (z.normalizedMass_nonneg rate)
    _ = (4*d) * ∑ z : Z, z.normalizedMass rate * ∑ e, (z.displacement i e)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

set_option maxHeartbeats 750000 in
/-- The resolvent error against a single clipped physical heat
polynomial on every finite report with the same bounds. -/
theorem normalized_report_resolvent_polynomial_error {t ε M A F Y : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hM : 0 < M) :
    ∃ N : ℕ, ∀ {sites : Finset (Site d)} {p : ℝ}
      {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
        BoxBits (sampleVolume sites c) → Finset (Site d)} (rate : I) (i : Fin d),
      let Report := PositiveMomentReport sites p selectCore
      (∑ z : Report, z.normalizedMass rate * ∑ e,
        (z.graph.gradient (zeroExtend (z.graph.heatTailPotential
          (z.graph.incidence (z.displacement i)) t)) e)^2) ≤ A →
      (∑ z : Report, z.normalizedMass rate * ∑ x, (z.graph.incidence (z.displacement i) x)^2) ≤ F →
      (∑ z : Report, z.normalizedMass rate * ∑ e,
        |z.graph.gradient (zeroExtend (z.correction i)) e|^(17/8 : ℝ)) ≤ Y →
      (∑ z : Report, z.normalizedMass rate * ∑ e,
        (z.graph.gradient (zeroExtend (z.correction i)) e -
          clipIncidenceCurrent M (groundedPolynomialCurrent z.graph N (integratedHeatCoeff t)
            (z.graph.incidence (z.displacement i)) e))^2) ≤
        4 * A + 16 * d * ε^2 * F + 2 * M^(-(1/8) : ℝ) * Y := by
  obtain ⟨N,hN⟩ := physical_integratedHeat_current_sq d ht hε
  refine ⟨N,?_⟩
  intro sites p selectCore rate i Report hA hF hY
  let f (z : Report) := z.graph.incidence (z.displacement i)
  let j (z : Report) := z.graph.gradient (zeroExtend (z.correction i))
  let w (z : Report) := coordinateWindowCurrent z.graph t (z.coord i)
  let q (z : Report) := groundedPolynomialCurrent z.graph N (integratedHeatCoeff t) (f z)
  let tail (z : Report) := z.graph.gradient (zeroExtend (z.graph.heatTailPotential (f z) t))
  have hf (z : Report) : coordinateCurrentForce z.graph (z.coord i) = f z := by
    funext x
    exact add_comm _ _
  have hj (z : Report) (e : z.volume.Arrow z.environment z.core z.orientation) :
      j z e - w z e = tail z e := by
    have eq := finitePhysicalCoordinateCurrent_sub_window z.volume z.environment z.core z.signs t i e
    have hf' : coordinateCurrentForce z.graph (z.volume.coordinate z.environment z.core i) = f z := by
      rw [← coord_eq_physical sites p selectCore z i]
      exact hf z
    change z.graph.gradient (zeroExtend (z.graph.heatTailPotential
        (coordinateCurrentForce z.graph (z.volume.coordinate z.environment z.core i)) 0)) e -
        coordinateWindowCurrent z.graph t (z.volume.coordinate z.environment z.core i) e =
      z.graph.gradient (zeroExtend (z.graph.heatTailPotential
        (coordinateCurrentForce z.graph (z.volume.coordinate z.environment z.core i)) t)) e at eq
    rw [hf',← coord_eq_physical sites p selectCore z i] at eq
    exact eq
  have hq (z : Report) : (∑ e, (w z e - q z e)^2) ≤ 4 * d * ε^2 * ∑ x, (f z x)^2 := by
    have hp : (∑ k ∈ Finset.range N, integratedHeatCoeff t k • z.graph.groundedMatrix^k) *ᵥ f z =
        fun x => ∑ k ∈ Finset.range N,
          integratedHeatCoeff t k * (z.graph.groundedMatrix^k *ᵥ f z) x := by
      rw [Matrix.sum_mulVec]
      funext x
      simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hw : w z = z.graph.gradient (zeroExtend (integratedGroundedHeat z.graph t *ᵥ f z)) := by
      unfold w coordinateWindowCurrent
      rw [hf]
      rw [integratedGroundedHeat_classical_eq]
    have hq' : q z = z.graph.gradient (zeroExtend
        ((∑ k ∈ Finset.range N, integratedHeatCoeff t k • z.graph.groundedMatrix^k) *ᵥ f z)) := by
      rw [hp]
      rfl
    have hground (e : z.volume.Arrow z.environment z.core z.orientation) :
        w z e - q z e =
        z.graph.gradient (zeroExtend ((integratedGroundedHeat z.graph t -
          ∑ k ∈ Finset.range N, integratedHeatCoeff t k • z.graph.groundedMatrix^k) *ᵥ f z)) e := by
      rw [hw,hq',Matrix.sub_mulVec]
      let u := integratedGroundedHeat z.graph t *ᵥ f z
      let v := (∑ k ∈ Finset.range N, integratedHeatCoeff t k • z.graph.groundedMatrix^k) *ᵥ f z
      have h : (zeroExtend (u-v) : z.volume.Interior z.environment z.core ⊕ z.volume.Terminal → ℝ) =
          zeroExtend u - zeroExtend v := by
        funext x
        cases x with
        | inl x => rfl
        | inr x => simp [zeroExtend]
      change z.graph.gradient (zeroExtend u) e - z.graph.gradient (zeroExtend v) e =
        z.graph.gradient (zeroExtend (u-v)) e
      rw [h]
      simp only [gradient,Pi.sub_apply]
      ring
    simp_rw [hground]
    exact hN z.volume z.environment z.core z.signs (f z)
  have herr (z : Report) (e : z.volume.Arrow z.environment z.core z.orientation) :
      (j z e - clipIncidenceCurrent M (q z e))^2 ≤
        4 * (tail z e)^2 + 4 * (w z e - q z e)^2 +
          2 * M^(-(1/8) : ℝ) * |j z e|^(17/8 : ℝ) := by
    have hh := clipIncidenceCurrent_approximation_sq hM (j z e) (q z e)
    rw [← hj]
    nlinarith only [hh,sq_nonneg ((j z e - w z e) - (w z e - q z e))]
  have hwindow : (∑ z : Report, z.normalizedMass rate * ∑ e, (w z e - q z e)^2) ≤
      (4*d*ε^2) * F := by
    calc
      _ ≤ ∑ z : Report, z.normalizedMass rate * ((4*d*ε^2) * ∑ x, (f z x)^2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hq z) (z.normalizedMass_nonneg rate)
      _ = (4*d*ε^2) * ∑ z : Report, z.normalizedMass rate * ∑ x, (f z x)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
  have hsum : (∑ z : Report, z.normalizedMass rate * ∑ e,
      (j z e - clipIncidenceCurrent M (q z e))^2) ≤
      ∑ z : Report, z.normalizedMass rate * ∑ e,
        (4 * (tail z e)^2 + 4 * (w z e - q z e)^2 +
          (2 * M^(-(1/8) : ℝ)) * |j z e|^(17/8 : ℝ)) :=
    Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => herr z e) (z.normalizedMass_nonneg rate)
  have scale (c : ℝ) (a : (z : Report) → z.volume.Arrow z.environment z.core z.orientation → ℝ) :
      (∑ z : Report, z.normalizedMass rate * ∑ e, c * a z e) =
        c * ∑ z : Report, z.normalizedMass rate * ∑ e, a z e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
    ring
  simp only [Finset.sum_add_distrib, mul_add] at hsum
  rw [scale 4 (fun z e => (tail z e)^2), scale 4 (fun z e => (w z e - q z e)^2),
    scale (2 * M^(-(1/8) : ℝ)) (fun z e => |j z e|^(17/8 : ℝ))] at hsum
  change (∑ z : Report, z.normalizedMass rate * ∑ e, (tail z e)^2) ≤ A at hA
  change (∑ z : Report, z.normalizedMass rate * ∑ e, |j z e|^(17/8 : ℝ)) ≤ Y at hY
  exact hsum.trans (by
    have h1 := mul_le_mul_of_nonneg_left hA (by norm_num : 0 ≤ (4 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hwindow (by norm_num : 0 ≤ (4 : ℝ))
    have h3 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 2 * M^(-(1/8) : ℝ))
    apply (add_le_add (add_le_add h1 h2) h3).trans_eq
    ring)

end LorentzMirror.Moments.PositiveMomentReport
