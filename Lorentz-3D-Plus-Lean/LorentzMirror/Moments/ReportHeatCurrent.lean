import LorentzMirror.Moments.ReportEdgeBudget
import LorentzMirror.Moments.AnnealedHeatCurrent
import LorentzMirror.Moments.PhysicalHeatCovariance

namespace LorentzMirror.Moments.PositiveMomentReport
open Retention Homogenization DirectedNetwork
open scoped Classical BigOperators Matrix unitInterval

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}
  {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d)}

variable (z : PositiveMomentReport sites p selectCore)

def heatGradient (j : Fin d) (t : ℝ) :=
  z.graph.gradient (zeroExtend (z.graph.groundedHeat t *ᵥ z.graph.incidence (z.displacement j)))

/-- The physical high-moment estimate after the two incidence and
gradient comparisons and the killed heat contraction. -/
theorem heatGradient_twentieth_le (hd : 0 < d) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (∑ e, |z.heatGradient j t e|^20) ≤
      ((2 : ℝ)^19 * (2 * d) * (2 * (2 * (d : ℝ))^(19 : ℕ))) *
        ∑ e, |z.displacement j e|^20 := by
  let D := (2 : ℝ) * d
  have hd₀ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ D := by dsimp [D]; linarith
  have hdeg (x : z.volume.Interior z.environment z.core) :
      z.graph.outDegree x + z.graph.inDegree x ≤ D := by
    rw [← z.balanced x]
    have h := z.volume.orientationFromSigns_outDegree_le z.environment z.core z.signs x
    dsimp [D]
    change z.graph.outDegree x ≤ d at h
    linarith
  have hi := z.graph.incidence_rpow_mass_le (z.displacement j) D 20 hp (by norm_num) hdeg
  have hg := z.graph.groundedHeat_gradient_rpow_le D 20 (by linarith) (by norm_num) hdeg ht
    (z.graph.incidence (z.displacement j))
  have h := hg.trans (mul_le_mul_of_nonneg_left hi
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)))
  norm_num [heatGradient,D,mul_assoc] at h ⊢
  exact h

variable (rate : I)

theorem normalized_heatGradient_twentieth_le (hd : 0 < d) (j : Fin d) (t : ℝ) (ht : 0 ≤ t) {A : ℝ}
    (hA : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
        ∑ e, |z.displacement j e|^20) ≤ A) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
        ∑ e, |z.heatGradient j t e|^20) ≤
      ((2 : ℝ)^19 * (2 * d) * (2 * (2 * (d : ℝ))^19)) * A := by
  let C := ((2 : ℝ)^19 * (2 * d) * (2 * (2 * (d : ℝ))^19))
  have hp : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ z : PositiveMomentReport sites p selectCore, C *
        (z.normalizedMass rate * ∑ e, |z.displacement j e|^20) := by
      apply Finset.sum_le_sum
      intro z _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (z.heatGradient_twentieth_le hd j ht) (z.normalizedMass_nonneg rate)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hA hp

private theorem abs_pow_17_8_le (a : ℝ) : |a|^(17/8 : ℝ) ≤ 1 + |a|^20 := by
  rw [← Real.rpow_natCast]
  by_cases h : |a| ≤ 1
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The normalized heat energy decay and the actual jump twentieth
moment give the required grounded correction power on the same reports. -/
theorem normalized_correction_power_le (hd : 0 < d) (j : Fin d) {A L : ℝ}
    (hA₀ : 0 ≤ A) (hL₀ : 0 ≤ L)
    (hA : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
        ∑ e, |z.displacement j e|^20) ≤ A)
    (hlow : ∀ t > (1 : ℝ), (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.heatGradient j t e|^2) ≤ L * t^(-(34/15) : ℝ)) :
    let B : ℝ := ((2 : ℝ)^19 * (2 * d) * (2 * (2 * (d : ℝ))^19)) * A
    let C₀ := (4 * (d : ℝ) + B)^(8/17 : ℝ)
    let C₁ := L^(143/306 : ℝ) * B^(1/306 : ℝ)
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ)) ≤
      (C₀ + C₁ / (143/135 - 1))^(17/8 : ℝ) := by
  intro B C₀ C₁
  let Z := PositiveMomentReport sites p selectCore
  let S := Σ z : Z, z.volume.Arrow z.environment z.core z.orientation
  let m (z : Z) := z.normalizedMass rate
  let W (s : S) := m s.1
  let f (t : ℝ) (s : S) := s.1.heatGradient j t s.2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm (z : Z) : 0 ≤ m z := z.normalizedMass_nonneg rate
  have hhi (t : ℝ) (ht : 0 ≤ t) : (∑ z : Z, m z * ∑ e, |z.heatGradient j t e|^20) ≤ B :=
    normalized_heatGradient_twentieth_le rate hd j t ht hA
  have h₀ (t : ℝ) (ht : 0 ≤ t) :
      (∑ z : Z, m z * ∑ e, |z.heatGradient j t e|^(17/8 : ℝ)) ≤ 4 * d + B := by
    refine le_trans ?_ (add_le_add
      (normalized_arrow_count_le (p := p) (selectCore := selectCore) rate) (hhi t ht))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hm z)
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun e _ => abs_pow_17_8_le (z.heatGradient j t e))
  have hearly (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      (∑ z : Z, m z * ∑ e, |z.heatGradient j t e|^(17/8 : ℝ))^(1/(17/8) : ℝ) ≤ C₀ := by
    rw [show (1/(17/8) : ℝ) = 8/17 by norm_num]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => mul_nonneg (hm z)
      (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (abs_nonneg _) _)) (h₀ t ht.1.le) (by norm_num)
  have hlate (t : ℝ) (ht : (1 : ℝ) < t) :
      (∑ z : Z, m z * ∑ e, |z.heatGradient j t e|^(17/8 : ℝ))^(1/(17/8) : ℝ) ≤
        C₁ * t^(-(143/135) : ℝ) := by
    have hpos : 0 < t := by linarith
    have h2 : (∑ s : S, W s * |f t s|^2) ≤ L * t^(-(34/15) : ℝ) := by
      simpa only [S,W,f,Fintype.sum_sigma,Finset.mul_sum] using hlow t ht
    have h20 : (∑ s : S, W s * |f t s|^20) ≤ B := by
      simpa only [S,W,f,Fintype.sum_sigma,Finset.mul_sum] using hhi t hpos.le
    rw [show (1/(17/8) : ℝ) = 8/17 by norm_num]
    simpa only [S,W,f,Fintype.sum_sigma,Finset.mul_sum] using
      heatGradient_interpolation W (fun s => hm s.1) (f t) L B hL₀ hB hpos h2 h20
  let G (z : Z) := z.graph
  let u (z : Z) := z.graph.incidence (z.displacement j)
  have hn := weighted_groundedInverse_gradient_norm_le G (fun z => z.ground) u m hm
    (r := 17/8) (by norm_num) (β := 143/135) (by norm_num) hearly hlate
  have hnon : 0 ≤ ∑ z : Z, m z *
      ∑ e, |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hm z)
      (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (abs_nonneg _) _)
  change (∑ z : Z, m z * ∑ e,
    |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ))^(1/(17/8) : ℝ) ≤ _ at hn
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hnon _) hn (by norm_num : (0 : ℝ) ≤ 17/8)
  rw [← Real.rpow_mul hnon, show (1/(17/8) : ℝ) * (17/8) = 1 by norm_num, Real.rpow_one] at hh
  exact hh

/-- The exact squared-jump diagonal in the covariance comparison has a
twentieth moment controlled by the physical fortieth jump moment. -/
theorem normalized_incidenceVariance_twentieth_le
    (hd : 0 < d) (j : Fin d) {M A : ℝ} (hM : 0 ≤ M)
    (hA : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
        ∑ e, |z.displacement j e|^40) ≤ A) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ i, (z.graph.incidenceVariance M (z.displacement j) i)^20) ≤
      ((2 * M)^20 * (2 * (2 * (d : ℝ))^19)) * A := by
  let Z := PositiveMomentReport sites p selectCore
  let D : ℝ := 2 * d
  let C := (2 * M)^20 * (2 * D^19)
  have hd₀ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (z : Z) : (∑ i, (z.graph.incidenceVariance M (z.displacement j) i)^20) ≤
      C * ∑ e, |z.displacement j e|^40 := by
    let a (e : z.volume.Arrow z.environment z.core z.orientation) := (z.displacement j e)^2
    have hdeg (x : z.volume.Interior z.environment z.core) :
        z.graph.outDegree x + z.graph.inDegree x ≤ D := by
      rw [← z.balanced x]
      have h := z.volume.orientationFromSigns_outDegree_le z.environment z.core z.signs x
      change z.graph.outDegree x ≤ d at h
      dsimp [D]
      linarith
    have hn (x : z.volume.Interior z.environment z.core) : 0 ≤ z.graph.incidence a x := by
      rw [← z.graph.sum_vertexIncidences]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := z.graph.incidence_rpow_mass_le a D 20 hD (by norm_num) hdeg
    have hpow (x : ℝ) : x^(20 : ℝ) = x^(20 : ℕ) := Real.rpow_natCast x 20
    have hscale : D^((20 : ℝ) - 1) = D^(19 : ℕ) := by
      rw [show (20 : ℝ) - 1 = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [hpow,hscale] at h
    have hab (x : z.volume.Interior z.environment z.core) :
        |z.graph.incidence a x| = z.graph.incidence a x := abs_of_nonneg (hn x)
    simp only [hab] at h
    have he (e : z.volume.Arrow z.environment z.core z.orientation) : |a e|^20 = |z.displacement j e|^40 := by
      dsimp [a]
      rw [abs_pow, ← pow_mul]
    simp_rw [he] at h
    change (∑ i, (2 * M * z.graph.incidence a i)^20) ≤ _
    have hmul (i : z.volume.Interior z.environment z.core) :
        (2 * M * z.graph.incidence a i)^20 = (2 * M)^20 * (z.graph.incidence a i)^20 := by
      rw [mul_pow]
    simp_rw [hmul]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 ≤ (2 : ℝ) * M by positivity) 20)).trans_eq
      (by dsimp [C]; ring)
  calc
    _ ≤ ∑ z : Z, C * (z.normalizedMass rate * ∑ e, |z.displacement j e|^40) := by
      apply Finset.sum_le_sum
      intro z _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hpoint z) (z.normalizedMass_nonneg rate)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hA hC

/-- Combine the actual covariance diagonal and the annealed trace at the
required decay exponent for the report heat-current energy. -/
theorem normalized_heatGradient_sq_of_covariance_trace (j : Fin d) {M A B : ℝ}
    (hM : 0 ≤ M) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ i, (z.graph.incidenceVariance M (z.displacement j) i)^20) ≤ A)
    {t : ℝ} (ht : 0 < t)
    (htrace : (∑ z : PositiveMomentReport sites p selectCore,
      z.normalizedMass rate * (z.graph.groundedHeat t).trace) ≤ B * t^(-(4/3) : ℝ))
    (hcov : (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.heatGradient j t e|^2) ≤
        t⁻¹ * ∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
          ∑ i, z.graph.incidenceVariance M (z.displacement j) i * z.graph.groundedHeat t i i) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.heatGradient j t e|^2) ≤
      (A^(1/20 : ℝ) * B^(19/20 : ℝ)) * t^(-(34/15) : ℝ) := by
  refine hcov.trans (annealed_heatGradient_sq (fun z : PositiveMomentReport sites p selectCore => z.graph)
    (fun z => z.normalizedMass rate) (fun z => z.normalizedMass_nonneg rate)
    (fun z i => z.graph.incidenceVariance M (z.displacement j) i) ?_ A B hA₀ hB₀ hA ht htrace)
  intro z i
  unfold incidenceVariance
  apply mul_nonneg (by positivity)
  rw [← z.graph.sum_vertexIncidences]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end LorentzMirror.Moments.PositiveMomentReport
