import LorentzMirror.Affine.FiniteTrial
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

namespace LorentzMirror.Affine

variable {F : Type*} [Fintype F]

noncomputable section

/-- Apply the reverse triangle inequality to the joint mean squared edge norm.
The index can be a dependent pair of a finite outcome and an arrow of its
actual graph. The weight may include the deterministic volume normalization. -/
theorem weighted_energy_difference (w a b : F → ℝ) (hw : ∀ f, 0 ≤ w f) :
    |√(∑ f, w f * a f ^ 2) - √(∑ f, w f * b f ^ 2)| ≤
      √(∑ f, w f * (a f - b f)^2) := by
  let U (x : F → ℝ) : EuclideanSpace ℝ F := WithLp.toLp 2 (fun f => √(w f) * x f)
  have hnorm (x : F → ℝ) : ‖U x‖ = √(∑ f, w f * x f ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (U x)), EuclideanSpace.real_norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun f _ => by
      change (√(w f) * x f)^2 = _
      rw [mul_pow, Real.sq_sqrt (hw f)]
  have hsub : U a - U b = U (a - b) := by
    apply PiLp.ext
    intro f
    change √(w f) * a f - √(w f) * b f = √(w f) * (a f - b f)
    ring
  simpa only [hsub, hnorm, Pi.sub_apply] using abs_norm_sub_norm_le (U a) (U b)

/-- A version indexed by finite samples and their possibly different finite
arrow types. The same sample weight is used for every arrow in its own graph. -/
theorem weighted_energy_difference_family {Ω : Type*} [Fintype Ω]
    {Arrow : Ω → Type*} [∀ o, Fintype (Arrow o)]
    (w : Ω → ℝ) (a b : ∀ o, Arrow o → ℝ) (hw : ∀ o, 0 ≤ w o) :
    |√(∑ o, w o * ∑ e, (a o e)^2) - √(∑ o, w o * ∑ e, (b o e)^2)| ≤
      √(∑ o, w o * ∑ e, (a o e - b o e)^2) := by
  have h := weighted_energy_difference (F := Sigma Arrow) (fun oe => w oe.1)
    (fun oe => a oe.1 oe.2) (fun oe => b oe.1 oe.2) (fun oe => hw oe.1)
  simpa only [Fintype.sum_sigma, ← Finset.mul_sum] using h

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- Finite affine correction versus finite-depth trial. The dual estimate
is a hypothesis about the actual residual tested in the grounded energy. -/
theorem finite_energy_comparison (hb : G.Balanced) (hg : G.ReachesGround)
    (a : E → ℝ) {chi : I → ℝ} (hchi : G.dirichlet chi = G.outFlux a) (depth : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (hdual : ∀ t : I → ℝ, |∑ x, t x * remaining G a depth x| ≤ R * √(G.energy t)) :
    |√(affineEnergy G a chi) - √(affineEnergy G a (trial G a depth))| ≤ 2 * R := by
  have hd := dirichlet_correction_sub_trial G hb hg a hchi depth
  have h := sqrt_energy_le_two_dual G hb hd hR hdual
  have he (e : E) : corrected G a chi e - corrected G a (trial G a depth) e =
      G.gradient (zeroExtend (chi - trial G a depth)) e := by
    let L := G.gradientLinear.comp (extendLinear (I := I) (T := T))
    have hL := congrFun (L.map_sub chi (trial G a depth)) e
    change G.gradient (zeroExtend (chi - trial G a depth)) e =
      G.gradient (zeroExtend chi) e - G.gradient (zeroExtend (trial G a depth)) e at hL
    rw [hL]
    unfold corrected
    ring
  have hh := weighted_energy_difference (fun _ : E => 1)
    (corrected G a chi) (corrected G a (trial G a depth)) (fun _ => zero_le_one)
  simp only [one_mul, he] at hh
  change |√(affineEnergy G a chi) - √(affineEnergy G a (trial G a depth))| ≤ _ at hh
  exact hh.trans (by simpa only [energy, energyPair, sq] using h)

/-- Average the residual control jointly over the graph and its own edges.
This proof allows terminals, interior vertices and arrows to vary with the
sample. It does not move the expectation inside the square root. -/
theorem weighted_trial_comparison {Ω : Type*} [Fintype Ω]
    {Interior Terminal Arrow : Ω → Type*}
    [∀ o, Fintype (Interior o)] [∀ o, Fintype (Arrow o)]
    (net : ∀ o, DirectedNetwork (Interior o) (Terminal o) (Arrow o))
    (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (a : ∀ o, Arrow o → ℝ)
    (chi : ∀ o, Interior o → ℝ) (depth : ℕ)
    (hb : ∀ o, (net o).Balanced) (hg : ∀ o, (net o).ReachesGround)
    (hc : ∀ o, (net o).dirichlet (chi o) = (net o).outFlux (a o))
    (R : Ω → ℝ) (hR : ∀ o, 0 ≤ R o)
    (hdual : ∀ o (t : Interior o → ℝ),
      |∑ x, t x * remaining (net o) (a o) depth x| ≤ R o * √((net o).energy t)) :
    |√(∑ o, w o * affineEnergy (net o) (a o) (chi o)) -
      √(∑ o, w o * affineEnergy (net o) (a o) (trial (net o) (a o) depth))| ≤
      2 * √(∑ o, w o * (R o)^2) := by
  let u (o : Ω) := trial (net o) (a o) depth
  have he (o : Ω) (e : Arrow o) :
      corrected (net o) (a o) (chi o) e - corrected (net o) (a o) (u o) e =
        (net o).gradient (zeroExtend (chi o - u o)) e := by
    let L := (net o).gradientLinear.comp (extendLinear (I := Interior o) (T := Terminal o))
    have hL := congrFun (L.map_sub (chi o) (u o)) e
    change (net o).gradient (zeroExtend (chi o - u o)) e =
      (net o).gradient (zeroExtend (chi o)) e - (net o).gradient (zeroExtend (u o)) e at hL
    rw [hL]
    unfold corrected
    ring
  have hcompare := weighted_energy_difference_family (Arrow := Arrow) w
    (fun o => corrected (net o) (a o) (chi o)) (fun o => corrected (net o) (a o) (u o)) hw
  simp only [he] at hcompare
  apply hcompare.trans
  have hbound (o : Ω) : (net o).energy (chi o - u o) ≤ (2 * R o)^2 := by
    have hr := dirichlet_correction_sub_trial (net o) (hb o) (hg o) (a o) (hc o) depth
    have hs := sqrt_energy_le_two_dual (net o) (hb o) hr (hR o) (hdual o)
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (hR o))).2 hs
    simpa only [Real.sq_sqrt ((net o).energy_nonneg _)] using hh
  have henergy (o : Ω) : (∑ e, (net o).gradient (zeroExtend (chi o - u o)) e ^ 2) =
      (net o).energy (chi o - u o) := by
    simp only [energy, energyPair, sq]
  simp only [henergy]
  calc
    _ ≤ √(∑ o, w o * (2 * R o)^2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hbound o) (hw o)
    _ = √((2 : ℝ)^2 * ∑ o, w o * (R o)^2) := by
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

end

end LorentzMirror.Affine
