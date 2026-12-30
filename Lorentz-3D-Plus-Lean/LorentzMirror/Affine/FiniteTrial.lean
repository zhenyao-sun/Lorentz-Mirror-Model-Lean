import LorentzMirror.Moments.Balance
import LorentzMirror.Moments.DirichletBoundary
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- The outgoing uniform transition killed at all terminal vertices. -/
def killed (u : I → ℝ) : I → ℝ := G.outAverage (zeroExtend u)

/-- The conditional mean of the affine increment at each interior vertex. -/
def drift (a : E → ℝ) : I → ℝ := G.outMean a

/-- The sum of the first `depth` terms in the killed-transition series. -/
def trial (a : E → ℝ) : ℕ → I → ℝ
  | 0 => 0
  | n + 1 => drift G a + killed G (trial a n)

def remaining (a : E → ℝ) (depth : ℕ) : I → ℝ :=
  fun x => G.outDegree x * ((killed G)^[depth] (drift G a)) x

def corrected (a : E → ℝ) (u : I → ℝ) : E → ℝ :=
  fun e => a e + G.gradient (zeroExtend u) e

def affineEnergy (a : E → ℝ) (u : I → ℝ) : ℝ := ∑ e, (corrected G a u e)^2

omit [Fintype I] in
theorem killed_sub (u v : I → ℝ) : killed G (u - v) = killed G u - killed G v := by
  funext x
  have hz (y : I ⊕ T) : zeroExtend (u - v) y = zeroExtend u y - zeroExtend v y := by
    cases y <;> simp
  simp only [killed, outAverage, Pi.sub_apply, hz, ← sub_div]
  exact congrArg (fun p : ℝ => p / G.outDegree x)
    (congrFun (G.outFluxLinear.map_sub (fun e => zeroExtend u (G.head e))
      (fun e => zeroExtend v (G.head e))) x)

omit [Fintype I] in
theorem trial_succ_sub (a : E → ℝ) (depth : ℕ) :
    trial G a (depth + 1) - trial G a depth = (killed G)^[depth] (drift G a) := by
  induction depth with
  | zero =>
    have hzero : killed G 0 = 0 := by simpa using killed_sub G 0 0
    simp [trial, hzero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, killed_sub]
    ext x
    simp only [Pi.sub_apply]
    change drift G a x + killed G (trial G a (n + 1)) x -
      (drift G a x + killed G (trial G a n) x) = _
    ring

omit [Fintype I] in
theorem outFlux_sub_dirichlet (hs : G.ReachesSink) (a : E → ℝ) (depth : ℕ) :
    G.outFlux a - G.dirichlet (trial G a depth) = remaining G a depth := by
  have ht (x : I) :
      trial G a (depth + 1) x - trial G a depth x =
        ((killed G)^[depth] (drift G a)) x :=
    congrFun (trial_succ_sub G a depth) x
  funext x
  rw [Pi.sub_apply, G.dirichlet_eq_degree_sub, remaining, ← ht]
  change _ = G.outDegree x * (G.outFlux a x / G.outDegree x +
    G.outFlux (fun e => zeroExtend (trial G a depth) (G.head e)) x / G.outDegree x -
      trial G a depth x)
  field_simp [(G.positive_outDegree hs x).ne']
  ring

/-- The finite-depth residual is exactly the remaining iterate on the grounded graph. -/
theorem dirichlet_correction_sub_trial (hb : G.Balanced) (hg : G.ReachesGround)
    (a : E → ℝ) {chi : I → ℝ} (hchi : G.dirichlet chi = G.outFlux a) (depth : ℕ) :
    G.dirichlet (chi - trial G a depth) = remaining G a depth := by
  rw [← G.dirichletLinear_apply, G.dirichletLinear.map_sub, G.dirichletLinear_apply,
    G.dirichletLinear_apply, hchi, outFlux_sub_dirichlet G (G.reachesSink_of_balanced hb hg)]

/-- Turning the directed correction equation into a bound in the symmetric
energy requires only a dual bound, with no spectral gap. -/
theorem sqrt_energy_le_two_dual (hb : G.Balanced) {u r : I → ℝ}
    (hu : G.dirichlet u = r) {R : ℝ} (hR : 0 ≤ R)
    (hdual : ∀ t : I → ℝ, |∑ x, t x * r x| ≤ R * √(G.energy t)) :
    √(G.energy u) ≤ 2 * R := by
  have h := hdual u
  have en := G.energy_nonneg u
  have he := G.energy_eq_two_dirichlet hb u
  rw [hu] at he
  have hn : 0 ≤ ∑ x, u x * r x := by linarith
  rw [abs_of_nonneg hn] at h
  have hs := Real.sq_sqrt en
  by_cases h0 : √(G.energy u) = 0
  · rw [h0]
    positivity
  · have hp := lt_of_le_of_ne (Real.sqrt_nonneg (G.energy u)) (Ne.symm h0)
    by_contra! hlt
    nlinarith [mul_pos hp (sub_pos.mpr hlt)]

/-- The finite trial residual tested against any terminal-zero potential
splits into a sign-linear part and a signed edge flux. -/
theorem pair_residual (a : E → ℝ) (u t : I → ℝ) :
    (∑ x, t x * (G.outFlux a x - G.dirichlet u x)) =
      (∑ e, a e * (zeroExtend t (G.tail e) + zeroExtend t (G.head e)) / 2) +
      (∑ e, (a e / 2 + zeroExtend u (G.head e)) *
        (zeroExtend t (G.tail e) - zeroExtend t (G.head e))) +
      (∑ e, (zeroExtend t (G.head e) * zeroExtend u (G.head e) -
        zeroExtend t (G.tail e) * zeroExtend u (G.tail e))) := by
  simp only [mul_sub, Finset.sum_sub_distrib, dirichlet, G.sum_mul_outFlux, gradient]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The last term of `pair_residual` vanishes on the actual balanced orientations. -/
theorem pair_residual_balanced (hb : G.Balanced) (a : E → ℝ) (u t : I → ℝ) :
    (∑ x, t x * (G.outFlux a x - G.dirichlet u x)) =
      (∑ e, a e * (zeroExtend t (G.tail e) + zeroExtend t (G.head e)) / 2) +
      (∑ e, (a e / 2 + zeroExtend u (G.head e)) *
        (zeroExtend t (G.tail e) - zeroExtend t (G.head e))) := by
  rw [pair_residual G a u t]
  have hz (v : I ⊕ T) : zeroExtend (t * u) v = zeroExtend t v * zeroExtend u v := by
    cases v <;> simp
  have h : (∑ x, (t * u) x * G.inDegree x) =
      (∑ x, (t * u) x * G.outDegree x) :=
    Finset.sum_congr rfl fun x _ => by rw [hb x]
  simp only [inDegree, outDegree, G.sum_mul_inFlux, G.sum_mul_outFlux, mul_one, hz] at h
  rw [Finset.sum_sub_distrib, h, sub_self, add_zero]

/-- Expansion of the trial energy. This is the finite identity behind the ideal
tree energy computation, and includes direct terminal-to-terminal arrows. -/
theorem affineEnergy_eq (hb : G.Balanced) (a : E → ℝ) (u : I → ℝ) :
    affineEnergy G a u = (∑ e, a e ^ 2) +
      2 * (∑ e, a e * zeroExtend u (G.head e)) -
      2 * (∑ x, u x * (G.outFlux a x - G.dirichlet u x)) := by
  suffices h : affineEnergy G a u = (∑ e, a e ^ 2) +
      2 * (∑ e, a e * zeroExtend u (G.head e)) -
      2 * (∑ x, u x * G.outFlux a x) + G.energy u by
    simp only [mul_sub, Finset.sum_sub_distrib, G.energy_eq_two_dirichlet hb] at h ⊢
    linarith
  rw [G.sum_mul_outFlux]
  unfold affineEnergy corrected energy energyPair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, gradient]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω) (i : Fin d) (p : ℝ)

local notation "O" => V.orientationFromSigns ω core s
local notation "N" => V.directed ω core O

/-- Use the actual coordinates of compressed endpoints, including half-bond terminals. -/
noncomputable def increment (e : V.Arrow ω core O) : ℝ := p * V.displacement ω core O i e

theorem existsUnique_correction :
    ∃! chi, (N).dirichlet chi = (N).outFlux (increment V ω core s i p) :=
  (N).dirichlet_existsUnique (V.reachesGround ω core O) (V.orientationFromSigns_balanced ω core s) _

theorem finite_trial_residual {chi : V.Interior ω core → ℝ}
    (hchi : (N).dirichlet chi = (N).outFlux (increment V ω core s i p)) (depth : ℕ) :
    (N).dirichlet (chi - trial N (increment V ω core s i p) depth) =
      remaining N (increment V ω core s i p) depth :=
  dirichlet_correction_sub_trial N (V.orientationFromSigns_balanced ω core s)
    (V.reachesGround ω core O) _ hchi depth

end CutVolume

end LorentzMirror.Affine
