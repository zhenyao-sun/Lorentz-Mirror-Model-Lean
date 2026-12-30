import LorentzMirror.Moments.Grounding
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

def extendLinear : (I → ℝ) →ₗ[ℝ] (I ⊕ T → ℝ) where
  toFun := zeroExtend
  map_add' u v := by funext x; cases x <;> simp
  map_smul' c u := by funext x; cases x <;> simp

def gradientLinear : (I ⊕ T → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := G.gradient
  map_add' u v := by funext e; simp [gradient]; ring
  map_smul' c u := by funext e; simp [gradient, mul_sub]

private def endpointFluxLinear (endpoint : E → I ⊕ T) : (E → ℝ) →ₗ[ℝ] (I → ℝ) := by
  classical
  exact
    { toFun := fun a x => ∑ e, if endpoint e = .inl x then a e else 0
      map_add' := fun a b => by
        funext x
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split <;> simp_all
      map_smul' := fun c a => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun e _ => by split <;> simp_all }

def outFluxLinear : (E → ℝ) →ₗ[ℝ] (I → ℝ) := endpointFluxLinear G.tail

def inFluxLinear : (E → ℝ) →ₗ[ℝ] (I → ℝ) := endpointFluxLinear G.head

omit [Fintype I] in
@[simp] theorem outFluxLinear_apply (a : E → ℝ) : G.outFluxLinear a = G.outFlux a := rfl

omit [Fintype I] in
@[simp] theorem inFluxLinear_apply (a : E → ℝ) : G.inFluxLinear a = G.inFlux a := rfl

def dirichletLinear : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  -(G.outFluxLinear.comp (G.gradientLinear.comp (extendLinear (I := I) (T := T))))

def reverseDirichletLinear : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  G.inFluxLinear.comp (G.gradientLinear.comp (extendLinear (I := I) (T := T)))

def groundedLinear : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  G.dirichletLinear + G.reverseDirichletLinear

omit [Fintype I] in
@[simp] theorem outFlux_neg (a : E → ℝ) : G.outFlux (-a) = -G.outFlux a := by
  simpa only [G.outFluxLinear_apply] using G.outFluxLinear.map_neg a

omit [Fintype I] in
@[simp] theorem dirichletLinear_apply (u : I → ℝ) :
    G.dirichletLinear u = G.dirichlet u := by
  change -G.outFlux (G.gradient (zeroExtend u)) = G.outFlux (-G.gradient (zeroExtend u))
  rw [G.outFlux_neg]

omit [Fintype I] in
@[simp] theorem reverseDirichletLinear_apply (u : I → ℝ) :
    G.reverseDirichletLinear u = G.reverseDirichlet u := rfl

omit [Fintype I] in
@[simp] theorem groundedLinear_apply (u : I → ℝ) :
    G.groundedLinear u = G.grounded u := by
  ext x
  simp [groundedLinear, grounded]

theorem grounded_injective (hg : G.ReachesGround) : Function.Injective G.grounded := by
  suffices hf : Function.Injective G.groundedLinear by
    intro u v h
    apply hf
    simpa only [G.groundedLinear_apply] using h
  refine (injective_iff_map_eq_zero G.groundedLinear).2 fun u hu => ?_
  rw [G.groundedLinear_apply] at hu
  apply G.eq_zero_of_energy_eq_zero hg
  rw [energy, ← G.grounded_green, hu]
  simp

theorem dirichlet_injective (hg : G.ReachesGround) (hb : G.Balanced) :
    Function.Injective G.dirichlet := by
  suffices hf : Function.Injective G.dirichletLinear by
    intro u v h
    apply hf
    simpa only [G.dirichletLinear_apply] using h
  refine (injective_iff_map_eq_zero G.dirichletLinear).2 fun u hu => ?_
  rw [G.dirichletLinear_apply] at hu
  apply G.eq_zero_of_energy_eq_zero hg
  rw [G.energy_eq_two_dirichlet hb, hu]
  simp

/-- The grounded symmetric equation has exactly one solution for each source. -/
theorem grounded_existsUnique (hg : G.ReachesGround) (g : I → ℝ) :
    ∃! u, G.grounded u = g := by
  have hi : Function.Injective G.groundedLinear := by
    intro u v huv
    exact G.grounded_injective hg (by simpa using huv)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hi g
  exact ⟨u, by simpa using hu, fun v hv => G.grounded_injective hg (hv.trans (by simpa using hu.symm))⟩

theorem dirichlet_existsUnique (hg : G.ReachesGround) (hb : G.Balanced) (g : I → ℝ) :
    ∃! u, G.dirichlet u = g := by
  have hi : Function.Injective G.dirichletLinear := by
    intro u v huv
    exact G.dirichlet_injective hg hb (by simpa using huv)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hi g
  exact ⟨u, by simpa using hu,
    fun v hv => G.dirichlet_injective hg hb (hv.trans (by simpa using hu.symm))⟩

def outMean (a : E → ℝ) (x : I) : ℝ := G.outFlux a x / G.outDegree x

def inMean (a : E → ℝ) (x : I) : ℝ := G.inFlux a x / G.inDegree x

omit [Fintype I] in
/-- The means removed for the forward and backward martingale transforms
cancel at every interior visit. At terminals both means are set to zero. -/
theorem paired_means_cancel (hb : G.Balanced) (a : E → ℝ) (y : I → ℝ)
    (hy : G.grounded y = G.incidence a) (x : I) :
    G.outMean (fun e => a e + G.gradient (zeroExtend y) e) x +
      G.inMean (fun e => a e - G.gradient (zeroExtend y) e) x = 0 := by
  have ha :
      G.outFlux (fun e => a e + G.gradient (zeroExtend y) e) x =
        G.outFlux a x - G.dirichlet y x := by
    have hr := congrFun (G.outFluxLinear.map_add a (G.gradient (zeroExtend y))) x
    simp only [G.outFluxLinear_apply, Pi.add_apply] at hr
    change G.outFlux (a + G.gradient (zeroExtend y)) x =
      G.outFlux a x - G.dirichlet y x
    rw [hr, ← G.dirichletLinear_apply]
    change G.outFlux a x + G.outFlux (G.gradient (zeroExtend y)) x =
      G.outFlux a x - -G.outFlux (G.gradient (zeroExtend y)) x
    ring
  have hi :
      G.inFlux (fun e => a e - G.gradient (zeroExtend y) e) x =
        G.inFlux a x - G.reverseDirichlet y x := by
    exact congrFun (G.inFluxLinear.map_sub a (G.gradient (zeroExtend y))) x
  have hz := congrFun hy x
  simp only [grounded, incidence] at hz
  rw [outMean, inMean, ha, hi, ← hb x, ← add_div]
  have hzero : G.outFlux a x - G.dirichlet y x +
      (G.inFlux a x - G.reverseDirichlet y x) = 0 := by linarith
  rw [hzero, zero_div]

end

end LorentzMirror.Moments.DirectedNetwork
