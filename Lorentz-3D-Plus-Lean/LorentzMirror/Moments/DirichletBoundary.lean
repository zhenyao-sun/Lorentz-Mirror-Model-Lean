import LorentzMirror.Moments.DirectedReach

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

def potential (u : I → ℝ) (g : T → ℝ) : I ⊕ T → ℝ
  | .inl x => u x
  | .inr t => g t

def Harmonic (f : I ⊕ T → ℝ) : Prop := ∀ x, G.outAverage f x = f (.inl x)

def forcing (g : T → ℝ) : I → ℝ := G.outFlux (fun e => potential 0 g (G.head e))

omit [Fintype I] in
theorem outFlux_tail (u : I → ℝ) (x : I) :
    G.outFlux (fun e => zeroExtend u (G.tail e)) x = G.outDegree x * u x := by
  classical
  unfold outDegree outFlux
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.tail e = .inl x <;> simp [h]

omit [Fintype I] in
theorem outFlux_sub_const (a : E → ℝ) (u : I → ℝ) (x : I) :
    G.outFlux (fun e => zeroExtend u (G.tail e) - a e) x =
      G.outDegree x * u x - G.outFlux a x := by
  have h := congrFun (G.outFluxLinear.map_sub (fun e => zeroExtend u (G.tail e)) a) x
  change G.outFlux ((fun e => zeroExtend u (G.tail e)) - a) x = _
  simpa only [G.outFluxLinear_apply, Pi.sub_apply, G.outFlux_tail] using h

omit [Fintype I] in
theorem dirichlet_eq_degree_sub (u : I → ℝ) (x : I) :
    G.dirichlet u x = G.outDegree x * u x - G.outFlux (fun e => zeroExtend u (G.head e)) x := by
  unfold dirichlet
  simpa only [gradient, neg_sub] using G.outFlux_sub_const (fun e => zeroExtend u (G.head e)) u x

omit [Fintype I] in
theorem potential_eq_zeroExtend_add (u : I → ℝ) (g : T → ℝ) :
    potential u g = zeroExtend u + potential 0 g := by
  ext x
  cases x <;> simp [potential]

omit [Fintype I] in
/-- Interior harmonicity with a prescribed terminal payoff is exactly the
grounded Dirichlet equation with the terminal forcing. -/
theorem harmonic_iff_dirichlet (hs : G.ReachesSink) (u : I → ℝ) (g : T → ℝ) :
    G.Harmonic (potential u g) ↔ G.dirichlet u = G.forcing g := by
  have hflux :
      G.outFlux (fun e => potential u g (G.head e)) =
        G.outFlux (fun e => zeroExtend u (G.head e)) + G.forcing g := by
    rw [potential_eq_zeroExtend_add]
    exact G.outFluxLinear.map_add _ _
  unfold Harmonic outAverage
  rw [hflux]
  refine ⟨fun h => ?_, fun h x => ?_⟩
  · funext x
    have hx := (div_eq_iff (G.positive_outDegree hs x).ne').1 (h x)
    change G.outFlux (fun e => zeroExtend u (G.head e)) x + G.forcing g x = u x * G.outDegree x at hx
    rw [G.dirichlet_eq_degree_sub]
    linarith [mul_comm (u x) (G.outDegree x)]
  · have hx := congrFun h x
    rw [G.dirichlet_eq_degree_sub] at hx
    apply (div_eq_iff (G.positive_outDegree hs x).ne').2
    change G.outFlux (fun e => zeroExtend u (G.head e)) x + G.forcing g x = u x * G.outDegree x
    linarith [mul_comm (u x) (G.outDegree x)]

theorem harmonic_existsUnique (hb : G.Balanced) (hg : G.ReachesGround) (g : T → ℝ) :
    ∃! u : I → ℝ, G.Harmonic (potential u g) := by
  simp only [G.harmonic_iff_dirichlet (G.reachesSink_of_balanced hb hg)]
  exact G.dirichlet_existsUnique hg hb (G.forcing g)

end
end LorentzMirror.Moments.DirectedNetwork
