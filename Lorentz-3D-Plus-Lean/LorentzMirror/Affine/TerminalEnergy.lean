import LorentzMirror.Affine.FiniteTrial

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

omit [Fintype I] in
theorem outFlux_gradient_eq_zero_of_harmonic {u : I ⊕ T → ℝ}
    (hs : G.ReachesSink) (hu : G.Harmonic u) (x : I) : G.outFlux (G.gradient u) x = 0 := by
  have hflux : G.outFlux (fun e => u (G.tail e)) x =
      G.outDegree x * u (.inl x) := by
    rw [← G.outFlux_tail (fun y => u (.inl y))]
    classical
    unfold outFlux
    exact Finset.sum_congr rfl fun e _ => by
      by_cases ht : G.tail e = .inl x <;> simp [ht]
  have he := congrFun (G.outFluxLinear.map_sub (fun e => u (G.head e))
    (fun e => u (G.tail e))) x
  simp only [outFluxLinear_apply, Pi.sub_apply] at he
  change G.outFlux (G.gradient u) x = _ at he
  rw [he, hflux, sub_eq_zero, mul_comm]
  exact (div_eq_iff (G.positive_outDegree hs x).ne').1 (hu x)

/-- The terminal-tail part is the only contribution to an edge sum whose
field has zero outgoing flux at interior sites. -/
theorem sum_tail_test_of_zero_flux (w : I ⊕ T → ℝ) (a : E → ℝ) (ha : G.outFlux a = 0) :
    (∑ e, w (G.tail e) * a e) =
      ∑ e, match G.tail e with
        | .inl _ => 0
        | .inr t => w (.inr t) * a e := by
  let u : I → ℝ := fun x => w (.inl x)
  have hh (e : E) :
      w (G.tail e) * a e = zeroExtend u (G.tail e) * a e +
        (match G.tail e with
         | .inl _ => 0
         | .inr t => w (.inr t) * a e) := by
    cases ht : G.tail e <;> simp [u, ht]
  simp only [hh, Finset.sum_add_distrib, ← G.sum_mul_outFlux, ha, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]

/-- With zero terminal data an unweighted sum of edge gradients is zero
by balance, even when both endpoints of an edge are terminals. -/
theorem sum_zeroExtended_gradient (hb : G.Balanced) (u : I → ℝ) :
    (∑ e, G.gradient (zeroExtend u) e) = 0 := by
  have h : (∑ x, u x * G.inDegree x) = ∑ x, u x * G.outDegree x :=
    Finset.sum_congr rfl fun x _ => by rw [hb x]
  simp only [inDegree, outDegree, G.sum_mul_inFlux, G.sum_mul_outFlux, mul_one] at h
  simp only [gradient, Finset.sum_sub_distrib, h, sub_self]

/-- The first and second harmonic boundary payoffs compute the exact energy
without appealing to an interchange of stopped martingale limits. In particular,
the expression counts a direct source-to-sink arrow with its full squared drop. -/
theorem harmonic_terminal_energy (hb : G.Balanced) (hreach : G.ReachesGround)
    {u q : I ⊕ T → ℝ} (hu : G.Harmonic u) (hq : G.Harmonic q)
    (hboundary : ∀ t, q (.inr t) = (u (.inr t))^2) :
    (∑ e, (G.gradient u e)^2) =
      ∑ e, match G.tail e with
        | .inl _ => 0
        | .inr t => q (G.head e) - 2 * u (.inr t) * u (G.head e) + (u (.inr t))^2 := by
  let w (x : I) := (u (.inl x))^2 - q (.inl x)
  have hw : zeroExtend w = fun v => (u v)^2 - q v := by
    funext v
    cases v <;> simp [w, hboundary]
  have hb0 := sum_zeroExtended_gradient G hb w
  have hs := G.reachesSink_of_balanced hb hreach
  have hu0 : G.outFlux (G.gradient u) = 0 := by
    funext x
    exact outFlux_gradient_eq_zero_of_harmonic G hs hu x
  have hq0 : G.outFlux (G.gradient q) = 0 := by
    funext x
    exact outFlux_gradient_eq_zero_of_harmonic G hs hq x
  have he : (∑ e, (G.gradient u e)^2) =
      (∑ e, G.gradient (zeroExtend w) e) + (∑ e, (1 : ℝ) * G.gradient q e) -
        2 * (∑ e, u (G.tail e) * G.gradient u e) := by
    simp only [hw, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, gradient]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, hb0, zero_add, sum_tail_test_of_zero_flux G (fun _ => 1) _ hq0,
    sum_tail_test_of_zero_flux G u _ hu0]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases ht : G.tail e with
  | inl x => simp
  | inr t =>
    simp only [ht, one_mul, gradient, hboundary]
    ring

/-- Adding the terminal-zero Dirichlet correction to the physical coordinate
potential produces the outgoing harmonic profile. -/
theorem harmonic_of_corrected {v : I ⊕ T → ℝ} {u : I → ℝ}
    (hs : G.ReachesSink) (hu : G.dirichlet u = G.outFlux (G.gradient v)) :
    G.Harmonic (v + zeroExtend u) := by
  have hgrad : G.gradient (v + zeroExtend u) =
      G.gradient v + G.gradient (zeroExtend u) := G.gradientLinear.map_add _ _
  have hzero : G.outFlux (G.gradient (v + zeroExtend u)) = 0 := by
    rw [hgrad, ← G.outFluxLinear_apply, G.outFluxLinear.map_add, G.outFluxLinear_apply,
      G.outFluxLinear_apply, ← hu]
    change G.outFlux (-G.gradient (zeroExtend u)) + G.outFlux (G.gradient (zeroExtend u)) = 0
    rw [G.outFlux_neg, neg_add_cancel]
  intro x
  apply (div_eq_iff (G.positive_outDegree hs x).ne').2
  let f := v + zeroExtend u
  have hout : G.outFlux (fun e => f (G.tail e)) x = G.outDegree x * f (.inl x) := by
    rw [← G.outFlux_tail (fun y => f (.inl y))]
    classical
    unfold outFlux
    exact Finset.sum_congr rfl fun e _ => by
      by_cases ht : G.tail e = .inl x <;> simp [ht]
  have hsub := congrFun (G.outFluxLinear.map_sub (fun e => f (G.head e))
    (fun e => f (G.tail e))) x
  simp only [outFluxLinear_apply, Pi.sub_apply] at hsub
  change G.outFlux (G.gradient f) x = _ at hsub
  rw [hzero, Pi.zero_apply, hout, eq_comm, sub_eq_zero, mul_comm] at hsub
  exact hsub


end

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω) (i : Fin d) (p : ℝ)

local notation "O" => V.orientationFromSigns ω core s
local notation "N" => V.directed ω core O

/-- The affine potential before correction, with the true terminal locations. -/
noncomputable def physicalPotential (x : V.Interior ω core ⊕ V.Terminal) : ℝ :=
  p * V.coordinate ω core i x

theorem gradient_physicalPotential :
    (N).gradient (physicalPotential V ω core i p) = increment V ω core s i p := by
  funext e
  unfold physicalPotential increment Moments.CutVolume.displacement gradient
  ring

/-- Form the actual harmonic affine field and the unique square-payoff
extension, and compute the corrected energy by the terminal-tail expression. -/
theorem exists_harmonic_terminal_energy :
    ∃ (chi : V.Interior ω core → ℝ) (q : V.Interior ω core ⊕ V.Terminal → ℝ),
      (N).dirichlet chi = (N).outFlux (increment V ω core s i p) ∧
      let u := physicalPotential V ω core i p + zeroExtend chi
      (N).Harmonic u ∧ (N).Harmonic q ∧
        (∀ t, q (.inr t) = (u (.inr t))^2) ∧
        affineEnergy N (increment V ω core s i p) chi =
          ∑ e, match (N).tail e with
            | .inl _ => 0
            | .inr t => q ((N).head e) - 2 * u (.inr t) * u ((N).head e) + (u (.inr t))^2 := by
  have hb := V.orientationFromSigns_balanced ω core s
  have hg := V.reachesGround ω core O
  obtain ⟨chi, hchi⟩ := (existsUnique_correction V ω core s i p).exists
  let v := physicalPotential V ω core i p
  let u := v + zeroExtend chi
  let boundary (t : V.Terminal) := (u (.inr t))^2
  obtain ⟨z, hz⟩ := ((N).harmonic_existsUnique hb hg boundary).exists
  let q := potential z boundary
  have hu : (N).Harmonic u := by
    apply harmonic_of_corrected N ((N).reachesSink_of_balanced hb hg)
    rwa [gradient_physicalPotential V ω core s i p]
  refine ⟨chi, q, hchi, hu, hz, fun _ => rfl, ?_⟩
  have he := harmonic_terminal_energy N hb hg (u := u) (q := q) hu hz (fun _ => rfl)
  have hd : (N).gradient u = corrected N (increment V ω core s i p) chi := by
    change (N).gradient (v + zeroExtend chi) = _
    rw [show (N).gradient (v + zeroExtend chi) = (N).gradient v + (N).gradient (zeroExtend chi)
      from (N).gradientLinear.map_add _ _]
    have hm := gradient_physicalPotential V ω core s i p
    change (N).gradient v = _ at hm
    rw [hm]
    rfl
  rw [hd] at he
  unfold affineEnergy
  convert he using 1
  apply Finset.sum_congr rfl
  intro e _
  cases (N).tail e <;> rfl

end CutVolume

end LorentzMirror.Affine
