import LorentzMirror.Homogenization.PhysicalCurrentIncidence
import LorentzMirror.Homogenization.PhysicalCurrentL2
import LorentzMirror.Moments.HeatIntegralMoment

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

noncomputable section

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

private theorem groundedGradient_sub {I T E : Type*}
    (network : DirectedNetwork I T E) (u v : I → ℝ) (e : E) :
    network.gradient (DirectedNetwork.zeroExtend u) e -
      network.gradient (DirectedNetwork.zeroExtend v) e =
    network.gradient (DirectedNetwork.zeroExtend (u - v)) e :=
  congrFun ((network.gradientLinear.comp
    (DirectedNetwork.extendLinear (I := I) (T := T))).map_sub u v).symm e

theorem integratedGroundedHeat_classical_eq {I T E : Type*} [Fintype I] [Fintype E]
    [dec : DecidableEq I] (network : DirectedNetwork I T E) (t : ℝ) :
    @integratedGroundedHeat I T E _ _ (fun a b => Classical.propDecidable (a = b)) network t =
      integratedGroundedHeat network t :=
  congrArg (fun q => @integratedGroundedHeat I T E _ _ q network t) (Subsingleton.elim _ dec)

/-- The finite heat window approximates the actual finite named
coordinate current with one polynomial order for every physical graph. -/
theorem finiteNamedCoordinateWindow_current_sq {T₀ ε : ℝ}
    (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
      (s : V.PathSigns ω) (i : Fin d),
      let orientation := V.orientationFromSigns ω K s
      let network := V.directed ω K orientation
      let f := coordinateCurrentForce network (V.coordinate ω K i)
      (∑ e, (coordinateWindowCurrent network T₀ (V.coordinate ω K i) e -
        (finiteNamedPolynomialCurrent V ω s K i N (integratedHeatCoeff T₀)
          (physicalArrowName V ω K orientation e)).getD 0) ^ 2) ≤
        4 * d * ε ^ 2 * ∑ x, (f x) ^ 2 := by
  obtain ⟨N, hN⟩ := physical_integratedHeat_current_sq d hT hε
  refine ⟨N, ?_⟩
  intro V ω K s i
  let orientation := V.orientationFromSigns ω K s
  let network := V.directed ω K orientation
  let f := coordinateCurrentForce network (V.coordinate ω K i)
  let heat := integratedGroundedHeat network T₀
  let P := ∑ k ∈ Finset.range N, integratedHeatCoeff T₀ k • network.groundedMatrix ^ k
  have he (e : V.Arrow ω K orientation) :
      coordinateWindowCurrent network T₀ (V.coordinate ω K i) e -
        (finiteNamedPolynomialCurrent V ω s K i N (integratedHeatCoeff T₀)
          (physicalArrowName V ω K orientation e)).getD 0 =
      network.gradient (DirectedNetwork.zeroExtend ((heat - P) *ᵥ f)) e := by
    have hpoly : finiteNamedPolynomialCurrent V ω s K i N (integratedHeatCoeff T₀)
        (physicalArrowName V ω K orientation e) =
        some (network.gradient (DirectedNetwork.zeroExtend (P *ᵥ f)) e) :=
      finiteNamedPolynomialCurrent_eq_matrix V ω K s i N (integratedHeatCoeff T₀) e
    have hm : (heat - P) *ᵥ f = (heat *ᵥ f) - (P *ᵥ f) := Matrix.sub_mulVec _ _ _
    rw [hpoly, Option.getD_some, hm]
    unfold coordinateWindowCurrent
    rw [integratedGroundedHeat_classical_eq]
    exact groundedGradient_sub network (heat *ᵥ f) (P *ᵥ f) e
  change (∑ e, (coordinateWindowCurrent network T₀ (V.coordinate ω K i) e -
        (finiteNamedPolynomialCurrent V ω s K i N (integratedHeatCoeff T₀)
          (physicalArrowName V ω K orientation e)).getD 0) ^ 2) ≤
        4 * d * ε ^ 2 * ∑ x, (f x) ^ 2
  simp only [he]
  exact hN V ω K s f

/-- The exact finite physical resolvent current from the signed
coordinate incidences, with zero potential at the labelled terminals. -/
noncomputable def finitePhysicalCoordinateCurrent (i : Fin d) (e : V.Arrow ω K O) : ℝ :=
  (G).gradient (DirectedNetwork.zeroExtend ((G).heatTailPotential
    (coordinateCurrentForce G (V.coordinate ω K i)) 0)) e

/-- The finite grounded inverse splits exactly into its bounded heat
window and the remaining tail. -/
theorem heatTailPotential_sub_window {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (network : DirectedNetwork I T E) (hg : network.ReachesGround) (f : I → ℝ) (t : ℝ) :
    network.heatTailPotential f 0 - (integratedGroundedHeat network t *ᵥ f) =
      network.heatTailPotential f t := by
  let u := integratedGroundedHeat network t *ᵥ f
  have hu : network.grounded u = f - network.groundedHeat t *ᵥ f := by
    rw [← network.groundedMatrix_mulVec]
    unfold u
    rw [Matrix.mulVec_mulVec, groundedMatrix_mul_integratedHeat, Matrix.sub_mulVec, Matrix.one_mulVec]
  apply network.grounded_injective hg
  change network.grounded (network.heatTailPotential f 0 - u) = network.grounded (network.heatTailPotential f t)
  rw [← network.groundedLinear_apply, ← network.groundedLinear_apply, map_sub]
  simp only [network.groundedLinear_apply, network.grounded_heatTailPotential_zero hg, hu,
    network.grounded_heatTailPotential hg]
  exact sub_sub_cancel _ _

/-- The error after a bounded heat window is exactly the gradient of
the remaining heat integral on the physical graph. -/
theorem finitePhysicalCoordinateCurrent_sub_window (T₀ : ℝ) (i : Fin d) (e : V.Arrow ω K O) :
    finitePhysicalCoordinateCurrent V ω K s i e -
      coordinateWindowCurrent G T₀ (V.coordinate ω K i) e =
    (G).gradient (DirectedNetwork.zeroExtend ((G).heatTailPotential
      (coordinateCurrentForce G (V.coordinate ω K i)) T₀)) e := by
  unfold finitePhysicalCoordinateCurrent coordinateWindowCurrent
  rw [integratedGroundedHeat_classical_eq]
  rw [groundedGradient_sub, heatTailPotential_sub_window G (V.reachesGround ω K O)]

/-- The exact potential of the finite physical resolvent, read at
named sites. Site names without an interior vertex contribute zero. -/
noncomputable def finitePhysicalCoordinatePotential (i : Fin d) (y : Site d) : ℝ :=
  if h : ∃ x : V.Interior ω K, x.val.val = y then
    (G).heatTailPotential (coordinateCurrentForce G (V.coordinate ω K i)) 0 (Classical.choose h)
  else 0

theorem finitePhysicalCoordinatePotential_on_interior (i : Fin d) (x : V.Interior ω K) :
    finitePhysicalCoordinatePotential V ω K s i x.val.val =
      (G).heatTailPotential (coordinateCurrentForce G (V.coordinate ω K i)) 0 x := by
  have h : ∃ y : V.Interior ω K, y.val.val = x.val.val := ⟨x,rfl⟩
  rw [finitePhysicalCoordinatePotential,dite_eq_left h]
  exact congrArg _ (Subtype.ext (Subtype.ext (Classical.choose_spec h)))

/-- The exact finite resolvent divergence is the named outward
incidence sum with negative sign, including both half-ports of loops. -/
theorem finitePhysicalCoordinatePotential_named_divergence (i : Fin d) (x : V.Interior ω K) :
    -(∑ p ∈ finiteCurrentPorts V ω s K x.val.val,
      finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) (x.val.val,p)) =
    finiteNamedCoordinateForce V ω s K i x.val.val := by
  rw [finiteNamedIncidenceCurrent_divergence]
  rw [show (fun x : V.Interior ω K => finitePhysicalCoordinatePotential V ω K s i x.val.val) =
    (G).heatTailPotential (coordinateCurrentForce G (V.coordinate ω K i)) 0 from
    funext (finitePhysicalCoordinatePotential_on_interior V ω K s i)]
  rw [(G).grounded_heatTailPotential_zero (V.reachesGround ω K O),
    finiteNamedCoordinateForce_eq_coordinateCurrentForce]

/-- The cutoff error measured across the actual named stars is
bounded by the same finite resolvent-versus-polynomial arrow error.
Absent incidences do not enter the site sum. -/
theorem finitePhysicalCoordinatePotential_named_polynomial_error_le
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    (∑ x ∈ V.sites, ∑ p ∈ finiteCurrentPorts V ω s K x,
      (finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) (x,p) -
        (finiteNamedPolynomialCurrent V ω s K i N coeff (.inl (x,p))).getD 0)^2) ≤
    2 * ∑ e, (finitePhysicalCoordinateCurrent V ω K s i e -
      (finiteNamedPolynomialCurrent V ω s K i N coeff (physicalArrowName V ω K O e)).getD 0)^2 := by
  let u := finitePhysicalCoordinatePotential V ω K s i
  let v := finiteNamedPolynomialPotential V ω s K i N coeff
  have hend (x : Site d) (p : Port d) :
      (finiteNamedPolynomialCurrent V ω s K i N coeff (.inl (x,p))).getD 0 =
        finiteNamedIncidenceCurrent V ω K v (x,p) := rfl
  simp_rw [hend, ← finiteNamedIncidenceCurrent_sub]
  refine (finiteNamedIncidenceCurrent_sq_site_mass_le V ω K s (u - v)).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun q : ℝ => q ^ 2)
  rw [finiteNamedPolynomialCurrent_eq_matrix,Option.getD_some]
  change (G).gradient (DirectedNetwork.zeroExtend
    ((fun x : V.Interior ω K => u x.val.val) - (fun x : V.Interior ω K => v x.val.val))) e = _
  rw [← groundedGradient_sub]
  have hu : (fun x : V.Interior ω K => u x.val.val) =
      (G).heatTailPotential (coordinateCurrentForce G (V.coordinate ω K i)) 0 :=
    funext (finitePhysicalCoordinatePotential_on_interior V ω K s i)
  have hv : (fun x : V.Interior ω K => v x.val.val) =
      ((∑ k ∈ Finset.range N, coeff k • (G).groundedMatrix ^ k) *ᵥ
        coordinateCurrentForce G (V.coordinate ω K i)) :=
    funext (finiteNamedPolynomialPotential_eq_matrix V ω K s i N coeff)
  rw [hu,hv]
  rfl

/-- The finite divergence equation on named sites also covers
absent core vertices, whose incidence sums and forcing are zero. -/
theorem finitePhysicalCoordinatePotential_named_divergence_site (i : Fin d) (x : Site d) :
    -(∑ p ∈ finiteCurrentPorts V ω s K x,
      finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) (x,p)) =
    finiteNamedCoordinateForce V ω s K i x := by
  by_cases hx : ∃ y : V.Interior ω K, y.val.val = x
  · obtain ⟨y,rfl⟩ := hx
    exact finitePhysicalCoordinatePotential_named_divergence V ω K s i y
  · have hp : finiteCurrentPorts V ω s K x = ∅ := by
      by_contra hn
      exact hx (finiteCurrentPorts_nonempty_interior V ω K s x
        (Finset.nonempty_iff_ne_empty.mpr hn))
    simp [finiteNamedCoordinateForce,hp]

theorem finitePhysicalCoordinateCurrent_divergence (i : Fin d) (x : V.Interior ω K) :
    (G).inFlux (finitePhysicalCoordinateCurrent V ω K s i) x -
      (G).outFlux (finitePhysicalCoordinateCurrent V ω K s i) x =
      finiteNamedCoordinateForce V ω s K i x.val.val := by
  unfold finitePhysicalCoordinateCurrent
  rw [grounded_gradient_divergence, (G).groundedMatrix_mulVec,
    (G).grounded_heatTailPotential_zero (V.reachesGround ω K O),
    finiteNamedCoordinateForce_eq_coordinateCurrentForce]

theorem finitePhysicalCoordinateCurrent_weak (i : Fin d) (test : V.Interior ω K → ℝ) :
    (∑ e, finitePhysicalCoordinateCurrent V ω K s i e *
      (G).gradient (DirectedNetwork.zeroExtend test) e) =
      ∑ x, finiteNamedCoordinateForce V ω s K i x.val.val * test x := by
  simp_rw [← finitePhysicalCoordinateCurrent_divergence V ω K s i]
  simp_rw [mul_comm (_ - _) (test _), mul_sub, Finset.sum_sub_distrib,
    (G).sum_mul_inFlux, (G).sum_mul_outFlux]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold DirectedNetwork.gradient
  ring

end

end LorentzMirror.Homogenization
