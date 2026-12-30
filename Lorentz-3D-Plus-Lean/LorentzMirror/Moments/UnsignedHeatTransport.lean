import LorentzMirror.Moments.PhysicalHeatCovariance
import Mathlib.LinearAlgebra.Matrix.Reindex

open NormedSpace MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

theorem pair_incidence (v : I → ℝ) (a : E → ℝ) :
    (∑ x, v x * G.incidence a x) =
      ∑ e, (zeroExtend v ((G).tail e) + zeroExtend v ((G).head e)) * a e := by
  simp only [incidence, mul_add, Finset.sum_add_distrib, G.sum_mul_outFlux, G.sum_mul_inFlux,
    add_mul]

theorem groundedMatrix_energyPair_single [DecidableEq I] (i j : I) :
    G.groundedMatrix i j = G.energyPair (Pi.single i 1) (Pi.single j 1) := by
  rw [← G.grounded_green]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, ite_mul] using
    congrFun (G.groundedMatrix_mulVec (Pi.single j 1)) i

end LorentzMirror.Moments.DirectedNetwork

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure

open Moments DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core) (O : V.Orientation η core)

local notation "G" => V.directed ω core R
local notation "G'" => V.directed η core O
local notation "J" => H.interiorEquiv

private theorem zeroExtend_transport (v : V.Interior ω core → ℝ)
    (x : V.Interior ω core ⊕ V.Terminal) :
    zeroExtend (v ∘ (J).symm) (x.map J id) = zeroExtend v x := by
  cases x <;> simp

private theorem coordinate_transport (i : Fin d) (x : V.Interior ω core ⊕ V.Terminal) :
    V.coordinate η core i (x.map J id) = V.coordinate ω core i x := by
  cases x <;> rfl

private theorem energyPair_transport (u v : V.Interior ω core → ℝ) :
    (G').energyPair (u ∘ (J).symm) (v ∘ (J).symm) = (G).energyPair u v := by
  rw [← energyPair_eq_of_orientation V η core ((H.symm).pullOrientation R) O]
  unfold energyPair
  symm
  apply Finset.sum_equiv (H.fixedReferenceEquiv R) (by simp)
  intro e _
  have ht : (V.directed η core ((H.symm).pullOrientation R)).tail (H.fixedReferenceEquiv R e) =
      ((G).tail e).map J id := by
    change V.activeTail η core (H.fixedReferenceEquiv R e).val = _
    rw [H.fixedReferenceEquiv_jump R]
    exact H.activeTail_jump e.val
  have hh : (V.directed η core ((H.symm).pullOrientation R)).head (H.fixedReferenceEquiv R e) =
      ((G).head e).map J id := by
    change V.activeTail η core (V.reverseJump η core (H.fixedReferenceEquiv R e).val) = _
    rw [H.fixedReferenceEquiv_jump R, ← H.jump_reverse]
    exact H.activeTail_jump _
  simp only [gradient, ht, hh, zeroExtend_transport H]

/-- Hidden pairings and changes of direction within one unsigned
physical fibre preserve the grounded matrix up to its exact vertex
reindexing. -/
theorem groundedMatrix_transport :
    Matrix.reindex J J (G).groundedMatrix = (G').groundedMatrix := by
  ext i j
  change (G).groundedMatrix ((J).symm i) ((J).symm j) = (G').groundedMatrix i j
  rw [groundedMatrix_energyPair_single, groundedMatrix_energyPair_single]
  have hs (x : V.Interior η core) :
      (Pi.single ((J).symm x) (1 : ℝ)) ∘ (J).symm = Pi.single x 1 := by
    funext y
    simp [Pi.single_apply, Equiv.apply_eq_iff_eq]
  rw [← H.energyPair_transport R O, hs, hs]

/-- Transport the actual heat kernel, with no distributional
independence required of the orientations. -/
theorem groundedHeat_transport (t : ℝ) :
    Matrix.reindex J J ((G).groundedHeat t) = (G').groundedHeat t := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ J
  change e (exp ((-t) • (G).groundedMatrix)) = exp ((-t) • (G').groundedMatrix)
  have he : Continuous (e : Matrix (V.Interior ω core) (V.Interior ω core) ℝ →
        Matrix (V.Interior η core) (V.Interior η core) ℝ) :=
    e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  calc
    _ = exp (e ((-t) • (G).groundedMatrix)) :=
      map_exp e.toAlgHom he ((-t) • (G).groundedMatrix)
    _ = _ := by
      rw [map_smul]
      change exp ((-t) • Matrix.reindex J J (G).groundedMatrix) = _
      rw [H.groundedMatrix_transport R O]

theorem reindex_mulVec (M : Matrix (V.Interior ω core) _ ℝ) (u : V.Interior ω core → ℝ) :
    Matrix.reindex J J M *ᵥ (u ∘ (J).symm) = (M *ᵥ u) ∘ (J).symm := by
  funext x
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_equiv (J).symm (by simp)
  intro j _
  rfl

/-- The transported heat-current energy equals the physical energy on
each individual orientation and matching of that fibre. -/
theorem groundedHeat_energy_transport (t : ℝ) (u : V.Interior ω core → ℝ) :
    (G').energy ((G').groundedHeat t *ᵥ (u ∘ (J).symm)) =
      (G).energy ((G).groundedHeat t *ᵥ u) := by
  rw [← H.groundedHeat_transport R O, H.reindex_mulVec]
  exact H.energyPair_transport R O _ _

/-- Signed reference displacements give exactly the incidence forcing
of the reoriented physical graph. This also reindexes terminal and
loop incidences with their multiplicities. -/
theorem incidence_displacement_transport (i : Fin d) :
    (G').incidence (V.displacement η core O i) =
      (G).incidence (fun e => V.displacement ω core R i e *
        Moments.CutVolume.realSign (O.forward (H.jump e.val))) ∘ (J).symm := by
  let ref := (H.symm).pullOrientation R
  let E := (H.fixedReferenceEquiv R).trans (arrowEquiv V η core ref O)
  let F := fun e : V.Arrow ω core R => V.displacement ω core R i e *
    Moments.CutVolume.realSign (O.forward (H.jump e.val))
  have hpair (v : V.Interior ω core → ℝ) :
      (∑ y, (v ∘ (J).symm) y * (G').incidence (V.displacement η core O i) y) =
        ∑ x, v x * (G).incidence F x := by
    rw [(G').pair_incidence, (G).pair_incidence]
    symm
    apply Finset.sum_equiv E (by simp)
    intro e _
    let x := (G).tail e
    let y := (G).head e
    have hx : V.activeTail η core (H.jump e.val) = x.map J id := H.activeTail_jump _
    have hy : V.activeTail η core (V.reverseJump η core (H.jump e.val)) = y.map J id := by
      rw [← H.jump_reverse]
      exact H.activeTail_jump _
    by_cases hf : O.forward (H.jump e.val) = true
    · have ha : (E e).val = H.jump e.val := by
        change (changeArrow V η core ref O (H.fixedReferenceEquiv R e)).val = _
        rw [changeArrow]
        split
        · exact H.fixedReferenceEquiv_jump R e
        · rename_i hn
          exact False.elim (hn (by rwa [H.fixedReferenceEquiv_jump R]))
      have ht : (G').tail (E e) = x.map J id := by
        change V.activeTail η core (E e).val = _
        rwa [ha]
      have hh : (G').head (E e) = y.map J id := by
        change V.activeTail η core (V.reverseJump η core (E e).val) = _
        rwa [ha]
      simp only [F, Moments.CutVolume.displacement, gradient, hf, Moments.CutVolume.realSign, if_true, mul_one,
        ht, hh, zeroExtend_transport H, coordinate_transport H]
      rfl
    · have ha : (E e).val = V.reverseJump η core (H.jump e.val) := by
        change (changeArrow V η core ref O (H.fixedReferenceEquiv R e)).val = _
        rw [changeArrow]
        split
        · rename_i hp
          exact False.elim (hf (by rwa [H.fixedReferenceEquiv_jump R] at hp))
        · exact congrArg (V.reverseJump η core) (H.fixedReferenceEquiv_jump R e)
      have ht : (G').tail (E e) = y.map J id := by
        change V.activeTail η core (E e).val = _
        rwa [ha]
      have hh : (G').head (E e) = x.map J id := by
        change V.activeTail η core (V.reverseJump η core (E e).val) = _
        rwa [ha, V.reverseJump_reverseJump]
      simp only [F, Moments.CutVolume.displacement, gradient, hf, Moments.CutVolume.realSign, if_false,
        ht, hh, zeroExtend_transport H, coordinate_transport H, x, y]
      norm_num
      ring <;> simp
  funext y
  have h := hpair (Pi.single ((J).symm y) 1)
  have hs : Pi.single ((J).symm y) (1 : ℝ) ∘ (J).symm = Pi.single y 1 := by
    funext x
    simp [Pi.single_apply,Equiv.apply_eq_iff_eq]
  rw [hs] at h
  simpa [Pi.single_apply,ite_mul,Function.comp_apply,F] using h

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments

open Retention _root_.LorentzMirror.Affine _root_.LorentzMirror.Affine.Raw DirectedNetwork CutVolume

/-- The heat-current energy on the actual field and the actual
orientation of a fair physical profile. -/
noncomputable def physicalFairHeatEnergy {d : ℕ} (V : CutVolume d) (core : Finset (Site d))
    (i : Fin d) (t : ℝ) (z : VolumeFairProfile V) : ℝ :=
  let ω := profileEnvironment V.sites z.1
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω z.2)
  let G := V.directed ω core O
  G.energy (G.groundedHeat t *ᵥ G.incidence (V.displacement ω core O i))

/-- The fibre estimate holds for the actual completed orientations,
rather than just for a quadratic form on the fixed reference labels. -/
theorem physical_unsignedFibre_actualHeatCurrent
    (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} (a : VolumeFairProfile V)
    {mark : Site (n+3) → Bool}
    (X : CutVolume.PhysicalCellMeans V (profileEnvironment V.sites a.1) mark B
      (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts (profileEnvironment V.sites a.1) (X.inside i) v.1).card)
    (O : V.Orientation (profileEnvironment V.sites a.1) X.core)
    {slope : ℝ} (hslope : 0 < slope) (expand : X.Expands slope)
    (p : ℝ) (hcore : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0)
    (coordinate : Fin (n+3)) {t : ℝ} (ht : 0 < t) :
    let ω := profileEnvironment V.sites a.1
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V X.core a : Set (VolumeFairProfile V))
    let G := V.directed ω X.core O
    let jump := V.displacement ω X.core O coordinate
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A : ℝ := 8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2
    let Q : ℝ := 8 * (X.maxMarks : ℝ) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1 : ℝ)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let M := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 16 * C * (10 * Q + 20) ≤ K →
    (∫ z, physicalFairHeatEnergy V X.core coordinate t z ∂μ) ≤
      t⁻¹ * ∑ i, G.incidenceVariance M jump i * G.groundedHeat t i i := by
  intro ω μ G jump η A Q C M hη hbudget
  let load z := G.incidence (fun e => jump e * unsignedReferenceSign V X.core a O z e)
  have hf := physical_unsignedFibre_heatCurrent b n h hb base root ghost axis hroot hface a X
    volume K hK shared outer O hslope expand p hcore hpos coordinate ht hη hbudget
  refine (le_of_eq (integral_congr_ae ?_)).trans hf
  have hmeas : MeasurableSet (unsignedFibre V X.core a : Set (VolumeFairProfile V)) :=
    (unsignedFibre V X.core a).finite_toSet.measurableSet
  filter_upwards [ae_cond_mem hmeas (μ := fairProfileLaw V.sites V.cuts p)] with z hz
  have hreport := (Finset.mem_filter.mp hz).2.2
  let H := unsignedReport_common V X.core a z hreport.symm
  let ω' := profileEnvironment V.sites z.1
  let O' := V.orientationFromSigns ω' X.core (V.pathSignsOfHalfSigns ω' z.2)
  change (V.directed ω' X.core O').energy ((V.directed ω' X.core O').groundedHeat t *ᵥ
    (V.directed ω' X.core O').incidence (V.displacement ω' X.core O' coordinate)) =
    G.energy (G.groundedHeat t *ᵥ load z)
  have hload := H.incidence_displacement_transport O O' coordinate
  change _ = _ ∘ H.interiorEquiv.symm at hload
  rw [hload, H.groundedHeat_energy_transport O O']
  simp only [load, jump, unsignedReferenceSign, dite_eq_left H, O']
  rfl

end LorentzMirror.Moments
