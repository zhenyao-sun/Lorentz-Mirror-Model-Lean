import LorentzMirror.Homogenization.RootedFairShift
import LorentzMirror.Moments.UnsignedHeatTransport
import LorentzMirror.Homogenization.FiniteIncidenceError

open LorentzMirror.Moments Function NormedSpace
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace LorentzMirror.Homogenization

noncomputable section

variable {d : ℕ} (V : CutVolume d) (x : Site d) (ω : Environment d) (K : Finset (Site d))

local notation "U" => rebaseVolume V x
local notation "η" => translate x ω
local notation "Ku" => rebaseBox K x
local notation "J" => rebaseJumpEquiv V x ω K

private def rebaseSiteEquiv : (U).sites ≃ V.sites where
  toFun q := ⟨x + q.val,(mem_rebaseBox _ _ _).mp q.property⟩
  invFun q := ⟨-x + q.val,(mem_rebaseBox _ _ _).mpr (by simp [← add_assoc])⟩
  left_inv q := Subtype.ext (by simp [← add_assoc])
  right_inv q := Subtype.ext (by simp [← add_assoc])

private theorem rebaseTail (e : (U).Jump η Ku) :
    V.tail ω K (J e) =
      ((U).tail η Ku e).map (rebaseSiteEquiv V x) (rebaseTerminalEquiv V x) := by
  change V.endpoint (rebaseDartEquiv V x e.val.val) =
    ((U).endpoint e.val.val).map (rebaseSiteEquiv V x) (rebaseTerminalEquiv V x)
  cases e.val.val <;> rfl

/-- The active interior sites of both charts correspond by translation. -/
def rebaseInteriorEquiv : (U).Interior η Ku ≃ V.Interior ω K :=
  Equiv.subtypeEquiv (rebaseSiteEquiv V x) (fun q => by
    constructor
    · rintro ⟨e,he⟩
      exact ⟨J e,(rebaseTail V x ω K e).trans (congrArg
        (fun t => t.map (rebaseSiteEquiv V x) (rebaseTerminalEquiv V x)) he)⟩
    · rintro ⟨f,hf⟩
      obtain ⟨e,rfl⟩ := (J).surjective f
      refine ⟨e,?_⟩
      rw [rebaseTail V x ω K e] at hf
      cases h : (U).tail η Ku e with
      | inl y =>
        rw [h] at hf
        exact congrArg Sum.inl ((rebaseSiteEquiv V x).injective (Sum.inl.inj hf))
      | inr t =>
        rw [h] at hf
        contradiction)

private theorem rebaseActiveTail (e : (U).Jump η Ku) :
    V.activeTail ω K (J e) =
      ((U).activeTail η Ku e).map (rebaseInteriorEquiv V x ω K) (rebaseTerminalEquiv V x) := by
  have h := rebaseTail V x ω K e
  unfold CutVolume.activeTail
  split
  · rename_i q hq
    split
    · rename_i y hy
      rw [hq,hy] at h
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · rename_i t ht
      rw [hq,ht] at h
      contradiction
  · rename_i t ht
    split
    · rename_i y hy
      rw [ht,hy] at h
      contradiction
    · rename_i t' ht'
      rw [ht,ht'] at h
      exact congrArg Sum.inr (Sum.inr.inj h)

local notation "Os[" z "]" => CutVolume.orientationFromSigns U η Ku z
local notation "Ov[" z "]" => V.orientationFromSigns ω K (pathSignsTransport
  (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) z)
local notation "Gs[" z "]" => CutVolume.directed U η Ku Os[z]
local notation "Gv[" z "]" => V.directed ω K Ov[z]
local notation "A[" z "]" => rebaseArrowEquiv V x ω K z
local notation "I" => rebaseInteriorEquiv V x ω K
local notation "T" => rebaseTerminalEquiv V x

private theorem rebaseDirected_tail (s : (U).PathSigns η) (e : (U).Arrow η Ku Os[s]) :
    (Gv[s]).tail (A[s] e) = ((Gs[s]).tail e).map I T :=
  rebaseActiveTail V x ω K e.val

private theorem rebaseDirected_head (s : (U).PathSigns η) (e : (U).Arrow η Ku Os[s]) :
    (Gv[s]).head (A[s] e) = ((Gs[s]).head e).map I T := by
  change V.activeTail ω K (V.reverseJump ω K (J e.val)) =
    ((U).activeTail η Ku ((U).reverseJump η Ku e.val)).map I T
  exact (congrArg (V.activeTail ω K) ((rebaseJumpEquiv_reverse V x ω K) e.val).symm).trans
    (rebaseActiveTail V x ω K _)

private theorem rebaseZeroExtend (f : (U).Interior η Ku → ℝ)
    (a : (U).Interior η Ku ⊕ (U).Terminal) :
    DirectedNetwork.zeroExtend (f ∘ (I).symm) (a.map I T) =
      DirectedNetwork.zeroExtend f a := by
  cases a <;> simp

private theorem rebaseEnergyPair (s : (U).PathSigns η) (f g : (U).Interior η Ku → ℝ) :
    (Gv[s]).energyPair (f ∘ (I).symm) (g ∘ (I).symm) = (Gs[s]).energyPair f g := by
  symm
  unfold DirectedNetwork.energyPair
  apply Finset.sum_equiv A[s] (by simp)
  intro e _
  simp only [DirectedNetwork.gradient, rebaseDirected_tail, rebaseDirected_head, rebaseZeroExtend]

/-- The actual grounded matrix is the reindexing by translated active
interior sites for the transported physical path signs. -/
theorem rebaseGroundedMatrix (s : (U).PathSigns η) :
    Matrix.reindex I I (Gs[s]).groundedMatrix = (Gv[s]).groundedMatrix := by
  ext i j
  change (Gs[s]).groundedMatrix ((I).symm i) ((I).symm j) = (Gv[s]).groundedMatrix i j
  rw [DirectedNetwork.groundedMatrix_energyPair_single,DirectedNetwork.groundedMatrix_energyPair_single]
  have hs (v : V.Interior ω K) :
      (Pi.single ((I).symm v) (1 : ℝ)) ∘ (I).symm = Pi.single v 1 := by
    funext y
    simp [Pi.single_apply]
  rw [← rebaseEnergyPair V x ω K s,hs,hs]

/-- The actual finite heat operator commutes with the physical recentering. -/
theorem rebaseGroundedHeat (s : (U).PathSigns η) (t : ℝ) :
    Matrix.reindex I I ((Gs[s]).groundedHeat t) = (Gv[s]).groundedHeat t := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ I
  change e (exp ((-t) • (Gs[s]).groundedMatrix)) = exp ((-t) • (Gv[s]).groundedMatrix)
  have he : Continuous (e : Matrix ((U).Interior η Ku) ((U).Interior η Ku) ℝ →
        Matrix (V.Interior ω K) (V.Interior ω K) ℝ) :=
    e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  calc
    _ = exp (e ((-t) • (Gs[s]).groundedMatrix)) :=
      map_exp e.toAlgHom he ((-t) • (Gs[s]).groundedMatrix)
    _ = _ := by
      rw [map_smul]
      change exp ((-t) • Matrix.reindex I I (Gs[s]).groundedMatrix) = _
      rw [rebaseGroundedMatrix V x ω K s]


private theorem rebaseCoordinate (i : Fin d) (a : (U).Interior η Ku ⊕ (U).Terminal) :
    V.coordinate ω K i (a.map I T) =
      (x i : ℝ) + (U).coordinate η Ku i a := by
  cases a with
  | inl y =>
    change ((x i + y.val.val i : ℤ) : ℝ) = (x i : ℝ) + (y.val.val i : ℝ)
    exact Int.cast_add _ _
  | inr t =>
    let y := t.val.1.val
    let u := t.val.2.displacement
    change ((((x i + y i) + (x i + y i) + u i : ℤ) : ℝ) / 2) =
      (x i : ℝ) + (((y i + y i + u i : ℤ) : ℝ) / 2)
    push_cast
    ring

/-- Physical coordinate increments have the same value in the
original and translated chart, including terminal-midpoint jumps. -/
theorem rebaseDisplacement (s : (U).PathSigns η) (i : Fin d) (e : (U).Arrow η Ku Os[s]) :
    V.displacement ω K Ov[s] i (A[s] e) = (U).displacement η Ku Os[s] i e := by
  unfold CutVolume.displacement DirectedNetwork.gradient
  rw [rebaseDirected_head, rebaseDirected_tail, rebaseCoordinate, rebaseCoordinate]
  exact add_sub_add_left_eq_sub _ _ _

private theorem rebaseIncidenceSum (s : (U).PathSigns η) (f : (U).Arrow η Ku Os[s] → ℝ)
    (tailU : (U).Arrow η Ku Os[s] → (U).Interior η Ku ⊕ (U).Terminal)
    (tailV : V.Arrow ω K Ov[s] → V.Interior ω K ⊕ V.Terminal)
    (h : ∀ e, tailV (A[s] e) = (tailU e).map I T) (q : (U).Interior η Ku) :
    (∑ e, if tailV e = .inl (I q) then f ((A[s]).symm e) else 0) =
      ∑ e, if tailU e = .inl q then f e else 0 := by
  symm
  apply Finset.sum_equiv A[s] (by simp)
  intro e _
  have hm : tailU e = .inl q ↔ tailV (A[s] e) = .inl (I q) := by
    rw [h]
    cases tailU e <;> simp
  by_cases he : tailU e = .inl q
  · rw [ite_eq_left he, ite_eq_left (hm.mp he), Equiv.symm_apply_apply]
  · rw [ite_eq_right he, ite_eq_right (fun he' => he (hm.mpr he'))]

/-- The signed coordinate forcing transports along the same actual
vertex and oriented-arrow equivalences as the heat kernel. -/
theorem rebaseCoordinateIncidence (s : (U).PathSigns η) (i : Fin d) :
    (Gv[s]).incidence (V.displacement ω K Ov[s] i) =
      (Gs[s]).incidence ((U).displacement η Ku Os[s] i) ∘ (I).symm := by
  funext y
  obtain ⟨q,rfl⟩ := (I).surjective y
  have hd (e : V.Arrow ω K Ov[s]) :
      V.displacement ω K Ov[s] i e = (U).displacement η Ku Os[s] i ((A[s]).symm e) := by
    simpa using rebaseDisplacement V x ω K s i ((A[s]).symm e)
  simp only [Function.comp_apply,Equiv.symm_apply_apply,DirectedNetwork.incidence,
    DirectedNetwork.outFlux,DirectedNetwork.inFlux, hd]
  rw [rebaseIncidenceSum V x ω K s _ (Gs[s]).tail (Gv[s]).tail
    (rebaseDirected_tail V x ω K s),
    rebaseIncidenceSum V x ω K s _ (Gs[s]).head (Gv[s]).head
    (rebaseDirected_head V x ω K s)]

private theorem rebaseMatrix_mulVec (M : Matrix ((U).Interior η Ku) ((U).Interior η Ku) ℝ)
    (f : (U).Interior η Ku → ℝ) :
    Matrix.reindex I I M *ᵥ (f ∘ (I).symm) = (M *ᵥ f) ∘ (I).symm := by
  funext y
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_equiv (I).symm (by simp)
  intro j _
  rfl

/-- Every labeled physical heat-current value, and hence its squared
contribution to the spatial heat budget, survives recentering. -/
theorem rebaseCoordinateHeatCurrent (s : (U).PathSigns η) (t : ℝ) (i : Fin d) (e : (U).Arrow η Ku Os[s]) :
    (Gv[s]).gradient (DirectedNetwork.zeroExtend ((Gv[s]).groundedHeat t *ᵥ
      (Gv[s]).incidence (V.displacement ω K Ov[s] i))) (A[s] e) =
    (Gs[s]).gradient (DirectedNetwork.zeroExtend ((Gs[s]).groundedHeat t *ᵥ
      (Gs[s]).incidence ((U).displacement η Ku Os[s] i))) e := by
  rw [rebaseCoordinateIncidence, ← rebaseGroundedHeat, rebaseMatrix_mulVec]
  unfold DirectedNetwork.gradient
  rw [rebaseDirected_head, rebaseDirected_tail, rebaseZeroExtend, rebaseZeroExtend]


/-- Squared heat currents on the labeled physical edges have the
same total in the recentered and original graphs. -/
theorem rebaseCoordinateHeatCurrent_sq_sum (s : (U).PathSigns η) (t : ℝ) (i : Fin d) :
    (∑ e, ((Gv[s]).gradient (DirectedNetwork.zeroExtend ((Gv[s]).groundedHeat t *ᵥ
      (Gv[s]).incidence (V.displacement ω K Ov[s] i))) e)^2) =
    ∑ e, ((Gs[s]).gradient (DirectedNetwork.zeroExtend ((Gs[s]).groundedHeat t *ᵥ
      (Gs[s]).incidence ((U).displacement η Ku Os[s] i))) e)^2 := by
  symm
  apply Finset.sum_equiv A[s] (by simp)
  intro e _
  rw [rebaseCoordinateHeatCurrent]

local notation "S[" s "]" => pathSignsTransport
  (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s

/-- The two actual half-port domains are translated copies of one
another, including at discarded or absent sites. -/
theorem rebaseFiniteCurrentPorts (s : (U).PathSigns η) (a : State d) :
    a.2 ∈ finiteCurrentPorts U η s Ku a.1 ↔
      a.2 ∈ finiteCurrentPorts V ω S[s] K (x+a.1) := by
  change a.2 ∈ finiteCurrentPorts U η s Ku a.1 ↔
    (shiftState x a).2 ∈ finiteCurrentPorts V ω S[s] K (shiftState x a).1
  rw [finiteCurrentPorts_iff_jumpName U η Ku s a,
    finiteCurrentPorts_iff_jumpName V ω K S[s] (shiftState x a)]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨J e,?_⟩
    change finiteDartName V (rebaseDartEquiv V x e.val.val) = _
    rw [rebaseDartEquiv_name,he]
    rfl
  · rintro ⟨e,he⟩
    obtain ⟨a',rfl⟩ := (J).surjective e
    refine ⟨a',?_⟩
    change finiteDartName V (rebaseDartEquiv V x a'.val.val) = _ at he
    rw [rebaseDartEquiv_name] at he
    cases ha : finiteDartName U a'.val.val with
    | inl p =>
      rw [ha] at he
      have hp : shiftState x p = shiftState x a := Sum.inl.inj he
      have hsite : x + p.1 = x + a.1 := congrArg Prod.fst hp
      have hport := congrArg (Prod.snd : State d → Port d) hp
      exact congrArg Sum.inl (Prod.ext (add_left_cancel hsite) hport)
    | inr t => simp [ha,shiftPhysicalDart] at he

private theorem shiftedNamedIncidence (a : State d) (e : (U).Jump η Ku)
    (he : finiteDartName U e.val.val = .inl a)
    (u : Site d → ℝ) (v : Site d → ℝ)
    (hv : ∀ q : (U).Interior η Ku, v ((I q).val.val) = u q.val.val) :
    finiteNamedIncidenceCurrent V ω K v (shiftState x a) =
      finiteNamedIncidenceCurrent U η Ku u a := by
  have he' : finiteDartName V (J e).val.val = .inl (shiftState x a) := by
    change finiteDartName V (rebaseDartEquiv V x e.val.val) = _
    rw [rebaseDartEquiv_name,he]
    rfl
  rw [finiteNamedIncidenceCurrent_of_jump V ω K v _ _ he',
    finiteNamedIncidenceCurrent_of_jump U η Ku u _ _ he,
    ← rebaseJumpEquiv_reverse,rebaseActiveTail,rebaseActiveTail]
  have h (p : (U).Interior η Ku ⊕ (U).Terminal) :
      DirectedNetwork.zeroExtend (fun q : V.Interior ω K => v q.val.val) (p.map I T) =
        DirectedNetwork.zeroExtend (fun q : (U).Interior η Ku => u q.val.val) p := by
    cases p with
    | inl q => exact hv q
    | inr t => rfl
  rw [h,h]

/-- The exact outward incidence error survives recentering with the
corresponding transported physical path signs. -/
theorem rebaseFiniteIncidenceCurrentError (s : (U).PathSigns η) (a : State d)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    finiteIncidenceCurrentError U η Ku s a i N coeff M =
      finiteIncidenceCurrentError V ω K S[s] (shiftState x a) i N coeff M := by
  unfold finiteIncidenceCurrentError
  have h := rebaseFiniteCurrentPorts V x ω K s a
  change (if a.2 ∈ finiteCurrentPorts U η s Ku a.1 then _ else 0) =
    (if a.2 ∈ finiteCurrentPorts V ω S[s] K (x+a.1) then _ else 0)
  by_cases ha : a.2 ∈ finiteCurrentPorts U η s Ku a.1
  · rw [if_pos ha,if_pos (h.mp ha)]
    obtain ⟨e,he⟩ := (finiteCurrentPorts_iff_jumpName U η Ku s a).mp ha
    let u := finitePhysicalCoordinatePotential U η Ku s i
    let v := finitePhysicalCoordinatePotential V ω K S[s] i
    let P := finiteNamedPolynomialPotential U η s Ku i N coeff
    let Q := finiteNamedPolynomialPotential V ω S[s] K i N coeff
    let f := (Gs[s]).incidence ((U).displacement η Ku Os[s] i)
    have hfU : coordinateCurrentForce Gs[s] ((U).coordinate η Ku i) = f := by
      funext y
      exact add_comm _ _
    have hfV : coordinateCurrentForce Gv[s] (V.coordinate ω K i) = f ∘ (I).symm := by
      calc
        _ = (Gv[s]).incidence (V.displacement ω K Ov[s] i) := funext (fun _ => add_comm _ _)
        _ = _ := rebaseCoordinateIncidence V x ω K s i
    have hres (q : (U).Interior η Ku) : v ((I q).val.val) = u q.val.val := by
      unfold u v
      rw [finitePhysicalCoordinatePotential_on_interior,finitePhysicalCoordinatePotential_on_interior,hfU,hfV,
        heatTailPotential_reindex Gs[s] Gv[s] I (rebaseGroundedHeat V x ω K s)]
      simp
    have hpoly (q : (U).Interior η Ku) : Q ((I q).val.val) = P q.val.val := by
      unfold Q P
      rw [finiteNamedPolynomialPotential_eq_matrix,finiteNamedPolynomialPotential_eq_matrix,hfU,hfV]
      simp only [Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
      simpa only [Equiv.symm_apply_apply] using groundedPolynomialPotential_reindex Gs[s] Gv[s] I
        (rebaseGroundedMatrix V x ω K s) f N coeff (I q)
    change (finiteNamedIncidenceCurrent U η Ku u a -
        clipIncidenceCurrent M (finiteNamedIncidenceCurrent U η Ku P a))^2 =
      (finiteNamedIncidenceCurrent V ω K v (shiftState x a) -
        clipIncidenceCurrent M (finiteNamedIncidenceCurrent V ω K Q (shiftState x a)))^2
    rw [shiftedNamedIncidence V x ω K a e he u v hres,
      shiftedNamedIncidence V x ω K a e he P Q hpoly]
  · rw [if_neg ha,if_neg (fun h' => ha (h.mpr h'))]

end

end LorentzMirror.Homogenization
