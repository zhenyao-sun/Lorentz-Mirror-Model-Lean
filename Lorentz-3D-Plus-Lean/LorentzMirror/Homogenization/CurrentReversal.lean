import LorentzMirror.Homogenization.IntegratedCurrent
import LorentzMirror.Moments.PathOrientation

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

section Reversal

variable {I T E F : Type*} [Fintype I] [Fintype E] [Fintype F]
  (G : DirectedNetwork I T E) (H : DirectedNetwork I T F) (flip : E ≃ F)
  (ht : ∀ e, H.tail (flip e) = G.head e) (hh : ∀ e, H.head (flip e) = G.tail e)

include ht hh in
private theorem reversed_gradient (u : I ⊕ T → ℝ) (e : E) :
    H.gradient u (flip e) = -G.gradient u e := by
  unfold DirectedNetwork.gradient
  rw [ht,hh,neg_sub]

include ht hh in
private theorem reversed_flux (u : I ⊕ T → ℝ) (x : I) :
    H.inFlux (H.gradient u) x = -G.outFlux (G.gradient u) x ∧
      H.outFlux (H.gradient u) x = -G.inFlux (G.gradient u) x := by
  unfold DirectedNetwork.inFlux DirectedNetwork.outFlux
  constructor
  · rw [← flip.sum_comp (fun e => if H.head e = .inl x then H.gradient u e else 0),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hh,reversed_gradient G H flip ht hh]
      split <;> simp_all
  · rw [← flip.sum_comp (fun e => if H.tail e = .inl x then H.gradient u e else 0),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by
      rw [ht,reversed_gradient G H flip ht hh]
      split <;> simp_all

include ht hh in
/-- The grounded energy operator uses the same labelled incidences after
all arrows are reversed. -/
theorem reversed_groundedMatrix : H.groundedMatrix = G.groundedMatrix := by
  ext x y
  simp only [DirectedNetwork.groundedMatrix, LinearMap.toMatrix'_apply, DirectedNetwork.groundedLinear_apply]
  let u : I → ℝ := Pi.single y 1
  change H.grounded u x = G.grounded u x
  rw [← H.groundedMatrix_mulVec, ← G.groundedMatrix_mulVec,
    ← grounded_gradient_divergence, ← grounded_gradient_divergence]
  obtain ⟨hi,ho⟩ := reversed_flux G H flip ht hh (DirectedNetwork.zeroExtend u) x
  rw [hi,ho]
  ring

/-- The unsigned incidence sum of signed coordinate displacements. A
loop contributes once at each endpoint. -/
noncomputable def coordinateCurrentForce (G : DirectedNetwork I T E) (a : I ⊕ T → ℝ) (x : I) : ℝ :=
  G.inFlux (G.gradient a) x + G.outFlux (G.gradient a) x

noncomputable def coordinateWindowCurrent (G : DirectedNetwork I T E) (T₀ : ℝ)
    (a : I ⊕ T → ℝ) : E → ℝ :=
  G.gradient (DirectedNetwork.zeroExtend (integratedGroundedHeat G T₀ *ᵥ coordinateCurrentForce G a))

include ht hh in
/-- At a fixed physical arrow, reversal changes both the signed
displacement forcing and oriented gradient. Their two signs cancel. -/
theorem coordinateWindowCurrent_reversal (T₀ : ℝ) (a : I ⊕ T → ℝ) (e : E) :
    coordinateWindowCurrent H T₀ a (flip e) = coordinateWindowCurrent G T₀ a e := by
  have hmat := reversed_groundedMatrix G H flip ht hh
  have hheat : integratedGroundedHeat H T₀ = integratedGroundedHeat G T₀ := by
    unfold integratedGroundedHeat DirectedNetwork.groundedHeat
    simp only [hmat]
  have hforce : coordinateCurrentForce H a = -coordinateCurrentForce G a := by
    funext x
    obtain ⟨hi,ho⟩ := reversed_flux G H flip ht hh a x
    unfold coordinateCurrentForce
    rw [hi,ho,Pi.neg_apply]
    ring
  unfold coordinateWindowCurrent
  rw [hheat,hforce,Matrix.mulVec_neg,reversed_gradient G H flip ht hh]
  simp only [DirectedNetwork.gradient]
  cases hh' : G.head e <;> cases ht' : G.tail e <;>
    simp [DirectedNetwork.zeroExtend,neg_sub] <;> ring

end Reversal

section Physical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω)

def flippedPathSigns : V.PathSigns ω where
  forward e := !s.forward e
  opposite_forward e := by rw [s.opposite_forward]

private theorem flipped_arrow_forward (e : V.Jump ω core) :
    (V.orientationFromSigns ω core (flippedPathSigns V ω s)).forward (V.reverseJump ω core e) =
      (V.orientationFromSigns ω core s).forward e := by
  change Bool.not ((V.orientationFromSigns ω core s).forward (V.reverseJump ω core e)) = _
  rw [(V.orientationFromSigns ω core s).reverse_forward,Bool.not_not]

/-- The actual reverse dart gives a label-preserving correspondence
between the two orientations of all finite physical paths. -/
noncomputable def flippedPhysicalArrow :
    V.Arrow ω core (V.orientationFromSigns ω core s) ≃
      V.Arrow ω core (V.orientationFromSigns ω core (flippedPathSigns V ω s)) := by
  let flip : V.Jump ω core ≃ V.Jump ω core :=
    ⟨V.reverseJump ω core,V.reverseJump ω core,V.reverseJump_reverseJump ω core,
      V.reverseJump_reverseJump ω core⟩
  refine flip.subtypeEquiv ?_
  intro e
  change _ ↔ (V.orientationFromSigns ω core (flippedPathSigns V ω s)).forward
    (V.reverseJump ω core e) = true
  rw [flipped_arrow_forward]

/-- The truncated physical coordinate current has the reversal property
on the actual cut graph, with the same retained core and terminal data. -/
theorem physical_coordinateWindowCurrent_reversal (T₀ : ℝ)
    (a : V.Interior ω core ⊕ V.Terminal → ℝ)
    (e : V.Arrow ω core (V.orientationFromSigns ω core s)) :
    coordinateWindowCurrent (V.directed ω core (V.orientationFromSigns ω core (flippedPathSigns V ω s)))
        T₀ a (flippedPhysicalArrow V ω core s e) =
      coordinateWindowCurrent (V.directed ω core (V.orientationFromSigns ω core s)) T₀ a e := by
  apply coordinateWindowCurrent_reversal (flip := flippedPhysicalArrow V ω core s)
  · intro f; rfl
  · intro f
    change V.activeTail ω core (V.reverseJump ω core (V.reverseJump ω core f.val)) = _
    rw [V.reverseJump_reverseJump]
    rfl

end Physical

end LorentzMirror.Homogenization
