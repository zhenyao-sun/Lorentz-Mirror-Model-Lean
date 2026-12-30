import LorentzMirror.Affine.FinitePathLocality
import LorentzMirror.Affine.MatchedMidpointScore

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

noncomputable section

variable {d : ℕ} (V : Moments.CutVolume d)

private abbrev localInterior {P : V.Dart → Prop} (A : Alternating (Subtype P)) :=
  {x : V.sites // ∃ e : A.Stop, V.endpoint e.val.val = .inl x}

private def localTail {P : V.Dart → Prop} (A : Alternating (Subtype P)) (e : A.Stop) :
    localInterior V A ⊕ V.Terminal :=
  match h : V.endpoint e.val.val with
  | .inl x => .inl ⟨x,⟨e,h⟩⟩
  | .inr t => .inr t

private def localDirected {P : V.Dart → Prop} (A : Alternating (Subtype P)) (forward : A.Stop → Bool) :
    DirectedNetwork (localInterior V A) V.Terminal {e : A.Stop // forward e = true} :=
  ⟨fun e => localTail V A e.val,fun e => localTail V A (A.opposite e.val)⟩

private def localCoordinate {P : V.Dart → Prop} (A : Alternating (Subtype P)) (axis : Fin d) :
    localInterior V A ⊕ V.Terminal → ℝ
  | .inl x => x.val.val axis
  | .inr t => (V.endpointTwice (.inr t) axis : ℝ)/2

private def rawBondWeight (p : V.PortAt) (z : V.Dart) : ℝ :=
  match z, V.cross z with
  | .inl x, .inl y =>
      if x.2.2 then (if x = p then 1 else 0) else (if y = p then -1 else 0)
  | _,_ => 0

private def localFaceTrialScore {P : V.Dart → Prop}
    (A : Alternating (Subtype P)) (forward : A.Stop → Bool)
    (axis : Fin d) (p : ℝ) (k : ℕ) (x : V.PortAt) : ℝ := by
  let I := localInterior V A
  let E := {e : A.Stop // forward e = true}
  haveI : Fintype I := Fintype.ofFinite _
  haveI : Fintype E := Fintype.ofFinite _
  let G := localDirected V A forward
  let a (e : E) := p * G.gradient (localCoordinate V A axis) e
  let w := G.fluxWeight a (trial G a k)
  exact ∑ e : ↥G.regularEdges, ∑ i : Fin (A.length e.val.val),
    rawBondWeight V x (((A.step^[i.val]) e.val.val.val).val) * w e.val

private theorem localFaceTrialScore_eq (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core) (axis : Fin d) (p : ℝ) (k : ℕ) (x : V.PortAt) :
    localFaceTrialScore V (V.alternating ω core) O.forward axis p k x =
      let G := V.directed ω core O
      let a (e : V.Arrow ω core O) := p * V.displacement ω core O axis e
      bondScore V ω core O (G.fluxWeight a (trial G a k)) x := by
  let G := V.directed ω core O
  let a (e : V.Arrow ω core O) := p * V.displacement ω core O axis e
  let w := G.fluxWeight a (trial G a k)
  have hG : localDirected V (V.alternating ω core) O.forward = G := by
    rfl
  have hC : localCoordinate V (V.alternating ω core) axis = V.coordinate ω core axis := by
    funext x
    cases x <;> rfl
  unfold localFaceTrialScore bondScore
  dsimp only
  rw [hG,hC]
  change (∑ e : ↥G.regularEdges, ∑ i : Fin ((V.alternating ω core).length e.val.val),
    rawBondWeight V x (V.route ω core e.val.val i) * w e.val) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  let z : Crossing V ω core O := ⟨e,i⟩
  change rawBondWeight V x (V.route ω core z.1.val.val z.2) * w z.1.val =
    if positiveBond V ω core O z = x then crossingSign V ω core O z * w z.1.val else 0
  rw [route_eq_departure]
  unfold rawBondWeight
  rw [route_cross_eq_arrival]
  unfold positiveBond crossingSign
  by_cases h : (departure V ω core O z).2.2 = true <;> by_cases h₁ : departure V ω core O z = x <;>
    by_cases h₂ : arrival V ω core O z = x <;> simp [h,h₁,h₂] <;> split <;> simp_all

private theorem localFaceTrialScore_congr {P Q : V.Dart → Prop}
    (hP : P = Q) {A : Alternating (Subtype P)} {C : Alternating (Subtype Q)} (hA : HEq A C)
    {f : A.Stop → Bool} {g : C.Stop → Bool} (hg : HEq f g) (axis : Fin d) (p : ℝ) (k : ℕ)
    (x : V.PortAt) :
    localFaceTrialScore V A f axis p k x = localFaceTrialScore V C g axis p k x := by
  subst Q
  cases hA
  cases hg
  rfl

private theorem heq_of_pointwise {T U : Type} (hu : T = U) (f : T → Bool) (g : U → Bool)
    (h : ∀ a b, HEq a b → f a = g b) : HEq f g := by
  subst U
  exact heq_of_eq (funext (fun a => h a a HEq.rfl))

/-- The oriented finite-depth bond score reads the physical matching
only inside its box. Equal finite scatter maps preserve the signed
regular arrows, their routes, and the full trial at their heads. -/
theorem ambientBondTrialScore_scatter_congr {ω ξ : Environment d} (hs : V.scatter ω = V.scatter ξ)
    (core : Finset (Site d)) (ambient : V.Dart → Bool) (axis : Fin d) (p : ℝ) (k : ℕ) (x : V.PortAt) :
    let O := V.orientationFromSigns ω core (V.signsOfCoins ω (fun q => ambient q.val.val.val))
    let R := V.orientationFromSigns ξ core (V.signsOfCoins ξ (fun q => ambient q.val.val.val))
    let G := V.directed ω core O
    let H := V.directed ξ core R
    let a (e : V.Arrow ω core O) := p * V.displacement ω core O axis e
    let b (e : V.Arrow ξ core R) := p * V.displacement ξ core R axis e
    bondScore V ω core O (G.fluxWeight a (trial G a k)) x =
      bondScore V ξ core R (H.fluxWeight b (trial H b k)) x := by
  intro O R G H a b
  rw [← localFaceTrialScore_eq V ω core O axis p k x, ← localFaceTrialScore_eq V ξ core R axis p k x]
  apply localFaceTrialScore_congr V (V.active_eq_of_scatter_eq hs) (V.alternating_heq_of_scatter_eq hs core)
  apply heq_of_pointwise (V.jump_eq_of_scatter_eq hs core)
  intro j l h
  exact V.ambientForward_eq_of_scatter_eq hs ambient core core (V.jump_raw_eq_of_heq hs core h)

end
end LorentzMirror.Affine.CutVolume
