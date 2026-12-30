import LorentzMirror.Affine.FiniteMidpointFrame
import LorentzMirror.Affine.FixedStageTrailTape
import LorentzMirror.Moments.Sampling

open scoped Classical

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) {ω ξ : Environment d}

/-- Connectivity, and hence every active dart, only sees the finite
volume matching table. -/
theorem active_eq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ) :
    V.Active ω = V.Active ξ := by
  have he : V.Joined ω = V.Joined ξ := by
    unfold Joined
    rw [hs]
  unfold Active
  rw [he]

theorem exposedTurn_eq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ) (core : Finset (Site d)) :
    V.exposedTurn ω core = V.exposedTurn ξ core := by
  unfold exposedTurn
  rw [hs]

private def liftDartMap {P : V.Dart → Prop} (f : V.Dart → V.Dart) (h : ∀ x, P x → P (f x)) :
    Subtype P → Subtype P := fun a => ⟨f a.val,h _ a.property⟩

private def liftAlternating (P : V.Dart → Prop) (cross turn : V.Dart → V.Dart)
    (hc : ∀ x, P x → P (cross x)) (ht : ∀ x, P x → P (turn x))
    (ic : Function.Involutive cross) (it : Function.Involutive turn) :
    Alternating (Subtype P) where
  cross := V.liftDartMap cross hc
  turn := V.liftDartMap turn ht
  cross_involutive a := Subtype.ext (ic a.val)
  turn_involutive a := Subtype.ext (it a.val)

private theorem liftAlternating_congr {P Q : V.Dart → Prop}
    {c₁ c₂ t₁ t₂ : V.Dart → V.Dart} (hp : P = Q) (hc : c₁ = c₂) (ht : t₁ = t₂)
    {hc₁ : ∀ x, P x → P (c₁ x)} {ht₁ : ∀ x, P x → P (t₁ x)}
    {hc₂ : ∀ x, Q x → Q (c₂ x)} {ht₂ : ∀ x, Q x → Q (t₂ x)}
    {ic₁ : Function.Involutive c₁} {it₁ : Function.Involutive t₁}
    {ic₂ : Function.Involutive c₂} {it₂ : Function.Involutive t₂} :
    HEq (V.liftAlternating P c₁ t₁ hc₁ ht₁ ic₁ it₁)
      (V.liftAlternating Q c₂ t₂ hc₂ ht₂ ic₂ it₂) := by
  subst Q
  subst c₂
  subst t₂
  rfl

theorem alternating_heq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ)
    (core : Finset (Site d)) : HEq (V.alternating ω core) (V.alternating ξ core) := by
  exact V.liftAlternating_congr (V.active_eq_of_scatter_eq hs) rfl
    (V.exposedTurn_eq_of_scatter_eq hs core)
    (hc₁ := fun _ h => (V.active_cross ω _).2 h)
    (hc₂ := fun _ h => (V.active_cross ξ _).2 h)
    (ht₁ := fun _ h => (V.active_exposedTurn ω core _).2 h)
    (ht₂ := fun _ h => (V.active_exposedTurn ξ core _).2 h)
    (ic₁ := V.cross_involutive) (ic₂ := V.cross_involutive)
    (it₁ := V.exposedTurn_involutive ω core) (it₂ := V.exposedTurn_involutive ξ core)

private theorem rawMap_alternating_congr {P Q : V.Dart → Prop}
    {A : Alternating (Subtype P)} {B : Alternating (Subtype Q)}
    (hP : P = Q) (hA : HEq A B) {a : Subtype P} {b : Subtype Q} (hab : a.val = b.val) (n : ℕ) :
    ((A.step^[n]) a).val = ((B.step^[n]) b).val := by
  subst Q
  cases hA
  obtain rfl : a = b := Subtype.ext hab
  rfl

theorem step_raw_eq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ) (core : Finset (Site d))
    {a : V.ActiveDart ω} {b : V.ActiveDart ξ} (hab : a.val = b.val) (n : ℕ) :
    (((V.alternating ω core).step^[n]) a).val = (((V.alternating ξ core).step^[n]) b).val :=
  V.rawMap_alternating_congr (V.active_eq_of_scatter_eq hs)
    (V.alternating_heq_of_scatter_eq hs core) hab n

private theorem stop_data_congr {P Q : V.Dart → Prop}
    {A : Alternating (Subtype P)} {B : Alternating (Subtype Q)}
    (hP : P = Q) (hA : HEq A B) :
    A.Stop = B.Stop ∧ HEq A.opposite B.opposite := by
  subst Q
  cases hA
  exact ⟨rfl, HEq.rfl⟩

theorem jump_eq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ) (core : Finset (Site d)) :
    V.Jump ω core = V.Jump ξ core :=
  (V.stop_data_congr (V.active_eq_of_scatter_eq hs)
    (V.alternating_heq_of_scatter_eq hs core)).1

theorem reverseJump_heq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ) (core : Finset (Site d)) :
    HEq (V.reverseJump ω core) (V.reverseJump ξ core) :=
  (V.stop_data_congr (V.active_eq_of_scatter_eq hs)
    (V.alternating_heq_of_scatter_eq hs core)).2

private theorem rawEntry_congr {P Q : V.Dart → Prop}
    {A : Alternating (Subtype P)} {B : Alternating (Subtype Q)}
    (hP : P = Q) (hA : HEq A B)
    {a : Subtype P} {b : Subtype Q} (hab : a.val = b.val)
    {e : A.Stop} {f : B.Stop}
    (he : ∃ i < A.length e, A.step^[i] e.val = a)
    (hf : ∃ j < B.length f, B.step^[j] f.val = b) :
    HEq e f := by
  subst Q
  cases hA
  have hab' : a = b := Subtype.ext hab
  obtain ⟨i,hi,he⟩ := he
  obtain ⟨j,hj,hf⟩ := hf
  exact heq_of_eq (A.route_departure_unique hi hj (he.trans (hab'.trans hf.symm)))

theorem pathEntry_heq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ)
    {a : V.ActiveDart ω} {b : V.ActiveDart ξ} (hab : a.val = b.val) :
    HEq (V.pathEntry ω a) (V.pathEntry ξ b) :=
  V.rawEntry_congr (V.active_eq_of_scatter_eq hs) (V.alternating_heq_of_scatter_eq hs ∅)
    hab (V.pathEntry_spec ω a) (V.pathEntry_spec ξ b)

private theorem jump_raw_heq {P Q : V.Dart → Prop}
    {A : Alternating (Subtype P)} {B : Alternating (Subtype Q)}
    (hP : P = Q) (hA : HEq A B) {a : A.Stop} {b : B.Stop} (hab : HEq a b) :
    a.val.val = b.val.val := by
  subst Q
  cases hA
  cases hab
  rfl

theorem jump_raw_eq_of_heq (hs : V.scatter ω = V.scatter ξ) (core : Finset (Site d))
    {a : V.Jump ω core} {b : V.Jump ξ core} (hab : HEq a b) : a.val.val = b.val.val :=
  V.jump_raw_heq (V.active_eq_of_scatter_eq hs) (V.alternating_heq_of_scatter_eq hs core) hab

universe u

private noncomputable def enumeratedSign {T : Type u} [Finite T] (reverse : T → T)
    (label : T → V.Dart) (ambient : V.Dart → Bool) (a : T) : Bool := by
  classical
  letI := Fintype.ofFinite T
  exact if (Fintype.equivFin T a).val < (Fintype.equivFin T (reverse a)).val then ambient (label a)
  else !(ambient (label (reverse a)))

private theorem enumeratedSign_congr {T U : Type u} [Finite T] [Finite U]
    (hT : T = U) {r₁ : T → T} {r₂ : U → U} (hr : HEq r₁ r₂)
    {l₁ : T → V.Dart} {l₂ : U → V.Dart} (hl : HEq l₁ l₂)
    (ambient : V.Dart → Bool) {a : T} {b : U} (ha : HEq a b) :
    V.enumeratedSign r₁ l₁ ambient a = V.enumeratedSign r₂ l₂ ambient b := by
  subst U
  cases hr
  cases hl
  cases ha
  rfl

private theorem jump_raw_fun_heq {P Q : V.Dart → Prop}
    {A : Alternating (Subtype P)} {B : Alternating (Subtype Q)}
    (hP : P = Q) (hA : HEq A B) :
    HEq (fun a : A.Stop => a.val.val) (fun b : B.Stop => b.val.val) := by
  subst Q
  cases hA
  rfl

private theorem ambientSign_enumerated (ω : Environment d) (ambient : V.Dart → Bool)
    (a : V.Jump ω ∅) :
    (V.signsOfCoins ω (fun q => ambient q.val.val.val)).forward a =
      V.enumeratedSign (V.reverseJump ω ∅) (fun q => q.val.val) ambient a := by
  classical
  by_cases h : V.IsRepresentative ω a
  · have h' : (Fintype.equivFin (V.Jump ω ∅) a).val <
        (Fintype.equivFin (V.Jump ω ∅) (V.reverseJump ω ∅ a)).val := h
    simp [signsOfCoins,enumeratedSign,h,h']
  · have h' : ¬ (Fintype.equivFin (V.Jump ω ∅) a).val <
        (Fintype.equivFin (V.Jump ω ∅) (V.reverseJump ω ∅ a)).val := h
    simp [signsOfCoins,enumeratedSign,h,h']

/-- The same ambient coin gives the same directed sign after passing
from a finite matching table to the original environment. This includes
the reference terminal label, not only the unoriented component. -/
theorem ambientForward_eq_of_scatter_eq (hs : V.scatter ω = V.scatter ξ)
    (ambient : V.Dart → Bool) (core core' : Finset (Site d))
    {a : V.Jump ω core} {b : V.Jump ξ core'} (hab : a.val.val = b.val.val) :
    (V.orientationFromSigns ω core (V.signsOfCoins ω (fun q => ambient q.val.val.val))).forward a =
      (V.orientationFromSigns ξ core' (V.signsOfCoins ξ (fun q => ambient q.val.val.val))).forward b := by
  simp only [orientationFromSigns,ambientSign_enumerated]
  exact V.enumeratedSign_congr (V.jump_eq_of_scatter_eq hs ∅)
    (V.reverseJump_heq_of_scatter_eq hs ∅)
    (V.jump_raw_fun_heq (V.active_eq_of_scatter_eq hs) (V.alternating_heq_of_scatter_eq hs ∅))
    ambient (V.pathEntry_heq_of_scatter_eq hs hab)

end LorentzMirror.Moments.CutVolume
