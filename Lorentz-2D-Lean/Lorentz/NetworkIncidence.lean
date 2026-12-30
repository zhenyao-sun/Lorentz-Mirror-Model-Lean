module

public import Lorentz.Network

@[expose] public section

namespace Lorentz.Network

/-- Orient each two-element orbit of the opposite-end involution once
by an arbitrary order on incidence names. -/
abbrev OrderedWire {I : Type*} [LinearOrder I] (other : I → I) := {i : I // i < other i}

noncomputable instance {I : Type*} [LinearOrder I] [Finite I] (other : I → I) :
    Fintype (OrderedWire other) := Fintype.ofFinite _

def incidenceEnd {I : Type*} [LinearOrder I] (other : I → I)
    (i : Incidence (OrderedWire other)) : I :=
  if i.2 then other i.1.val else i.1.val

theorem incidenceEnd_reverse {I : Type*} [LinearOrder I] {other : I → I}
    (h : Function.Involutive other) (i : Incidence (OrderedWire other)) :
    incidenceEnd other (i.1, !i.2) = other (incidenceEnd other i) := by
  cases i with
  | mk e side => cases side <;> simp [incidenceEnd, show ∀ x, other (other x) = x from h]

theorem incidenceEnd_injective {I : Type*} [LinearOrder I] {other : I → I}
    (h : Function.Involutive other) : Function.Injective (incidenceEnd other) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ he
  cases a <;> cases b <;> simp only [incidenceEnd, Bool.false_eq_true, ↓reduceIte] at he ⊢
  · subst j
    rfl
  · subst i
    rw [h j] at hi
    exact (lt_asymm hj hi).elim
  · subst j
    rw [h i] at hj
    exact (lt_asymm hi hj).elim
  · have hij := h.injective he
    subst j
    rfl

theorem incidenceEnd_surjective {I : Type*} [LinearOrder I] {other : I → I}
    (h : Function.Involutive other) (hne : ∀ i, other i ≠ i) :
    Function.Surjective (incidenceEnd other) := by
  intro i
  by_cases hi : i < other i
  · exact ⟨(⟨i, hi⟩, false), rfl⟩
  · have hj : other i < i := lt_of_le_of_ne (le_of_not_gt hi) (hne i)
    refine ⟨(⟨other i, ?_⟩, true), ?_⟩
    · simpa only [h i] using hj
    · exact h i

/-- The network orientation retains every physical incidence exactly once. -/
noncomputable def incidenceEquiv {I : Type*} [LinearOrder I] {other : I → I}
    (h : Function.Involutive other) (hne : ∀ i, other i ≠ i) :
    Incidence (OrderedWire other) ≃ I :=
  Equiv.ofBijective _ ⟨incidenceEnd_injective h, incidenceEnd_surjective h hne⟩

/-- Two directed incidences name the same wire precisely when they are
equal or opposite in the physical record. -/
theorem same_wire_iff {I : Type*} [LinearOrder I] {other : I → I}
    (h : Function.Involutive other) (i j : Incidence (OrderedWire other)) :
    i.1 = j.1 ↔ incidenceEnd other i = incidenceEnd other j ∨
      incidenceEnd other i = other (incidenceEnd other j) := by
  constructor
  · rcases i with ⟨a, x⟩
    rcases j with ⟨b, y⟩
    dsimp only
    rintro rfl
    cases x <;> cases y <;> simp [incidenceEnd, show ∀ x, other (other x) = x from h]
  · rintro (he | he)
    · exact congrArg Prod.fst (incidenceEnd_injective h he)
    · rw [← incidenceEnd_reverse h j] at he
      have hj : i = (j.1, !j.2) := incidenceEnd_injective h he
      subst i
      rfl

/-- Build the ordinary graph by assigning each physical incidence its free
vertex or fixed terminal value. Every wire has unit conductance. -/
def ordinaryGraph {I : Type*} [LinearOrder I] (other : I → I)
    (location : I → Endpoint V) : Graph V (OrderedWire other) :=
  fun e => ⟨location e.val, location (other e.val), 1, zero_le_one⟩

@[simp] theorem endpoint_ordinaryGraph {I : Type*} [LinearOrder I] (other : I → I)
    (location : I → Endpoint V) (i : Incidence (OrderedWire other)) :
    endpoint (ordinaryGraph other location) i = location (incidenceEnd other i) := by
  cases h : i.2 <;> simp [endpoint, ordinaryGraph, incidenceEnd, h]

end Lorentz.Network
