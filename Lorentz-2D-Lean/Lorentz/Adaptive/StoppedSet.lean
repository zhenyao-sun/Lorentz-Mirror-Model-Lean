module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union

/-! Finite stopped observations and the product law on their fibers. -/

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators

variable {ι : Type*} {A : ι → Type*}

/-- Two configurations agree on the indicated coordinates. -/
def AgreeOn (I : Finset ι) (x y : ∀ i, A i) : Prop :=
  ∀ i ∈ I, x i = y i

namespace AgreeOn

theorem refl (I : Finset ι) (x : ∀ i, A i) : AgreeOn I x x :=
  fun _ _ => rfl

theorem symm {I : Finset ι} {x y : ∀ i, A i} (h : AgreeOn I x y) :
    AgreeOn I y x :=
  fun i hi => (h i hi).symm

theorem trans {I : Finset ι} {x y z : ∀ i, A i}
    (hxy : AgreeOn I x y) (hyz : AgreeOn I y z) : AgreeOn I x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

theorem mono {I J : Finset ι} {x y : ∀ i, A i} (h : AgreeOn J x y) (hIJ : I ⊆ J) :
    AgreeOn I x y :=
  fun i hi => h i (hIJ hi)

end AgreeOn

/-- The set of coordinates inspected by an observation is determined by their values. -/
structure StoppedSet (A : ι → Type*) where
  sites : (∀ i, A i) → Finset ι
  stable : ∀ {x y}, AgreeOn (sites x) x y → sites y = sites x

namespace StoppedSet

/-- Two inputs have the same stopped observation, including the queried coordinate set. -/
def SameObservation (S : StoppedSet A) (x y : ∀ i, A i) : Prop :=
  AgreeOn (S.sites x) x y

theorem sameObservation_iff (S : StoppedSet A) (x y : ∀ i, A i) :
    S.SameObservation x y ↔ S.sites x = S.sites y ∧ AgreeOn (S.sites x) x y :=
  ⟨fun h => ⟨(S.stable h).symm, h⟩, And.right⟩

theorem observation_equivalence (S : StoppedSet A) : Equivalence S.SameObservation where
  refl x := AgreeOn.refl _ x
  symm h := by
    change AgreeOn (S.sites _) _ _
    rw [S.stable h]
    exact AgreeOn.symm h
  trans hxy hyz := by
    change AgreeOn (S.sites _) _ _ at hyz
    rw [S.stable hxy] at hyz
    exact AgreeOn.trans hxy hyz

/-- A function of the values recorded by a stopped observation. -/
def Determines {B : Type*} (S : StoppedSet A) (f : (∀ i, A i) → B) : Prop :=
  ∀ ⦃x y⦄, S.SameObservation x y → f x = f y

/-- An observation of a fixed set of coordinates. -/
def fixed (I : Finset ι) : StoppedSet A where
  sites _ := I
  stable _ := rfl

/-- Observing any fixed selection of stopped sets is itself a stopped observation. -/
def biUnion [DecidableEq ι] {σ : Type*} (J : Finset σ) (S : σ → StoppedSet A) :
    StoppedSet A where
  sites x := J.biUnion fun s => (S s).sites x
  stable h := Finset.biUnion_congr rfl fun s hs =>
    (S s).stable fun i hi => h i (Finset.mem_biUnion.mpr ⟨s, hs, hi⟩)

theorem determines_of_subset {B : Type*} {S T : StoppedSet A} {f : (∀ i, A i) → B}
    (h : S.Determines f) (hST : ∀ x, S.sites x ⊆ T.sites x) : T.Determines f :=
  fun {x _} hxy => h (AgreeOn.mono hxy (hST x))

end StoppedSet

section Mass

variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (A i)]

/-- The product of the coordinate masses at a configuration. -/
def productMass (p : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ :=
  ∏ i, p i (x i)

/-- The cylinder of configurations with coordinate values in the respective finite sets. -/
abbrev cylinder (C : ∀ i, Finset (A i)) : Finset (∀ i, A i) :=
  Fintype.piFinset C

/-- Sum of the weights of a finite event. -/
def eventMass {Ω : Type*} (p : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ x ∈ E, p x

omit [∀ i, DecidableEq (A i)] in
theorem eventMass_cylinder (p : ∀ i, A i → ℝ) (C : ∀ i, Finset (A i)) :
    eventMass (productMass p) (cylinder C) = ∏ i, eventMass (p i) (C i) :=
  (Finset.prod_univ_sum C p).symm

/-- A fiber of the observation together with arbitrary coordinate-wise restrictions. -/
def StoppedSet.restrictedFiber (S : StoppedSet A) (x : ∀ i, A i)
    (C : ∀ i, Finset (A i)) : Finset (∀ i, A i) :=
  cylinder fun i => if i ∈ S.sites x then {x i} else C i

omit [∀ i, DecidableEq (A i)] in
theorem StoppedSet.mem_restrictedFiber {S : StoppedSet A} {x y : ∀ i, A i}
    {C : ∀ i, Finset (A i)} :
    y ∈ S.restrictedFiber x C ↔ S.SameObservation x y ∧ ∀ i ∉ S.sites x, y i ∈ C i := by
  rw [StoppedSet.restrictedFiber, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi, eq_comm] using h i,
      fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨hxy, hC⟩ i
    by_cases hi : i ∈ S.sites x
    · simpa [hi, eq_comm] using hxy i hi
    · simpa [hi] using hC i hi

omit [∀ i, DecidableEq (A i)] in
/-- The observed values contribute their fixed masses. Restrictions on the other coordinates
contribute their original coordinate masses, even if some atom weights vanish. -/
theorem StoppedSet.eventMass_restrictedFiber (S : StoppedSet A) (p : ∀ i, A i → ℝ)
    (x : ∀ i, A i) (C : ∀ i, Finset (A i)) :
    eventMass (productMass p) (S.restrictedFiber x C) =
      (∏ i ∈ S.sites x, p i (x i)) *
      ∏ i ∈ (S.sites x)ᶜ, eventMass (p i) (C i) := by
  rw [StoppedSet.restrictedFiber, eventMass_cylinder, ← Finset.prod_mul_prod_compl (S.sites x)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi, eventMass]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]

variable [∀ i, Fintype (A i)]

/-- The entire fiber of a stopped observation. -/
abbrev StoppedSet.fiber (S : StoppedSet A) (x : ∀ i, A i) : Finset (∀ i, A i) :=
  S.restrictedFiber x fun _ => Finset.univ

omit [∀ i, DecidableEq (A i)] in
@[simp]
theorem StoppedSet.mem_fiber {S : StoppedSet A} {x y : ∀ i, A i} :
    y ∈ S.fiber x ↔ S.SameObservation x y := by
  simp [StoppedSet.mem_restrictedFiber]

omit [∀ i, DecidableEq (A i)] in
theorem StoppedSet.eventMass_fiber (S : StoppedSet A) (p : ∀ i, A i → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (x : ∀ i, A i) :
    eventMass (productMass p) (S.fiber x) = ∏ i ∈ S.sites x, p i (x i) := by
  change eventMass (productMass p) (S.restrictedFiber x (fun _ => Finset.univ)) = _
  rw [S.eventMass_restrictedFiber]
  simp [eventMass, hp]

omit [∀ i, DecidableEq (A i)] in
/-- Given a positive-mass observation, the complementary coordinates retain their product law. -/
theorem StoppedSet.conditionalMass_restrictedFiber (S : StoppedSet A) (p : ∀ i, A i → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (x : ∀ i, A i) (C : ∀ i, Finset (A i))
    (hx : eventMass (productMass p) (S.fiber x) ≠ 0) :
    eventMass (productMass p) (S.restrictedFiber x C) /
      eventMass (productMass p) (S.fiber x) =
      ∏ i ∈ (S.sites x)ᶜ, eventMass (p i) (C i) := by
  rw [S.eventMass_restrictedFiber, ← S.eventMass_fiber p hp x, mul_comm, mul_div_cancel_right₀ _ hx]

end Mass

end Lorentz.Adaptive
