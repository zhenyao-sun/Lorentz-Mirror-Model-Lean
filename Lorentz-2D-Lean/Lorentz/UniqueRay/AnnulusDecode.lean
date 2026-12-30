module

public import Lorentz.UniqueRay.AnnulusEdit
public import Lorentz.UniqueRay.AnnulusTransfer

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function MeasureTheory
open scoped Classical ENNReal

/-- A canonical field has a single directed scan at the tag. This
definition is total on the finite section, using none when the physical
trajectory does not meet the window. -/
noncomputable def canonicalFlagField (ω : FlaggedConfig) (e : Dart) (sites : Finset Vertex) :
    Option Config :=
  if h : Nonempty (OrientedFlagWindow (flaggedPhysical ω) e sites) then
    some (((Classical.choice h).omitted (flagsIn sites ω)).field)
  else none

theorem canonicalFlagField_eq {ω : FlaggedConfig} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow (flaggedPhysical ω) e sites) :
    canonicalFlagField ω e sites = some ((W.omitted (flagsIn sites ω)).field) := by
  rw [canonicalFlagField, dite_eq_left ⟨W⟩]
  rw [OrientedFlagWindow.unique (Classical.choice ⟨W⟩) W]

/-- The deterministic record recovers the test site and the base from
the canonical field and all other flags. The test flag is read as on. -/
noncomputable def annulusKeyOfContact {τ : Config} {e : Dart} {f : Vertex}
    {r R : ℕ} (C : AnnulusContact τ e f r R) (flags : Finset Vertex) : Option (Vertex × Vertex) :=
  if h : Nonempty (C.Earliest flags) then
    some (C.test, (orbit τ e (Classical.choice h).time).head)
  else none

noncomputable def annulusContactKey (τ : Config) (e : Dart) (f : Vertex) (r R : ℕ)
    (flags : Finset Vertex) : Option (Vertex × Vertex) :=
  (selectedAnnulusContact τ e f r R).bind fun C ↦ annulusKeyOfContact C (insert C.test flags)

theorem annulusContactKey_eq {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    {C : AnnulusContact τ e f r R} (hC : selectedAnnulusContact τ e f r R = some C)
    {flags : Finset Vertex} (B : C.Earliest (insert C.test flags)) :
    annulusContactKey τ e f r R flags = some (C.test, (orbit τ e B.time).head) := by
  rw [annulusContactKey, hC]
  change annulusKeyOfContact C (insert C.test flags) = _
  rw [annulusKeyOfContact, dite_eq_left ⟨B⟩]
  rw [(Classical.choice ⟨B⟩).unique B]

theorem annulusContactKey_insert_test_eq {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    {C : AnnulusContact τ e f r R} (hC : selectedAnnulusContact τ e f r R = some C)
    {flags : Finset Vertex} :
    annulusContactKey τ e f r R (insert C.test flags) = annulusContactKey τ e f r R flags := by
  simp only [annulusContactKey, hC]
  change annulusKeyOfContact C (insert C.test (insert C.test flags)) =
    annulusKeyOfContact C (insert C.test flags)
  rw [Finset.insert_idem]

/-- At the base write the physical splice pairing, and at the test site
write the chosen flag. The same operation implements decoding. -/
def editInside {sites : Finset Vertex} (p : InsideFlags sites)
    (test base : ↥sites) (pairing : Pairing) (flag : Bool) : InsideFlags sites :=
  fun y ↦ (if y = base then pairing else (p y).1, if y = test then flag else (p y).2)

theorem editInside_restore {sites : Finset Vertex} (p : InsideFlags sites)
    (test base : ↥sites) (pairing : Pairing) (flag : Bool) :
    editInside (editInside p test base pairing flag) test base (p base).1 (p test).2 = p := by
  funext y
  apply Prod.ext
  · by_cases hb : y = base
    · subst y
      simp [editInside]
    · simp [editInside, hb]
  · by_cases ht : y = test
    · subst y
      simp [editInside]
    · simp [editInside, ht]

theorem flaggedPhysical_joinFlags_editInside {sites : Finset Vertex} (p : InsideFlags sites)
    (out : OutsideFlags sites) (test base : ↥sites) (pairing : Pairing) (flag : Bool) :
    flaggedPhysical (joinFlags sites (out, editInside p test base pairing flag)) =
      Surgery.switch (flaggedPhysical (joinFlags sites (out, p))) base pairing := by
  funext x
  by_cases hs : x ∈ sites
  · by_cases hb : x = (base : Vertex)
    · subst x
      simp [flaggedPhysical, joinFlags, editInside, base.property]
    · have hb' : (⟨x, hs⟩ : ↥sites) ≠ base := fun he ↦ hb (congrArg Subtype.val he)
      rw [Surgery.switch_eq_of_ne _ _ _ _ hb]
      simp [flaggedPhysical, joinFlags, editInside, hs, hb']
  · have hb : x ≠ (base : Vertex) := fun h ↦ hs (h ▸ base.property)
    rw [Surgery.switch_eq_of_ne _ _ _ _ hb]
    simp [flaggedPhysical, joinFlags, hs]

theorem flagsIn_joinFlags_editInside_on {sites : Finset Vertex} (p : InsideFlags sites)
    (out : OutsideFlags sites) (test base : ↥sites) (pairing : Pairing) :
    flagsIn sites (joinFlags sites (out, editInside p test base pairing true)) =
      insert (test : Vertex) (flagsIn sites (joinFlags sites (out, p))) := by
  ext x
  by_cases hs : x ∈ sites
  · by_cases ht : x = (test : Vertex)
    · subst x
      simp [flagsIn, joinFlags, editInside, test.property]
    · have ht' : (⟨x, hs⟩ : ↥sites) ≠ test := fun he ↦ ht (congrArg Subtype.val he)
      simp [flagsIn, joinFlags, editInside, hs, ht, ht']
  · have ht : x ≠ (test : Vertex) := fun h ↦ hs (h ▸ test.property)
    simp [flagsIn, hs, ht]

/-- Decode by reading the same canonical field and recovering the test
and base from the output. The only extra input is the prior test flag. -/
noncomputable def annulusDecode (e : Dart) (f : Vertex) (r R : ℕ)
    (out : OutsideFlags (square 0 R)) (p : InsideFlags (square 0 R)) (old : Bool) :
    InsideFlags (square 0 R) :=
  let sites := square 0 R
  let ω := joinFlags sites (out, p)
  match canonicalFlagField ω e sites with
  | none => p
  | some τ =>
    match annulusContactKey τ e f r R (flagsIn sites ω) with
    | none => p
    | some (x, y) =>
      if h : x ∈ sites ∧ y ∈ sites then
        editInside p ⟨x, h.1⟩ ⟨y, h.2⟩ (τ y) old
      else p

theorem annulusDecode_edit {e : Dart} {f : Vertex} {r R : ℕ}
    (out : OutsideFlags (square 0 R)) (p : InsideFlags (square 0 R))
    (test base : ↥(square 0 R)) (pairing : Pairing) (τ : Config)
    (hcanon : canonicalFlagField
      (joinFlags (square 0 R) (out, editInside p test base pairing true)) e (square 0 R) = some τ)
    (hkey : annulusContactKey τ e f r R
      (flagsIn (square 0 R) (joinFlags (square 0 R) (out, editInside p test base pairing true))) =
        some (test.val, base.val))
    (hold : τ base = (p base).1) :
    annulusDecode e f r R out (editInside p test base pairing true) (p test).2 = p := by
  unfold annulusDecode
  dsimp only
  rw [hcanon]
  simp only [hkey]
  rw [dite_eq_left ⟨test.property, base.property⟩, hold]
  exact editInside_restore p test base pairing true

end Lorentz.UniqueRay
