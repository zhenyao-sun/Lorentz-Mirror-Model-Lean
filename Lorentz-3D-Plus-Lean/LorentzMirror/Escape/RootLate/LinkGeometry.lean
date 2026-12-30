import LorentzMirror.Escape.RootLate.SeedGeometry
import LorentzMirror.Escape.RootLate.BlankPassage

namespace LorentzMirror.Escape.RootLate

open scoped Classical

/-- One exterior link between transverse rows determines at most one
possible location of a turn revisited during its own flight. -/
theorem transverse_link_intersection_unique {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (x y z w : Site d) (hz₁ : onLine a x z) (hz₂ : onLine b y z)
    (hw₁ : onLine a x w) (hw₂ : onLine b y w) : z = w := by
  funext i
  by_cases hi : i = a
  · subst i
    exact (hz₂ _ hab).trans (hw₂ _ hab).symm
  · exact (hz₁ _ hi).trans (hw₁ _ hi).symm

/-- Same-row exterior links join opposite ends. A flight that uses such
a link and returns to its starting point consumes at least the whole
row, after charging the two interior fragments only. -/
theorem same_row_link_return_length {low high atTurn : ℤ}
    (hIn : low ≤ atTurn ∧ atTurn ≤ high) (forward : Bool)
    (first second : ℕ)
    (hFirst : (first:ℤ) =
      if forward then high-atTurn+1 else atTurn-low+1)
    (hSecond : (second:ℤ) =
      if forward then atTurn-low else high-atTurn) :
    ((first+second:ℕ) : ℤ) = high-low+1 := by
  cases forward <;> simp_all <;> omega

/-- Cardinality version of the transverse link intersection bound.
The potential revisits are indexed together with the directed link that
can cause them. -/
theorem transverse_link_turnSite_card {d : ℕ} {L : Type*} [Fintype L]
    (outAxis inAxis : L → Fin d) (outPoint inPoint : L → Site d)
    (haxis : ∀ l, outAxis l ≠ inAxis l) :
    Nat.card {q : L × Site d //
      onLine (outAxis q.1) (outPoint q.1) q.2 ∧
      onLine (inAxis q.1) (inPoint q.1) q.2} ≤ Fintype.card L := by
  let A := {q : L × Site d // onLine (outAxis q.1) (outPoint q.1) q.2 ∧
    onLine (inAxis q.1) (inPoint q.1) q.2}
  let f : A → L := fun q => q.1.1
  have hf : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    have h : u.val.1 = v.val.1 := he
    have hv₁ := v.property.1
    have hv₂ := v.property.2
    rw [← h] at hv₁ hv₂
    exact Prod.ext h (transverse_link_intersection_unique (haxis _) _ _ _ _ u.property.1 u.property.2 hv₁ hv₂)
  simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf

end LorentzMirror.Escape.RootLate
