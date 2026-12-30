import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

namespace LorentzMirror.Retention

/-- A path from the inside to the outside of a set includes a directed
crossing from the inside to the outside. -/
theorem cross_of_path {V : Type*} {Adj : V → V → Prop} {S : Set V} {a b : V}
    (h : Relation.ReflTransGen Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, Adj x y := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail c b hpath hlast ih =>
    by_cases hc : c ∈ S
    · exact ⟨c, hc, b, hb, hlast⟩
    · exact ih hc

/-- A nonempty bipartite cut either contains two vertex-disjoint crossings
or all its crossings share a common endpoint. -/
theorem disjoint_crossings_or_center {V : Type*} {Adj : V → V → Prop} (S : Set V)
    (h : ∃ x ∈ S, ∃ y ∉ S, Adj x y) :
    (∃ x₁ ∈ S, ∃ y₁ ∉ S, ∃ x₂ ∈ S, ∃ y₂ ∉ S,
      Adj x₁ y₁ ∧ Adj x₂ y₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂) ∨
        ∃ c, ∀ x ∈ S, ∀ y ∉ S, Adj x y → x = c ∨ y = c := by
  classical
  by_cases hdis : ∃ x₁ ∈ S, ∃ y₁ ∉ S, ∃ x₂ ∈ S, ∃ y₂ ∉ S,
      Adj x₁ y₁ ∧ Adj x₂ y₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂
  · exact Or.inl hdis
  right
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  by_cases hc : ∀ a ∈ S, ∀ b ∉ S, Adj a b → a = x
  · exact ⟨x, fun a ha b hb hab => Or.inl (hc a ha b hb hab)⟩
  · push Not at hc
    obtain ⟨a, ha, b, hb, hab, hax⟩ := hc
    have hby : b = y := by
      by_contra hne
      exact hdis ⟨a, ha, b, hb, x, hx, y, hy, hab, hxy, hax, hne⟩
    subst b
    refine ⟨y, fun c hc d hd hcd => Or.inr ?_⟩
    by_contra hdy
    by_cases hcx : c = x
    · exact hdis ⟨a, ha, y, hy, c, hc, d, hd, hab, hcd, hax.trans_eq hcx.symm, Ne.symm hdy⟩
    · exact hdis ⟨c, hc, d, hd, x, hx, y, hy, hcd, hxy, hcx, hdy⟩

/-- In a graph connected after deletion of a single vertex, every cut with
at least two vertices on each side admits two vertex-disjoint crossings.
These crossings certify the non-overlap of the two child witnesses. -/
theorem exists_disjoint_crossings {V : Type*} {Adj : V → V → Prop} (S : Set V)
    (hpaths : ∀ c (x y : {v : V // v ≠ c}),
      Relation.ReflTransGen (fun a b : {v : V // v ≠ c} => Adj a.val b.val) x y)
    (hinside : ∀ c : V, ∃ x ∈ S, x ≠ c) (houtside : ∀ c : V, ∃ y ∉ S, y ≠ c)
    (hV : Nonempty V) :
    ∃ x₁ ∈ S, ∃ y₁ ∉ S, ∃ x₂ ∈ S, ∃ y₂ ∉ S,
      Adj x₁ y₁ ∧ Adj x₂ y₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  have cross (c : V) : ∃ a ∈ S, ∃ b ∉ S, Adj a b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨x, hx, hxc⟩ := hinside c
    obtain ⟨y, hy, hyc⟩ := houtside c
    obtain ⟨a, ha, b, hb, hab⟩ :=
      cross_of_path (S := {v : {v : V // v ≠ c} | v.val ∈ S})
        (hpaths c ⟨x, hxc⟩ ⟨y, hyc⟩) hx hy
    exact ⟨a.val, ha, b.val, hb, hab, a.property, b.property⟩
  obtain ⟨c⟩ := hV
  have hc : ∃ a ∈ S, ∃ b ∉ S, Adj a b := by
    obtain ⟨a, ha, b, hb, hab, _, _⟩ := cross c
    exact ⟨a, ha, b, hb, hab⟩
  rcases disjoint_crossings_or_center S hc with h | ⟨c, hc⟩
  · exact h
  · obtain ⟨a, ha, b, hb, hab, hac, hbc⟩ := cross c
    exact ((hc a ha b hb hab).elim hac hbc).elim

end LorentzMirror.Retention
