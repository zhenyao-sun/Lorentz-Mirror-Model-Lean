import LorentzMirror.Escape.Retention.RectangularCut
import LorentzMirror.Escape.Retention.CorrectedChildGrid

namespace LorentzMirror.Retention

open SimpleGraph

/-- Select two disjoint adjacent bad-good child pairs. The good
endpoints stay connected to the given good parent through good
children, so the same paths are available for the current. The
rectangle has already omitted the possible hole of the good parent. -/
theorem rectangularCut_bad_good_pairs (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (missing : Finset (Fin a × GridCoordinates b (n+2))) (hm : missing.card ≤ 1)
    (good : {x : Fin a × GridCoordinates b (n+2) // x ∉ missing} → Prop)
    (root : {x : Fin a × GridCoordinates b (n+2) // x ∉ missing}) (hroot : good root)
    (goodSecond : {x : Fin a × GridCoordinates b (n+2) // x ∉ missing})
    (badFirst badSecond : {x : Fin a × GridCoordinates b (n+2) // x ∉ missing})
    (hgoodNe : root ≠ goodSecond) (hbadNe : badFirst ≠ badSecond)
    (hbadFirst : ¬good badFirst) (hbadSecond : ¬good badSecond)
    (hsecond : Relation.ReflTransGen
      (fun x y => (pathGraph a □ gridCoordinatesGraph b (n+2)).Adj x.val y.val ∧ good y)
      root goodSecond) :
    ∃ x₁ y₁ x₂ y₂,
      let G := pathGraph a □ gridCoordinatesGraph b (n+2)
      let reachable := Relation.ReflTransGen (fun x y => G.Adj x.val y.val ∧ good y) root
      reachable x₁ ∧ good x₁ ∧ ¬good y₁ ∧ G.Adj x₁.val y₁.val ∧
      reachable x₂ ∧ good x₂ ∧ ¬good y₂ ∧ G.Adj x₂.val y₂.val ∧
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  let V := {x : Fin a × GridCoordinates b (n+2) // x ∉ missing}
  let G := pathGraph a □ gridCoordinatesGraph b (n+2)
  let AdjGood (x y : V) := G.Adj x.val y.val ∧ good y
  let C : Set V := {x | Relation.ReflTransGen AdjGood root x}
  have hmem (x : V) (hx : x ∈ C) : good x := by
    induction hx with
    | refl => exact hroot
    | tail _ hlast _ => exact hlast.2
  have hinside (c : V) : ∃ x ∈ C, x ≠ c := by
    by_cases h : root = c
    · exact ⟨goodSecond,hsecond,fun he => hgoodNe (h.trans he.symm)⟩
    · exact ⟨root,.refl,h⟩
  have houtside (c : V) : ∃ x ∉ C, x ≠ c := by
    by_cases h : badFirst = c
    · exact ⟨badSecond,fun hx => hbadSecond (hmem _ hx),fun he => hbadNe (h.trans he.symm)⟩
    · exact ⟨badFirst,fun hx => hbadFirst (hmem _ hx),h⟩
  have hcross (x y : V) (hx : x ∈ C) (hy : y ∉ C) (hxy : G.Adj x.val y.val) : ¬good y := by
    intro hg
    exact hy (Relation.ReflTransGen.tail hx ⟨hxy,hg⟩)
  obtain ⟨x₁,hx₁,y₁,hy₁,x₂,hx₂,y₂,hy₂,h₁,h₂,hx,hy⟩ :=
    rectangularCut_disjoint_crossings a b n ha hb missing hm C hinside houtside ⟨root⟩
  exact ⟨x₁,y₁,x₂,y₂,hx₁,hmem _ hx₁,hcross _ _ hx₁ hy₁ h₁,h₁,
    hx₂,hmem _ hx₂,hcross _ _ hx₂ hy₂ h₂,h₂,hx,hy⟩

/-- In an actual joined child grid, two surviving children on the
good side suffice to anchor the two disjoint recursive pairs. The
good-side paths used to obtain the pairs are constructed here. -/
theorem joinedChildGrid_bad_good_pairs (b n : ℕ) (hb : 3 ≤ b)
    (missing : Finset (Child b n)) (hm : missing.card ≤ 1) (left : Bool)
    (good : {x : Child b n // x ∉ missing} → Prop)
    (hgood : ∀ x ∈ survivingSide b n missing left, good x)
    (root second : ↥(survivingSide b n missing left)) (hne : root ≠ second)
    (badFirst badSecond : {x : Child b n // x ∉ missing})
    (hbadNe : badFirst ≠ badSecond) (hbadFirst : ¬good badFirst) (hbadSecond : ¬good badSecond) :
    ∃ x₁ y₁ x₂ y₂,
      let G := pathGraph (2*b) □ gridCoordinatesGraph b (n+2)
      let reachable := Relation.ReflTransGen (fun x y => G.Adj x.val y.val ∧ good y) root.val
      reachable x₁ ∧ good x₁ ∧ ¬good y₁ ∧ G.Adj x₁.val y₁.val ∧
      reachable x₂ ∧ good x₂ ∧ ¬good y₂ ∧ G.Adj x₂.val y₂.val ∧
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  apply rectangularCut_bad_good_pairs (2*b) b n (by omega) (by omega) missing hm good
    root.val (hgood _ root.property) second.val badFirst badSecond
    (fun he => hne (Subtype.ext he)) hbadNe hbadFirst hbadSecond
  have hp := survivingSide_reachable b n missing left hb (by omega) root second
  exact hp.lift Subtype.val (fun _ y hy => ⟨hy,hgood _ y.property⟩)

end LorentzMirror.Retention
