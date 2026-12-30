import LorentzMirror.Escape.Retention.GridDetours
import LorentzMirror.Escape.Retention.CutWitnesses

namespace LorentzMirror.Retention

open SimpleGraph

/-- After omitting at most one child, each cut of a retained rectangle with at
least two children on either side has two vertex-disjoint crossings. This is
the local separation used to choose the two child pairs at a bad parent. -/
theorem rectangularCut_disjoint_crossings (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (missing : Finset (Fin a × GridCoordinates b (n + 2))) (hm : missing.card ≤ 1)
    (cut : Set {x : Fin a × GridCoordinates b (n+2) // x ∉ missing})
    (hgood : ∀ c, ∃ x ∈ cut, x ≠ c) (hbad : ∀ c, ∃ x ∉ cut, x ≠ c)
    (hne : Nonempty {x : Fin a × GridCoordinates b (n+2) // x ∉ missing}) :
    ∃ x₁ ∈ cut, ∃ y₁ ∉ cut, ∃ x₂ ∈ cut, ∃ y₂ ∉ cut,
      let G := pathGraph a □ gridCoordinatesGraph b (n+2)
      G.Adj x₁.val y₁.val ∧ G.Adj x₂.val y₂.val ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  let G := pathGraph a □ gridCoordinatesGraph b (n+2)
  let Keep := {x : Fin a × GridCoordinates b (n+2) // x ∉ missing}
  have hpaths (c : Keep) (x y : {v : Keep // v ≠ c}) :
      Relation.ReflTransGen (fun u v : {v : Keep // v ≠ c} => G.Adj u.val.val v.val.val) x y := by
    let forbidden := insert c.val missing
    have hc : c.val ∉ missing := c.property
    have hf : forbidden.card ≤ 2 := by
      rw [show forbidden = insert c.val missing from rfl, Finset.card_insert_of_notMem hc]
      omega
    have lifted (z : {v : Keep // v ≠ c}) : z.val.val ∉ forbidden := by
      simp only [forbidden, Finset.mem_insert, not_or]
      exact ⟨fun he => z.property (Subtype.ext he), z.val.property⟩
    let K := G.induce {z | z ∉ forbidden}
    let xx : {z // z ∉ forbidden} := ⟨x.val.val, lifted x⟩
    let yy : {z // z ∉ forbidden} := ⟨y.val.val, lifted y⟩
    obtain ⟨w, _⟩ := rectangularGrid_delete_two_walk_bound a b n ha hb forbidden hf xx yy
    let f (z : {z // z ∉ forbidden}) : {v : Keep // v ≠ c} :=
      ⟨⟨z.val, fun hz => z.property (Finset.mem_insert_of_mem hz)⟩,
        fun he => z.property (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val he)))⟩
    have liftWalk {u v : {z // z ∉ forbidden}} (w : K.Walk u v) :
        Relation.ReflTransGen (fun u v : {v : Keep // v ≠ c} => G.Adj u.val.val v.val.val)
          (f u) (f v) := by
      induction w with
      | nil => exact .refl
      | @cons u z v had _ ih =>
        have he : G.Adj (f u).val.val (f z).val.val := had
        exact ih.head he
    have h := liftWalk w
    have hx : f xx = x := Subtype.ext (Subtype.ext rfl)
    have hy : f yy = y := Subtype.ext (Subtype.ext rfl)
    rwa [hx, hy] at h
  exact exists_disjoint_crossings cut hpaths hgood hbad hne

end LorentzMirror.Retention
