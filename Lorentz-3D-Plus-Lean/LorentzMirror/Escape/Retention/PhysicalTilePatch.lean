import LorentzMirror.Escape.Retention.PhysicalTiling

namespace LorentzMirror.Retention

open SimpleGraph CurrentLevel
open scoped Classical BigOperators

/-- Choose an orientation independently on each physical tile edge. -/
noncomputable def reorientedTileLevel {d : ℕ} (parents : Finset (Site d))
    (flip : (tileCurrentLevel parents).Edge → Bool) : CurrentLevel :=
  { tileCurrentLevel parents with
    tail := fun e => if flip e then (tileCurrentLevel parents).head e else (tileCurrentLevel parents).tail e
    head := fun e => if flip e then (tileCurrentLevel parents).tail e else (tileCurrentLevel parents).head e }

/-- Construct a two-parent patch directly from the retained physical
tiling. The coarse edge is oriented in its positive coordinate
direction. The hole count uses precisely the one-bad-child rule. -/
noncomputable def physicalTilePatch (b n : ℕ) (hb : 0 < b)
    (parents : Finset (Site (n+3))) (good : Site (n+3) → Prop)
    (flip : (tileCurrentLevel parents).Edge → Bool)
    (e : (reorientedTileLevel parents flip).Edge) (axis : Fin (n+3))
    (hstep : axisStep ((reorientedTileLevel parents flip).tail e).val
      ((reorientedTileLevel parents flip).head e).val axis)
    (hgood : ∀ p ∈ parents, ((physicalChildren b p).filter fun x => ¬good x).card ≤ 1) :
    RectangularPatch (reorientedTileLevel parents flip)
      (tileCurrentLevel (retainedTileChildren b parents good))
      (retainedTileParent hb parents good) b n e := by
  classical
  let s := (reorientedTileLevel parents flip).tail e
  let t := (reorientedTileLevel parents flip).head e
  let frame : Fin (n+3) ≃ Fin (n+3) := Equiv.swap 0 axis
  have ha : frame 0 = axis := Equiv.swap_apply_left _ _
  have hs : axisStep s.val t.val (frame 0) := ha.symm ▸ hstep
  let place := physicalTileChart b n s.val frame
  have hf := physicalTileChart_injective b n s.val frame
  let missing : Finset (Child b n) := Finset.univ.filter (fun x => ¬good (place x))
  have hmiss (x : Child b n) : x ∈ missing ↔ ¬good (place x) := by simp [missing]
  have hside (x : Child b n) := physicalTileChart_side b n hb s.val t.val frame hs x
  have hparent (x : Child b n) : tileParent b (place x) = s.val ∨ tileParent b (place x) = t.val := by
    rcases lt_or_ge x.1.val b with h | h
    · exact Or.inl ((hside x).1.mpr h)
    · exact Or.inr ((hside x).2.mpr h)
  let bad (p : Site (n+3)) := (physicalChildren b p).filter (fun x => ¬good x)
  have hmap (x : Child b n) (hx : x ∈ missing) : place x ∈ bad s.val ∪ bad t.val := by
    have hin (p : Site (n+3)) (hp : tileParent b (place x) = p) : place x ∈ bad p :=
      Finset.mem_filter.mpr ⟨(mem_physicalChildren hb p (place x)).mpr hp,(hmiss x).mp hx⟩
    exact Finset.mem_union.mpr ((hparent x).imp (hin _) (hin _))
  have hcount : missing.card ≤ 2 := by
    have hc := Finset.card_le_card_of_injOn place hmap hf.injOn
    have hu := Finset.card_union_le (bad s.val) (bad t.val)
    have hs' := hgood s.val s.property
    have ht' := hgood t.val t.property
    change (bad s.val).card ≤ 1 at hs'
    change (bad t.val).card ≤ 1 at ht'
    omega
  have hsame (x) (hx : x ∈ missing) (y) (hy : y ∈ missing) (h : sameParent b n x y) : x = y := by
    have uniq (p : ↥parents) (hpx : tileParent b (place x) = p.val)
        (hpy : tileParent b (place y) = p.val) : x = y := by
      have hm (z : Child b n) (hz : z ∈ missing) (h' : tileParent b (place z) = p.val) :
          place z ∈ bad p.val :=
        Finset.mem_filter.mpr ⟨(mem_physicalChildren hb _ _).mpr h',(hmiss _).mp hz⟩
      apply hf
      exact Finset.card_le_one.mp (hgood p.val p.property) _ (hm x hx hpx) _ (hm y hy hpy)
    by_cases hx' : x.1.val < b
    · exact uniq s ((hside x).1.mpr hx') ((hside y).1.mpr (h.mp hx'))
    · exact uniq t ((hside x).2.mpr (le_of_not_gt hx'))
        ((hside y).2.mpr (le_of_not_gt fun hy' => hx' (h.mpr hy')))
  let survives (x : {x // x ∉ missing}) : ↥(retainedTileChildren b parents good) := ⟨place x.val,
    (mem_retainedTileChildren hb parents good _).mpr ⟨by
      rcases hparent x.val with hh | hh
      · rw [hh]; exact s.property
      · rw [hh]; exact t.property,
      Classical.not_not.mp (fun h => x.property ((hmiss _).mpr h))⟩⟩
  let hom : survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) missing →g
      finiteTileGrid (retainedTileChildren b parents good) := {
    toFun := survives
    map_rel' := fun {_ _} h => physicalTileChart_adj b n s.val frame h }
  let emb := EdgeEmbedding.ofGraphHom hom
    (fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he)))
  change RectangularPatch _ _ _ _ _ e
  refine ⟨missing,hcount,hsame,emb,?_,?_,?_⟩
  · intro x
    constructor
    · intro hp
      have hx : tileParent b x.val = s.val := congrArg Subtype.val hp
      obtain ⟨y,hy⟩ := physicalTileChart_cover b n hb s.val t.val x.val frame hs (Or.inl hx)
      have hgoodx := ((mem_retainedTileChildren hb parents good x.val).mp x.property).2
      have hn : y ∉ missing := by
        intro hm
        exact (hmiss y).mp hm (by rwa [show place y = x.val from hy])
      refine ⟨⟨y,hn⟩,(survivingSide_true_iff _).mpr ((hside y).1.mp (hy ▸ hx)),Subtype.ext hy⟩
    · rintro ⟨y,hy,rfl⟩
      exact Subtype.ext ((hside y.val).1.mpr ((survivingSide_true_iff y).mp hy))
  · intro x
    constructor
    · intro hp
      have hx : tileParent b x.val = t.val := congrArg Subtype.val hp
      obtain ⟨y,hy⟩ := physicalTileChart_cover b n hb s.val t.val x.val frame hs (Or.inr hx)
      have hgoodx := ((mem_retainedTileChildren hb parents good x.val).mp x.property).2
      have hn : y ∉ missing := by
        intro hm
        exact (hmiss y).mp hm (by rwa [show place y = x.val from hy])
      refine ⟨⟨y,hn⟩,(survivingSide_false_iff _).mpr ((hside y).2.mp (hy ▸ hx)),Subtype.ext hy⟩
    · rintro ⟨y,hy,rfl⟩
      exact Subtype.ext ((hside y.val).2.mpr ((survivingSide_false_iff y).mp hy))
  · intro y
    exact (hparent y.val).imp Subtype.ext Subtype.ext

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open SimpleGraph CurrentLevel
open scoped Classical

private theorem tileEdge_adj {d : ℕ} (s : Finset (Site d)) (e : (tileCurrentLevel s).Edge) :
    (tileGrid d).Adj ((tileCurrentLevel s).tail e).val ((tileCurrentLevel s).head e).val := by
  change (finiteTileGrid s).Adj (SimpleGraphCurrent.edgeTail _ e) (SimpleGraphCurrent.edgeHead _ e)
  let f : (finiteTileGrid s).edgeSet := e
  have he : s(SimpleGraphCurrent.edgeTail (finiteTileGrid s) f,
      SimpleGraphCurrent.edgeHead (finiteTileGrid s) f) ∈ (finiteTileGrid s).edgeSet :=
    (SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) f).symm ▸ f.property
  exact (SimpleGraph.mem_edgeSet (finiteTileGrid s)).mp he

/-- Orient the coarse tiling in the positive coordinate direction on
each edge. This changes no incidence or neighbor relation. -/
noncomputable def physicalTileFlip {d : ℕ} (s : Finset (Site d)) (e : (tileCurrentLevel s).Edge) : Bool :=
  decide (¬∃ a, axisStep ((tileCurrentLevel s).tail e).val ((tileCurrentLevel s).head e).val a)

noncomputable def positiveTileLevel {d : ℕ} (s : Finset (Site d)) : CurrentLevel :=
  reorientedTileLevel s (physicalTileFlip s)

theorem positiveTileLevel_axis {d : ℕ} (s : Finset (Site d)) (e : (positiveTileLevel s).Edge) :
    ∃ a, axisStep ((positiveTileLevel s).tail e).val ((positiveTileLevel s).head e).val a := by
  have h := tileEdge_adj s e
  by_cases hp : ∃ a, axisStep ((tileCurrentLevel s).tail e).val ((tileCurrentLevel s).head e).val a
  · simpa [positiveTileLevel,reorientedTileLevel,physicalTileFlip,hp] using hp
  · have hr : ∃ a, axisStep ((tileCurrentLevel s).head e).val ((tileCurrentLevel s).tail e).val a := by
      obtain ⟨a,h | h⟩ := h
      · exact (hp ⟨a,h⟩).elim
      · exact ⟨a,h⟩
    simpa [positiveTileLevel,reorientedTileLevel,physicalTileFlip,hp] using hr

theorem positiveTileLevel_incidence_le {d : ℕ} (s : Finset (Site d)) (x : ↥s) :
    (Finset.univ.filter (fun e : (positiveTileLevel s).Edge =>
      x = (positiveTileLevel s).tail e ∨ x = (positiveTileLevel s).head e)).card ≤ 2*d := by
  refine (Finset.card_le_card ?_).trans (tileCurrentLevel_incidence_le s x)
  intro e he
  have h := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change (x = (if physicalTileFlip s e then (tileCurrentLevel s).head e else (tileCurrentLevel s).tail e) ∨
    x = (if physicalTileFlip s e then (tileCurrentLevel s).tail e else (tileCurrentLevel s).head e)) at h
  cases hf : physicalTileFlip s e
  · simpa [hf] using h
  · simpa [hf,or_comm] using h

/-- Actual simultaneous refinement across two levels of the retained
physical tiling. Every local patch is constructed from its parent
coordinate pair and the one-bad-child test. -/
noncomputable def physicalTileRefinement (b n : ℕ) (hb : 3 ≤ b)
    (parents : Finset (Site (n+3))) (good : Site (n+3) → Prop)
    (hgood : ∀ p ∈ parents, ((physicalChildren b p).filter fun x => ¬good x).card ≤ 1) :
    Refinement (positiveTileLevel parents)
      (tileCurrentLevel (retainedTileChildren b parents good))
      (retainedTileParent (by omega) parents good) (2*(n+3))
      ((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) :=
  rectangularRefinement _ _ _ b n _ hb
    (fun e => physicalTilePatch b n (by omega) parents good (physicalTileFlip parents) e
      (positiveTileLevel_axis parents e).choose (positiveTileLevel_axis parents e).choose_spec hgood)
    (positiveTileLevel_incidence_le parents)

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical

/-- Identity on the physical vertices and edges, changing only
the signs of currents on edges with a different orientation. -/
noncomputable def tileReorientationEmbedding {d : ℕ} (s : Finset (Site d)) :
    EdgeEmbedding (tileCurrentLevel s) (positiveTileLevel s) where
  vertex := Function.Embedding.refl _
  edge := Function.Embedding.refl _
  aligned e := !(physicalTileFlip s e)
  tail_eq e := by
    change (if physicalTileFlip s e then (tileCurrentLevel s).head e else (tileCurrentLevel s).tail e) =
      (if !(physicalTileFlip s e) then (tileCurrentLevel s).tail e else (tileCurrentLevel s).head e)
    cases he : physicalTileFlip s e <;> simp [he]
  head_eq e := by
    change (if physicalTileFlip s e then (tileCurrentLevel s).tail e else (tileCurrentLevel s).head e) =
      (if !(physicalTileFlip s e) then (tileCurrentLevel s).head e else (tileCurrentLevel s).tail e)
    cases he : physicalTileFlip s e <;> simp [he]

/-- The composition-ready physical refinement uses the same positive
orientation on both levels. -/
noncomputable def physicalTileRefinementPositive (b n : ℕ) (hb : 3 ≤ b)
    (parents : Finset (Site (n+3))) (good : Site (n+3) → Prop)
    (hgood : ∀ p ∈ parents, ((physicalChildren b p).filter fun x => ¬good x).card ≤ 1) :
    Refinement (positiveTileLevel parents)
      (positiveTileLevel (retainedTileChildren b parents good))
      (retainedTileParent (by omega) parents good) (2*(n+3))
      ((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) := by
  let R := physicalTileRefinement b n hb parents good hgood
  let E := tileReorientationEmbedding (retainedTileChildren b parents good)
  refine ⟨fun e => E.extend (R.transfer e),?_,?_,?_⟩
  · intro e x
    have hx := E.divergence_extend_at (R.transfer e) x
    exact hx.trans (R.transfersDivergence e x)
  · intro e
    exact (E.energy_extend (R.transfer e)).le.trans (R.energyBound e)
  · intro f
    have he (e : (positiveTileLevel parents).Edge) :
        E.extend (R.transfer e) f = 0 ↔ R.transfer e f = 0 :=
      E.extend_at_edge_eq_zero_iff (R.transfer e) f
    refine (Finset.card_le_card ?_).trans (R.overlapBound f)
    intro e h
    have hn := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hz => hn ((he e).mpr hz)⟩

end LorentzMirror.Retention
