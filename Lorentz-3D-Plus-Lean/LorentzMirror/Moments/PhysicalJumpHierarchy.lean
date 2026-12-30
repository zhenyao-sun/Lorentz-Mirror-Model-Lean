import LorentzMirror.Moments.RecursiveJumpWitness
import LorentzMirror.Escape.Retention.PhysicalTileHierarchy

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}
variable {e : V.Jump ω core}

namespace RouteSection

/-- Device-independent integer indices of the physical tiles visited
by a section, at a fixed physical tile side. -/
noncomputable def visitedTiles (p : V.RouteSection ω core e) (anchor : Site d) (w : ℤ) :
    Finset (Site d) := by
  classical
  exact (Finset.range (p.length + 1)).image (fun j => latticeCellIndex anchor w (p.site j))

theorem mem_visitedTiles (p : V.RouteSection ω core e) (anchor : Site d) (w : ℤ)
    {t : Site d} : t ∈ p.visitedTiles anchor w ↔
      ∃ j ≤ p.length, latticeCellIndex anchor w (p.site j) = t := by
  classical
  simp [visitedTiles, Finset.mem_image]

theorem visitedTiles_card_le (p : V.RouteSection ω core e) (anchor : Site d)
    {w s : ℤ} (hw : 0 < w) (hs : s ≤ w) (hp : p.HasDiameter s) :
    (p.visitedTiles anchor w).card ≤ 3 ^ d := by
  apply visited_lattice_cells_card anchor w hw _ p.site 0 (by simp)
  intro a ha b hb i
  exact (hp.1 b (by simpa using hb) a (by simpa using ha) i).trans hs

/-- The actual bad-child labels in all parent tiles visited by a
section. The parent track uses the same physical anchor and scale. -/
noncomputable def visitedBadChildren (p : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop) (w : ℤ) :
    Finset (Site d) := by
  classical
  exact (p.visitedTiles anchor (w * b)).biUnion fun t =>
    (Retention.physicalChildren b t).filter (fun y => ¬ Retention.physicalChildTest b top base depth y)

theorem visitedBadChildren_card_le (p : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop) (roots : Finset (Site d))
    (hb : 0 < b) (hroot : ∀ x ∈ roots, Retention.physicalTileGood b base top x)
    {s w : ℤ} (hw : 0 < w) (hs : s ≤ w * b) (hp : p.HasDiameter s)
    (retained : p.visitedTiles anchor (w * b) ⊆ Retention.physicalTileFrontier b top base roots depth) :
    (p.visitedBadChildren anchor b depth top base w).card ≤ 3 ^ d := by
  classical
  unfold visitedBadChildren
  calc
    _ ≤ ∑ t ∈ p.visitedTiles anchor (w * b),
      ((Retention.physicalChildren b t).filter (fun y => ¬ Retention.physicalChildTest b top base depth y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ p.visitedTiles anchor (w * b), 1 :=
      Finset.sum_le_sum fun t ht =>
        Retention.physicalTileFrontier_oneBad hb base roots hroot depth t (retained ht)
    _ ≤ _ := by
      simpa using p.visitedTiles_card_le anchor
        (show 0 < w * (b : ℤ) from mul_pos hw (by exact_mod_cast hb)) hs hp

/-- The physical lower edge of a tile along one coordinate axis. -/
def tileLower (anchor : Site d) (w : ℤ) (tile : Site d) (i : Fin d) : ℤ :=
  anchor i + tile i * w

private theorem tile_axis_bounds (anchor : Site d) (w : ℤ) (hw : 0 < w) (x : Site d) (i : Fin d) :
    tileLower anchor w (latticeCellIndex anchor w x) i ≤ x i ∧
      x i ≤ tileLower anchor w (latticeCellIndex anchor w x) i + w - 1 := by
  have hl := Int.ediv_mul_le (x i - anchor i) hw.ne'
  have hr := Int.lt_ediv_add_one_mul_self (x i - anchor i) hw
  unfold tileLower latticeCellIndex
  rw [add_mul, one_mul] at hr
  omega

/-- Project the actual bad child tiles to signed coordinate intervals.
There is one label per bad child, with no multiplicity from the
number of route visits to its parent. -/
noncomputable def physicalHoleProjection (anchor : Site d) (w : ℤ) (bad : Finset (Site d)) :
    HoleProjection d bad.card where
  lower i positive k :=
    let t := (Fintype.equivFin bad).symm (Fin.cast (Fintype.card_coe bad).symm k)
    let x := tileLower anchor w t.val i
    if positive then x else -(x + w - 1)
  upper i positive k :=
    let t := (Fintype.equivFin bad).symm (Fin.cast (Fintype.card_coe bad).symm k)
    let x := tileLower anchor w t.val i
    if positive then x + w - 1 else -x

theorem physicalHoleProjection_width (anchor : Site d) (w : ℤ) (bad : Finset (Site d))
    (i : Fin d) (positive : Bool) (k : Fin bad.card) :
    (physicalHoleProjection anchor w bad).upper i positive k ≤
      (physicalHoleProjection anchor w bad).lower i positive k + w := by
  cases positive <;> simp [physicalHoleProjection] <;> omega

theorem avoidsProjection_not_bad (p : V.RouteSection ω core e) (anchor : Site d)
    {w : ℤ} (hw : 0 < w) (bad : Finset (Site d)) {i : Fin d} {b : Bool}
    (havoid : p.AvoidsProjection (physicalHoleProjection anchor w bad) i b) :
    ∀ x ∈ p.visitedTiles anchor w, x ∉ bad := by
  classical
  intro x hx hx'
  obtain ⟨j, hj, he⟩ := (p.mem_visitedTiles anchor w).mp hx
  let f := Fintype.equivFin bad
  let k : Fin bad.card := Fin.cast (Fintype.card_coe bad) (f ⟨x, hx'⟩)
  have ht : (f.symm (Fin.cast (Fintype.card_coe bad).symm k)).val = x := by simp [k, f]
  have hs := tile_axis_bounds anchor w hw (p.site j) i
  rw [he] at hs
  dsimp only [f] at ht
  have ha := havoid j hj k
  cases b
  · simp only [physicalHoleProjection, ht, signedAxis, Bool.false_eq_true, ite_false] at ha
    omega
  · simp only [physicalHoleProjection, ht, signedAxis, ite_true] at ha
    omega

private theorem tileParent_latticeCellIndex (anchor x : Site d) (b : ℕ) {w : ℤ} (hw : 0 < w) :
    Retention.tileParent b (latticeCellIndex anchor w x) = latticeCellIndex anchor (w * b) x := by
  funext i
  change (x i - anchor i) / w / (b : ℤ) = (x i - anchor i) / (w * (b : ℤ))
  exact Int.ediv_ediv_of_nonneg hw.le

/-- Avoiding the actual bad-child projections promotes each child
section to the next physical frontier. The finer tile containing
each visited site has the same parent as its coarser tile. -/
theorem retainedChild_of_avoidance (p q : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop)
    (roots : Finset (Site d)) (hb : 0 < b) {w : ℤ} (hw : 0 < w)
    (hsub : q.Subsection p)
    (retained : p.visitedTiles anchor (w * b) ⊆ Retention.physicalTileFrontier b top base roots depth)
    {i : Fin d} {positive : Bool}
    (avoids : q.AvoidsProjection (physicalHoleProjection anchor w
      (p.visitedBadChildren anchor b depth top base w)) i positive) :
    q.visitedTiles anchor w ⊆ Retention.physicalTileFrontier b top base roots (depth + 1) := by
  classical
  intro t ht
  obtain ⟨j, hj, hu⟩ := (q.mem_visitedTiles anchor w).mp ht
  obtain ⟨k, hk, hq⟩ := RouteSection.site_eq_on_subsection hsub hj
  have hcoarse : Retention.tileParent b t = latticeCellIndex anchor (w * b) (p.site k) := by
    rw [← hu, tileParent_latticeCellIndex anchor _ b hw, hq]
  have hparent : Retention.tileParent b t ∈ p.visitedTiles anchor (w * b) :=
    (p.mem_visitedTiles anchor (w * b)).mpr ⟨k, hk, hcoarse.symm⟩
  change t ∈ Retention.retainedTileChildren b (Retention.physicalTileFrontier b top base roots depth)
    (Retention.physicalChildTest b top base depth)
  refine (Retention.mem_retainedTileChildren hb _ _ _).mpr ⟨retained hparent, ?_⟩
  by_contra! hn
  have hb' : t ∈ p.visitedBadChildren anchor b depth top base w :=
    Finset.mem_biUnion.mpr ⟨_, hparent, Finset.mem_filter.mpr
      ⟨(Retention.mem_physicalChildren hb _ _).mpr rfl, hn⟩⟩
  exact (q.avoidsProjection_not_bad anchor hw _ avoids t ht) hb'

/-- One physical refinement of a retained jump section, with at most
one hole projected from each visited parent cube. Both children lie
entirely in the next retained frontier. -/
theorem refine_retained_section (p : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop)
    (roots : Finset (Site d)) (hb : 0 < b)
    (hroot : ∀ x ∈ roots, Retention.physicalTileGood b base top x)
    {w s t : ℤ} (hw : 0 < w) (ht : 0 < t) (htw : t ≤ 3 * w) (hsp : s ≤ w * b)
    (hspan : (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ s)
    (hp : p.HasDiameter s)
    (retained : p.visitedTiles anchor (w * b) ⊆ Retention.physicalTileFrontier b top base roots depth) :
    ∃ q r : V.RouteSection ω core e, q.Subsection p ∧ r.Subsection p ∧
      q.SiteDisjoint r ∧ q.HasDiameter t ∧ r.HasDiameter t ∧
      q.visitedTiles anchor w ⊆ Retention.physicalTileFrontier b top base roots (depth + 1) ∧
      r.visitedTiles anchor w ⊆ Retention.physicalTileFrontier b top base roots (depth + 1) := by
  classical
  let holes := p.visitedBadChildren anchor b depth top base w
  have hcount : holes.card ≤ 3 ^ d :=
    p.visitedBadChildren_card_le anchor b depth top base roots hb hroot hw hsp hp retained
  have hspan' : ((holes.card : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ s := by
    have h : (holes.card : ℤ) ≤ ((3 ^ d : ℕ) : ℤ) := by exact_mod_cast hcount
    have hh := mul_le_mul_of_nonneg_right (add_le_add_left h (1 : ℤ)) (show 0 ≤ 4 * w + 1 by omega)
    exact (add_le_add_left hh (3 * w)).trans hspan
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd, i, positive, hqa, hra⟩ :=
    p.refine_diameter (physicalHoleProjection anchor w holes) hw ht htw hspan'
      (physicalHoleProjection_width anchor w holes) hp
  exact ⟨q, r, hq, hr, hqr, hqd, hrd,
    p.retainedChild_of_avoidance q anchor b depth top base roots (by omega) hw hq retained hqa,
    p.retainedChild_of_avoidance r anchor b depth top base roots (by omega) hw hr retained hra⟩

/-- Iterate slab excision on the actual retained physical tiling.
It produces (2^n) disjoint sections at the base diameter, with
every visited elementary tile retained. -/
theorem retained_jump_leaves (anchor : Site d) (b top : ℕ) (base : Site d → Prop)
    (roots : Finset (Site d)) (hb : 0 < b)
    (hroot : ∀ x ∈ roots, Retention.physicalTileGood b base top x)
    (w diameter : ℕ → ℤ) (hw : ∀ n, 0 < w n)
    (hscale : ∀ n, w (n + 1) = w n * b)
    (hd : ∀ n, 0 < diameter n) (hfit : ∀ n, diameter n ≤ w n)
    (hspan : ∀ n, (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w n + 1) + 3 * w n ≤ diameter (n + 1))
    (n : ℕ) (hn : n ≤ top) (p : V.RouteSection ω core e) (hp : p.HasDiameter (diameter n))
    (hret : p.visitedTiles anchor (w n) ⊆ Retention.physicalTileFrontier b top base roots (top - n)) :
    ∃ leaves : SlabLeaves n → V.RouteSection ω core e,
      (∀ a, (leaves a).Subsection p ∧ (leaves a).HasDiameter (diameter 0) ∧
        (leaves a).visitedTiles anchor (w 0) ⊆ Retention.physicalTileFrontier b top base roots top) ∧
      Pairwise (fun a b => (leaves a).SiteDisjoint (leaves b)) := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p, fun _ => ⟨⟨le_rfl, le_rfl⟩, hp, by simpa using hret⟩, ?_⟩
    intro a b hne
    exact False.elim (hne (@Subsingleton.elim PUnit _ a b))
  | succ n ih =>
    rw [hscale] at hret
    have hfit' := hfit (n + 1)
    rw [hscale] at hfit'
    obtain ⟨q, r, hq, hr, hsep, hqd, hrd, hqret, hrret⟩ :=
      p.refine_retained_section anchor b (top - (n + 1)) top base roots hb hroot
        (hw n) (hd n) (by linarith only [hfit n, hw n]) hfit' (hspan n) hp hret
    rw [show top - (n + 1) + 1 = top - n by omega] at hqret hrret
    obtain ⟨l, hl, hld⟩ := ih (by omega) q hqd hqret
    obtain ⟨r', hr', hrd'⟩ := ih (by omega) r hrd hrret
    let leaves (a : SlabLeaves (n + 1)) := if a.1 then r' a.2 else l a.2
    refine ⟨leaves, ?_, ?_⟩
    · rintro ⟨side, a⟩
      cases side
      · exact ⟨RouteSection.subsection_trans (hl a).1 hq, (hl a).2⟩
      · exact ⟨RouteSection.subsection_trans (hr' a).1 hr, (hr' a).2⟩
    · rintro ⟨side, a⟩ ⟨side', a'⟩ hne
      cases side <;> cases side'
      · exact hld (fun h => hne (congrArg (fun x => (false, x)) h))
      · exact RouteSection.siteDisjoint_of_subsections hsep (hl a).1 (hr' a').1
      · intro u hu v hv he
        exact (RouteSection.siteDisjoint_of_subsections hsep (hl a').1 (hr' a).1) v hv u hu he.symm
      · exact hrd' (fun h => hne (congrArg (fun x => (true, x)) h))

end RouteSection
end LorentzMirror.Moments.CutVolume
