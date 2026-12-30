import LorentzMirror.Moments.ProjectionCongestion
import LorentzMirror.Escape.Retention.CorrectedChildGrid

namespace LorentzMirror.Moments

open LorentzMirror.Retention SimpleGraph LorentzMirror.Retention.CurrentLevel
open scoped Classical

/-- The actual good children of adjacent parents form a connected
two-parent patch. Within either single parent the corresponding
good children are also connected without using the other parent. -/
theorem physicalChildren_pair_reachable (b n : ℕ) (hb : 3 ≤ b)
    (s t : Site (n + 3)) (frame : Fin (n + 3) ≃ Fin (n + 3))
    (hstep : axisStep s t (frame 0)) (good : Site (n + 3) → Prop)
    (hs : ((physicalChildren b s).filter (fun x => ¬good x)).card ≤ 1)
    (ht : ((physicalChildren b t).filter (fun x => ¬good x)).card ≤ 1) :
    let g := tileGrid (n + 3)
    let valid (x : Site (n + 3)) := tileParent b x = s ∨ tileParent b x = t
    (∀ x y, valid x → valid y → good x → good y →
      Relation.ReflTransGen (fun u v => g.Adj u v ∧ good v ∧ valid v) x y) ∧
    (∀ p, p = s ∨ p = t → ∀ x y, tileParent b x = p → tileParent b y = p →
      good x → good y →
      Relation.ReflTransGen (fun u v => g.Adj u v ∧ good v ∧ tileParent b v = p) x y) := by
  intro g valid
  have hb' : 0 < b := by omega
  let place := physicalTileChart b n s frame
  let missing := (Finset.univ : Finset (Child b n)).filter fun x => ¬good (place x)
  have hmiss (x : Child b n) : x ∈ missing ↔ ¬good (place x) := by simp [missing]
  have hside (x : Child b n) := physicalTileChart_side b n hb' s t frame hstep x
  have hpar (x : Child b n) : valid (place x) := by
    rcases lt_or_ge x.1.val b with h | h
    · exact Or.inl ((hside x).1.mpr h)
    · exact Or.inr ((hside x).2.mpr h)
  let bad (p : Site (n + 3)) := (physicalChildren b p).filter fun x => ¬good x
  have hcount : missing.card ≤ 2 := by
    have hf : Set.MapsTo place ↑missing ↑(bad s ∪ bad t) := by
      intro x hx
      have hm := (hmiss x).mp hx
      have hp (p : Site (n + 3)) (hp : tileParent b (place x) = p) : place x ∈ bad p :=
        Finset.mem_filter.mpr ⟨(mem_physicalChildren hb' _ _).mpr hp, hm⟩
      exact Finset.mem_union.mpr ((hpar x).imp (hp s) (hp t))
    have h₁ := Finset.card_le_card_of_injOn place hf (physicalTileChart_injective b n s frame).injOn
    have h₂ := Finset.card_union_le (bad s) (bad t)
    change (bad s).card ≤ 1 at hs
    change (bad t).card ≤ 1 at ht
    omega
  let H := survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) missing
  have liftSite (x : Site (n + 3)) (hx : valid x) (hg : good x) :
      ∃ u : {z : Child b n // z ∉ missing}, place u.val = x := by
    obtain ⟨z, hz⟩ := physicalTileChart_cover b n hb' s t x frame hstep hx
    change place z = x at hz
    exact ⟨⟨z, fun h => (hmiss z).mp h (by rw [hz]; exact hg)⟩, hz⟩
  have adjacent {x y : {z : Child b n // z ∉ missing}} (h : H.Adj x y) :
      (tileGrid (n + 3)).Adj (place x.val) (place y.val) :=
    physicalTileChart_adj b n s frame h
  have reached {x y : {z : Child b n // z ∉ missing}} (w : H.Walk x y) :
      Relation.ReflTransGen (fun u v => g.Adj u v ∧ good v ∧ valid v) (place x.val) (place y.val) := by
    induction w with
    | nil => exact .refl
    | @cons u v w h _ ih =>
      exact ih.head ⟨adjacent h, Classical.not_not.mp (fun hn => v.property ((hmiss _).mpr hn)),
        hpar _⟩
  refine ⟨?_, ?_⟩
  · intro x y hx hy hgx hgy
    obtain ⟨u, hu⟩ := liftSite x hx hgx
    obtain ⟨v, hv⟩ := liftSite y hy hgy
    obtain ⟨w, _⟩ := rectangularGrid_delete_two_walk_bound
      (2 * b) b n (by omega) (by omega) missing hcount u v
    simpa only [hu, hv] using reached w
  · intro p hp x y hx hy hgx hgy
    obtain ⟨u, hu⟩ := liftSite x (hp.imp (hx.trans) (hx.trans)) hgx
    obtain ⟨v, hv⟩ := liftSite y (hp.imp (hy.trans) (hy.trans)) hgy
    have hpu := (congrArg (tileParent b) hu).trans hx
    have hpv := (congrArg (tileParent b) hv).trans hy
    rcases hp with hps | hpt
    · have hu' : u ∈ survivingSide b n missing true :=
        (survivingSide_true_iff _).mpr ((hside _).1.mp (hpu.trans hps))
      have hv' : v ∈ survivingSide b n missing true :=
        (survivingSide_true_iff _).mpr ((hside _).1.mp (hpv.trans hps))
      have hw := survivingSide_reachable b n missing true hb hcount ⟨u, hu'⟩ ⟨v, hv'⟩
      have hlift (a z : ↥(survivingSide b n missing true))
          (h : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj a.val.val z.val.val) :
          g.Adj (place a.val.val) (place z.val.val) ∧ good (place z.val.val) ∧
            tileParent b (place z.val.val) = p :=
        ⟨physicalTileChart_adj b n s frame h,
          Classical.not_not.mp (fun hn => z.val.property ((hmiss _).mpr hn)),
          ((hside _).1.mpr ((survivingSide_true_iff _).mp z.property)).trans hps.symm⟩
      have hpath := hw.lift (p := fun u v => g.Adj u v ∧ good v ∧ tileParent b v = p)
        (fun a => place a.val.val) (fun {_ _} h => hlift _ _ h)
      change Relation.ReflTransGen (fun u v => g.Adj u v ∧ good v ∧ tileParent b v = p)
        (place u.val) (place v.val) at hpath
      rwa [hu, hv] at hpath
    · have hu' : u ∈ survivingSide b n missing false :=
        (survivingSide_false_iff _).mpr ((hside _).2.mp (hpu.trans hpt))
      have hv' : v ∈ survivingSide b n missing false :=
        (survivingSide_false_iff _).mpr ((hside _).2.mp (hpv.trans hpt))
      have hw := survivingSide_reachable b n missing false hb hcount ⟨u, hu'⟩ ⟨v, hv'⟩
      have hlift (a z : ↥(survivingSide b n missing false))
          (h : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj a.val.val z.val.val) :
          g.Adj (place a.val.val) (place z.val.val) ∧ good (place z.val.val) ∧
            tileParent b (place z.val.val) = p :=
        ⟨physicalTileChart_adj b n s frame h,
          Classical.not_not.mp (fun hn => z.val.property ((hmiss _).mpr hn)),
          ((hside _).2.mpr ((survivingSide_false_iff _).mp z.property)).trans hpt.symm⟩
      have hpath := hw.lift (p := fun u v => g.Adj u v ∧ good v ∧ tileParent b v = p)
        (fun a => place a.val.val) (fun {_ _} h => hlift _ _ h)
      change Relation.ReflTransGen (fun u v => g.Adj u v ∧ good v ∧ tileParent b v = p)
        (place u.val) (place v.val) at hpath
      rwa [hu, hv] at hpath

/-- Deleting the possible bad child preserves connectivity inside a
single physical parent. An auxiliary second parent is used only to
chart the rectangle and contributes no step to the walk. -/
theorem physicalChildren_same_reachable (b n : ℕ) (hb : 3 ≤ b)
    (p : Site (n + 3)) (good : Site (n + 3) → Prop)
    (h : ((physicalChildren b p).filter (fun x => ¬good x)).card ≤ 1)
    {x y : Site (n + 3)} (hx : tileParent b x = p) (hy : tileParent b y = p)
    (hgx : good x) (hgy : good y) :
    Relation.ReflTransGen (fun u v => (tileGrid (n + 3)).Adj u v ∧ good v ∧ tileParent b v = p) x y := by
  let t : Site (n + 3) := fun i => p i + if i = 0 then 1 else 0
  have hstep : axisStep p t ((Equiv.refl (Fin (n + 3))) 0) := by
    refine ⟨by simp [t], fun i hi => ?_⟩
    have hneq : i ≠ 0 := hi
    simp [t, hneq]
  have hne : t ≠ p := by
    intro he
    have h := hstep.1
    rw [he] at h
    omega
  let good' (x : Site (n + 3)) : Prop := if tileParent b x = p then good x else True
  have hp : ((physicalChildren b p).filter (fun x => ¬good' x)).card ≤ 1 := by
    apply (Finset.card_le_card (t := (physicalChildren b p).filter (fun x => ¬good x)) ?_).trans h
    intro z hz
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hz
    have hpz := (mem_physicalChildren (by omega : 0 < b) _ _).mp hm
    exact Finset.mem_filter.mpr ⟨hm, by simpa [good', hpz] using hbad⟩
  have ht : ((physicalChildren b t).filter (fun x => ¬good' x)).card ≤ 1 := by
    have he : (physicalChildren b t).filter (fun x => ¬good' x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hz
      have hpz := (mem_physicalChildren (by omega : 0 < b) _ _).mp hm
      exact hbad (by simp [good', hpz, hne])
    rw [he, Finset.card_empty]
    decide
  have hpair := physicalChildren_pair_reachable b n hb p t (Equiv.refl _) hstep (fun z => good' z)
    (by convert hp using 1 <;> congr) (by convert ht using 1 <;> congr)
  have hr := hpair.2 p (Or.inl rfl) x y hx hy
    (by simpa [good', hx] using hgx) (by simpa [good', hy] using hgy)
  have hm : (fun u v => (tileGrid (n + 3)).Adj u v ∧ good' v ∧ tileParent b v = p) ≤
      (fun u v => (tileGrid (n + 3)).Adj u v ∧ good v ∧ tileParent b v = p) := by
    intro a z he
    exact ⟨he.1, by simpa [good', he.2.2] using he.2.1, he.2.2⟩
  exact Relation.ReflTransGen.mono hm x y hr

/-- Keeping all but at most one physical child per parent preserves the
connectivity of a selected parent region. -/
theorem retainedTileChildren_reachable (b n : ℕ) (hb : 3 ≤ b) (parents : Finset (Site (n + 3)))
    (good : Site (n + 3) → Prop)
    (hgood : ∀ p ∈ parents, ((physicalChildren b p).filter (fun x => ¬good x)).card ≤ 1)
    (hconn : ∀ x ∈ parents, ∀ y ∈ parents,
      Relation.ReflTransGen (fun u v => (tileGrid (n + 3)).Adj u v ∧ v ∈ parents) x y) :
    ∀ x ∈ retainedTileChildren b parents good, ∀ y ∈ retainedTileChildren b parents good,
      Relation.ReflTransGen (fun u v => (tileGrid (n + 3)).Adj u v ∧
        v ∈ retainedTileChildren b parents good) x y := by
  have hb' : 0 < b := by omega
  have hsize : 3 ≤ b^(n+3) := by
    calc
      _ ≤ b := hb
      _ = b^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right hb' (by omega)
  have existsChild (p : Site (n + 3)) (hp : p ∈ parents) :
      ∃ x, tileParent b x = p ∧ x ∈ retainedTileChildren b parents good := by
    obtain ⟨x, hx, _, _, _, hg, _⟩ :=
      (physicalChildren_two_good_bad p good hsize).1 (hgood p hp)
    have he := (mem_physicalChildren hb' _ _).mp hx
    exact ⟨x, he, (mem_retainedTileChildren hb' _ _ _).mpr ⟨by rwa [he], hg⟩⟩
  let child (p : Site (n + 3)) := if hp : p ∈ parents then (existsChild p hp).choose else p
  have hchild (p : Site (n + 3)) (hp : p ∈ parents) :
      tileParent b (child p) = p ∧ child p ∈ retainedTileChildren b parents good := by
    simpa [child, hp] using (existsChild p hp).choose_spec
  let adj := (tileGrid (n+3)).Adj
  let children := retainedTileChildren b parents good
  have same (x y : Site (n+3)) (hx : x ∈ children) (hy : y ∈ children)
      (he : tileParent b x = tileParent b y) :
      Relation.ReflTransGen (fun u v => adj u v ∧ v ∈ children) x y := by
    obtain ⟨hp, hgx⟩ := (mem_retainedTileChildren hb' _ _ _).mp hx
    have hgy := ((mem_retainedTileChildren hb' _ _ _).mp hy).2
    have hr := physicalChildren_same_reachable b n hb (tileParent b x) good
      (hgood _ hp) rfl he.symm hgx hgy
    have hmap : (fun u v => adj u v ∧ good v ∧ tileParent b v = tileParent b x) ≤
        (fun u v => adj u v ∧ v ∈ children) := by
      intro u v h
      exact ⟨h.1, (mem_retainedTileChildren hb' _ _ _).mpr ⟨by rw [h.2.2]; exact hp, h.2.1⟩⟩
    exact Relation.ReflTransGen.mono hmap x y hr
  have pairOfStep (p q : Site (n+3)) (i : Fin (n+3)) (step : axisStep p q i)
      (hp : p ∈ parents) (hq : q ∈ parents)
      (x y : Site (n+3)) (hx : x ∈ children) (hy : y ∈ children)
      (hpx : tileParent b x = p ∨ tileParent b x = q)
      (hpy : tileParent b y = p ∨ tileParent b y = q) :
      Relation.ReflTransGen (fun u v => adj u v ∧ v ∈ children) x y := by
    let frame := Equiv.swap 0 i
    have haxis : frame 0 = i := Equiv.swap_apply_left _ _
    have hr := (physicalChildren_pair_reachable b n hb p q frame
        (by rw [haxis]; exact step) good (hgood _ hp) (hgood _ hq)).1
      x y hpx hpy ((mem_retainedTileChildren hb' _ _ _).mp hx).2
        ((mem_retainedTileChildren hb' _ _ _).mp hy).2
    have hmap : (fun u v => adj u v ∧ good v ∧ (tileParent b v = p ∨ tileParent b v = q)) ≤
        (fun u v => adj u v ∧ v ∈ children) := by
      intro u v h
      exact ⟨h.1, (mem_retainedTileChildren hb' _ _ _).mpr
        ⟨h.2.2.elim (fun he => by rwa [he]) (fun he => by rwa [he]), h.2.1⟩⟩
    exact Relation.ReflTransGen.mono hmap x y hr
  have liftPath {p q : Site (n+3)}
      (h : Relation.ReflTransGen (fun u v => adj u v ∧ v ∈ parents) p q) (hp : p ∈ parents) :
      q ∈ parents ∧ Relation.ReflTransGen (fun u v => adj u v ∧ v ∈ children) (child p) (child q) := by
    induction h with
    | refl => exact ⟨hp, .refl⟩
    | @tail v w _ hstep ih =>
      obtain ⟨hvp, hv⟩ := ih
      obtain ⟨hvw, hwp⟩ := hstep
      have hvc := hchild v hvp
      have hwc := hchild w hwp
      refine ⟨hwp, hv.trans ?_⟩
      obtain ⟨i, hi | hi⟩ := hvw
      · exact pairOfStep v w i hi hvp hwp (child v) (child w) hvc.2 hwc.2
          (Or.inl hvc.1) (Or.inr hwc.1)
      · exact pairOfStep w v i hi hwp hvp (child v) (child w) hvc.2 hwc.2
          (Or.inr hvc.1) (Or.inl hwc.1)
  intro x hx y hy
  have hp := ((mem_retainedTileChildren hb' _ _ _).mp hx).1
  have hq := ((mem_retainedTileChildren hb' _ _ _).mp hy).1
  have hwalk := (liftPath (hconn _ hp _ hq) hp).2
  have hxp := hchild _ hp
  have hyq := hchild _ hq
  exact (same x _ hx hxp.2 hxp.1.symm).trans (hwalk.trans (same _ y hyq.2 hy hyq.1))

/-- The connected parent region remains connected after any prescribed
number of actual physical hierarchy refinements. -/
theorem physicalTileFrontier_reachable (b n top : ℕ) (hb : 3 ≤ b)
    (base : Site (n + 3) → Prop) (roots : Finset (Site (n + 3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    (hconn : ∀ x ∈ roots, ∀ y ∈ roots,
      Relation.ReflTransGen (fun u v => (tileGrid (n + 3)).Adj u v ∧ v ∈ roots) x y)
    (j : ℕ) :
    ∀ x ∈ physicalTileFrontier b top base roots j, ∀ y ∈ physicalTileFrontier b top base roots j,
      Relation.ReflTransGen (fun u v => (tileGrid (n + 3)).Adj u v ∧
        v ∈ physicalTileFrontier b top base roots j) x y := by
  induction j with
  | zero => exact hconn
  | succ j ih =>
    exact retainedTileChildren_reachable b n hb
      (physicalTileFrontier b top base roots j) (physicalChildTest b top base j)
      (physicalTileFrontier_oneBad (by omega) base roots hgood j) ih

/-- Any connected retained frontier has a simple physical path between
its cells, with length strictly less than the number of retained cells. -/
theorem retainedFrontier_simplePath {s : Finset (Site d)} {x y : s}
    (h : Relation.ReflTransGen (fun u v => (tileGrid d).Adj u v ∧ v ∈ s) x.val y.val) :
    ∃ p : (finiteTileGrid s).Walk x y, p.IsPath ∧ p.length < s.card := by
  have lift (a : Site d) (ha : Relation.ReflTransGen (fun u v => (tileGrid d).Adj u v ∧ v ∈ s) x.val a) :
      ∃ z : s, z.val = a ∧ (finiteTileGrid s).Reachable x z := by
    induction ha with
    | refl => exact ⟨x, rfl, Reachable.refl x⟩
    | @tail v w _ hvw ih =>
      obtain ⟨z, hz, hp⟩ := ih
      let w' : s := ⟨w, hvw.2⟩
      have he : (finiteTileGrid s).Adj z w' := by
        change (tileGrid d).Adj z.val w
        rw [hz]
        exact hvw.1
      exact ⟨w', rfl, hp.trans he.reachable⟩
  obtain ⟨z, hz, hp⟩ := lift _ h
  have hzy : z = y := Subtype.ext hz
  subst z
  obtain ⟨w⟩ := hp
  exact ⟨w.toPath.val, w.toPath.property, by simpa using w.toPath.property.length_lt⟩

/-- Restricting the frontier to selected parent cells keeps exactly the
global descendants of those parents. This identifies the local graph
in the routing argument with a subset of the global retained grid. -/
theorem physicalTileFrontier_shift_mem {b top : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (roots parents : Finset (Site d)) (k : ℕ) (hk : k ≤ top)
    (hp : parents ⊆ physicalTileFrontier b top base roots k) (j : ℕ) (x : Site d) :
    x ∈ physicalTileFrontier b (top-k) base parents j ↔
      x ∈ physicalTileFrontier b top base roots (k+j) ∧ (tileParent b)^[j] x ∈ parents := by
  induction j generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨hp h, h⟩
    · exact fun h => h.2
  | succ j ih =>
    have htest : physicalChildTest b (top-k) base j x ↔ physicalChildTest b top base (k+j) x := by
      have h₁ : j < top-k ↔ k+j < top := by omega
      have h₂ : top-k-(j+1) = top-(k+j+1) := by omega
      unfold physicalChildTest
      rw [h₁, h₂]
    rw [show k + (j + 1) = k+j+1 by omega]
    change x ∈ retainedTileChildren b (physicalTileFrontier b (top-k) base parents j)
        (physicalChildTest b (top-k) base j) ↔
      x ∈ retainedTileChildren b (physicalTileFrontier b top base roots (k+j))
        (physicalChildTest b top base (k+j)) ∧
        (tileParent b)^[j+1] x ∈ parents
    rw [mem_retainedTileChildren hb, mem_retainedTileChildren hb, ih, htest,
      Function.iterate_succ_apply]
    tauto

/-- The retained endpoints of an actual projected link can be joined
by a simple path confined to the two selected physical ancestors.
The length is at most their combined elementary volume. -/
theorem RetainedProjection.actual_link_path (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x y : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (r : RetainedProjection b top base roots y) (hxy : (tileGrid (n+3)).Adj x.val y.val) :
    let j := max q.level r.level
    let a := (tileParent b)^[j] x.val
    let c := (tileParent b)^[j] y.val
    let region := physicalTileFrontier b j base {a, c} j
    ∃ (u v : region) (p : (finiteTileGrid region).Walk u v), u.val = q.target.val ∧
      v.val = r.target.val ∧ p.IsPath ∧ p.length < 2 * (b ^ j) ^ (n+3) ∧
      ∀ z ∈ region, z ∈ physicalTileFrontier b top base roots top ∧
        ((tileParent b)^[j] z = a ∨ (tileParent b)^[j] z = c) := by
  classical
  intro j a c region
  have hj : j ≤ top := max_le q.bounded r.bounded
  have hb' : 0 < b := by omega
  have hsub : ({a, c} : Finset (Site (n+3))) ⊆ physicalTileFrontier b top base roots (top-j) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | he
    · exact q.ancestor_mem hb' (le_max_left _ _) hj
    · rw [Finset.mem_singleton.mp he]
      exact r.ancestor_mem hb' (le_max_right _ _) hj
  have hr (z : Site (n+3)) : z ∈ region ↔
      z ∈ physicalTileFrontier b top base roots top ∧
        ((tileParent b)^[j] z = a ∨ (tileParent b)^[j] z = c) := by
    have he := physicalTileFrontier_shift_mem hb' base roots {a,c} (top-j) (Nat.sub_le _ _) hsub j z
    simpa only [Nat.sub_sub_self hj, Nat.sub_add_cancel hj, Finset.mem_insert,
      Finset.mem_singleton, region] using he
  have hlocal (z : Site (n+3)) (hz : z ∈ ({a, c} : Finset (Site (n+3)))) : physicalTileGood b base j z := by
    have he := physicalTileFrontier_good hb' base roots hgood (top-j) (Nat.sub_le _ _) z (hsub hz)
    simpa only [Nat.sub_sub_self hj] using he
  have hab : a = c ∨ (tileGrid (n+3)).Adj a c := by
    have he := q.adjacent_ancestors hb' r hxy
    change (tileParent b)^[j] q.target.val = (tileParent b)^[j] r.target.val ∨
      (tileGrid (n+3)).Adj ((tileParent b)^[j] q.target.val) ((tileParent b)^[j] r.target.val) at he
    simpa only [q.ancestor_eq (show q.level ≤ j from le_max_left _ _),
      r.ancestor_eq (show r.level ≤ j from le_max_right _ _), a, c] using he
  have hc : ∀ x ∈ ({a,c} : Finset (Site (n+3))), ∀ y ∈ ({a,c} : Finset (Site (n+3))),
      Relation.ReflTransGen (fun u v => (tileGrid (n+3)).Adj u v ∧ v ∈ ({a,c} : Finset _)) x y := by
    intro x hx y hy
    have hx' : x = a ∨ x = c := by simpa using hx
    have hy' : y = a ∨ y = c := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact .refl
    · rcases hab with he | he
      · rw [he]
      · exact Relation.ReflTransGen.single ⟨he, hy⟩
    · rcases hab with he | he
      · rw [he]
      · exact Relation.ReflTransGen.single ⟨he.symm, hy⟩
    · exact .refl
  let u : region := ⟨q.target.val, (hr _).mpr
    ⟨q.target.property, Or.inl (q.ancestor_eq (le_max_left _ _))⟩⟩
  let v : region := ⟨r.target.val, (hr _).mpr
    ⟨r.target.property, Or.inr (r.ancestor_eq (le_max_right _ _))⟩⟩
  obtain ⟨p, hp, hlen⟩ := retainedFrontier_simplePath (x := u) (y := v)
    (physicalTileFrontier_reachable b n j hb base {a,c} hlocal hc j _ u.property _ v.property)
  let A := region.filter fun z => (tileParent b)^[j] z = a
  let C := region.filter fun z => (tileParent b)^[j] z = c
  have hAA := physicalAncestorBlock_card b j hb' A x.val (fun z hz => (Finset.mem_filter.mp hz).2)
  have hCC := physicalAncestorBlock_card b j hb' C y.val (fun z hz => (Finset.mem_filter.mp hz).2)
  have hcov : region ⊆ A ∪ C := by
    intro z hz
    exact Finset.mem_union.mpr (((hr z).mp hz).2.imp (fun he => Finset.mem_filter.mpr ⟨hz, he⟩)
      (fun he => Finset.mem_filter.mpr ⟨hz, he⟩))
  have hsize := (Finset.card_le_card hcov).trans (Finset.card_union_le A C)
  exact ⟨u, v, p, rfl, rfl, hp, by omega, fun z hz => (hr z).mp hz⟩

end LorentzMirror.Moments

namespace LorentzMirror.Moments

open LorentzMirror.Retention SimpleGraph LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

theorem simpleRoute_unit_sq {V E : Type*} [Fintype E] {tail head : E → V}
    {x y : V} (p : CurrentRoute tail head x y) (hp : p.edges.Nodup)
    (f : E) (hf : p.unit f ≠ 0) : (p.unit f)^2 = 1 := by
  induction p with
  | nil x => exact (hf rfl).elim
  | forward e p ih =>
    obtain ⟨hne, hp'⟩ := List.nodup_cons.mp hp
    by_cases h : f = e
    · subst f
      simp [CurrentRoute.unit, p.unit_eq_zero_of_notMem hne]
    · have hu : (CurrentRoute.forward e p).unit f = p.unit f := by simp [CurrentRoute.unit, h]
      rw [hu] at hf ⊢
      exact ih hp' hf
  | backward e p ih =>
    obtain ⟨hne, hp'⟩ := List.nodup_cons.mp hp
    by_cases h : f = e
    · subst f
      simp [CurrentRoute.unit, p.unit_eq_zero_of_notMem hne]
    · have hu : (CurrentRoute.backward e p).unit f = p.unit f := by simp [CurrentRoute.unit, h]
      rw [hu] at hf ⊢
      exact ih hp' hf

/-- The unit current for a projected link is supported in its two
physical ancestor blocks. Every nonzero coefficient has squared
value one and the total energy is bounded by their volume. -/
theorem RetainedProjection.actual_link_unit (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x y : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (r : RetainedProjection b top base roots y) (hxy : (tileGrid (n+3)).Adj x.val y.val) :
    let j := max q.level r.level
    let M := tileCurrentLevel (physicalTileFrontier b top base roots top)
    ∃ J : M.Edge → ℝ,
      (∀ v, M.divergence J v = (if q.target = v then 1 else 0) - (if r.target = v then 1 else 0)) ∧
      M.energy J ≤ 2 * (b : ℝ)^( (n+3) * j) ∧
      ∀ f, J f ≠ 0 → (J f)^2 = 1 ∧
        ((tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] x.val ∨
          (tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] y.val) := by
  classical
  intro j M
  let a := (tileParent b)^[j] x.val
  let c := (tileParent b)^[j] y.val
  let region := physicalTileFrontier b j base {a,c} j
  let L := tileCurrentLevel region
  obtain ⟨u, v, p, hu, hv, hpath, hlen, hregion⟩ := q.actual_link_path b n top hb hgood r hxy
  let hom : finiteTileGrid region →g finiteTileGrid (physicalTileFrontier b top base roots top) :=
    { toFun := fun w => ⟨w.val, (hregion w.val w.property).1⟩
      map_rel' := fun {_ _} h => h }
  let emb : EdgeEmbedding L M := EdgeEmbedding.ofGraphHom hom
    (fun _ _ he => Subtype.ext (congrArg (fun x : ↥(physicalTileFrontier b top base roots top) => x.val) he))
  let R := SimpleGraphCurrent.ofWalk (finiteTileGrid region) p
  have hnodup : R.edges.Nodup := List.Nodup.of_map Subtype.val (by
    rw [SimpleGraphCurrent.ofWalk_edges]; exact hpath.isTrail.edges_nodup)
  have hqu : emb.vertex u = q.target := Subtype.ext hu
  have hrv : emb.vertex v = r.target := Subtype.ext hv
  let J₀ : L.Edge → ℝ := R.unit
  refine ⟨emb.extend J₀, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ Set.range emb.vertex
    · obtain ⟨z, rfl⟩ := hw
      rw [emb.divergence_extend_at J₀ z]
      change currentDivergence (SimpleGraphCurrent.edgeTail _) (SimpleGraphCurrent.edgeHead _) R.unit z = _
      have hz₁ : q.target = emb.vertex z ↔ u = z := by
        rw [← hqu]
        exact emb.vertex.injective.eq_iff
      have hz₂ : r.target = emb.vertex z ↔ v = z := by
        rw [← hrv]
        exact emb.vertex.injective.eq_iff
      rw [hz₁, hz₂]
      exact R.divergence_unit z
    · rw [emb.divergence_extend_outside J₀ _ hw]
      have hq : q.target ≠ w := fun he => hw ⟨u, hqu.trans he⟩
      have hr : r.target ≠ w := fun he => hw ⟨v, hrv.trans he⟩
      simp [hq, hr]
  · rw [emb.energy_extend J₀]
    change (∑ e, (R.unit e)^2) ≤ _
    rw [R.unit_energy hnodup, SimpleGraphCurrent.ofWalk_length]
    have h : (p.length : ℝ) ≤ ((2 * (b^j)^(n+3) : ℕ) : ℝ) := by exact_mod_cast hlen.le
    rw [Nat.mul_comm (n+3) j, pow_mul]
    exact_mod_cast hlen.le
  · intro f hf
    have hm : f ∈ Set.range emb.edge := by
      by_contra! hn
      exact hf (emb.extend_eq_zero_outside J₀ _ hn)
    obtain ⟨e, rfl⟩ := hm
    have hn := (emb.extend_at_edge_eq_zero_iff J₀ e).not.mp hf
    have hs := simpleRoute_unit_sq R hnodup e hn
    have hsq : (emb.extend J₀ (emb.edge e))^2 = (J₀ e)^2 := by
      rw [emb.extend_at_edge J₀ e]
      change (if emb.aligned e then J₀ e else -J₀ e)^2 = (J₀ e)^2
      split <;> simp
    refine ⟨hsq.trans hs, ?_⟩
    rw [emb.tail_eq]
    let w := if emb.aligned e then L.tail e else L.head e
    exact (hregion w.val w.property).2

end LorentzMirror.Moments

namespace LorentzMirror.Moments

open LorentzMirror.Retention SimpleGraph LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- Interior-link part of the projected energy test. The currents are
built from the actual retained paths and the projection selects its
lowest retained ancestor for each endpoint. -/
theorem retainedProjection_interior_dual (b n top : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    (links : Finset (GridLink (n+3)))
    (hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots)
    (hr : ∀ f ∈ links, (tileParent b)^[top] f.head ∈ roots)
    (U : ↥(physicalTileFrontier b top base roots top) → ℝ) (flow : links → ℝ) :
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let l := fun f : links => q ⟨f.val.1, hl _ f.property⟩
    let r := fun f : links => q ⟨f.val.head, hr _ f.property⟩
    let M := tileCurrentLevel (physicalTileFrontier b top base roots top)
    (∑ f : links, flow f * (U (r f).target - U (l f).target))^2 ≤
      (16 * (n+3 : ℝ) * ∑ e : M.Edge, (U (M.tail e) - U (M.head e))^2) *
        ∑ f : links, (b : ℝ)^((2 * (n+3) + 1) * max (l f).level (r f).level) * (flow f)^2 := by
  classical
  intro q l r M
  let level (f : links) := max (l f).level (r f).level
  have hAdj (f : links) : (tileGrid (n+3)).Adj f.val.1 f.val.head :=
    (tileGrid_adj_iff_port _ _).mpr ⟨f.val.2, rfl⟩
  have hunit (f : links) := (l f).actual_link_unit b n top hb hgood (r f) (hAdj f)
  let J (f : links) := (hunit f).choose
  have hJ (f : links) :
      (∀ v, M.divergence (J f) v = (if (l f).target = v then 1 else 0) -
        (if (r f).target = v then 1 else 0)) ∧
      M.energy (J f) ≤ 2 * (b : ℝ)^((n+3)*level f) ∧
      ∀ e, J f e ≠ 0 → (J f e)^2 = 1 ∧
        ((tileParent b)^[level f] (M.tail e).val = (tileParent b)^[level f] f.val.1 ∨
          (tileParent b)^[level f] (M.tail e).val = (tileParent b)^[level f] f.val.head) :=
    (hunit f).choose_spec
  let D (x : Site (n+3)) : ℝ :=
    if hx : (tileParent b)^[top] x ∈ roots then U (q ⟨x, hx⟩).target else 0
  have hleft (f : links) : D f.val.1 = U (l f).target := by simp [D, hl _ f.property, l]
  have hright (f : links) : D f.val.head = U (r f).target := by simp [D, hr _ f.property, r]
  let a (e : M.Edge) (f : links) := -J f e
  let drop (e : M.Edge) := U (M.tail e) - U (M.head e)
  have htel (f : links) : D f.val.head - D f.val.1 = ∑ e, a e f * drop e := by
    have ht := sum_currentDivergence_mul M.tail M.head (J f) U
    change (∑ x, M.divergence (J f) x * U x) = ∑ e, J f e * drop e at ht
    simp only [(hJ f).1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul] at ht
    change ((∑ x : ↥(physicalTileFrontier b top base roots top),
        @ite ℝ ((l f).target = x) (Classical.propDecidable _) (U x) 0) -
      ∑ x : ↥(physicalTileFrontier b top base roots top),
        @ite ℝ ((r f).target = x) (Classical.propDecidable _) (U x) 0) =
        ∑ e, J f e * drop e at ht
    have hs (v : ↥(physicalTileFrontier b top base roots top)) :
        (∑ x, @ite ℝ (v = x) (Classical.propDecidable _) (U x) 0) = U v := by
      rw [Finset.sum_eq_single v]
      · exact if_pos rfl
      · intro x _ hx
        exact if_neg (Ne.symm hx)
      · intro hx
        exact (hx (Finset.mem_univ v)).elim
    rw [hs, hs] at ht
    rw [hright, hleft]
    calc
      _ = -(U (l f).target - U (r f).target) := (neg_sub _ _).symm
      _ = -(∑ e, J f e * drop e) := congrArg Neg.neg ht
      _ = _ := by simp only [a, neg_mul, Finset.sum_neg_distrib] <;> rfl
  have he := projectedRouting_dual b top (by omega) links level
    (fun f => max_le (l f).bounded (r f).bounded) (fun e => (M.tail e).val) a
    (fun e f hf => by simpa [a] using ((hJ f).2.2 e (by simpa [a] using hf)).1)
    (fun e f hf => ((hJ f).2.2 e (by simpa [a] using hf)).2.imp Eq.symm Eq.symm)
    (fun f => by simpa [a, CurrentLevel.energy] using (hJ f).2.1)
    D drop htel flow
  simpa only [hright, hleft, level, drop, Nat.cast_add, Nat.cast_ofNat] using he

/-- The scale tail for a real grid link is exactly the union of the
nonretention events for its two ancestors at that depth. In particular
the route scale need not be estimated through its random path. -/
theorem RetainedProjection.link_level_tail {b h : ℕ} (hb : 0 < b)
    {base : Site d → Prop} {roots : Finset (Site d)} {x y : FullBottom b h roots}
    (p : RetainedProjection b h base roots x) (q : RetainedProjection b h base roots y)
    (j : ℕ) (hj : j ≤ h) :
    j < max p.level q.level ↔
      (tileParent b)^[j] x.val ∉ physicalTileFrontier b h base roots (h-j) ∨
      (tileParent b)^[j] y.val ∉ physicalTileFrontier b h base roots (h-j) := by
  rw [lt_max_iff]
  have h (z : FullBottom b h roots) (r : RetainedProjection b h base roots z) :
      j < r.level ↔ (tileParent b)^[j] z.val ∉ physicalTileFrontier b h base roots (h-j) :=
    ⟨r.lowest j, fun hbad => lt_of_not_ge (fun he => hbad (r.ancestor_mem hb he hj))⟩
  rw [h x p, h y q]

end LorentzMirror.Moments
