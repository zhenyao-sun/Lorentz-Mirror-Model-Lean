import LorentzMirror.Homogenization.RareRoot.OriginalRouteExistence

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero B]

/-- An actual occupied core slot is itself an admissible mark of the
first retained ancestor. This uses its full retained chain, including
the elementary cell that contains the slot. -/
theorem zeroCutAnchorCandidates_of_core
    (hb : 0 < b) (L M K h : ℝ) (mark : Site (n+3) → Bool)
    (ω : Environment (n+3)) (digits : Fin (n+3) → ℕ → Fin b)
    (q x : Site (n+3)) (m : ℕ) (hx : gridCellIndex B x = q)
    (hcell : x ∈ cellSites (gridCellCorner B q) B)
    (hcore : x ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits) :
    x ∈ zeroCutAnchorCandidates (B := B) L M K h mark ω digits m
      (alignedAncestor digits q m) := by
  have hr := hcore.2.1
  have hl := hcore.2.2
  rw [hx] at hr hl
  exact Finset.mem_biUnion.mpr ⟨q,
    (mem_alignedBaseDescendants hb digits m _ q).mpr rfl,
    Finset.mem_filter.mpr ⟨hcell,hcore.1,hl,fun k _ => hr k⟩⟩

/-- All candidate marks in one retained ancestor, including any
alternative anchor, have their cells in its actual retained frontier. -/
private theorem candidate_in_frontier
    (hb : 0 < b) (L M K h : ℝ) (mark : Site (n+3) → Bool)
    (ω : Environment (n+3)) (digits : Fin (n+3) → ℕ → Fin b)
    (q a : Site (n+3)) (m : ℕ) :
    let t := tileOrigin digits 0 m
    let root := physicalAncestor b (q+t) m
    let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
    let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
    good m (alignedAncestor digits q m) →
    a ∈ zeroCutAnchorCandidates (B := B) L M K h mark ω digits m
      (alignedAncestor digits q m) →
    gridCellIndex B a + t ∈ physicalTileFrontier b m (fun u => base (u-t)) {root} m := by
  intro t root base good hg ha
  let P (u : Site (n+3)) := base (u-t)
  have hchart (v : Site (n+3)) {k : ℕ} (hk : k ≤ m) :
      physicalTileGood b P k (physicalAncestor b (v+t) k) ↔
        good k (alignedAncestor digits v k) := by
    rw [physicalAncestor_aligned hb digits v hk]
    simpa [P,good,t] using
      physicalTileGood_aligned hb digits P hk (alignedAncestor digits v k)
  have hroot : physicalTileGood b P m root := (hchart q le_rfl).mpr hg
  have hfilter : ({root} : Finset (Site (n+3))).filter (physicalTileGood b P m) = {root} := by
    simp [hroot]
  obtain ⟨v,hv,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hav,_,_,hbelow⟩ := Finset.mem_filter.mp ha
  have hindex := gridCellIndex_of_cellSites_mem v a hav
  have hsame := (mem_alignedBaseDescendants hb digits m _ v).mp hv
  rw [hindex]
  have hmem := physicalTileFrontier_mem_ancestors hb P {root} m m le_rfl (v+t)
  rw [hfilter] at hmem
  apply hmem.mpr
  simp only [Nat.sub_self,zero_add,Finset.mem_singleton]
  refine ⟨?_,fun k hk => (hchart v hk).mpr (hbelow k hk)⟩
  rw [physicalAncestor_aligned hb digits v le_rfl,hsame]
  exact (physicalAncestor_aligned hb digits q le_rfl).symm

/-- The physical uncut comparison joins any two actual marks of the
same retained ancestor, with each named interval supported within
one ancestor side of the home cell. -/
theorem originalSameAncestorRoute_exists (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (q x y : Site (n+3)) (m : ℕ)
    (hex : ∀ u, ∀ᶠ k in atTop, u ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ u, (z.2 u).1 = false → (z.2 u).2 = Matching.straight (n+3)) :
    let mark (u : Site (n+3)) := (z.2 u).1
    let ω (u : Site (n+3)) := (z.2 u).2
    let digits := anchorGeometryDigits z
    let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
    (∀ k ≥ m, goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
      k (alignedAncestor digits q k)) →
    x ∈ zeroCutAnchorCandidates (B := B) L M K h mark ω digits m
      (alignedAncestor digits q m) →
    y ∈ zeroCutAnchorCandidates (B := B) L M K h mark ω digits m
      (alignedAncestor digits q m) →
    ∃ w, originalRouteEligible (B := B) L M K h z q (b^m) x y w := by
  intro mark ω digits base hgood hx hy
  let t := tileOrigin digits 0 m
  let root := physicalAncestor b (q+t) m
  let P (u : Site (n+3)) := base (u-t)
  let R := physicalTileFrontier b m P {root} m
  let corners := R.image (fun u => gridCellCorner B (u-t))
  let patch := corners.biUnion (fun c => cellSites c B)
  have hb' : 0 < b := by omega
  have hroot : physicalTileGood b P m root := by
    change physicalTileGood b P m (physicalAncestor b (q+t) m)
    rw [physicalAncestor_aligned hb' digits q le_rfl]
    apply (physicalTileGood_aligned hb' digits P (show m ≤ m from le_rfl) _).mpr
    simpa [P,t] using hgood m le_rfl
  have hR (u : Site (n+3)) (hu : u ∈ R) :
      alignedAncestor digits (u-t) m = alignedAncestor digits q m ∧ base (u-t) := by
    have hmem := physicalTileFrontier_mem_ancestors hb' P {root} m m le_rfl u
    have hf : ({root} : Finset (Site (n+3))).filter (physicalTileGood b P m) = {root} := by
      simp [hroot]
    rw [hf] at hmem
    have hr := hmem.mp hu
    simp only [Nat.sub_self,zero_add,Finset.mem_singleton] at hr
    refine ⟨?_,hr.2 0 (Nat.zero_le _)⟩
    apply add_right_cancel (b := tileOrigin digits m m)
    rw [← physicalAncestor_aligned hb' digits (u-t) le_rfl,sub_add_cancel,
      hr.1,show root = physicalAncestor b (q+t) m from rfl,
      physicalAncestor_aligned hb' digits q le_rfl]
  have hRet (u : Site (n+3)) (hu : u ∈ R) :=
    zeroCutAnchor_patch_retained hb' (B := B) L M K h mark ω digits q q m hgood hgood u
      (by simpa [R,root,P,t] using hu)
  let s : R := ⟨_,candidate_in_frontier hb' L M K h mark ω digits q x m (hgood m le_rfl) hx⟩
  let v : R := ⟨_,candidate_in_frontier hb' L M K h mark ω digits q y m (hgood m le_rfl) hy⟩
  have hpath := physicalTileFrontier_reachable b n m hb P {root}
    (by simpa using hroot)
    (by intro a ha c hc; simp at ha hc; subst a; subst c; exact .refl)
    m _ s.property _ v.property
  obtain ⟨path,_,_⟩ := retainedFrontier_simplePath hpath
  have hfit : ∀ᶠ k in atTop, patch ⊆ digitRootBox B digits k :=
    (eventually_all_finite patch.finite_toSet).mpr (fun u _ => hex u)
  have hact : ∀ᶠ k in atTop, ∀ u ∈ patch, ∀ p : Port (n+3),
      Active ω (keptBonds (digitRootBox B digits k) (cutSet (fun _ => false))) (u,p) ↔
        Nonreturning ω (u,p) :=
    (eventually_all_finite patch.finite_toSet).mpr (fun u _ => eventually_all.mpr fun p =>
      eventually_boxActivity_iff_nonreturning ω (u,p) (digitRootBox B digits)
        (fun _ _ => false) hex (fun _ => Eventually.of_forall fun _ => rfl))
  obtain ⟨k,hK,hA⟩ := (hfit.and hact).exists
  let V : CutVolume (n+3) := ⟨digitRootBox B digits k,fun _ => false⟩
  have hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites :=
    fun c hc u hu => hK (Finset.mem_biUnion.mpr ⟨c,hc,hu⟩)
  let C := V.retainedCore ω mark corners hcell
  have hinf (a : State (n+3)) (ha : Nonreturning ω a) :
      Active ω (keptBonds V.sites V.cuts) a :=
    active_of_nonreturning ω (keptBonds_finite _ _) ha
  have hg (u : Site (n+3)) (hu : u ∈ R) :
      MarkedCellGood B L M K h mark V.sites (gridCellCorner B (u-t))
        (Active ω (keptBonds V.sites V.cuts)) := by
    apply markedCellGood_mono L M K h mark _ _ hinf (hR u hu).2
    rw [Finset.inter_self]
    exact Finset.inter_subset_right
  have hline (a : Site (n+3)) (ha : a ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits) :
      completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B a)) a
        (Active ω (keptBonds V.sites V.cuts)) := by
    obtain ⟨line,j,he,hl⟩ := ha.2.2
    exact ⟨line,j,he,fun l side => hinf _ (hl l side)⟩
  have hxc := zeroCutAnchorCandidates_subset_core (B := B) L M K h mark ω digits hb' q m hgood hx
  have hyc := zeroCutAnchorCandidates_subset_core (B := B) L M K h mark ω digits hb' q m hgood hy
  have hs : s.val - t = gridCellIndex B x := add_sub_cancel_right _ _
  have hv : v.val - t = gridCellIndex B y := add_sub_cancel_right _ _
  have hroute : Relation.ReflTransGen (axialCoreStep V ω C mark) x y :=
    retainedGridWalk_axialCoreReachable V ω mark corners hcell L M K h hcap hsize hpos
      hstraight (fun _ => rfl) R t (fun u hu => Finset.mem_image_of_mem _ hu)
      hg path x y hxc.1 hyc.1 (hs.symm ▸ hline x hxc) (hv.symm ▸ hline y hyc)
  have hC (u : Site (n+3)) (hu : u ∈ C) :
      u ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits ∧
        cellWithin (b^m) (gridCellIndex B u) q := by
    unfold C CutVolume.retainedCore at hu
    simp only [Finset.mem_filter] at hu
    obtain ⟨_,hm,c,hc,line,j,hcomplete,he⟩ := hu
    obtain ⟨w,hw,hcorner⟩ := Finset.mem_image.mp hc
    have hindex : gridCellIndex B u = w-t :=
      gridCellIndex_of_cellSites_mem (w-t) u (hcorner.symm ▸ (he ▸ line.site_mem_cell c j))
    refine ⟨⟨hm,?_ ,?_⟩,?_⟩
    · rw [hindex]
      exact hRet w hw
    · rw [hindex,hcorner]
      refine ⟨line,j,he,fun l side => ?_⟩
      apply (hA _ (Finset.mem_biUnion.mpr ⟨c,hc,line.site_mem_cell c l⟩) (line.axis,side)).mp
      exact (V.active_iff_retention ω (V.lineDart (hcell c hc) line l side)).mp (hcomplete l side)
    · rw [hindex]
      exact alignedAncestor_same_cell_radius hb' digits (w-t) q m (hR w hw).1
  have hopen (a : State (n+3)) (ha : a.1 ∈ C)
      (hw : Active ω (keptBonds V.sites V.cuts) a) : Nonreturning ω a := by
    unfold C CutVolume.retainedCore at ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨_,_,c,hc,line,j,_,he⟩ := ha
    exact (hA _ (Finset.mem_biUnion.mpr ⟨c,hc,he ▸ line.site_mem_cell c j⟩) a.2).mp hw
  exact originalRouteEligible_exists L M K h z q (b^m)
    (Relation.ReflTransGen.mono
      (fun _ _ hh => originalNamedRouteStep_of_axialCoreStep L M K h z q (b^m) V C hC hopen hh)
      x y hroute)

/-- At an occupied slot, the elementary cell is already retained
at every level. The actual first-retained anchor therefore has
height zero. -/
theorem zeroCutAnchor_of_occupiedSlot (hb : 0 < b)
    (L M K h : ℝ) (mark : Site (n+3) → Bool)
    (ω : Environment (n+3)) (digits : Fin (n+3) → ℕ → Fin b)
    (q x : Site (n+3)) (hx : gridCellIndex B x = q)
    (hcell : x ∈ cellSites (gridCellCorner B q) B)
    (hcore : x ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits) :
    ∃ a, zeroCutAnchor (B := B) L M K h mark ω digits q = some (0,a) := by
  have hz : ∀ k ≥ 0, goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h mark ω) k (alignedAncestor digits q k) := by
    have hr := hcore.2.1
    rw [hx] at hr
    exact fun k _ => hr k
  let T := zeroCutAnchorCandidates (B := B) L M K h mark ω digits 0
    (alignedAncestor digits q 0)
  let ordered := T.image fun a => toLex (a-gridCellCorner B q)
  have hN : ordered.Nonempty := (show T.Nonempty from
    ⟨x,zeroCutAnchorCandidates_of_core hb L M K h mark ω digits q x 0 hx hcell hcore⟩).image _
  let a := ofLex (ordered.min' hN) + gridCellCorner B q
  refine ⟨a,?_⟩
  have ht : ∃ m, ∀ k ≥ m, goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h mark ω) k (alignedAncestor digits q k) := ⟨0,hz⟩
  have he : Nat.find ht = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' ht hz)
  unfold zeroCutAnchor
  rw [dite_eq_left ht,he]
  exact dite_eq_left hN

/-- A physical occupied slot and its actual anchor admit a simple
original route in a fixed window, independently of ancestor tails. -/
theorem originalWithinCellAnchorRoute_exists (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (q x : Site (n+3))
    (hx : gridCellIndex B x = q) (hcell : x ∈ cellSites (gridCellCorner B q) B)
    (hex : ∀ u, ∀ᶠ k in atTop, u ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ u, (z.2 u).1 = false → (z.2 u).2 = Matching.straight (n+3)) :
    let mark (u : Site (n+3)) := (z.2 u).1
    let ω (u : Site (n+3)) := (z.2 u).2
    let digits := anchorGeometryDigits z
    x ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits →
    ∃ a w, zeroCutAnchor (B := B) L M K h mark ω digits q = some (0,a) ∧
      originalRouteEligible (B := B) L M K h z q 1 x a w := by
  intro mark ω digits hc
  have hb' : 0 < b := by omega
  obtain ⟨a,ha⟩ := zeroCutAnchor_of_occupiedSlot hb' L M K h mark ω digits q x hx hcell hc
  obtain ⟨hg,hac⟩ := zeroCutAnchor_some_retained (B := B) L M K h mark ω digits q 0 a ha
  have hxc := zeroCutAnchorCandidates_of_core hb' L M K h mark ω digits q x 0 hx hcell hc
  obtain ⟨w,hw⟩ := originalSameAncestorRoute_exists hb L M K h hcap hsize hpos z q x a 0
    hex hstraight hg hxc hac
  exact ⟨a,w,ha,by simpa using hw⟩

/-- A countable relative selector for the occupied slot and its actual
height-zero anchor. Its finite window is independent of the environment. -/
def withinCellRouteEligible {d : ℕ} (L M K h : ℝ) (q x : Site d)
    (z : AnchorGeometrySample b d) (word : OriginalRouteWord d) : Prop :=
  ∃ a, zeroCutAnchor (B := B) L M K h (fun u => (z.2 u).1) (fun u => (z.2 u).2)
      (anchorGeometryDigits z) q = some (0,a) ∧
    originalRouteEligible (B := B) L M K h z q 1 x a word

theorem measurableSet_withinCellRouteEligible {d : ℕ} (hb : 0 < b)
    (L M K h : ℝ) (q x : Site d) (word : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d | withinCellRouteEligible (B := B) L M K h q x z word} := by
  rw [show {z : AnchorGeometrySample b d | withinCellRouteEligible (B := B) L M K h q x z word} =
    ⋃ a : Site d, {z | zeroCutAnchor (B := B) L M K h (fun u => (z.2 u).1)
      (fun u => (z.2 u).2) (anchorGeometryDigits z) q = some (0,a)} ∩
      {z | originalRouteEligible (B := B) L M K h z q 1 x a word} by
        ext z
        simp [withinCellRouteEligible]]
  exact MeasurableSet.iUnion fun a => (measurableSet_zeroCutAnchor_some hb L M K h q a 0).inter
    (measurableSet_originalRouteEligible L M K h q 1 x a word)

noncomputable def selectWithinCellRoute {d : ℕ} (L M K h : ℝ) (q x : Site d)
    (z : AnchorGeometrySample b d) : Option (OriginalRouteWord d) :=
  if hex : ∃ j, ∃ w, Encodable.encode w = j ∧ withinCellRouteEligible (B := B) L M K h q x z w
    then Encodable.decode (Nat.find hex)
    else none

theorem selectWithinCellRoute_some_iff {d : ℕ} (L M K h : ℝ) (q x : Site d)
    (z : AnchorGeometrySample b d) (w : OriginalRouteWord d) :
    selectWithinCellRoute (B := B) L M K h q x z = some w ↔
      withinCellRouteEligible (B := B) L M K h q x z w ∧
      ∀ v, Encodable.encode v < Encodable.encode w →
        ¬ withinCellRouteEligible (B := B) L M K h q x z v := by
  let E := withinCellRouteEligible (B := B) L M K h q x z
  unfold selectWithinCellRoute
  by_cases hex : ∃ j, ∃ w, Encodable.encode w = j ∧ E w
  · rw [dite_eq_left hex]
    obtain ⟨v,hv,hE⟩ := Nat.find_spec hex
    rw [← hv,Encodable.encodek,Option.some.injEq]
    refine ⟨fun he => he ▸ ⟨hE,fun u hu h => Nat.find_min hex (hv ▸ hu) ⟨u,rfl,h⟩⟩,
      fun ⟨hw,hmin⟩ => ?_⟩
    apply Encodable.encode_injective
    apply le_antisymm
    · exact hv.trans_le (Nat.find_min' hex ⟨w,rfl,hw⟩)
    · exact le_of_not_gt fun h => hmin v h hE
  · rw [dite_eq_right hex]
    constructor
    · intro he
      cases he
    · rintro ⟨hw,_⟩
      exact (hex ⟨_,w,rfl,hw⟩).elim

theorem measurableSet_selectWithinCellRoute_some {d : ℕ} (hb : 0 < b)
    (L M K h : ℝ) (q x : Site d) (word : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      selectWithinCellRoute (B := B) L M K h q x z = some word} := by
  let E (w : OriginalRouteWord d) := {z : AnchorGeometrySample b d |
    withinCellRouteEligible (B := B) L M K h q x z w}
  rw [show {z : AnchorGeometrySample b d | selectWithinCellRoute (B := B) L M K h q x z = some word} =
    E word ∩ ⋂ w : OriginalRouteWord d, ⋂ (_ : Encodable.encode w < Encodable.encode word), (E w)ᶜ by
      ext z
      simp [E,selectWithinCellRoute_some_iff]]
  exact (measurableSet_withinCellRouteEligible hb L M K h q x word).inter
    (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (measurableSet_withinCellRouteEligible hb L M K h q x w).compl)

theorem selectWithinCellRoute_exists_of_occupied (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (q x : Site (n+3))
    (hx : gridCellIndex B x = q) (hcell : x ∈ cellSites (gridCellCorner B q) B)
    (hex : ∀ u, ∀ᶠ k in atTop, u ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ u, (z.2 u).1 = false → (z.2 u).2 = Matching.straight (n+3))
    (hc : x ∈ zeroCutMarkedGridCore (B := B) L M K h (fun u => (z.2 u).1)
      (fun u => (z.2 u).2) (anchorGeometryDigits z)) :
    ∃ w, selectWithinCellRoute (B := B) L M K h q x z = some w := by
  obtain ⟨a,w,ha,hw⟩ := originalWithinCellAnchorRoute_exists hb L M K h hcap hsize hpos z
    q x hx hcell hex hstraight hc
  have hE : ∃ j, ∃ w, Encodable.encode w = j ∧ withinCellRouteEligible (B := B) L M K h q x z w :=
    ⟨_,w,rfl,a,ha,hw⟩
  obtain ⟨v,hv,_⟩ := Nat.find_spec hE
  exact ⟨v,by rw [selectWithinCellRoute,dite_eq_left hE,← hv,Encodable.encodek]⟩

end LorentzMirror.Homogenization
