import LorentzMirror.Homogenization.RootedCoreShift
import LorentzMirror.Moments.FullBoxCoreReport

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Moments.CutVolume.RouteSection LorentzMirror.Retention

variable {d B : ℕ} [NeZero B]

omit [NeZero B] in
private theorem clippedTriple_iff (sites : Finset (Site d)) (corner x : Site d) :
    InClippedTriple sites corner x B ↔ x ∈ sites ∩ markedCellTriple B corner := by
  unfold InClippedTriple markedCellTriple
  rw [Finset.mem_inter]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    let q (i : Fin d) : Fin (3*B) := ⟨(x i - (corner i - B)).toNat, by
      have hi := h i
      have h0 : 0 ≤ x i - (corner i - (B : ℤ)) := by omega
      have ht : x i - (corner i - (B : ℤ)) < ((3*B : ℕ) : ℤ) := by push_cast; omega
      rw [← Int.toNat_of_nonneg h0] at ht
      exact_mod_cast ht⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,funext fun i => ?_⟩
    have h0 : 0 ≤ x i - (corner i - (B : ℤ)) := by have := (h i).1; omega
    change corner i - B + (((x i - (corner i - B)).toNat : ℕ) : ℤ) = x i
    rw [Int.toNat_of_nonneg h0]
    ring
  · rintro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    intro i
    have hq : ((q i).val : ℤ) < ((3*B : ℕ) : ℤ) := by exact_mod_cast (q i).isLt
    have hn : (0 : ℤ) ≤ (q i).val := by positivity
    push_cast at hq
    change corner i - B ≤ corner i - B + (q i).val ∧
      corner i - B + (q i).val < corner i + 2*(B : ℤ)
    omega

private def MarkedTestTrail.toLinked {mark : Site d → Bool} {n : ℕ}
    (w : MarkedTestTrail mark n) : LinkedBondTrail d n where
  state i := (w.site i, w.port i)
  linked := w.step
  simple := w.distinct

private def MarkedTestTrail.ofLinked {mark : Site d → Bool} {n : ℕ}
    (w : LinkedBondTrail d n)
    (h : ∀ i : Fin n, mark (w.state i.succ).1 = false →
      (w.state i.succ).2 = (w.state i.castSucc).2) : MarkedTestTrail mark n where
  site i := (w.state i).1
  port i := (w.state i).2
  step := w.linked
  distinct := w.simple
  straight := h

private theorem planeLine_eq_image (i j : Fin d) (hij : i ≠ j) (offset : Fin d → Fin B) :
    (Finset.univ.filter (cellPlaneLine i j offset)) =
      Finset.univ.image (fun k : Fin B => CellLine.atOffset i (Function.update offset j k)) := by
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cellPlaneLine]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨L.base j, ?_⟩
    cases L with
    | mk axis base hzero =>
      change axis = i at ha
      subst axis
      have he : Function.update (Function.update offset j (base j)) i 0 = base := by
        funext k
        by_cases hi : k = i
        · subst k
          rw [Function.update_self]
          exact (Fin.ext (by simpa using hzero) : base i = 0).symm
        · by_cases hj : k = j
          · simp [hj,hij.symm]
          · simpa [Function.update_of_ne hi,Function.update_of_ne hj] using (hb k hi hj).symm
      simp [CellLine.atOffset,he]
  · rintro ⟨k,rfl⟩
    exact ⟨rfl, fun u hi hj => by simp [CellLine.atOffset,Function.update_of_ne hi,Function.update_of_ne hj]⟩

private theorem card_incompletePlane_eq {complete : Finset (CellLine d B)}
    (i j : Fin d) (hij : i ≠ j) (offset : Fin d → Fin B) :
    (Finset.univ.filter fun L => cellPlaneLine i j offset L ∧ L ∉ complete).card =
      (Finset.univ.filter fun k : Fin B => CellLine.atOffset i (Function.update offset j k) ∉ complete).card := by
  let f := fun k : Fin B => CellLine.atOffset i (Function.update offset j k)
  have hf : Function.Injective f := by
    intro k l h
    simpa [f,CellLine.atOffset,Function.update_of_ne hij.symm] using congrArg (fun L : CellLine d B => L.base j) h
  have he : (Finset.univ.filter fun L => cellPlaneLine i j offset L ∧ L ∉ complete) =
      (Finset.univ.filter (fun k => f k ∉ complete)).image f := by
    rw [← Finset.filter_filter, planeLine_eq_image i j hij offset]
    ext L
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k,rfl⟩,h⟩
      exact ⟨k,h,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨⟨k,rfl⟩,h⟩
  rw [he,Finset.card_image_of_injective _ hf]

/-- The rooted cell test and the actual finite moment-report test on a
cell inside the physical box are identical on every physical sample. -/
theorem markedCellGood_iff_momentCellGood (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corner : Site d) (inside : cellSites corner B ⊆ V.sites)
    (L K M : ℕ) (slope : ℝ) :
    MarkedCellGood B L M K slope mark V.sites corner (Active ω (keptBonds V.sites V.cuts)) ↔
      MomentCellGood V ω mark corner inside L K M slope := by
  have hc : completeMarkedLines B corner (Active ω (keptBonds V.sites V.cuts)) =
      V.actualCompleteLines corner inside ω := by
    ext ℓ
    simp only [completeMarkedLines,actualCompleteLines,Finset.mem_filter,Finset.mem_univ,true_and]
    change (∀ k side, Active ω (keptBonds V.sites V.cuts) (ℓ.site corner k,ℓ.axis,side)) ↔
      (∀ k side, V.Active ω (.inl (V.lineDart inside ℓ k side)))
    exact forall_congr' fun k => forall_congr' fun side =>
      (V.active_iff_retention ω (V.lineDart inside ℓ k side)).symm
  have he (U S : Finset (CellLine d B)) : contactsCut (markedCellContacts B corner mark)
      CellLine.fullContactTail CellLine.fullContactHead U S =
      (CellLine.completeContactBoundary U S).filter (fun e => mark (fun i => corner i + (e.2 i : ℤ)) = true) := by
    ext e
    simp only [contactsCut,markedCellContacts,CellLine.completeContactBoundary,contactBoundary,
      Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  unfold MarkedCellGood
  rw [hc]
  constructor
  · rintro ⟨hl,ht,hp,hx⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro ℓ
      exact_mod_cast hl ℓ
    · intro n hn w hw hstraight
      exact_mod_cast ht n hn (MarkedTestTrail.ofLinked w hstraight)
        (fun i => (clippedTriple_iff V.sites corner _).mp (hw i))
    · intro ℓ i hne
      have h := hp i ℓ.axis hne ℓ.base
      rw [card_incompletePlane_eq i ℓ.axis hne ℓ.base] at h
      exact_mod_cast h
    · intro U S hU hS hh
      rw [← he]
      exact hx U hU S hS hh
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro ℓ
      exact_mod_cast h.lineCap ℓ
    · intro n hn w hw
      exact_mod_cast h.trailCap n hn w.toLinked
        (fun i => (clippedTriple_iff V.sites corner _).mpr (hw i)) w.straight
    · intro i j hij off
      rw [card_incompletePlane_eq i j hij off]
      have hL := h.slices (CellLine.atOffset j off) i hij
      have hfilter : (Finset.univ.filter (fun k : Fin B =>
          CellLine.atOffset i (Function.update (CellLine.atOffset j off).base j k) ∉
            V.actualCompleteLines corner inside ω)) =
          (Finset.univ.filter (fun k : Fin B => CellLine.atOffset i (Function.update off j k) ∉
            V.actualCompleteLines corner inside ω)) := by
        ext k
        rw [Finset.mem_filter,Finset.mem_filter]
        simp only [Finset.mem_univ,true_and,CellLine.atOffset,Function.update_idem]
      change (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset i (Function.update (CellLine.atOffset j off).base j k) ∉
          V.actualCompleteLines corner inside ω)).card ≤ K at hL
      rw [hfilter] at hL
      exact_mod_cast hL
    · intro U hU S hS hh
      rw [he]
      exact h.expand U S hU hS hh

private theorem physicalTileGood_congr_below {b top : ℕ} (hb : 0 < b)
    {left right : Site d → Prop}
    (he : ∀ x, (tileParent b)^[top] x = 0 → (left x ↔ right x))
    (h : ℕ) (x : Site d) (hle : h ≤ top)
    (hx : (tileParent b)^[top-h] x = 0) :
    physicalTileGood b left h x ↔ physicalTileGood b right h x := by
  induction h generalizing x with
  | zero => exact he x (by simpa using hx)
  | succ h ih =>
    change ((physicalChildren b x).filter (fun y => ¬physicalTileGood b left h y)).card ≤ 1 ↔
      ((physicalChildren b x).filter (fun y => ¬physicalTileGood b right h y)).card ≤ 1
    have hf : ((physicalChildren b x).filter (fun y => ¬physicalTileGood b left h y)) =
        (physicalChildren b x).filter (fun y => ¬physicalTileGood b right h y) := by
      apply Finset.filter_congr
      intro y hy
      have hparent := (mem_physicalChildren hb x y).mp hy
      apply not_congr
      apply ih y (by omega)
      rw [show top-h = (top-(h+1))+1 by omega, Function.iterate_succ_apply, hparent]
      exact hx
    rw [hf]

private theorem cellCoords_top_iff (b top : ℕ) (hb : 0 < b) (x : Site d) :
    (tileParent b)^[top] x = 0 ↔ ∃ c : AmbientCell d (b^top), cellCoords c = x := by
  have hp : (0 : ℤ) < (b : ℤ)^top := pow_pos (by exact_mod_cast hb) _
  constructor
  · intro hx
    have hbound (i : Fin d) : 0 ≤ x i ∧ x i < (b : ℤ)^top := by
      have h := congrFun hx i
      rw [iterate_tileParent_apply] at h
      change x i / (b : ℤ)^top = 0 at h
      have h₁ := Int.ediv_mul_le (x i) hp.ne'
      have h₂ := Int.lt_ediv_add_one_mul_self (x i) hp
      rw [h,zero_mul] at h₁
      rw [h,zero_add,one_mul] at h₂
      exact ⟨h₁,h₂⟩
    let c (i : Fin d) : Fin (b^top) := ⟨(x i).toNat, by
      have h := (hbound i).2
      rw [← Int.toNat_of_nonneg (hbound i).1] at h
      exact_mod_cast h⟩
    exact ⟨c, funext fun i => Int.toNat_of_nonneg (hbound i).1⟩
  · rintro ⟨c,rfl⟩
    funext i
    rw [iterate_tileParent_apply]
    change ((c i).val : ℤ) / (b : ℤ)^top = 0
    exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (c i).isLt)

omit [NeZero B] in
private theorem frontierCorners_eq_ambient (b top : ℕ) (hb : 0 < b)
    (left right : Site d → Prop) (anchor : Site d)
    (he : ∀ x, (tileParent b)^[top] x = 0 → (left x ↔ right x)) :
    (Finset.univ.filter fun c : AmbientCell d (b^top) => cellCoords c ∈
      physicalTileFrontier b top left (({0} : Finset (Site d)).filter
        (physicalTileGood b left top)) top).image (fun c => tileLower anchor B (cellCoords c)) =
      frontierCorners anchor B b top right := by
  have ht : physicalTileGood b left top 0 ↔ physicalTileGood b right top 0 :=
    physicalTileGood_congr_below hb he top 0 le_rfl (by simp)
  have hs : ∀ x : Site d, x ∈ physicalTileFrontier b top left (({0} : Finset (Site d)).filter
        (physicalTileGood b left top)) top ↔
      x ∈ physicalTileFrontier b top right (({0} : Finset (Site d)).filter
        (physicalTileGood b right top)) top := by
    intro x
    simp only [mem_physicalTileFrontier_chain hb _ _ _ le_rfl,Finset.mem_filter,
      Finset.mem_singleton,Nat.sub_self,zero_add]
    by_cases hx : (tileParent b)^[top] x = 0
    · simp only [hx,true_and,ht]
      refine and_congr Iff.rfl ?_
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      apply physicalTileGood_congr_below hb he i _ hi.le
      rw [← Function.iterate_add_apply,show top-i+i = top by omega]
      exact hx
    · simp [hx]
  have hr : frontierCorners anchor B b top right =
      (physicalTileFrontier b top right (({0} : Finset (Site d)).filter
        (physicalTileGood b right top)) top).image (tileLower anchor B) := by
    unfold frontierCorners
    split
    · rename_i h
      have hf : ({0} : Finset (Site d)).filter (physicalTileGood b right top) = {0} :=
        Finset.filter_true_of_mem (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ h)
      rw [hf]
    · rename_i h
      have hf : ({0} : Finset (Site d)).filter (physicalTileGood b right top) = ∅ := by simp [h]
      rw [hf]
      have hz : physicalTileFrontier b top right ∅ top = ∅ := by
        ext x
        rw [mem_physicalTileFrontier_chain hb _ _ _ le_rfl]
        simp
      rw [hz,Finset.image_empty]
  rw [hr]
  ext y
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨cellCoords c,(hs _).mp hc,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hx' := ((mem_physicalTileFrontier_chain hb right _ top le_rfl x).mp hx).1
    obtain ⟨c,rfl⟩ := (cellCoords_top_iff b top hb x).mp
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hx').1)
    exact ⟨c,(hs _).mpr hx,rfl⟩

/-- The centered rooted finite chart uses the exact report frontier,
including the case of an unsuccessful top tile. -/
theorem uncenteredMarkedGridCorners_eq_reportFrontier (b top : ℕ) [NeZero b] (hb : 0 < b)
    (V : CutVolume d) (hV : V.sites = cube d (B*b^top))
    (ω : Environment d) (mark : Site d → Bool) (L K M : ℕ) (slope : ℝ) :
    uncenteredMarkedGridCorners (B := B) (b := b) L M K slope mark ω V.cut top =
      frontierCorners (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top
        (momentCellBase V ω mark (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B L K M slope) := by
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let left (x : Site d) := MarkedCellGood B L M K slope mark V.sites
    (tileLower anchor B x) (Active ω (keptBonds V.sites V.cuts))
  let right := momentCellBase V ω mark anchor B L K M slope
  have he (x : Site d) (hx : (tileParent b)^[top] x = 0) : left x ↔ right x := by
    have hi : cellSites (tileLower anchor B x) B ⊆ V.sites := by
      rw [hV,cube_eq_cellSites_centered]
      exact cellSites_tileLower_subset_fullBox anchor hb x (Finset.mem_singleton.mpr hx)
    refine (markedCellGood_iff_momentCellGood V ω mark _ hi L K M slope).trans ?_
    exact ⟨fun h => ⟨hi,h⟩,fun ⟨_,h⟩ => h⟩
  have hc : ∀ c : AmbientCell d (b^top), tileLower anchor B (cellCoords c) = ambientCellCorner B c := by
    intro c
    funext i
    simp only [tileLower,anchor,cellCoords,ambientCellCorner]
    ring
  have hm := frontierCorners_eq_ambient (B := B) b top hb left right anchor he
  simp_rw [hc] at hm
  rw [← hm]
  let rootBase (q : Site d) := MarkedCellGood B L M K slope mark (cube d (B*b^top))
    (fun j => (B : ℤ) * q j - ((B*b^top/2 : ℕ) : ℤ))
    (Active ω (keptBonds (cube d (B*b^top)) (cutSet V.cut)))
  have hbase : rootBase = left := by
    funext q
    have hq : (fun j => (B : ℤ) * q j - ((B*b^top/2 : ℕ) : ℤ)) = tileLower anchor B q := by
      funext i
      simp only [tileLower,anchor]
      ring
    unfold rootBase
    rw [hq]
    simp only [left,hV]
    rfl
  change (Finset.univ.filter fun c : AmbientCell d (b^top) => cellCoords c ∈
    physicalTileFrontier b top rootBase (({0} : Finset (Site d)).filter
      (physicalTileGood b rootBase top)) top).image (ambientCellCorner B) = _
  rw [hbase]

/-- The law of the original finite fair report selects the same physical
retained sites as the centered rooted finite chart. -/
theorem uncenteredMarkedGridCore_eq_report (b top : ℕ) [NeZero b] (hb : 0 < b)
    (L K M : ℕ) (slope : ℝ) :
    let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^top)
    ∀ (cut : CutSample sites),
      let V := sampleVolume sites cut
      ∀ (u : FairProfile V.sites V.cuts),
      uncenteredMarkedGridCore (B := B) (b := b) L M K slope
        (sampleMark u.1) (profileEnvironment sites u.1) V.cut top =
      fullBoxMomentCoreRule anchor hb L K M slope cut (fun i => (u.1 i).1)
        (observedActiveBits V u) := by
  intro anchor sites cut V u
  have hV : V.sites = cube d (B*b^top) := (cube_eq_cellSites_centered _ _).symm
  have hc := uncenteredMarkedGridCorners_eq_reportFrontier (B := B) b top hb V hV
    (profileEnvironment sites u.1) (sampleMark u.1) L K M slope
  rw [fullBoxMomentCoreRule_observed]
  unfold uncenteredMarkedGridCore
  let K₁ := uncenteredMarkedGridCorners (B := B) (b := b) L M K slope
    (sampleMark u.1) (profileEnvironment sites u.1) V.cut top
  let K₂ := frontierCorners anchor B b top (sampledCellBase sites anchor B L K M slope true (u.1,cut))
  have hK : K₁ = K₂ := hc
  have h₁ : ∀ c ∈ K₁, cellSites c B ⊆ cube d (B*b^top) :=
    uncenteredMarkedGridCorners_subset _ _ _ _ _ _ _ _
  have h₂ : ∀ c ∈ K₂, cellSites c B ⊆ V.sites :=
    frontierCorners_inside anchor hb _
  change (CutVolume.mk (cube d (B*b^top)) V.cut).retainedCore
      (profileEnvironment sites u.1) (sampleMark u.1) K₁ h₁ =
    V.retainedCore (profileEnvironment sites u.1) (sampleMark u.1) K₂ h₂
  have hbox : CutVolume.mk (cube d (B*b^top)) V.cut = V := by
    revert hV
    generalize hvol : V = W
    cases W with
    | mk domain cuts =>
      intro he
      change domain = cube d (B*b^top) at he
      rw [he]
  have transfer {U W : CutVolume d} (h : U = W) {A₁ A₂ : Finset (Site d)}
      (hk : A₁ = A₂) (ω : Environment d) (mark : Site d → Bool)
      (ha : ∀ c ∈ A₁, cellSites c B ⊆ U.sites)
      (hb : ∀ c ∈ A₂, cellSites c B ⊆ W.sites) :
      U.retainedCore ω mark A₁ ha = W.retainedCore ω mark A₂ hb := by
    subst W
    subst A₂
    rfl
  exact transfer hbox hK _ _ h₁ h₂

/-- Physical cores agree after any change preserving the marks inside
the original box and every active physical state. -/
theorem uncenteredMarkedGridCore_congr_active (b top : ℕ) [NeZero b] (hb : 0 < b)
    (L K M : ℕ) (slope : ℝ) (mark mark' : Site d → Bool) (ω η : Environment d)
    (cut cut' : PhysicalBond d → Bool)
    (hmark : ∀ x ∈ cube d (B*b^top), mark x = mark' x)
    (hactive : ∀ a : State d, a.1 ∈ cube d (B*b^top) →
      (Active ω (keptBonds (cube d (B*b^top)) (cutSet cut)) a ↔
       Active η (keptBonds (cube d (B*b^top)) (cutSet cut')) a)) :
    uncenteredMarkedGridCore (B := B) (b := b) L M K slope mark ω cut top =
      uncenteredMarkedGridCore (B := B) (b := b) L M K slope mark' η cut' top := by
  let box := cube d (B*b^top)
  let V : CutVolume d := ⟨box,cut⟩
  let W : CutVolume d := ⟨box,cut'⟩
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let left := momentCellBase V ω mark anchor B L K M slope
  let right := momentCellBase W η mark' anchor B L K M slope
  have he (x : Site d) (hx : (tileParent b)^[top] x = 0) : left x ↔ right x := by
    let corner := tileLower anchor B x
    have inside : cellSites corner B ⊆ box := by
      unfold box
      rw [cube_eq_cellSites_centered]
      exact cellSites_tileLower_subset_fullBox anchor hb x (Finset.mem_singleton.mpr hx)
    have h₁ : left x ↔ MomentCellGood V ω mark corner inside L K M slope :=
      ⟨fun ⟨_,h⟩ => h, fun h => ⟨inside,h⟩⟩
    have h₂ : right x ↔ MomentCellGood W η mark' corner inside L K M slope :=
      ⟨fun ⟨_,h⟩ => h, fun h => ⟨inside,h⟩⟩
    rw [h₁,h₂,← markedCellGood_iff_momentCellGood,← markedCellGood_iff_momentCellGood]
    change MarkedCellGood B L M K slope mark box corner
      (Active ω (keptBonds box (cutSet cut))) ↔ MarkedCellGood B L M K slope mark' box corner
      (Active η (keptBonds box (cutSet cut')))
    exact markedCellGood_agrees L M K slope corner box inside hmark (fun x hx p => hactive (x,p) hx)
  have hcorners : frontierCorners anchor B b top left = frontierCorners anchor B b top right :=
    (frontierCorners_eq_ambient (B := B) b top hb left left anchor (fun _ _ => Iff.rfl)).symm.trans
      (frontierCorners_eq_ambient (B := B) b top hb left right anchor he)
  let C := uncenteredMarkedGridCorners (B := B) (b := b) L M K slope mark ω cut top
  let C' := uncenteredMarkedGridCorners (B := B) (b := b) L M K slope mark' η cut' top
  have hc : C = C' := (uncenteredMarkedGridCorners_eq_reportFrontier b top hb V rfl ω mark L K M slope).trans
    (hcorners.trans (uncenteredMarkedGridCorners_eq_reportFrontier b top hb W rfl η mark' L K M slope).symm)
  have hsub : ∀ c ∈ C, cellSites c B ⊆ box := uncenteredMarkedGridCorners_subset _ _ _ _ _ _ _ _
  have hsub' : ∀ c ∈ C', cellSites c B ⊆ box := uncenteredMarkedGridCorners_subset _ _ _ _ _ _ _ _
  have hline (c : Site d) (p : cellSites c B ⊆ box) (ℓ : CellLine d B) :
      V.CompleteLine ω p ℓ ↔ W.CompleteLine η p ℓ := by
    unfold CutVolume.CompleteLine
    exact forall_congr' fun k => forall_congr' fun side =>
      (V.active_iff_retention ω (V.lineDart p ℓ k side)).trans
        ((hactive _ (p (ℓ.site_mem_cell c k))).trans
        (W.active_iff_retention η (W.lineDart p ℓ k side)).symm)
  ext x
  change x ∈ V.retainedCore ω mark C hsub ↔ x ∈ W.retainedCore η mark' C' hsub'
  simp only [retainedCore,Finset.mem_filter]
  constructor
  · rintro ⟨hx,hm,c,hc',ℓ,k,hl,hx'⟩
    exact ⟨hx,hmark x hx ▸ hm,c,hc ▸ hc',ℓ,k,(hline c _ ℓ).mp hl,hx'⟩
  · rintro ⟨hx,hm,c,hc',ℓ,k,hl,hx'⟩
    exact ⟨hx,(hmark x hx).symm ▸ hm,c,hc.symm ▸ hc',ℓ,k,(hline c _ ℓ).mpr hl,hx'⟩

end LorentzMirror.Homogenization
