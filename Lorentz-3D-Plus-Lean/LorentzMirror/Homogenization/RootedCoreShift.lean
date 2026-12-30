import LorentzMirror.Homogenization.RootedFairShift
import LorentzMirror.Homogenization.GridCoreReports

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B]

theorem cellSites_rebase (corner x : Site d) (side : ℕ) :
    CutVolume.cellSites (-x+corner) side = rebaseBox (CutVolume.cellSites corner side) x := by
  ext y
  rw [mem_rebaseBox]
  constructor
  · intro hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨q,hq,?_⟩
    funext j
    simp [Pi.add_apply,Pi.neg_apply,add_assoc]
  · intro hy
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨q,hq,?_⟩
    funext j
    have hp := congrFun he j
    simp only [Pi.add_apply] at hp
    simp only [Pi.add_apply,Pi.neg_apply]
    omega

theorem markedCellTriple_rebase (corner x : Site d) :
    markedCellTriple B (-x+corner) = rebaseBox (markedCellTriple B corner) x := by
  unfold markedCellTriple
  rw [show (fun j => (-x+corner) j - (B : ℤ)) = -x + (fun j => corner j - (B : ℤ)) by
    funext j; simp [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg,add_assoc],cellSites_rebase]

theorem cellLine_site_rebase (L : CutVolume.CellLine d B) (corner x : Site d)
    (k : Fin B) : x + L.site (-x+corner) k = L.site corner k := by
  funext j
  simp [CutVolume.CellLine.site,Pi.add_apply,Pi.neg_apply,add_assoc]

private def shiftMarkedTestTrail (x : Site d) (mark : Site d → Bool) (n : ℕ)
    (w : MarkedTestTrail (fun y => mark (x+y)) n) : MarkedTestTrail mark n where
  site i := x + w.site i
  port := w.port
  step i := by rw [w.step i,add_assoc]
  distinct i j h := by
    have he : shiftBond x (physicalBond (w.site i,w.port i)) =
        shiftBond x (physicalBond (w.site j,w.port j)) := by
      rw [← physicalBond_shiftState,← physicalBond_shiftState]
      exact h
    exact w.distinct ((shiftBond x).injective he)
  straight := w.straight

private def rebaseMarkedTestTrail (x : Site d) (mark : Site d → Bool) (n : ℕ)
    (w : MarkedTestTrail mark n) : MarkedTestTrail (fun y => mark (x+y)) n where
  site i := -x + w.site i
  port := w.port
  step i := by rw [w.step i,add_assoc]
  distinct i j h := by
    apply w.distinct
    exact (shiftBond (-x)).injective (by
      rw [← physicalBond_shiftState,← physicalBond_shiftState]
      exact h)
  straight i hb := w.straight i (by simpa [← add_assoc] using hb)

/-- The complete base-cell test is covariant under box translation.
This includes the clipped distinct-bond trails and marked contacts. -/
theorem markedCellGood_rebase (lineCap trailCap incompleteCap expansion : ℝ)
    (x corner : Site d) (box : Finset (Site d)) (mark : Site d → Bool)
    (a : State d → Prop) :
    MarkedCellGood B lineCap trailCap incompleteCap expansion (fun y => mark (x+y))
      (rebaseBox box x) (-x+corner) (fun s => a (shiftState x s)) ↔
    MarkedCellGood B lineCap trailCap incompleteCap expansion mark box corner a := by
  have hLines : completeMarkedLines B (-x+corner) (fun s => a (shiftState x s)) =
      completeMarkedLines B corner a := by
    ext L
    simp only [completeMarkedLines,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> intro h k side
    · simpa only [shiftState,cellLine_site_rebase] using h k side
    · simpa only [shiftState,cellLine_site_rebase] using h k side
  have hContact : markedCellContacts B (-x+corner) (fun y => mark (x+y)) =
      markedCellContacts B corner mark := by
    ext e
    simp only [markedCellContacts,Finset.mem_filter,Finset.mem_univ,true_and]
    have hq : x + (fun j => (-x+corner) j + ((e.2 j).val : ℤ)) =
        (fun j => corner j + ((e.2 j).val : ℤ)) := by
      funext j
      simp [Pi.add_apply,Pi.neg_apply,add_assoc]
    rw [hq]
  unfold MarkedCellGood
  rw [hLines,hContact,markedCellTriple_rebase]
  constructor
  · rintro ⟨hline,htrail,hp,he⟩
    refine ⟨?_,?_,hp,he⟩
    · intro L
      simpa only [cellLine_site_rebase] using hline L
    · intro n hn w hw
      let W := rebaseMarkedTestTrail x mark n w
      have hW (i : Fin (n+1)) : W.site i ∈ rebaseBox box x ∩ rebaseBox (markedCellTriple B corner) x := by
        rw [Finset.mem_inter,mem_rebaseBox,mem_rebaseBox]
        simpa [W,rebaseMarkedTestTrail,← add_assoc,Finset.mem_inter] using hw i
      have h := htrail n hn W hW
      simpa [W,rebaseMarkedTestTrail,← add_assoc] using h
  · rintro ⟨hline,htrail,hp,he⟩
    refine ⟨?_,?_,hp,he⟩
    · intro L
      simpa only [cellLine_site_rebase] using hline L
    · intro n hn w hw
      let W := shiftMarkedTestTrail x mark n w
      have hW (i : Fin (n+1)) : W.site i ∈ box ∩ markedCellTriple B corner := by
        have h := hw i
        rw [Finset.mem_inter,mem_rebaseBox,mem_rebaseBox] at h
        exact Finset.mem_inter.mpr h
      exact htrail n hn W hW

theorem physicalBond_mem_keptBonds_rebase (V : CutVolume d) (x : Site d) (a : State d) :
    physicalBond a ∈ keptBonds (rebaseVolume V x).sites (rebaseVolume V x).cuts ↔
      physicalBond (shiftState x a) ∈ keptBonds V.sites V.cuts := by
  rw [physicalBond_mem_keptBonds,physicalBond_mem_keptBonds,physicalBond_shiftState,
    reverseState_shiftState]
  change ((shiftBond x (physicalBond a) ∉ V.cuts) ∧ a.1 ∈ rebaseBox V.sites x ∧
    (reverseState a).1 ∈ rebaseBox V.sites x) ↔
    (shiftBond x (physicalBond a) ∉ V.cuts ∧ x + a.1 ∈ V.sites ∧
      x + (reverseState a).1 ∈ V.sites)
  simp only [mem_rebaseBox]

theorem active_keptBonds_rebase (V : CutVolume d) (x : Site d) (ω : Environment d) (a : State d) :
    Active (translate x ω) (keptBonds (rebaseVolume V x).sites (rebaseVolume V x).cuts) a ↔
      Active ω (keptBonds V.sites V.cuts) (shiftState x a) := by
  unfold Active
  simp_rw [physicalBond_mem_keptBonds_rebase,stateAt_shiftState,reverseState_shiftState]

private theorem completeLine_rebase (V : CutVolume d) (x corner : Site d)
    (ω : Environment d) (L : CutVolume.CellLine d B)
    (h : CutVolume.cellSites corner B ⊆ V.sites)
    (h' : CutVolume.cellSites (-x+corner) B ⊆ (rebaseVolume V x).sites) :
    (rebaseVolume V x).CompleteLine (translate x ω) h' L ↔ V.CompleteLine ω h L := by
  apply forall_congr'
  intro k
  apply forall_congr'
  intro side
  rw [(rebaseVolume V x).active_iff_retention,V.active_iff_retention,active_keptBonds_rebase]
  change Active ω (keptBonds V.sites V.cuts) (x + L.site (-x+corner) k,L.axis,side) ↔
    Active ω (keptBonds V.sites V.cuts) (L.site corner k,L.axis,side)
  rw [cellLine_site_rebase]

/-- Retained marked line vertices are covariant under the same shift
of the retained cell corners. -/
theorem retainedCore_rebase (V : CutVolume d) (x : Site d) (ω : Environment d)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (h : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (h' : ∀ c ∈ rebaseBox corners x,
      CutVolume.cellSites c B ⊆ (rebaseVolume V x).sites) :
    (rebaseVolume V x).retainedCore (translate x ω) (fun y => mark (x+y)) (rebaseBox corners x) h' =
      rebaseBox (V.retainedCore ω mark corners h) x := by
  ext y
  rw [mem_rebaseBox]
  simp only [CutVolume.retainedCore,Finset.mem_filter]
  have hy : y ∈ (rebaseVolume V x).sites ↔ x+y ∈ V.sites := mem_rebaseBox V.sites x y
  constructor
  · rintro ⟨hy',hm,c,hc,L,k,hL,he⟩
    refine ⟨hy.mp hy',hm,x+c,(mem_rebaseBox corners x c).mp hc,L,k,?_,?_⟩
    · have hcc : -x + (x+c) = c := by simp [← add_assoc]
      have h'c := (completeLine_rebase V x (x+c) ω L
        (h _ ((mem_rebaseBox corners x c).mp hc)) (by simpa only [hcc] using h' c hc)).mp
      exact h'c (by simpa only [hcc] using hL)
    · have hlo := cellLine_site_rebase L (x+c) x k
      rw [show -x + (x+c) = c by simp [← add_assoc],he] at hlo
      exact hlo.symm
  · rintro ⟨hy',hm,c,hc,L,k,hL,he⟩
    have hc' : -x+c ∈ rebaseBox corners x := (mem_rebaseBox corners x _).mpr
      (by simpa [← add_assoc] using hc)
    refine ⟨hy.mpr hy',hm,-x+c,hc',L,k,(completeLine_rebase V x c ω L
      (h c hc) (h' _ hc')).mpr hL,?_⟩
    exact add_left_cancel ((cellLine_site_rebase L c x k).trans he)

variable [NeZero b]

private def topCellCorner (B n : ℕ) (q : Site d) : Site d :=
  fun j => (B : ℤ) * q j - ((B*n/2 : ℕ) : ℤ)

private theorem rootedCorner_eq_rebase (digits : Fin d → ℕ → Fin b) (n : ℕ) (q : Site d) :
    rootedCorner (B := B) digits n q =
      -ambientCellCorner B (digitAmbientRoot digits n) + topCellCorner B (b^n) q := by
  funext j
  simp only [rootedCorner,gridCellCorner,tileOrigin,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    pow_zero,Int.ediv_one,ambientCellCorner,topCellCorner]
  ring

/-- The uncentered finite box has a single retained-core construction,
shared by all ambient root cells. -/
noncomputable def uncenteredMarkedGridCorners (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (cut : PhysicalBond d → Bool) (n : ℕ) :
    Finset (Site d) :=
  let box := cube d (B*b^n)
  let base q := MarkedCellGood B lineCap trailCap incompleteCap expansion mark box
    (topCellCorner B (b^n) q) (Active ω (keptBonds box (cutSet cut)))
  (Finset.univ.filter fun c : AmbientCell d (b^n) => cellCoords c ∈
      physicalTileFrontier b n base ((({0} : Finset (Site d))).filter (physicalTileGood b base n)) n).image
    (ambientCellCorner B)

theorem uncenteredMarkedGridCorners_subset (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (cut : PhysicalBond d → Bool) (n : ℕ) :
    ∀ c ∈ uncenteredMarkedGridCorners (B := B) (b := b)
      lineCap trailCap incompleteCap expansion mark ω cut n,
      CutVolume.cellSites c B ⊆ cube d (B*b^n) := by
  intro c hc
  unfold uncenteredMarkedGridCorners at hc
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  exact ambientCell_subset_cube B (b^n) q

noncomputable def uncenteredMarkedGridCore (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (cut : PhysicalBond d → Bool) (n : ℕ) :
    Finset (Site d) :=
  (CutVolume.mk (cube d (B*b^n)) cut).retainedCore ω mark
    (uncenteredMarkedGridCorners (B := B) (b := b) lineCap trailCap incompleteCap expansion mark ω cut n)
    (uncenteredMarkedGridCorners_subset (b := b) lineCap trailCap incompleteCap expansion mark ω cut n)

/-- Every rooted finite retained core is exactly the spatial rebase of
one uncentered physical core. In particular the root affects the
coordinate names and does not select a different physical frontier. -/
theorem finiteMarkedGridCore_eq_rebase_uncentered (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (cut : PhysicalBond d → Bool)
    (digits : Fin d → ℕ → Fin b) (n : ℕ) :
    let x := ambientCellCorner B (digitAmbientRoot digits n)
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
      (fun y => mark (x+y)) (translate x ω) digits (cut ∘ shiftBond x) n =
    rebaseBox (uncenteredMarkedGridCore (B := B) (b := b)
      lineCap trailCap incompleteCap expansion mark ω cut n) x := by
  intro x
  let V := CutVolume.mk (cube d (B*b^n)) cut
  let F := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion
    (fun y => mark (x+y)) (translate x ω) digits (cut ∘ shiftBond x) n
  let G (q : Site d) := MarkedCellGood B lineCap trailCap incompleteCap expansion mark V.sites
    (topCellCorner B (b^n) q) (Active ω (keptBonds V.sites V.cuts))
  have hbase : F = G := by
    funext q
    apply propext
    unfold F finiteMarkedGridBase G
    rw [rootedCorner_eq_rebase]
    have hact : Active (translate x ω) (keptBonds (rebaseVolume V x).sites (rebaseVolume V x).cuts) =
        (fun s => Active ω (keptBonds V.sites V.cuts) (shiftState x s)) :=
      funext fun s => propext (active_keptBonds_rebase V x ω s)
    change MarkedCellGood B lineCap trailCap incompleteCap expansion (fun y => mark (x+y))
      (rebaseVolume V x).sites (-x+topCellCorner B (b^n) q)
      (Active (translate x ω) (keptBonds (rebaseVolume V x).sites (rebaseVolume V x).cuts)) ↔ _
    rw [hact]
    exact markedCellGood_rebase lineCap trailCap incompleteCap expansion x _ _ _ _
  let corners := uncenteredMarkedGridCorners (B := B) (b := b)
    lineCap trailCap incompleteCap expansion mark ω cut n
  have hcorners : rootedRetainedGridCorners (B := B) digits n F = rebaseBox corners x := by
    unfold rootedRetainedGridCorners corners uncenteredMarkedGridCorners rebaseBox
    rw [hbase,Finset.map_eq_image,Finset.image_image]
    congr 1
    funext c
    exact rootedCorner_eq_rebase digits n (cellCoords c)
  let h := uncenteredMarkedGridCorners_subset (B := B) (b := b)
    lineCap trailCap incompleteCap expansion mark ω cut n
  have h' : ∀ c ∈ rebaseBox corners x,
      CutVolume.cellSites c B ⊆ (rebaseVolume V x).sites := by
    rw [← hcorners]
    exact rootedRetainedGridCorners_subset digits n F
  change (rebaseVolume V x).retainedCore (translate x ω) (fun y => mark (x+y))
    (rootedRetainedGridCorners (B := B) digits n F) (rootedRetainedGridCorners_subset digits n F) =
      rebaseBox (V.retainedCore ω mark corners h) x
  rw [← retainedCore_rebase V x ω mark corners h h']
  have congrCorners (c c' : Finset (Site d)) (he : c = c')
      (hc : ∀ q ∈ c, CutVolume.cellSites q B ⊆ (rebaseVolume V x).sites)
      (hc' : ∀ q ∈ c', CutVolume.cellSites q B ⊆ (rebaseVolume V x).sites) :
      (rebaseVolume V x).retainedCore (translate x ω) (fun y => mark (x+y)) c hc =
      (rebaseVolume V x).retainedCore (translate x ω) (fun y => mark (x+y)) c' hc' := by
    subst c'
    rfl
  exact congrCorners _ _ hcorners _ _

end LorentzMirror.Homogenization
