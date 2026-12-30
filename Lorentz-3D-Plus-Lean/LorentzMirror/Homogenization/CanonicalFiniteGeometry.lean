import LorentzMirror.Homogenization.CanonicalReturnLimit
import LorentzMirror.Homogenization.CutFootprintSigns

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The finite retained mask uses exactly the first (n) phase digits. -/
theorem finiteMarkedGridCore_extendDigitPrefix
    (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool) (ω : Environment d)
    (digits : Fin d × ℕ → Fin b) (cut : PhysicalBond d → Bool) (n : ℕ) :
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω
      (extendDigitPrefix n (readDigitPrefix n digits)) cut n =
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω
      (fun j k => digits (j,k)) cut n := by
  let D₁ := extendDigitPrefix n (readDigitPrefix n digits)
  let D₂ := fun j k => digits (j,k)
  let V₁ : CutVolume d := ⟨digitRootBox B D₁ n,cut⟩
  let V₂ : CutVolume d := ⟨digitRootBox B D₂ n,cut⟩
  have hbox : V₁.sites = V₂.sites := digitRootBox_extendDigitPrefix n digits
  have hc (q : Site d) : rootedCorner (B := B) D₁ n q = rootedCorner (B := B) D₂ n q :=
    rootedCorner_extendDigitPrefix n digits q
  let F (D : Fin d → ℕ → Fin b) :=
    finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  have hbase : F D₁ = F D₂ := by
    funext q
    unfold F finiteMarkedGridBase
    rw [digitRootBox_extendDigitPrefix n digits,hc q]
  let corners (D : Fin d → ℕ → Fin b) := rootedRetainedGridCorners (B := B) D n (F D)
  have hcorners : corners D₁ = corners D₂ := by
    unfold corners rootedRetainedGridCorners
    rw [hbase]
    congr 1
    funext c
    exact hc (cellCoords c)
  dsimp only [corners] at hcorners
  ext x
  change x ∈ V₁.retainedCore ω mark (corners D₁) (rootedRetainedGridCorners_subset D₁ n (F D₁)) ↔
    x ∈ V₂.retainedCore ω mark (corners D₂) (rootedRetainedGridCorners_subset D₂ n (F D₂))
  rw [mem_retainedCore_of_uniqueCell V₁ ω mark _
      (rootedRetainedGridCorners_subset D₁ n (F D₁)) _ x
      (rootedRetainedGridCorners_unique (B := B) D₁ n (F D₁) x),
    mem_retainedCore_of_uniqueCell V₂ ω mark _
      (rootedRetainedGridCorners_subset D₂ n (F D₂)) _ x
      (rootedRetainedGridCorners_unique (B := B) D₂ n (F D₂) x),hcorners]
  have hK : keptBonds V₁.sites V₁.cuts = keptBonds V₂.sites V₂.cuts := by
    change keptBonds V₁.sites (cutSet cut) = keptBonds V₂.sites (cutSet cut)
    rw [hbox]
  rw [hK]

theorem active_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (x : Site d) (hx : x ∈ V.sites) (p : Port d) :
    Active ω (keptBonds V.sites V.cuts) (x,p) ↔ Active η (keptBonds V.sites V.cuts) (x,p) := by
  let q : V.PortAt := (⟨x,hx⟩,p)
  exact ((V.active_iff_retention ω q).symm.trans (by rw [finiteBoxActive_congr V ω η he])).trans
    (V.active_iff_retention η q)

/-- Extending the finite marks and matching outside the physical
volume preserves all actual retained decisions inside that volume. -/
theorem finiteMarkedGridCore_boxMatching_congr
    (lineCap trailCap incompleteCap expansion : ℝ) (mark mark' : Site d → Bool)
    (ω η : Environment d) (digits : Fin d → ℕ → Fin b) (cut : PhysicalBond d → Bool) (n : ℕ)
    (hm : ∀ x ∈ digitRootBox B digits n, mark x = mark' x)
    (he : ∀ x ∈ digitRootBox B digits n, ω x = η x) :
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n =
      finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark' η digits cut n := by
  let V : CutVolume d := ⟨digitRootBox B digits n,cut⟩
  let F := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
  let G := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark' η digits cut n
  have ha := active_boxMatching_congr V ω η he
  have hbase : ∀ c : AmbientCell d (b^n), F (cellCoords c) ↔ G (cellCoords c) := by
    intro c
    exact markedCellGood_agrees lineCap trailCap incompleteCap expansion _ _
      (rootedCorner_in_box digits n c) hm ha
  have hf : rootedRetainedGridCorners (B := B) digits n F = rootedRetainedGridCorners (B := B) digits n G :=
    rootedRetainedGridCorners_agree (B := B) (Nat.pos_of_ne_zero (NeZero.ne b))
      digits n F G hbase
  ext x
  change x ∈ V.retainedCore ω mark _ (rootedRetainedGridCorners_subset digits n F) ↔
    x ∈ V.retainedCore η mark' _ (rootedRetainedGridCorners_subset digits n G)
  rw [mem_retainedCore_of_uniqueCell V ω mark _ (rootedRetainedGridCorners_subset digits n F) _ x
    (rootedRetainedGridCorners_unique (B := B) digits n F x),
    mem_retainedCore_of_uniqueCell V η mark' _ (rootedRetainedGridCorners_subset digits n G) _ x
      (rootedRetainedGridCorners_unique (B := B) digits n G x)]
  let corner := gridCellCorner B (gridCellIndex B x)
  constructor
  · rintro ⟨hmx,hc,L,k,hx,hl⟩
    have hsites := rootedRetainedGridCorners_subset digits n F corner hc
    exact ⟨(hm x (hsites (hx ▸ L.site_mem_cell corner k))) ▸ hmx,hf ▸ hc,L,k,hx,
      fun j side => (ha _ (hsites (L.site_mem_cell corner j)) _).mp (hl j side)⟩
  · rintro ⟨hmx,hc,L,k,hx,hl⟩
    have hsites := rootedRetainedGridCorners_subset digits n G corner hc
    exact ⟨(hm x (hsites (hx ▸ L.site_mem_cell corner k))).symm ▸ hmx,hf.symm ▸ hc,L,k,hx,
      fun j side => (ha _ (hsites (L.site_mem_cell corner j)) _).mpr (hl j side)⟩

/-- The retained core computed from the sampled report of the finite
atom is the actual rooted core in the complete digit and cut fields. -/
theorem retainedGridReportCore_onNormalizedAtom
    (lineCap trailCap incompleteCap expansion : ℝ) (digits : Fin d × ℕ → Fin b)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (cut : PhysicalBond d → Bool)
    (hQ : internalBonds (digitRootBox B (fun j k => digits (j,k)) n) ⊆ Q)
    (z : (Site d → Bool × Matching d) × (State d → Bool))
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    let D := extendDigitPrefix n (readDigitPrefix n digits)
    let c := extendCutFootprint Q (Q.restrict cut)
    let V := CutVolume.mk (digitRootBox B D n) c
    let w := sharedFairProfile V rank hr z
    retainedGridReportCore (B := B) D n lineCap trailCap incompleteCap expansion c
      (fun x => (w.1 x).1) (observedActiveBits V w) =
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
      (fun x => (z.1 x).1) (fun x => (z.1 x).2) (fun j k => digits (j,k)) cut n := by
  intro D c V w
  let mark (x : Site d) := (z.1 x).1
  let ω (x : Site d) := (z.1 x).2
  have hmask := retainedGridReportCore_eq (B := B) (Nat.pos_of_ne_zero (NeZero.ne b))
    D n lineCap trailCap incompleteCap expansion c w
  change _ = finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    mark ω (fun j k => digits (j,k)) cut n
  rw [hmask]
  calc
    _ = finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D c n := by
      apply finiteMarkedGridCore_boxMatching_congr
      · intro x hx
        change (if hx' : x ∈ V.sites then (w.1 ⟨x,hx'⟩).1 else false) = mark x
        rw [dite_eq_left hx]
        rfl
      · intro x hx
        exact sharedFairProfile_matching V rank hr z x hx
    _ = finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        mark ω (fun j k => digits (j,k)) c n :=
      finiteMarkedGridCore_extendDigitPrefix lineCap trailCap incompleteCap expansion mark ω digits c n
    _ = _ := finiteMarkedGridCore_extendCutFootprint lineCap trailCap incompleteCap expansion
      mark ω (fun j k => digits (j,k)) n Q hQ cut

/-- The finite variance plan's graph cylinder is the concrete signed
port readout on the actual sampled profile. -/
theorem finiteGraphCylinder_eq_physicalPortReadouts (V : CutVolume d)
    (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (w : FairProfile V.sites V.cuts) (hw : validMarkedProfile V w)
    (ports : List (State d)) (mark : Site d → Bool)
    (hm : ∀ x : V.sites, (w.1 x).1 = mark x.val) :
    let ω := profileEnvironment V.sites w.1
    let s := V.pathSignsOfHalfSigns ω w.2
    let K := selectCore (fun x => (w.1 x).1) (observedActiveBits V w)
    (finiteObservedGrid V selectCore w).map (finiteGraphCylinder V ports) =
      some (ports.map (finiteRootedGraphAt V ω s K mark)) := by
  intro ω s K
  have hB : V.exposureBoxOrientation ω s = w.2.boxOrientation := by
    unfold CutVolume.exposureBoxOrientation
    rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  unfold finiteObservedGrid
  rw [if_pos hw]
  apply congrArg some
  unfold finiteGraphCylinder
  apply List.map_congr_left
  intro a _
  unfold finiteRootedGraphAt
  split <;> rename_i hs
  · dsimp only
    change (V.cut (physicalBond a),(w.1 ⟨a.1,hs⟩).1,decide (w.2.boxOrientation.active a),
      decide (w.2.boxOrientation.outward a),_) =
      (V.cut (physicalBond a),mark a.1,decide ((V.exposureBoxOrientation ω s).active a),
      decide ((V.exposureBoxOrientation ω s).outward a),_)
    rw [hB,hm ⟨a.1,hs⟩]
  · rfl

/-- Every coordinate of the finite graph cylinder evaluated on the
normalized atom equals the raw rooted physical port observation. -/
theorem finiteGraphCylinder_onNormalizedAtom
    (lineCap trailCap incompleteCap expansion : ℝ) (digits : Fin d × ℕ → Fin b)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (cut : PhysicalBond d → Bool)
    (hQ : internalBonds (digitRootBox B (fun j k => digits (j,k)) n) ⊆ Q)
    (z : (Site d → Bool × Matching d) × (State d → Bool))
    (hblank : ∀ x, (z.1 x).1 = false → (z.1 x).2 = Matching.straight d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (ports : List (State d))
    (hports : ∀ a ∈ ports, physicalBond a ∈ Q) :
    let D := extendDigitPrefix n (readDigitPrefix n digits)
    let c := extendCutFootprint Q (Q.restrict cut)
    let V := CutVolume.mk (digitRootBox B D n) c
    let w := sharedFairProfile V rank hr z
    let K := retainedGridReportCore (B := B) D n lineCap trailCap incompleteCap expansion c
    let U := CutVolume.mk (digitRootBox B (fun j k => digits (j,k)) n) cut
    let ω := fun x => (z.1 x).2
    let mark := fun x => (z.1 x).1
    let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
      mark ω (fun j k => digits (j,k)) cut n
    (finiteObservedGrid V K w).map (finiteGraphCylinder V ports) =
      some (ports.map (finiteRootedGraphAt U ω (sharedPhysicalPathSigns U ω rank hr z.2) core mark)) := by
  intro D c V w K U ω mark core
  have hw : validMarkedProfile V w := fun x => hblank x.val
  have hm (x : V.sites) : (w.1 x).1 = mark x.val := rfl
  have hc : K (fun x => (w.1 x).1) (observedActiveBits V w) = core :=
    retainedGridReportCore_onNormalizedAtom lineCap trailCap incompleteCap expansion digits n Q cut
      hQ z rank hr
  rw [finiteGraphCylinder_eq_physicalPortReadouts V K w hw ports mark hm]
  apply congrArg some
  apply List.map_congr_left
  intro a ha
  rw [hc,sharedFairProfile_pathSigns]
  rw [finiteRootedGraphAt_boxMatching_congr V (profileEnvironment V.sites w.1) ω
    (sharedFairProfile_matching V rank hr z) core mark rank hr z.2 a]
  have hV : V = CutVolume.mk U.sites c :=
    congrArg (fun box => CutVolume.mk box c) (digitRootBox_extendDigitPrefix n digits)
  rw [hV]
  exact finiteRootedGraphAt_extendCutFootprint U.sites Q hQ cut ω core mark rank hr z.2 a (hports a ha)

end LorentzMirror.Homogenization
