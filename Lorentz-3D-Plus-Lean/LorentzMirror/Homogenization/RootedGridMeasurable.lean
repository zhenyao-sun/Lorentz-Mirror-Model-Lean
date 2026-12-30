import LorentzMirror.Homogenization.GridCoreStability
import LorentzMirror.Homogenization.MarkedCellMeasurable
import LorentzMirror.Homogenization.JointActivityLimit

open MeasureTheory Set Filter
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedGridSample (b d : ℕ) := (Fin d × ℕ → Fin b) × MarkedCutSample d

def sampleDigits (z : RootedGridSample b d) (j : Fin d) (n : ℕ) : Fin b := z.1 (j,n)

def sampleMark (z : RootedGridSample b d) (x : Site d) : Bool := (z.2.1 x).1

def sampleMatching (z : RootedGridSample b d) : Environment d := markedMatching z.2

def sampleCut (z : RootedGridSample b d) : PhysicalBond d → Bool := z.2.2

theorem measurable_sampleMark (x : Site d) : Measurable (fun z : RootedGridSample b d => sampleMark z x) :=
  measurable_fst.comp ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))

theorem measurable_sampleMatching : Measurable (sampleMatching : RootedGridSample b d → Environment d) :=
  measurable_markedMatching.comp measurable_snd

theorem measurable_sampleCut : Measurable (sampleCut : RootedGridSample b d → PhysicalBond d → Bool) :=
  measurable_snd.comp measurable_snd

local instance {X : Type*} : MeasurableSpace (Finset X) := ⊤
local instance {X : Type*} : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩

theorem measurable_sampleBox (n : ℕ) :
    Measurable (fun z : RootedGridSample b d => digitRootBox B (sampleDigits z) n) :=
  (measurable_of_countable (fun c : AmbientCell d (b^n) =>
    rebaseBox (cube d (B * b^n)) (ambientCellCorner B c))).comp
      ((measurable_digitAmbientRoot n).comp measurable_fst)

theorem measurableSet_sampleBox_containsBond (n : ℕ) (e : PhysicalBond d) :
    MeasurableSet {z : RootedGridSample b d | ∀ x ∈ e, x ∈ digitRootBox B (sampleDigits z) n} :=
  measurable_sampleBox (B := B) n
    ((Set.to_countable {Q : Finset (Site d) | ∀ x ∈ e, x ∈ Q}).measurableSet)

private theorem measurable_rootedCorner (n : ℕ) (q : Site d) :
    Measurable (fun z : RootedGridSample b d => rootedCorner (B := B) (sampleDigits z) n q) :=
  (measurable_of_countable (fun c : AmbientCell d (b^n) =>
    gridCellCorner B (q - fun j => ((c j).val : ℤ) / (b : ℤ)^0))).comp
      ((measurable_digitAmbientRoot n).comp measurable_fst)

private theorem measurable_phaseDigit (m : ℕ) :
    Measurable (fun z : RootedGridSample b d => fun j : Fin d => ((sampleDigits z j m).val : ℤ)) :=
  measurable_pi_iff.mpr fun j =>
    (measurable_of_countable (fun h : Fin b => (h.val : ℤ))).comp
      ((measurable_pi_apply (j,m)).comp measurable_fst)

theorem measurable_alignedAncestor (q : Site d) (m : ℕ) :
    Measurable (fun z : RootedGridSample b d => alignedAncestor (sampleDigits z) q m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_of_countable (fun t : Site d × Site d => tileParent b (t.1 + t.2))).comp
      (ih.prodMk (measurable_phaseDigit m))

private theorem measurable_alignedChildren (m : ℕ) (x : Site d) :
    Measurable (fun z : RootedGridSample b d => alignedTileChildren (sampleDigits z) m x) :=
  (measurable_of_countable (fun q : Site d => (physicalChildren b x).image fun y => y-q)).comp
    (measurable_phaseDigit m)

private theorem measurableSet_sampleBoxActive (n : ℕ) (a : State d) :
    MeasurableSet {z : RootedGridSample b d | Active (sampleMatching z)
      (keptBonds (digitRootBox B (sampleDigits z) n) (cutSet (sampleCut z))) a} := by
  let Ω := RootedGridSample b d
  let box (z : Ω) := digitRootBox B (sampleDigits z) n
  have hkeep (s : State d) (k : ℕ) : MeasurableSet
      {z : Ω | physicalBond (stateAt (sampleMatching z) s k) ∉ keptBonds (box z) (cutSet (sampleCut z))} := by
    have hp (Q : Finset (Site d)) : MeasurableSet
        {z : Ω | physicalBond (stateAt (sampleMatching z) s k) ∉ keptBonds Q (cutSet (sampleCut z))} := by
      have h := (measurableSet_physical_kept
        ((measurable_stateAt s k).comp (measurable_sampleMatching (b := b) (d := d))) (measurable_sampleCut (b := b) (d := d)) (Q : Set _)).compl
      convert h using 1
      ext z
      let y := stateAt (sampleMatching z) s k
      change (physicalBond y ∉ keptBonds Q (cutSet (sampleCut z))) ↔
        ¬(sampleCut z (physicalBond y) = false ∧ y.1 ∈ Q ∧ (reverseState y).1 ∈ Q)
      rw [physicalBond_mem_keptBonds]
      change ¬(¬sampleCut z (physicalBond y) = true ∧ y.1 ∈ Q ∧ (reverseState y).1 ∈ Q) ↔ _
      cases sampleCut z (physicalBond y) <;> simp
    have he : {z : Ω | physicalBond (stateAt (sampleMatching z) s k) ∉
          keptBonds (box z) (cutSet (sampleCut z))} =
        ⋃ Q : Finset (Site d), {z | box z = Q} ∩ {z | physicalBond (stateAt (sampleMatching z) s k) ∉
          keptBonds Q (cutSet (sampleCut z))} := by
      ext z
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨box z,rfl,h⟩, fun ⟨Q,hq,h⟩ => hq.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun Q => ((measurable_sampleBox (B := B) n)
      (measurableSet_singleton Q)).inter (hp Q)
  change MeasurableSet {z : Ω | Active (sampleMatching z) (keptBonds (box z) (cutSet (sampleCut z))) a}
  have he : {z : Ω | Active (sampleMatching z) (keptBonds (box z) (cutSet (sampleCut z))) a} =
      (⋃ k : ℕ, {z | physicalBond (stateAt (sampleMatching z) a k) ∉ keptBonds (box z) (cutSet (sampleCut z))}) ∪
      (⋃ k : ℕ, {z | physicalBond (stateAt (sampleMatching z) (reverseState a) k) ∉
        keptBonds (box z) (cutSet (sampleCut z))}) := by
    ext z
    simp [Active]
  rw [he]
  exact (MeasurableSet.iUnion (hkeep a)).union (MeasurableSet.iUnion (hkeep (reverseState a)))

theorem measurableSet_sampleInfiniteActive (a : State d) :
    MeasurableSet {z : RootedGridSample b d | Active (sampleMatching z) (infiniteKept (sampleCut z)) a} :=
  measurable_snd (measurableSet_markedInfiniteActive a)

set_option maxHeartbeats 600000 in
private theorem measurableSet_alignedGood (base : RootedGridSample b d → Site d → Prop)
    (hbase : ∀ x, MeasurableSet {z | base z x}) (m : ℕ) (x : Site d) :
    MeasurableSet {z | goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z))
      (base z) m x} := by
  induction m generalizing x with
  | zero => exact hbase x
  | succ m ih =>
    let Ω := RootedGridSample b d
    let good (z : Ω) (q : Site d) := goodAt (L := fun _ => Site d)
      (alignedTileChildren (sampleDigits z)) (base z) m q
    let ch (z : Ω) := alignedTileChildren (sampleDigits z) m x
    let filt (z : Ω × Finset (Site d)) := z.2.filter fun q => ¬good z.1 q
    have hh : Measurable filt := by
      apply measurable_from_prod_countable_left
      intro s
      convert measurable_filter_observations s (fun z q => ¬good z q)
        (fun q _ => (ih q).compl) using 1
      funext z
      ext q
      simp [filt]
    have hm := hh.comp (measurable_id.prodMk (measurable_alignedChildren (b := b) m x))
    have h := hm (show MeasurableSet {s : Finset (Site d) | s.card ≤ 1} from trivial)
    have he : {z : Ω | goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z))
        (base z) (m+1) x} =
      (filt ∘ (fun z : Ω => (z,ch z))) ⁻¹' {s | s.card ≤ 1} := by
      ext z
      simp only [mem_ofPred_eq,mem_preimage,Function.comp_apply,goodAt]
      have hF : ((alignedTileChildren (sampleDigits z) m x).filter fun q =>
          ¬goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z)) (base z) m q) =
          filt (z,ch z) := by
        ext q
        simp [filt,ch,good]
      rw [hF]
    exact he.symm ▸ h

theorem measurableSet_alignedGood_at (base : RootedGridSample b d → Site d → Prop)
    (hbase : ∀ x, MeasurableSet {z | base z x}) (q : Site d) (m : ℕ) :
    MeasurableSet {z | goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z))
      (base z) m (alignedAncestor (sampleDigits z) q m)} := by
  let Ω := RootedGridSample b d
  let x (z : Ω) := alignedAncestor (sampleDigits z) q m
  let P (z : Ω) (y : Site d) := goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z))
    (base z) m y
  have he : {z : Ω | P z (x z)} = ⋃ y : Site d, {z | x z = y} ∩ {z | P z y} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨x z,rfl,h⟩, fun ⟨y,hy,h⟩ => hy.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun y =>
    ((measurable_alignedAncestor q m) (measurableSet_singleton y)).inter
      (measurableSet_alignedGood base hbase m y)

theorem measurableSet_completeLine {Ω : Type*} [MeasurableSpace Ω]
    (corner x : Site d) (active : Ω → State d → Prop)
    (ha : ∀ a, MeasurableSet {z | active z a}) :
    MeasurableSet {z | completeLineAtSite (B := B) corner x (active z)} := by
  have he : {z | completeLineAtSite (B := B) corner x (active z)} =
      ⋃ L : CutVolume.CellLine d B, ⋃ k : Fin B, {z | L.site corner k = x} ∩
        ⋂ j : Fin B, ⋂ side : Bool, {z | active z (L.site corner j,L.axis,side)} := by
    ext z
    simp [completeLineAtSite]
  rw [he]
  refine MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · by_cases h : L.site corner k = x <;> simp [h]
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun side =>
      ha (L.site corner j,L.axis,side)

variable (lineCap trailCap incompleteCap expansion : ℝ)

theorem measurableSet_infiniteMarkedGridCore (x : Site d) :
    MeasurableSet {z : RootedGridSample b d | x ∈ infiniteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z)
      (sampleDigits z) (sampleCut z)} := by
  let Ω := RootedGridSample b d
  let active (z : Ω) := Active (sampleMatching z) (infiniteKept (sampleCut z))
  let base (z : Ω) := infiniteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark z) (sampleMatching z) (sampleCut z)
  have hbase (q : Site d) : MeasurableSet {z | base z q} :=
    measurableSet_markedCellGood lineCap trailCap incompleteCap expansion
      (markedCellTriple B (gridCellCorner B q)) (gridCellCorner B q) sampleMark active
      measurable_sampleMark measurableSet_sampleInfiniteActive
  have he : {z : Ω | x ∈ infiniteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z)
      (sampleDigits z) (sampleCut z)} =
    {z : Ω | sampleMark z x = true} ∩
    ((⋂ m : ℕ, {z | goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z))
      (base z) m (alignedAncestor (sampleDigits z) (gridCellIndex B x) m)}) ∩
    {z | completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B x)) x (active z)}) := by
    ext z
    simp [infiniteMarkedGridCore,base,active]
  rw [he]
  exact (measurable_sampleMark x (measurableSet_singleton true)).inter
    ((MeasurableSet.iInter (measurableSet_alignedGood_at base hbase (gridCellIndex B x))).inter
      (measurableSet_completeLine _ _ active measurableSet_sampleInfiniteActive))

/-- Every finite retained mask is jointly measurable in the same digit,
mark, and cut sample used for its infinite limit. -/
theorem measurableSet_finiteMarkedGridCore (n : ℕ) (x : Site d) :
    MeasurableSet {z : RootedGridSample b d | x ∈ finiteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z)
      (sampleDigits z) (sampleCut z) n} := by
  let Ω := RootedGridSample b d
  let box (z : Ω) := digitRootBox B (sampleDigits z) n
  let active (z : Ω) := Active (sampleMatching z) (keptBonds (box z) (cutSet (sampleCut z)))
  let base (z : Ω) := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z) n
  let V (z : Ω) : CutVolume d := ⟨box z,sampleCut z⟩
  let coord := gridCellIndex B x
  let corner := gridCellCorner B coord
  let shiftedBase (z : Ω) (q : Site d) := base z (q + tileOrigin (sampleDigits z) 0 n)
  have hbase (q : Site d) : MeasurableSet {z | shiftedBase z q} := by
    let S : Set (Ω × Finset (Site d)) := {w | MarkedCellGood B lineCap trailCap incompleteCap
      expansion (sampleMark w.1) w.2 (gridCellCorner B q) (active w.1)}
    have hS : MeasurableSet S := by
      have h : Measurable (S.indicator (fun _ => (1 : ℝ))) := by
        apply measurable_from_prod_countable_left
        intro box'
        apply measurable_const.indicator
        exact measurableSet_markedCellGood lineCap trailCap incompleteCap expansion
          box' (gridCellCorner B q) sampleMark active measurable_sampleMark
          (measurableSet_sampleBoxActive (B := B) n)
      have he : S = (S.indicator (fun _ => (1 : ℝ))) ⁻¹' {1} := by
        ext w
        by_cases hw : w ∈ S <;> simp [hw]
      rw [he]
      exact h (measurableSet_singleton 1)
    have hZ := (measurable_id.prodMk (measurable_sampleBox (B := B) n)) hS
    have he : {z : Ω | shiftedBase z q} = (fun z => (z,box z)) ⁻¹' S := by
      ext z
      simp [shiftedBase,base,finiteMarkedGridBase,rootedCorner,box,active,S]
    exact he.symm ▸ hZ
  have hTests : MeasurableSet (⋂ m : ℕ, ⋂ _ : m ≤ n, {z |
      goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z)) (shiftedBase z) m
        (alignedAncestor (sampleDigits z) coord m)}) :=
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_alignedGood_at shiftedBase hbase coord m
  have hbox : MeasurableSet {z : Ω | x ∈ box z} :=
    (measurable_sampleBox (B := B) n) (show MeasurableSet {Q : Finset (Site d) | x ∈ Q} from trivial)
  have he : {z : Ω | x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
      (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z) n} =
      {z | x ∈ box z} ∩ {z | sampleMark z x = true} ∩
      (⋂ m : ℕ, ⋂ _ : m ≤ n, {z |
        goodAt (L := fun _ => Site d) (alignedTileChildren (sampleDigits z)) (shiftedBase z) m
          (alignedAncestor (sampleDigits z) coord m)}) ∩
      {z | completeLineAtSite (B := B) corner x (active z)} := by
    ext z
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    let corners := rootedRetainedGridCorners (B := B) (sampleDigits z) n (base z)
    have unique := rootedRetainedGridCorners_unique (B := B) (sampleDigits z) n (base z) x
    let hc : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ (V z).sites :=
      rootedRetainedGridCorners_subset (sampleDigits z) n (base z)
    change x ∈ (V z).retainedCore (sampleMatching z) (sampleMark z) corners hc ↔ _
    by_cases hx : x ∈ box z
    · rw [mem_retainedCore_of_uniqueCell (V z) (sampleMatching z) (sampleMark z)
        corners hc corner x unique]
      have hg := rootedRetainedGridCorners_iff (B := B) (Nat.pos_of_ne_zero (NeZero.ne b))
        (sampleDigits z) n (base z) x hx
      change corner ∈ corners ↔ ∀ m ≤ n, goodAt (L := fun _ => Site d)
        (alignedTileChildren (sampleDigits z)) (shiftedBase z) m
        (alignedAncestor (sampleDigits z) coord m) at hg
      rw [hg]
      tauto
    · simp [hx, CutVolume.retainedCore, V]
  rw [he]
  exact ((hbox.inter (measurable_sampleMark x (measurableSet_singleton true))).inter hTests).inter
    (measurableSet_completeLine _ _ active (measurableSet_sampleBoxActive (B := B) n))

/-- The actual finite and infinite retained masks stabilize on the
joint rooted marked-field and cut law. -/
theorem markedGridCore_eventually_joint_ae (hb : 1 < b) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate), ∀ x, ∀ᶠ n in atTop,
      (x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z) n ↔
      x ∈ infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z)) := by
  let Ω := RootedGridSample b d
  let F (n : ℕ) (x : Site d) : Set Ω := {z | x ∈ finiteMarkedGridCore (B := B)
    lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z) n}
  let U (x : Site d) : Set Ω := {z | x ∈ infiniteMarkedGridCore (B := B)
    lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z)}
  let good : Set Ω := ⋂ x : Site d, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ _ : m ≤ n,
    (F n x ∩ U x) ∪ ((F n x)ᶜ ∩ (U x)ᶜ)
  have hgood : MeasurableSet good := by
    refine MeasurableSet.iInter fun x => MeasurableSet.iUnion fun m =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    have hF : MeasurableSet (F n x) := measurableSet_finiteMarkedGridCore _ _ _ _ _ _
    have hU : MeasurableSet (U x) := measurableSet_infiniteMarkedGridCore _ _ _ _ _
    exact (hF.inter hU).union (hF.compl.inter hU.compl)
  have hE (z : Ω) : z ∈ good ↔ ∀ x, ∀ᶠ n in atTop, (z ∈ F n x ↔ z ∈ U x) := by
    simp only [good,mem_iInter,mem_iUnion,mem_inter_iff,mem_union,mem_compl_iff,eventually_atTop]
    exact forall_congr' fun x => exists_congr fun m => forall_congr' fun n =>
      imp_congr_right fun _ => by tauto
  have hμ : ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate), z ∈ good := by
    apply (Measure.ae_prod_iff_ae_ae hgood).mpr
    filter_upwards [digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B))] with ξ hξ
    have hsection : MeasurableSet (Prod.mk ξ ⁻¹' good) :=
      (measurable_const.prodMk measurable_id) hgood
    apply (Measure.ae_prod_iff_ae_ae hsection).mpr
    refine ae_of_all _ fun η => ?_
    filter_upwards [markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
      (fun x => (η x).1) (fun x => (η x).2) (fun j n => ξ (j,n)) (by omega) rate hpos hξ] with c hc
    exact (hE (ξ,η,c)).mpr hc
  exact hμ.mono fun z h => (hE z).mp h


end LorentzMirror.Homogenization
