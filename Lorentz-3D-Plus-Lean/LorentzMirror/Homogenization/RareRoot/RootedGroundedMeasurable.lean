import LorentzMirror.Homogenization.RareRoot.GroundedChargeFiniteProfile
import LorentzMirror.Homogenization.RareRoot.GroundedWindowShift
import LorentzMirror.Homogenization.RootedFiniteCurrentMeasurable

open LorentzMirror.Moments LorentzMirror.Retention
open MeasureTheory Filter Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

local instance groundedMeas0 : MeasurableSpace (PortWalkChart d) := ⊤
local instance groundedMeas1 : MeasurableSpace (PhysicalDart d) := ⊤
local instance groundedMeas2 : MeasurableSpace (Finset (Site d)) := ⊤
local instance groundedMeas3 : MeasurableSpace (Finset (Port d)) := ⊤

/-- The common-sign physical chart of the finite rooted sample. -/
noncomputable def rootedGroundedFiniteChart (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (z : RootedSignedSample b d) : PortWalkChart d :=
  let V := rootedCurrentVolume (B := B) n z
  let ω := sampleMatching z.1
  let core := rootedCurrentCore (B := B) L M K h n z
  physicalPortWalkChart V ω core (V.orientationFromSigns ω core
    (rootedCurrentSigns (B := B) rank hr n z))

private theorem rootedCurrentCore_subset (L M K h : ℝ) (n : ℕ) (z : RootedSignedSample b d) :
    rootedCurrentCore (B := B) L M K h n z ⊆ (rootedCurrentVolume (B := B) n z).sites := by
  intro x hx
  let U := rootedCurrentVolume (B := B) n z
  let D := sampleDigits z.1
  let ω := sampleMatching z.1
  let mark := sampleMark z.1
  let F := finiteMarkedGridBase (B := B) L M K h mark ω D (sampleCut z.1) n
  have hk := (mem_retainedCore_of_uniqueCell U ω mark _
    (rootedRetainedGridCorners_subset D n F) _ x
    (rootedRetainedGridCorners_unique (B := B) D n F x)).mp hx
  obtain ⟨_,hc,line,k,he,_⟩ := hk
  exact he ▸ rootedRetainedGridCorners_subset D n F _ hc (line.site_mem_cell _ k)

private theorem measurable_rootedGroundedCore (L M K h : ℝ) (n : ℕ) :
    Measurable (rootedCurrentCore (B := B) (b := b) (d := d) L M K h n) := by
  apply measurable_to_countable'
  intro T
  have he : rootedCurrentCore (B := B) (b := b) L M K h n ⁻¹' {T} =
      ⋂ x : Site d, if x ∈ T then {z | x ∈ rootedCurrentCore (B := B) L M K h n z}
      else {z | x ∈ rootedCurrentCore (B := B) L M K h n z}ᶜ := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,mem_iInter]
    constructor
    · intro hz x
      by_cases hx : x ∈ T <;> simp [hx,hz]
    · intro hz
      ext x
      specialize hz x
      split at hz <;> simp_all
  rw [he]
  apply MeasurableSet.iInter
  intro x
  have hm : MeasurableSet {z : RootedSignedSample b d | x ∈ rootedCurrentCore (B := B) L M K h n z} :=
    measurable_fst (measurableSet_finiteMarkedGridCore L M K h n x)
  split
  · exact hm
  · exact hm.compl

private theorem measurable_fixedBoxCommonChart
    (box core : Finset (Site d)) (hcore : core ⊆ box)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      let V : CutVolume d := ⟨box,z.1.2⟩
      let ω := markedMatching z.1
      physicalPortWalkChart V ω core (V.orientationFromSigns ω core
        (sharedPhysicalPathSigns V ω rank hr z.2))) := by
  let Q := internalBonds box
  let At := (Site d → Bool × Matching d) × (State d → Bool)
  let F (c : Q → Bool) (z : At) :=
    let V : CutVolume d := ⟨box,extendCutFootprint Q c⟩
    let w := sharedFairProfile V rank hr z
    let ω := profileEnvironment V.sites w.1
    physicalPortWalkChart V ω core (V.orientationFromSigns ω core
      (V.pathSignsOfHalfSigns ω w.2))
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_right fun c =>
    (measurable_of_countable (fun w : FairProfile box (CutVolume.mk box (extendCutFootprint Q c)).cuts =>
      let V : CutVolume d := ⟨box,extendCutFootprint Q c⟩
      let ω := profileEnvironment V.sites w.1
      physicalPortWalkChart V ω core (V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω w.2)))).comp
        (measurable_sharedFairProfile ⟨box,extendCutFootprint Q c⟩ rank hr)
  let read (z : MarkedCutSample d × (State d → Bool)) := (Q.restrict z.1.2,(z.1.1,z.2))
  have hread : Measurable read :=
    (Q.measurable_restrict.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm := hF.comp hread
  convert hm using 1
  funext z
  symm
  let V : CutVolume d := ⟨box,extendCutFootprint Q (Q.restrict z.1.2)⟩
  let w := sharedFairProfile V rank hr (z.1.1,z.2)
  let η := profileEnvironment V.sites w.1
  let ω := markedMatching z.1
  change physicalPortWalkChart V η core (V.orientationFromSigns η core (V.pathSignsOfHalfSigns η w.2)) = _
  rw [sharedFairProfile_pathSigns V rank hr (z.1.1,z.2)]
  have he (x : Site d) (hx : x ∈ V.sites) : η x = ω x :=
    sharedFairProfile_matching V rank hr (z.1.1,z.2) x hx
  exact (physicalPortWalkChart_boxMatching_congr V η ω he core hcore rank hr z.2).trans
    (physicalPortWalkChart_extendCutFootprint box Q subset_rfl z.1.2 ω core hcore rank hr z.2)

theorem measurable_rootedGroundedFiniteChart (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) :
    Measurable (rootedGroundedFiniteChart (B := B) (b := b) L M K h rank hr n) := by
  let At := Finset (Site d) × Finset (Site d)
  let F (a : At) (z : MarkedCutSample d × (State d → Bool)) :=
    if a.2 ⊆ a.1 then
      let V : CutVolume d := ⟨a.1,z.1.2⟩
      let ω := markedMatching z.1
      physicalPortWalkChart V ω a.2 (V.orientationFromSigns ω a.2
        (sharedPhysicalPathSigns V ω rank hr z.2))
    else ⟨fun _ => ∅, Sum.inl⟩
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_right fun a => by
    change Measurable (F a)
    by_cases ha : a.2 ⊆ a.1
    · simpa only [F,ite_eq_left ha] using measurable_fixedBoxCommonChart a.1 a.2 ha rank hr
    · simp only [F,ite_eq_right ha]
      exact measurable_const
  let read (z : RootedSignedSample b d) :=
    (((rootedCurrentVolume (B := B) n z).sites,rootedCurrentCore (B := B) L M K h n z),(z.1.2,z.2))
  have hb : Measurable (fun z : RootedSignedSample b d => (rootedCurrentVolume (B := B) n z).sites) :=
    (measurable_sampleBox (B := B) n).comp measurable_fst
  have hread : Measurable read := (hb.prodMk (measurable_rootedGroundedCore L M K h n)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm := hF.comp hread
  convert hm using 1
  funext z
  symm
  have hc := rootedCurrentCore_subset (B := B) L M K h n z
  change F (read z).1 (read z).2 = _
  have he : (read z).1.2 ⊆ (read z).1.1 := hc
  unfold F
  rw [ite_eq_left he]
  rfl

theorem measurable_rootedGroundedFiniteValue (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ) (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      groundedChartValue (rootedGroundedFiniteChart (B := B) L M K h rank hr n z) f a) :=
  (show Measurable (fun A : PortWalkChart d => groundedChartValue A f a) from
    fun _ _ => trivial).comp (measurable_rootedGroundedFiniteChart L M K h rank hr n)

private theorem measurable_fixedBoxGroundedChargeAt
    (box core : Finset (Site d)) (hcore : core ⊆ box) (rank : State d → ℕ)
    (hr : Function.Injective rank) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (r : PositiveRootSlot d) (R H : ℕ) :
    Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      let V : CutVolume d := ⟨box,z.1.2⟩
      let ω := markedMatching z.1
      finiteGroundedChargeAt V ω core (sharedPhysicalPathSigns V ω rank hr z.2) f r R H) := by
  let U₀ : CutVolume d := ⟨box,fun _ => false⟩
  let Q := internalBonds box ∪ insert r.bond ((positiveRootSlots U₀).image PositiveRootSlot.bond)
  let At := (Site d → Bool × Matching d) × (State d → Bool)
  let F (c : Q → Bool) (z : At) :=
    let V : CutVolume d := ⟨box,extendCutFootprint Q c⟩
    let w := sharedFairProfile V rank hr z
    let ω := profileEnvironment V.sites w.1
    finiteGroundedChargeAt V ω core (V.pathSignsOfHalfSigns ω w.2) f r R H
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_right fun c =>
    (measurable_of_countable (fun w : FairProfile box (CutVolume.mk box (extendCutFootprint Q c)).cuts =>
      let V : CutVolume d := ⟨box,extendCutFootprint Q c⟩
      let ω := profileEnvironment V.sites w.1
      finiteGroundedChargeAt V ω core (V.pathSignsOfHalfSigns ω w.2) f r R H)).comp
        (measurable_sharedFairProfile ⟨box,extendCutFootprint Q c⟩ rank hr)
  let read (z : MarkedCutSample d × (State d → Bool)) := (Q.restrict z.1.2,(z.1.1,z.2))
  have hread : Measurable read :=
    (Q.measurable_restrict.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm := hF.comp hread
  convert hm using 1
  funext z
  symm
  let V : CutVolume d := ⟨box,extendCutFootprint Q (Q.restrict z.1.2)⟩
  let w := sharedFairProfile V rank hr (z.1.1,z.2)
  let η := profileEnvironment V.sites w.1
  let ω := markedMatching z.1
  change finiteGroundedChargeAt V η core (V.pathSignsOfHalfSigns η w.2) f r R H = _
  rw [sharedFairProfile_pathSigns V rank hr (z.1.1,z.2)]
  have he (x : Site d) (hx : x ∈ V.sites) : η x = ω x :=
    sharedFairProfile_matching V rank hr (z.1.1,z.2) x hx
  exact (finiteGroundedChargeAt_boxMatching_congr V η ω core hcore he rank hr z.2 f hf r R H).trans
    (finiteGroundedChargeAt_extendCutFootprint box Q Finset.subset_union_left z.1.2
      ω core hcore rank hr z.2 f hf r (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (fun a ha => Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))) R H)

/-- The actual finite rooted capped charge in a physical window. -/
noncomputable def rootedFiniteGroundedChargeAt (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ)
    (r : PositiveRootSlot d) (R H : ℕ) (z : RootedSignedSample b d) : ℝ :=
  finiteGroundedChargeAt (rootedCurrentVolume (B := B) n z) (sampleMatching z.1)
    (rootedCurrentCore (B := B) L M K h n z) (rootedCurrentSigns (B := B) rank hr n z) f r R H

theorem measurable_rootedFiniteGroundedChargeAt (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (r : PositiveRootSlot d) (R H : ℕ) :
    Measurable (rootedFiniteGroundedChargeAt (B := B) (b := b) L M K h rank hr n f r R H) := by
  let At := Finset (Site d) × Finset (Site d)
  let F (a : At) (z : MarkedCutSample d × (State d → Bool)) :=
    if a.2 ⊆ a.1 then
      let V : CutVolume d := ⟨a.1,z.1.2⟩
      let ω := markedMatching z.1
      finiteGroundedChargeAt V ω a.2 (sharedPhysicalPathSigns V ω rank hr z.2) f r R H
    else 0
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_right fun a => by
    change Measurable (F a)
    by_cases ha : a.2 ⊆ a.1
    · simpa only [F,ite_eq_left ha] using measurable_fixedBoxGroundedChargeAt
        a.1 a.2 ha rank hr f hf r R H
    · simp only [F,ite_eq_right ha]
      exact measurable_const
  let read (z : RootedSignedSample b d) :=
    (((rootedCurrentVolume (B := B) n z).sites,rootedCurrentCore (B := B) L M K h n z),(z.1.2,z.2))
  have hb : Measurable (fun z : RootedSignedSample b d => (rootedCurrentVolume (B := B) n z).sites) :=
    (measurable_sampleBox (B := B) n).comp measurable_fst
  have hread : Measurable read := (hb.prodMk (measurable_rootedGroundedCore L M K h n)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm := hF.comp hread
  convert hm using 1
  funext z
  symm
  have hc := rootedCurrentCore_subset (B := B) L M K h n z
  change F (read z).1 (read z).2 = _
  have he : (read z).1.2 ⊆ (read z).1.1 := hc
  unfold F
  rw [ite_eq_left he]
  rfl

end LorentzMirror.Homogenization
