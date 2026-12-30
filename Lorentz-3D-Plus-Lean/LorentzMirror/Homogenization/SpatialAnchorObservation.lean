import LorentzMirror.Homogenization.RareRoot.ActualAnchors
import LorentzMirror.Homogenization.RootedZeroCutTailLaw
import LorentzMirror.Homogenization.RootedGridMeasurable

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments
open CutVolume

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ)

local instance spatialAnchorObservationOptionSpace : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance spatialAnchorObservationOptionSingleton : MeasurableSingletonClass (Option (ℕ × Site d)) := ⟨fun _ => trivial⟩


private def anchorGrid (z : RootedZeroCutSample b d) : RootedGridSample b d :=
  (z.1,z.2,fun _ => false)

private theorem measurable_anchorGrid : Measurable (anchorGrid (b := b) (d := d)) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

private def anchorGood (q : Site d) (k : ℕ) (z : RootedZeroCutSample b d) : Prop :=
  goodAt (L := fun _ => Site d) (alignedTileChildren fun j n => z.1 (j,n))
    (zeroCutMarkedGridBase (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2))
    k (alignedAncestor (fun j n => z.1 (j,n)) q k)

private theorem measurableSet_anchorGood (q : Site d) (k : ℕ) :
    MeasurableSet {z : RootedZeroCutSample b d | anchorGood (B := B) L M K slope q k z} := by
  let base (z : RootedGridSample b d) := zeroCutMarkedGridBase (B := B) L M K slope
    (sampleMark z) (sampleMatching z)
  have hb (x : Site d) : MeasurableSet {z | base z x} :=
    measurableSet_markedCellGood L M K slope (markedCellTriple B (gridCellCorner B x))
      (gridCellCorner B x) sampleMark (fun z a => Nonreturning (sampleMatching z) a)
      measurable_sampleMark (fun a => measurable_sampleMatching (measurableSet_nonreturning a))
  exact measurable_anchorGrid (measurableSet_alignedGood_at base hb q k)

private def eventualAnchorGood (q : Site d) (m : ℕ) (z : RootedZeroCutSample b d) : Prop :=
  ∀ k ≥ m, anchorGood (B := B) L M K slope q k z

private theorem measurableSet_eventualAnchorGood (q : Site d) (m : ℕ) :
    MeasurableSet {z : RootedZeroCutSample b d | eventualAnchorGood (B := B) L M K slope q m z} := by
  simpa only [eventualAnchorGood, Set.ofPred_forall] using
    (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : m ≤ k =>
      measurableSet_anchorGood (B := B) (b := b) L M K slope q k)

private noncomputable def anchorCandidatesAt (q : Site d) (m : ℕ) (z : RootedZeroCutSample b d) :=
  zeroCutAnchorCandidates (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
    (fun j n => z.1 (j,n)) m (alignedAncestor (fun j n => z.1 (j,n)) q m)

private theorem measurable_anchorCandidatesAt (q : Site d) (m : ℕ) :
    Measurable (anchorCandidatesAt (B := B) (b := b) L M K slope q m) := by
  apply measurable_finset_iff.mpr
  intro a
  apply measurableSet_setOfPred.mp
  let Ω := RootedZeroCutSample b d
  let anc (r : Site d) (z : Ω) := alignedAncestor (fun j n => z.1 (j,n)) r m
  have hanc (r : Site d) : Measurable (anc r) :=
    (measurable_alignedAncestor r m).comp measurable_anchorGrid
  have hmem :
      {z : Ω | a ∈ anchorCandidatesAt (B := B) L M K slope q m z} =
        ⋃ r : Site d, {z | anc r z = anc q z} ∩
          ({_z | a ∈ cellSites (gridCellCorner B r) B} ∩
          ({z | (z.2 a).1 = true} ∩
          ({z | completeLineAtSite (B := B) (gridCellCorner B r) a
              (Nonreturning (fun y => (z.2 y).2))} ∩
          ⋂ k : ℕ, ⋂ _ : k ≤ m, {z | anchorGood (B := B) L M K slope r k z}))) := by
    ext z
    simp only [anchorCandidatesAt, zeroCutAnchorCandidates, Finset.mem_biUnion,
      mem_alignedBaseDescendants (NeZero.pos b), Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, anc, anchorGood]
  rw [hmem]
  refine MeasurableSet.iUnion fun r => (measurableSet_eq_fun (hanc r) (hanc q)).inter
    (MeasurableSet.inter ?_ ?_)
  · by_cases h : a ∈ cellSites (gridCellCorner B r) B <;> simp [h]
  refine ((measurable_sampleMark a).comp measurable_anchorGrid (measurableSet_singleton true)).inter ?_
  exact (measurableSet_completeLine (B := B) (gridCellCorner B r) a
    (fun z : Ω => Nonreturning (fun y => (z.2 y).2))
    (fun s => (measurable_sampleMatching.comp measurable_anchorGrid) (measurableSet_nonreturning s))).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_anchorGood (B := B) L M K slope r k)

private noncomputable def pickAnchorAt (q : Site d) (m : ℕ) (C : Finset (Site d)) :
    Option (ℕ × Site d) :=
  let ordered := C.image fun a => toLex (a - gridCellCorner B q)
  if h : ordered.Nonempty then some (m,ofLex (ordered.min' h) + gridCellCorner B q)
  else none

/-- The exact first-retained, relative-lexicographic anchor is measurable
in the original frozen geometry and grid. -/
theorem measurable_zeroCutAnchor (q : Site d) :
    Measurable (fun z : RootedZeroCutSample b d =>
      zeroCutAnchor (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (fun j n => z.1 (j,n)) q) := by
  let Ω := RootedZeroCutSample b d
  let P (m : ℕ) (z : Ω) := eventualAnchorGood (B := B) L M K slope q m z
  let candidate (m : ℕ) (z : Ω) := pickAnchorAt (B := B) q m
    (anchorCandidatesAt (B := B) L M K slope q m z)
  have hP (m : ℕ) : MeasurableSet {z | P m z} :=
    measurableSet_eventualAnchorGood (B := B) L M K slope q m
  have hFirst (m : ℕ) :
      MeasurableSet {z : Ω | P m z ∧ ∀ n < m, ¬P n z} := by
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (hP m).inter (MeasurableSet.iInter fun n : ℕ => ?_)
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ : n < m => (hP n).compl
  have hNone : MeasurableSet {z : Ω | ¬∃ m, P m z} := by
    convert (MeasurableSet.iUnion hP).compl using 1
    ext z
    simp
  have hc (m : ℕ) : Measurable (candidate m) :=
    (measurable_of_countable (pickAnchorAt (B := B) q m)).comp
      (measurable_anchorCandidatesAt (B := B) L M K slope q m)
  apply measurable_to_countable'
  intro u
  have he :
      {z : Ω | zeroCutAnchor (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (fun j n => z.1 (j,n)) q = u} =
      ({z | ¬∃ m, P m z} ∩ {z | (none : Option (ℕ × Site d)) = u}) ∪
      ⋃ m : ℕ, {z | P m z ∧ ∀ n < m, ¬P n z} ∩ {z | candidate m z = u} := by
    ext z
    change (if h : ∃ m, P m z then candidate (Nat.find h) z else none) = u ↔ _
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    split
    · rename_i h
      simp only [h,not_true_eq_false,false_and,false_or]
      exact ⟨fun hu => ⟨Nat.find h,(Nat.find_eq_iff h).mp rfl,hu⟩,
        fun ⟨m,hm,hu⟩ => (Nat.find_eq_iff h).mpr hm ▸ hu⟩
    · rename_i h
      simp only [h, not_false_eq_true,true_and]
      exact ⟨Or.inl, fun h' => h'.elim id (fun ⟨m,hm,_⟩ => False.elim (h ⟨m,hm.1⟩))⟩
  change MeasurableSet {z : Ω | zeroCutAnchor (B := B) L M K slope
    (fun y => (z.2 y).1) (fun y => (z.2 y).2) (fun j n => z.1 (j,n)) q = u}
  rw [he]
  exact (hNone.inter (measurableSet_eq_fun measurable_const measurable_const)).union
    (MeasurableSet.iUnion fun m => (hFirst m).inter (hc m (measurableSet_singleton u)))

end LorentzMirror.Homogenization
