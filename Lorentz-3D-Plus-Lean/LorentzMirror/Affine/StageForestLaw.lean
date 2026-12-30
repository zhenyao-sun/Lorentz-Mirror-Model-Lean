import LorentzMirror.Affine.StageTreeSlots

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ} {s : SearchState d}

/-- Each half-root has its own incoming scan length and a full
decorated tree, including all irrelevant inward branches. -/
abbrev DecoratedStageForest (s : SearchState d) (n : ℕ) :=
  Fin s.pending.length → ℕ × IdealDecoratedTree d n

abbrev StageForestTape (s : SearchState d) (n : ℕ) :=
  ((Fin s.pending.length × DecoratedSeedSlot d n) → PortSeed d) × (StageForestWaitSlot s n → ℕ)

noncomputable def stageForestTapeLaw (s : SearchState d) (p : I) (n : ℕ) : Measure (StageForestTape s n) :=
  (Measure.pi (fun _ => portSeedLaw d)).prod (Measure.pi (fun _ => geometricMeasure p))

instance (s : SearchState d) (p : I) (n : ℕ) : IsProbabilityMeasure (stageForestTapeLaw s p n) := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  unfold stageForestTapeLaw
  infer_instance

def decodeStageForest (n : ℕ) (z : StageForestTape s n) : DecoratedStageForest s n :=
  fun j => (z.2 (j,.inl ()), decodeDecoratedTape n (fun a => z.1 (j,a), fun a => z.2 (j,.inr a)))

def encodeStageForest (n : ℕ) (t : DecoratedStageForest s n) : StageForestTape s n :=
  (fun (j,a) => (encodeDecoratedTape n (t j).2).1 a,
   fun (j,a) => Sum.elim (fun _ => (t j).1) (encodeDecoratedTape n (t j).2).2 a)

theorem decode_encodeStageForest (n : ℕ) (t : DecoratedStageForest s n) :
    decodeStageForest n (encodeStageForest n t) = t := by
  funext j
  exact Prod.ext rfl (decode_encodeDecoratedTape n (t j).2)

theorem encode_decodeStageForest (n : ℕ) (z : StageForestTape s n) :
    encodeStageForest n (decodeStageForest n z) = z := by
  apply Prod.ext
  · funext a
    obtain ⟨j,a⟩ := a
    exact congrFun (congrArg Prod.fst (encode_decodeDecoratedTape n
      ((fun i => z.1 (j,i)), (fun i => z.2 (j,.inr i))))) a
  · funext a
    obtain ⟨j,u | a⟩ := a
    · cases u; rfl
    · exact congrFun (congrArg Prod.snd (encode_decodeDecoratedTape n
        ((fun i => z.1 (j,i)), (fun i => z.2 (j,.inr i))))) a

private theorem pairMeasure_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (z : X × Y) :
    (μ.prod ν) {z} = μ {z.1} * ν {z.2} := by
  rcases z with ⟨x,y⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

/-- The full forest law makes the half-root waits and all of the
decorated trees independent. -/
theorem decodeStageForest_measurePreserving (p : I) (n : ℕ) :
    MeasurePreserving (decodeStageForest (s := s) n) (stageForestTapeLaw s p n)
      (Measure.pi fun _ : Fin s.pending.length => (geometricMeasure p).prod (idealDecoratedLaw d p n)) := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  have hm : Measurable (decodeStageForest (s := s) n) := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun t => ?_⟩
  have he : decodeStageForest n ⁻¹' {t} = {encodeStageForest n t} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, encode_decodeStageForest]
    · rintro rfl
      exact decode_encodeStageForest n t
  have htree (z : IdealDecoratedTree d n) :
      idealDecoratedLaw d p n {z} = decoratedTapeLaw d p n {encodeDecoratedTape n z} := by
    have h := (decodeDecoratedTape_measurePreserving (d := d) p n)
    rw [← h.map_eq, Measure.map_apply h.measurable (measurableSet_singleton _)]
    congr 1
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro he
      rw [← he,encode_decodeDecoratedTape]
    · rintro rfl
      exact decode_encodeDecoratedTape n z
  rw [Measure.map_apply hm (measurableSet_singleton _), he, Measure.pi_singleton]
  unfold stageForestTapeLaw
  simp only [pairMeasure_atom, Measure.pi_singleton, htree, decoratedTapeLaw]
  simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, Finset.prod_mul_distrib,
    encodeStageForest, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique]
  ac_rfl

/-- Use the actual scan slots for both draws and fill every remaining
slot with independent data. The output samples all midpoint half-roots
simultaneously. -/
noncomputable def paddedStageForest (n : ℕ)
    (hs : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d))
    (unused : StageForestTape s n) : DecoratedStageForest s n :=
  decodeStageForest n (padStageField (stageForestSeedSlot s n hs) (actual.2,unused.1),
    padStageField (stageForestWaitSlot s n fun i => (hs i).trans (Nat.le_succ n)) (actual.1,unused.2))

theorem paddedStageForest_measurePreserving (p : I) (n : ℕ)
    (hs : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n) :
    MeasurePreserving
      (fun z : ((StageScans s → ℕ) × (StageScans s → PortSeed d)) × StageForestTape s n =>
        paddedStageForest n hs z.1 z.2)
      (((Measure.pi fun _ : StageScans s => geometricMeasure p).prod
        (Measure.pi fun _ : StageScans s => portSeedLaw d)).prod (stageForestTapeLaw s p n))
      (Measure.pi fun _ : Fin s.pending.length => (geometricMeasure p).prod (idealDecoratedLaw d p n)) := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  let a := Measure.pi fun _ : StageScans s => portSeedLaw d
  let b := Measure.pi fun _ : StageScans s => geometricMeasure p
  let c := Measure.pi fun _ : Fin s.pending.length × DecoratedSeedSlot d n => portSeedLaw d
  let e := Measure.pi fun _ : StageForestWaitSlot s n => geometricMeasure p
  have hmid := (measurePreserving_prodAssoc c b e).comp
    (((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id e)).comp
      ((measurePreserving_prodAssoc b c e).symm))
  have hswap := ((measurePreserving_prodAssoc a c (b.prod e)).symm).comp
    (((MeasurePreserving.id a).prod hmid).comp (measurePreserving_prodAssoc a b (c.prod e)))
  have horder := (Measure.measurePreserving_swap (μ := b) (ν := a)).prod
    (MeasurePreserving.id (c.prod e))
  exact (decodeStageForest_measurePreserving p n).comp
    (((padStageField_measurePreserving (portSeedLaw d) (stageForestSeedSlot s n hs)).prod
      (padStageField_measurePreserving (geometricMeasure p)
        (stageForestWaitSlot s n fun i => (hs i).trans (Nat.le_succ n)))).comp (hswap.comp horder))

end LorentzMirror.Affine.Raw
