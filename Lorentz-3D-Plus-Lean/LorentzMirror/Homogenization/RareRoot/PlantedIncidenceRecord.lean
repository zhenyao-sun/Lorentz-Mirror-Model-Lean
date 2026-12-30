import LorentzMirror.Homogenization.RareRoot.PlantedDecorationIncidence
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedGeometry

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedIncidenceIndex (d : ℕ) :=
  (PhysicalDart d × PhysicalDart d) ⊕ PhysicalDart d

def incidenceFlagName : RootedIncidenceIndex d → RootedDecorationFlag d
  | .inl (a,t) => rootedArrivalFlag a t
  | .inr a => rootedOutgoingFlag a

def incidenceTail : RootedIncidenceIndex d → PhysicalDart d
  | .inl (a,_) => a
  | .inr a => a

noncomputable def plantedIncidenceFlag (ω : Environment d) (K : Set (Site d))
    (root : State d) (rank : State d → ℕ) (bits : State d → Bool)
    (i : RootedIncidenceIndex d) : Fin 2 :=
  rootedFlagBit (PlantedDartValid ω K root (incidenceTail i) ∧
    plantedDartForward rank bits ω root (incidenceTail i) = true ∧
    match i with
    | .inl (a,t) => ∃ m, namedReturn ω (plantedSingleCut root) K a = some (m,t)
    | .inr _ => True)

theorem rootedFlagBit_eq_one {P : Prop} : rootedFlagBit P = 1 ↔ P := by
  by_cases h : P <;> simp [rootedFlagBit,h]

theorem rootedFlagBit_congr {P Q : Prop} (h : P ↔ Q) :
    rootedFlagBit P = rootedFlagBit Q := congrArg rootedFlagBit (propext h)

theorem PlantedChartInput.plantedIncidenceFlag_outgoing_iff {ω : Environment d}
    {K : Set (Site d)} {root : State d} (P : PlantedChartInput ω K root) (a : PhysicalDart d) :
    plantedIncidenceFlag ω K root P.rank P.bits (.inr a) = 1 ↔ ∃ e : P.Arrow, e.val.val = a := by
  simp only [plantedIncidenceFlag,incidenceTail,and_true,rootedFlagBit_eq_one]
  constructor
  · rintro ⟨hv,hs⟩
    exact ⟨⟨⟨a,hv⟩,hs⟩,rfl⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e.val.property,e.property⟩

theorem PlantedChartInput.plantedIncidenceFlag_arrival_iff {ω : Environment d}
    {K : Set (Site d)} {root : State d} (P : PlantedChartInput ω K root)
    (a t : PhysicalDart d) :
    plantedIncidenceFlag ω K root P.rank P.bits (.inl (a,t)) = 1 ↔
      ∃ e : P.Arrow, e.val.val = a ∧ (P.mate e.val).val = t := by
  simp only [plantedIncidenceFlag,incidenceTail,rootedFlagBit_eq_one]
  constructor
  · rintro ⟨hv,hs,m,hm⟩
    let e : P.Arrow := ⟨⟨a,hv⟩,hs⟩
    have hret := (plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits e.val).property.1
    have he := congrArg Prod.snd (Option.some.inj (hret.symm.trans hm))
    exact ⟨e,rfl,he⟩
  · rintro ⟨e,rfl,ht⟩
    have he := (plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits e.val).property.1
    exact ⟨e.val.property,e.property,_,ht ▸ he⟩

abbrev RootedPhysicalSpace (b d : ℕ) :=
  RootedFrozenSpace b d × (RootedIncidenceIndex d → Fin 2)

def rootedPhysicalProjection (z : RootedDecorationSpace b d) : RootedPhysicalSpace b d :=
  (rootedFrozenProjection z,fun i => z.2.1 (incidenceFlagName i))

theorem continuous_rootedPhysicalProjection :
    Continuous (rootedPhysicalProjection (b := b) (d := d)) :=
  continuous_rootedFrozenProjection.prodMk (continuous_pi fun i =>
    (continuous_apply (incidenceFlagName i)).comp continuous_snd.fst)

/-- The total measurable version uses the eventually retained core.
On the conull exhausting hierarchy it is the actual zero-cut core. -/
noncomputable def originalPhysicalRecord (L M K h : ℝ) (root : State d)
    (rank : State d → ℕ) (z : AnchorGeometrySample b d × (State d → Bool)) :
    RootedPhysicalSpace b d :=
  (originalFrozenRecord (B := B) L M K h z.1,
   plantedIncidenceFlag (fun x => (z.1.2 x).2) (zeroSampleCore (B := B) L M K h z.1) root rank z.2)

theorem measurable_plantedOrbitForward (rank : State d → ℕ) (hr : Function.Injective rank)
    (root a : State d) :
    Measurable (fun z : Environment d × (State d → Bool) =>
      plantedOrbitForward rank z.2 z.1 root a) := by
  have hpos : MeasurableSet {z : Environment d × (State d → Bool) |
      ∃ j : ℤ, 0 < j ∧ (stateAtInt z.1 root j = a ∨ stateAtInt z.1 (reverseState root) j = a)} := by
    have he : {z : Environment d × (State d → Bool) |
        ∃ j : ℤ, 0 < j ∧ (stateAtInt z.1 root j = a ∨ stateAtInt z.1 (reverseState root) j = a)} =
        ⋃ j : ℤ, ⋃ _ : 0 < j, {z | stateAtInt z.1 root j = a} ∪
          {z | stateAtInt z.1 (reverseState root) j = a} := by ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      (measurableSet_eq_fun ((measurable_stateAtInt root j).comp measurable_fst) measurable_const).union
        (measurableSet_eq_fun ((measurable_stateAtInt (reverseState root) j).comp measurable_fst) measurable_const)
  have hmem : MeasurableSet {z : Environment d × (State d → Bool) |
      physicalBond a ∈ trajectoryBonds z.1 root} := by
    have he : {z : Environment d × (State d → Bool) | physicalBond a ∈ trajectoryBonds z.1 root} =
        ⋃ j : ℤ, {z | stateAtInt z.1 root j = a} ∪
          {z | stateAtInt z.1 (reverseState root) j = a} := by
      ext z
      simp [mem_rootTrajectory_iff_orbit]
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((measurable_stateAtInt root j).comp measurable_fst) measurable_const).union
        (measurableSet_eq_fun ((measurable_stateAtInt (reverseState root) j).comp measurable_fst) measurable_const)
  exact measurable_const.ite hpos (measurable_const.ite hmem (measurable_zeroPathForward rank hr a))

theorem measurable_originalPhysicalRecord (L M K h : ℝ) (root : State d)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    Measurable (originalPhysicalRecord (B := B) (b := b) L M K h root rank) := by
  classical
  let Z := AnchorGeometrySample b d × (State d → Bool)
  let ω (z : Z) : Environment d := fun x => (z.1.2 x).2
  let C (z : Z) := zeroSampleCore (B := B) L M K h z.1
  have hω : Measurable ω := measurable_pi_iff.mpr fun x => measurable_snd.comp
    ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  have hC (x : Site d) : MeasurableSet {z : Z | x ∈ C z} :=
    measurable_fst (measurableSet_zeroSampleCore L M K h x)
  have hvalid (a : PhysicalDart d) : MeasurableSet {z : Z | PlantedDartValid (ω z) (C z) root a} := by
    cases a with
    | inl t => exact (hC t.1).inter (hω (measurableSet_nonreturning t))
    | inr a => exact MeasurableSet.const _
  have hs (a : PhysicalDart d) :
      MeasurableSet {z : Z | plantedDartForward rank z.2 (ω z) root a = true} := by
    cases a with
    | inl t => exact ((measurable_plantedOrbitForward rank hr root t).comp
        (hω.prodMk measurable_snd)) (measurableSet_singleton true)
    | inr t => exact (MeasurableSet.const (true = true))
  refine ((measurable_originalFrozenRecord L M K h).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => ?_)
  change Measurable fun z : Z => plantedIncidenceFlag (ω z) (C z) root rank z.2 i
  cases i with
  | inl v =>
    rcases v with ⟨a,t⟩
    unfold plantedIncidenceFlag rootedFlagBit
    apply measurable_const.ite _ measurable_const
    refine (hvalid a).inter ((hs a).inter ?_)
    have he : {z : Z | ∃ m, namedReturn (ω z) (plantedSingleCut root) (C z) a = some (m,t)} =
        ⋃ m : ℕ, {z | namedReturn (ω z) (plantedSingleCut root) (C z) a = some (m,t)} := by ext z; simp
    refine MeasurableSet.congr (MeasurableSet.iUnion (fun m => (measurable_namedReturn hω measurable_const hC measurable_const)
      (measurableSet_singleton (some (m,t))))) he.symm
  | inr a =>
    unfold plantedIncidenceFlag rootedFlagBit
    exact measurable_const.ite ((hvalid a).inter ((hs a).inter MeasurableSet.univ)) measurable_const

end LorentzMirror.Homogenization
