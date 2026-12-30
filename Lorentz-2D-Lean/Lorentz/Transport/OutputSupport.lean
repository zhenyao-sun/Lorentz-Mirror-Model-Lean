module

public import Lorentz.ExposureFresh

@[expose] public section

namespace Lorentz.Transport

open MeasureTheory Exposure
open scoped ENNReal

/-- Every sampled nomination on the completed exposure law comes from
the allowed physical choices of its tile, even before applying the clock
mask. The result supplies the choice certificate of the fresh record
constructed from an actual outcome. -/
theorem outputLaw_ae_nomination_choices {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    ∀ᵐ a ∂finiteExposureLaw sites exterior tile q hq c hcap, ∀ i x,
      a.2.1 i = some x → x ∈ (tile i).choices (fill sites exterior a.1) := by
  classical
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let bad (f : sites → Pairing) :=
    {nom : ι → Option Vertex | ¬ ∀ i x, nom i = some x → x ∈ (tile i).choices (fill sites exterior f)}
  let atoms (f : sites → Pairing) (nom : bad f) :=
    ({f} : Set (sites → Pairing)) ×ˢ ({nom.val} ×ˢ (Set.univ : Set (ι ⊕ ι → ℝ)))
  have hbad : {a : ExposureOutcome ι sites | ¬ ∀ i x,
       a.2.1 i = some x → x ∈ (tile i).choices (fill sites exterior a.1)} =
      ⋃ f, ⋃ nom : bad f, atoms f nom := by
    ext a
    constructor
    · intro ha
      exact Set.mem_iUnion.mpr ⟨a.1, Set.mem_iUnion.mpr ⟨⟨a.2.1, ha⟩, rfl, rfl, trivial⟩⟩
    · intro ha
      obtain ⟨f, ha⟩ := Set.mem_iUnion.mp ha
      obtain ⟨nom, hf, hn, _⟩ := Set.mem_iUnion.mp ha
      change a.1 = f at hf
      change a.2.1 = nom.val at hn
      exact fun h ↦ nom.property (by simpa only [← hf, ← hn] using h)
  apply ae_iff.2
  rw [hbad]
  apply measure_iUnion_null
  intro f
  apply measure_iUnion_null
  intro nom
  rw [show μ (atoms f nom) =
      iidLaw q hq (patternCylinder sites (fill sites exterior f)) *
        (∏ i, (tile i).mass q c (fill sites exterior f) (nom.val i)) * clockLaw ι Set.univ
    from finiteExposureLaw_atom_clock sites exterior tile q hq c hcap f nom.val _ MeasurableSet.univ]
  have hh := nom.property
  change ¬ ∀ i x, nom.val i = some x → x ∈ (tile i).choices (fill sites exterior f) at hh
  push Not at hh
  obtain ⟨i, x, hi, hx⟩ := hh
  have hzero : (tile i).mass q c (fill sites exterior f) (nom.val i) = 0 := by
    rw [hi, NominationTile.mass, NominationTile.siteMass, ite_eq_right hx]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero, zero_mul]

/-- A finite index for the completed-output fibers. The physical pattern
stores only the visible pairings. The clocks enter through their alive and
active masks, with exact continuous coordinates integrated on each fiber. -/
abbrev OutputFiber (ι : Type*) (sites : Finset Vertex) :=
  ((sites → Pairing) × (ι → Option sites)) × (Finset ι × Finset ι)

noncomputable def outputFiberFromMasks {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (f : sites → Pairing) (nomination : ι → Option Vertex) (alive active : Finset ι) :
    OutputFiber ι sites := by
  classical
  let hidden := active.biUnion fun i ↦ (nomination i).toFinset
  exact ((fun x ↦ if x.val ∈ hidden then .straight else f x,
      fun i ↦ (nomination i).bind (fun x ↦ if h : x ∈ sites then some (⟨x, h⟩ : sites) else none)),
    (alive, active))

noncomputable def outputFiber {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (a : ExposureOutcome ι sites) :
    OutputFiber ι sites :=
  let test : ClockTest ι := {D with field := fill sites exterior a.1, nomination := a.2.1}
  let O := test.observe a.2.2
  outputFiberFromMasks a.1 a.2.1 O.alive O.active

/-- All finite visible branches are measurable for the actual clock tests. -/
theorem measurableSet_outputFiber {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (z : OutputFiber ι sites)
    (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet {a : ExposureOutcome ι sites | outputFiber D exterior a = z} := by
  let f (x : (sites → Pairing) × (ι → Option Vertex)) (v : ι ⊕ ι → ℝ) :=
    ({D with field := fill sites exterior x.1, nomination := x.2} : ClockTest ι).observe v
  let masks (x : (sites → Pairing) × (ι → Option Vertex)) (v : ι ⊕ ι → ℝ) :=
    ((f x v).alive, (f x v).active)
  have hm (x : (sites → Pairing) × (ι → Option Vertex)) : Measurable (masks x) := by
    apply measurable_to_countable'
    rintro ⟨alive, active⟩
    let T : ClockTest ι := {D with field := fill sites exterior x.1, nomination := x.2}
    have he : masks x ⁻¹' { (alive, active) } = T.maskEvent alive active := by
      ext v
      change ((f x v).alive, (f x v).active) = (alive, active) ↔ _
      rw [Prod.mk.injEq]
      exact (T.mem_maskEvent_iff_observe v alive active).symm
    rw [he]
    exact T.measurableSet_maskEvent _ _ hS hmono hg hα
  let decode (x : ((sites → Pairing) × (ι → Option Vertex)) × (Finset ι × Finset ι)) :=
    outputFiberFromMasks x.1.1 x.1.2 x.2.1 x.2.2
  let out (a : ExposureOutcome ι sites) := ((a.1, a.2.1), masks (a.1, a.2.1) a.2.2)
  have hout : Measurable out := by
    apply Measurable.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hjoin : Measurable (fun p : ((sites → Pairing) × (ι → Option Vertex)) × (ι ⊕ ι → ℝ) =>
        masks p.1 p.2) := measurable_from_prod_countable_right hm
    exact hjoin.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hset : MeasurableSet {x | decode x = z} := (Set.to_countable _).measurableSet
  exact hout hset

open Classical in
/-- The unrestricted expectation is the sum of the expectations on the
actual finite visible branches under the same completed-output law. -/
theorem integral_outputFiber_partition {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (μ : Measure (ExposureOutcome ι sites))
    (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (f : ExposureOutcome ι sites → ℝ) (hf : Integrable f μ) :
    (∫ a, f a ∂μ) = ∑ z : OutputFiber ι sites,
      ∫ a, f a ∂μ.restrict {a | outputFiber D exterior a = z} := by
  classical
  let E (z : OutputFiber ι sites) := {a | outputFiber D exterior a = z}
  have hdis : Pairwise (fun y z ↦ Disjoint (E y) (E z)) := by
    intro y z hyz
    exact Set.disjoint_left.2 (fun a ha hb ↦ hyz (ha.symm.trans hb))
  have hunion : (⋃ z ∈ (Finset.univ : Finset (OutputFiber ι sites)), E z) = Set.univ := by
    ext a
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨outputFiber D exterior a, rfl⟩
  have hμ : μ = ∑ z : OutputFiber ι sites, μ.restrict (E z) := by
    rw [← Measure.sum_coe_finset, ← Measure.restrict_biUnion_finset (fun a _ b _ hab ↦ hdis hab)
      (fun a ↦ measurableSet_outputFiber D exterior a hS hmono hg hα), hunion,
      Measure.restrict_univ]
  conv_lhs => rw [hμ]
  exact integral_finsetSum_measure (fun _ _ ↦ hf.mono_measure Measure.restrict_le_self)

private theorem outputFiber_nomination_injective_on {ι : Type*} {sites : Finset Vertex}
    (a b : ι → Option Vertex)
    (ha : ∀ i x, a i = some x → x ∈ sites) (hb : ∀ i x, b i = some x → x ∈ sites)
    (he : ∀ i, (a i).bind (fun x ↦ if h : x ∈ sites then some (⟨x, h⟩ : sites) else none) =
      (b i).bind (fun x ↦ if h : x ∈ sites then some (⟨x, h⟩ : sites) else none)) : a = b := by
  classical
  funext i
  have hi := he i
  cases h₁ : a i with
  | none =>
    cases h₂ : b i with
    | none => rfl
    | some x => simp [h₁, h₂, hb i x h₂] at hi
  | some x =>
    cases h₂ : b i with
    | none => simp [h₁, h₂, ha i x h₁] at hi
    | some y =>
      have hxy := he i
      simp [h₁, h₂, ha i x h₁, hb i y h₂] at hxy
      exact congrArg some hxy

theorem outputFiber_eq_iff {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (a b : ExposureOutcome ι sites)
    (ha : ∀ i x, a.2.1 i = some x → x ∈ sites) (hb : ∀ i x, b.2.1 i = some x → x ∈ sites) :
    let A : ClockTest ι := {D with field := fill sites exterior a.1, nomination := a.2.1}
    let B : ClockTest ι := {D with field := fill sites exterior b.1, nomination := b.2.1}
    let oa := A.observe a.2.2
    let ob := B.observe b.2.2
    outputFiber D exterior a = outputFiber D exterior b ↔
      (∀ i : sites, i.val ∉ ob.activeNominees → a.1 i = b.1 i) ∧ a.2.1 = b.2.1 ∧
      oa.alive = ob.alive ∧ oa.active = ob.active := by
  classical
  intro A B oa ob
  have hhidden (hn : a.2.1 = b.2.1) (hact : oa.active = ob.active) :
      oa.activeNominees = ob.activeNominees := by
    unfold ClockObservation.activeNominees
    rw [hact]
    exact congrArg (fun k : ι → Option Vertex ↦ ob.active.biUnion fun i ↦ (k i).toFinset) hn
  constructor
  · intro he
    have hn := outputFiber_nomination_injective_on a.2.1 b.2.1 ha hb
      (fun i ↦ congrFun (congrArg (fun z : OutputFiber ι sites ↦ z.1.2) he) i)
    have hact : oa.active = ob.active := congrArg (fun z : OutputFiber ι sites ↦ z.2.2) he
    refine ⟨fun i hi ↦ ?_, hn, congrArg (fun z : OutputFiber ι sites ↦ z.2.1) he, hact⟩
    have hv := congrFun (congrArg (fun z : OutputFiber ι sites ↦ z.1.1) he) i
    change (if i.val ∈ oa.activeNominees then Pairing.straight else a.1 i) =
      (if i.val ∈ ob.activeNominees then Pairing.straight else b.1 i) at hv
    rw [hhidden hn hact, ite_eq_right hi, ite_eq_right hi] at hv
    exact hv
  · rintro ⟨hv, hn, ha, hact⟩
    unfold outputFiber
    apply Prod.ext
    · apply Prod.ext
      · funext i
        change (if i.val ∈ oa.activeNominees then Pairing.straight else a.1 i) =
          (if i.val ∈ ob.activeNominees then Pairing.straight else b.1 i)
        rw [hhidden hn hact]
        split
        · rfl
        · rename_i hi
          exact hv i hi
      · simp only [outputFiberFromMasks, hn]
    · exact Prod.ext ha hact

/-- On honest nominations, an event of an actual fresh record is precisely
the corresponding finite visible fiber. -/
theorem outputFiber_eq_reference_iff {ι : Type*} [Fintype ι] (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
    (a : ExposureOutcome ι R.nominal.sites)
    (ha : ∀ i x, a.2.1 i = some x → x ∈ R.nominal.sites) :
    outputFiber R.test R.exterior a = outputFiber R.test R.exterior (R.reference, R.nominal.nominated, v) ↔
      a ∈ R.event := by
  classical
  let b : ExposureOutcome ι R.nominal.sites := (R.reference, R.nominal.nominated, v)
  have hb (i : ι) (x : Vertex) (hx : b.2.1 i = some x) : x ∈ R.nominal.sites :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, (R.nominal.tile i).choices_subset _ (R.choice i x hx)⟩)
  let A : ClockTest ι := {R.test with field := fill R.nominal.sites R.exterior a.1, nomination := a.2.1}
  let B : ClockTest ι := {R.test with field := fill R.nominal.sites R.exterior b.1, nomination := b.2.1}
  have hB : B = R.test := by
    dsimp only [B, b]
    rw [← R.test_nomination, ← R.test_field]

  have hm := (R.test.mem_maskEvent_iff_observe v _ _).mp hv
  have hA : (A.observe a.2.2).alive = R.observation.alive ∧
      (A.observe a.2.2).active = R.observation.active ↔
      a.2.2 ∈ A.maskEvent R.observation.alive R.observation.active :=
    (A.mem_maskEvent_iff_observe a.2.2 _ _).symm
  change outputFiber R.test R.exterior a = outputFiber R.test R.exterior b ↔ _
  have heq : outputFiber R.test R.exterior a = outputFiber R.test R.exterior b ↔
      (∀ i : R.nominal.sites, i.val ∉ (B.observe v).activeNominees → a.1 i = b.1 i) ∧
      a.2.1 = b.2.1 ∧ (A.observe a.2.2).alive = (B.observe v).alive ∧
        (A.observe a.2.2).active = (B.observe v).active :=
    outputFiber_eq_iff R.test R.exterior a b ha hb
  rw [heq]
  have hh : (B.observe v).activeNominees = R.nominal.hidden := by
    rw [hB, hhidden]
    simp only [ClockObservation.activeNominees, hm.2]
  rw [hh, hB, hm.1, hm.2, hA, ← R.complete_visible_iff]
  change (a.1 ∈ Set.range R.complete ∧ a.2.1 = R.nominal.nominated ∧ _) ↔ _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hn
  have ht : A = {R.test with field := fill R.nominal.sites R.exterior a.1} := by
    dsimp only [A]
    rw [hn, R.test_nomination]
  rw [ht]

/-- The restriction to the measurable finite key is precisely the law on
its actual fresh record. Invalid nominations form a null set. -/
theorem outputFiber_restrict_eq_record {ι : Type*} [Fintype ι] (R : FreshExposureRecord ι)
    (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (v : ι ⊕ ι → ℝ) (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    μ.restrict {a | outputFiber R.test R.exterior a =
      outputFiber R.test R.exterior (R.reference, R.nominal.nominated, v)} = μ.restrict R.event := by
  intro μ
  apply Measure.restrict_congr_set
  filter_upwards [outputLaw_ae_nomination_choices R.nominal.sites R.exterior R.nominal.tile q hq c hcap]
    with a ha
  apply propext (outputFiber_eq_reference_iff R hhidden v hv a ?_)
  intro i x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, (R.nominal.tile i).choices_subset _ (ha i x hx)⟩)

/-- Every positive-mass completed-output branch has an actual sampled
representative and its fresh record. This identifies the branch restriction
without conditioning on a continuous clock vector. -/
theorem exists_outputFiber_freshRecord {ι : Type*} [Fintype ι] (layout : NominationRecord ι)
    (exterior : Config) (D : ClockTest ι) (center : ι → Point) (d : ℝ)
    (hdist : D.distance = fun i j ↦ dist (center i) (center j))
    (hd : 1 ≤ d) (hspacing : ∀ i j, i ≠ j → 20 * d ≤ dist (center i) (center j))
    (hnear : ∀ i x, x ∈ (layout.tile i).sites → dist (center i) x.toPoint ≤ d)
    (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (hα' : D.alpha ≤ 1 / 4)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : layout.sites → Pairing) i,
      (∑ y ∈ (layout.tile i).sites, (layout.tile i).siteMass q c (fill layout.sites exterior x) y) ≤ 1)
    (z : OutputFiber ι layout.sites)
    (hnz : finiteExposureLaw layout.sites exterior layout.tile q hq c hcap
      {a | outputFiber D exterior a = z} ≠ 0) :
    let μ := finiteExposureLaw layout.sites exterior layout.tile q hq c hcap
    ∃ (a : ExposureOutcome ι layout.sites)
      (hc : ∀ i x, a.2.1 i = some x → x ∈ (layout.tile i).choices (fill layout.sites exterior a.1)),
      outputFiber D exterior a = z ∧
      let T : ClockTest ι := {D with field := fill layout.sites exterior a.1, nomination := a.2.1}
      let R := FreshExposureRecord.ofSample layout exterior a T rfl rfl center d hdist hd hspacing
        (fun i x hx ↦ hnear i x ((layout.tile i).choices_subset _ (hc i x hx)))
        hS hmono hg hα hα' hc
      μ.restrict {b | outputFiber D exterior b = z} = μ.restrict R.event := by
  intro μ
  let E := {a : ExposureOutcome ι layout.sites | outputFiber D exterior a = z}
  let G := {a : ExposureOutcome ι layout.sites | ∀ i x,
    a.2.1 i = some x → x ∈ (layout.tile i).choices (fill layout.sites exterior a.1)}
  have hE : E ∩ G =ᵐ[μ] E := by
    filter_upwards [outputLaw_ae_nomination_choices layout.sites exterior layout.tile q hq c hcap]
      with a ha
    exact propext ⟨And.left, fun h ↦ ⟨h,ha⟩⟩
  have hpos : μ (E ∩ G) ≠ 0 := (measure_congr hE).trans_ne hnz
  obtain ⟨a, ha, hc⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨a, hc, ha, ?_⟩
  intro T R
  have hv : a.2.2 ∈ R.test.maskEvent R.observation.alive R.observation.active :=
    (T.mem_maskEvent_iff_observe a.2.2 _ _).2 ⟨rfl,rfl⟩
  have hrecord := outputFiber_restrict_eq_record R rfl a.2.2 hv q hq c hcap
  have hsame (b : ExposureOutcome ι layout.sites) :
      outputFiber R.test exterior b = outputFiber D exterior b := rfl
  change μ.restrict {b | outputFiber R.test exterior b = outputFiber R.test exterior a}
    = μ.restrict R.event at hrecord
  have hkey : outputFiber D exterior a = z := ha
  simpa only [hsame, hkey] using hrecord

end Lorentz.Transport
