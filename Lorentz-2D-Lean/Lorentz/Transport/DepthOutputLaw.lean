module

public import Lorentz.Transport.DepthSlabs
public import Lorentz.Transport.RemovalTimeStep

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Network Network.ExposedWire Network.PhysicalEnergy ProbabilityTheory
open scoped Classical ENNReal

/-- Erase the active coordinates from the physical reference field. A
completed output can then recompute this same reference from its own field. -/
noncomputable def depthReference (hidden : Finset Vertex) (ω : Config) : Config :=
  fill hidden ω (fun _ ↦ .straight)

theorem fill_depthReference_self (hidden : Finset Vertex) (ω : Config) :
    fill hidden (depthReference hidden ω) (fun x ↦ ω x.val) = ω := by
  funext x
  by_cases hx : x ∈ hidden <;> simp [depthReference,fill,hx]

private theorem depthReference_fill (hidden : Finset Vertex) (ω : Config) (p : hidden → Pairing) :
    depthReference hidden (fill hidden ω p) = depthReference hidden ω := by
  funext x
  by_cases hx : x ∈ hidden <;> simp [depthReference,fill,hx]

/-- Read the actual score at a fixed inward stub of a completed output. -/
noncomputable def completedDepthStubScore (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) {cut : Finset Vertex} (stub : CutStub cut)
    (depth : CutLine) (region : Set Point) (n : ℕ) (ω : Config) : ℝ :=
  let base := depthReference (inside ∩ active) ω
  let x : ↥(inside ∩ active) → Pairing := fun x ↦ ω x.val
  (depthScoreChargeAt base cut (fun v ↦ minimizer (active := active) geo axis base (.inl v)) n
    (physicalDepthEntry stub depth region base x)
    (completionColors (fill (inside ∩ active) base x))).score

theorem completedDepthStubScore_nonneg (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) {cut : Finset Vertex} (stub : CutStub cut)
    (depth : CutLine) (region : Set Point) (n : ℕ) (ω : Config) :
    0 ≤ completedDepthStubScore inside active geo axis stub depth region n ω :=
  depthScoreChargeAt_nonneg _ _ _ _ _ _

/-- The full depth score of one rounded line, as a statistic of the
completed field, including the exterior paths before the first hit. -/
noncomputable def completedDepthScore (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (cut : Finset Vertex) (depth : CutLine)
    (region : Set Point) (n : ℕ) (ω : Config) : ℝ :=
  physicalDepthFillingScore (inside := inside) (active := active) geo axis cut depth region
    (depthReference (inside ∩ active) ω) n (fun x ↦ ω x.val)

theorem completedDepthScore_eq_sum_stubs (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (cut : Finset Vertex) (depth : CutLine)
    (region : Set Point) (n : ℕ) (ω : Config) :
    completedDepthScore inside active geo axis cut depth region n ω =
      ∑ stub : CutStub cut, completedDepthStubScore inside active geo axis stub depth region n ω := by
  unfold completedDepthScore physicalDepthFillingScore completedDepthStubScore
  rfl

theorem completedDepthScore_nonneg (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (cut : Finset Vertex) (depth : CutLine)
    (region : Set Point) (n : ℕ) (ω : Config) :
    0 ≤ completedDepthScore inside active geo axis cut depth region n ω := by
  rw [completedDepthScore_eq_sum_stubs]
  exact Finset.sum_nonneg fun a _ ↦ completedDepthStubScore_nonneg inside active geo axis a depth region n ω

theorem depthFillingCutFamily_uniform_le {J : Type*} (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (region : Set Point) (base : Config)
    (rows : Finset J) (cut : J → Finset Vertex) (depth : J → CutLine) (n K : ℕ)
    (hcover : ∀ y, (rows.filter fun k ↦ y ∈ cut k).card ≤ K) :
    (∫ p, ∑ k ∈ rows, physicalDepthFillingScore (inside := inside) (active := active) geo axis
      (cut k) (depth k) region base n p
      ∂(uniformOn Set.univ : Measure (↥(inside ∩ active) → Pairing))) ≤
    300 * K * ((2 + (n : ℝ) * geo.weak / 4) *
      D (inside := inside) (active := active) geo base) := by
  let cost := physicalDepthHeadCost (inside := inside) (active := active) geo base n
  let μ : Measure (↥(inside ∩ active) → Pairing) := uniformOn Set.univ
  let score (k : J) := physicalDepthFillingScore (inside := inside) (active := active) geo axis
    (cut k) (depth k) region base n
  change (∫ p, ∑ k ∈ rows, score k p ∂μ) ≤ _
  have hint (k : J) : Integrable (score k) μ := by
    simpa only [Function.comp_id] using integrable_finite_test μ id measurable_id (score k)
  rw [integral_finsetSum rows (fun k _ ↦ hint k)]
  calc
    _ ≤ ∑ k ∈ rows, 300 * ∑ y ∈ inside ∩ active ∩ cut k, cost y :=
      Finset.sum_le_sum (fun k _ ↦ physicalDepthFillingScore_uniform_local_le geo axis _ _ region base n)
    _ = 300 * ∑ k ∈ rows, ∑ y ∈ inside ∩ active ∩ cut k, cost y := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have ho := depthCutFamily_headCost_sum_le inside active rows cut K hcover cost
        (physicalDepthHeadCost_nonneg geo base n)
      have hd := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo base n
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ho.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (by norm_num)

theorem depthFillingSlabs_uniform_le (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (region : Set Point) (base : Config)
    (r v : ℕ) (hv : 530 ≤ v) (unit : Fin 256) (rows : Finset ℤ) (n : ℕ) :
    (∫ p, ∑ k ∈ rows, physicalDepthFillingScore (inside := inside) (active := active) geo axis
      (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region base n p
      ∂(uniformOn Set.univ : Measure (↥(inside ∩ active) → Pairing))) ≤
    300 * transportLineBound * ((2 + (n : ℝ) * geo.weak / 4) *
      D (inside := inside) (active := active) geo base) :=
  depthFillingCutFamily_uniform_le inside active geo axis region base rows (transportDepthSlab r v unit)
    (transportSlabDepth v unit) n transportLineBound (transportDepthSlab_overlap_le r v hv unit rows)

set_option maxHeartbeats 700000 in
/-- Recombine a statistic of the actual completed field over its finite
visible records. The assumed uniform estimate is applied to each fixed
physical network before the measurable records are summed. -/
theorem finiteExposure_completedScore_le {ι : Type*} [Fintype ι]
    (layout : NominationRecord ι) (sites : Finset Vertex) (hsites : layout.sites = sites)
    (exterior : Config) (inside : Finset Vertex)
    (T : ClockTest ι) (center : ι → Point) (d : ℝ)
    (hinside : T.inside = (inside : Set Vertex))
    (hdist : T.distance = fun i k ↦ dist (center i) (center k))
    (hd : 1 ≤ d) (hspacing : ∀ i k, i ≠ k → 20*d ≤ dist (center i) (center k))
    (hnear : ∀ i x, x ∈ (layout.tile i).sites → dist (center i) x.toPoint ≤ d)
    (hS : T.start ≤ T.time) (hmono : Monotone T.threshold) (hg : 0 ≤ T.threshold T.time)
    (hα : 0 ≤ T.alpha) (hαsmall : T.alpha ≤ 1/4)
    (geo : PhysicalEnergy.Geometry) (C : ℝ)
    (score : (active : Finset Vertex) → Config → (↥(inside ∩ active) → Pairing) → ℝ)
    (hmean : ∀ active base, (∫ p, score active base p ∂uniformOn Set.univ) ≤
      C * D (inside := inside) (active := active) geo base)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ y ∈ (layout.tile i).sites,
      (layout.tile i).siteMass q mass (fill sites exterior p) y) ≤ 1) :
    let μ := finiteExposureLaw sites exterior layout.tile q hq mass hcap
    let sample (o : ExposureOutcome ι sites) := SquareSample.fromExposure sites
      inside exterior Finset.univ T.distance T.threshold T.start T.time T.alpha o
    let ω (o : ExposureOutcome ι sites) := fill sites exterior o.1
    (∫ o, score (sample o).active (depthReference (inside ∩ (sample o).active) (ω o))
      (fun x ↦ ω o x.val) ∂μ) ≤ C *
      ∫ o, D (inside := inside) (active := (sample o).active) geo (ω o) ∂μ := by
  classical
  subst sites
  intro μ sample ω
  let Fiber := OutputFiber ι layout.sites
  let A (z : Fiber) := {o | outputFiber T exterior o = z}
  let W (o : ExposureOutcome ι layout.sites) :=
    score (sample o).active (depthReference (inside ∩ (sample o).active) (ω o)) (fun x ↦ ω o x.val)
  let E (o : ExposureOutcome ι layout.sites) := D (inside := inside) (active := (sample o).active) geo (ω o)
  let read (o : ExposureOutcome ι layout.sites) := (o.1,sample o)
  let : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = finiteExposureLaw layout.sites exterior layout.tile q hq mass hcap from rfl,
      finiteExposureLaw,Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]
    simp
  have hread : Measurable read := measurable_fst.prodMk
    (SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hS hmono hg hα)
  have hW : Integrable W μ := integrable_finite_test μ read hread
    (fun p ↦ score p.2.active (depthReference (inside ∩ p.2.active) (fill layout.sites exterior p.1))
      (fun x ↦ fill layout.sites exterior p.1 x.val))
  have hE : Integrable E μ := integrable_finite_test μ read hread
    (fun p ↦ D (inside := inside) (active := p.2.active) geo (fill layout.sites exterior p.1))
  change (∫ o, W o ∂μ) ≤ C * ∫ o, E o ∂μ
  rw [integral_outputFiber_partition T exterior μ hS hmono hg hα W hW,
      integral_outputFiber_partition T exterior μ hS hmono hg hα E hE,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : μ (A z) = 0
  · rw [Measure.restrict_eq_zero.mpr hz]
    simp
  obtain ⟨o,hc,_,hrest⟩ := exists_outputFiber_freshRecord layout exterior T center d hdist hd hspacing
    hnear hS hmono hg hα hαsmall q hq mass hcap z hz
  let U : ClockTest ι := {T with field := ω o, nomination := o.2.1}
  let R := FreshExposureRecord.ofSample layout exterior o U rfl rfl center d hdist hd hspacing
    (fun i x hx ↦ hnear i x ((layout.tile i).choices_subset _ (hc i x hx))) hS hmono hg hα hαsmall hc
  change μ.restrict (A z) = μ.restrict R.event at hrest
  rw [show {a | outputFiber T exterior a = z} = A z from rfl,hrest]
  let H := R.nominal.hidden
  have hmask (p : ExposureOutcome ι layout.sites) (hp : p ∈ R.event) : (sample p).active = H :=
    removalRecord_sample_active_old R rfl hinside p hp
  have hsub : H ⊆ inside := by
    have hpos : μ R.event ≠ 0 := by
      intro he
      exact hz (Measure.restrict_eq_zero.mp (hrest.trans (Measure.restrict_eq_zero.mpr he)))
    obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hpos
    rw [← hmask p hp]
    exact (sample p).active_subset
  have hi : inside ∩ H = H := Finset.inter_eq_right.mpr hsub
  let base := depthReference H R.test.field
  let readScore (p : R.Filling) := score H base (fun x ↦ p ⟨x.val,(Finset.mem_inter.mp x.property).2⟩)
  have hfield (p : ExposureOutcome ι layout.sites) (hp : p ∈ R.event) :
      ω p = fill H R.test.field (R.readHidden p.1) := by
    obtain ⟨form,hform⟩ := hp.1
    change fill R.nominal.sites R.exterior p.1 = _
    rw [← hform,R.field_completed,R.readHidden_complete]
  have hscore (p : ExposureOutcome ι layout.sites) (hp : p ∈ R.event) : W p = readScore (R.readHidden p.1) := by
    unfold W readScore
    rw [hmask p hp]
    have href : depthReference (inside ∩ H) (ω p) = base := by
      rw [hi,hfield p hp,depthReference_fill]
    rw [href]
    congr 1
    funext x
    rw [hfield p hp]
    simp only [fill,dif_pos (Finset.mem_inter.mp x.property).2]
  have he (p : ExposureOutcome ι layout.sites) (hp : p ∈ R.event) : E p = D (inside := inside) (active := H) geo base := by
    unfold E
    rw [hmask p hp,hfield p hp]
    apply outputEnergy_D_eq_of_visible _ geo
    intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    simp [base,depthReference,fill,hn]
  have hw' : (∫ p, W p ∂μ.restrict R.event) = ∫ p, readScore (R.readHidden p.1) ∂μ.restrict R.event := by
    exact integral_congr_ae ((ae_restrict_mem R.measurableSet_event).mono hscore)
  have he' : (∫ p, E p ∂μ.restrict R.event) = (μ R.event).toReal * D (inside := inside) (active := H) geo base := by
    calc
      _ = (∫ _ : ExposureOutcome ι layout.sites, D (inside := inside) (active := H) geo base
          ∂μ.restrict R.event) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem R.measurableSet_event] with p hp
        exact he p hp
      _ = _ := by
        rw [integral_const,measureReal_def,smul_eq_mul]
        exact congrArg (fun w : ℝ≥0∞ ↦ w.toReal * D (inside := inside) (active := H) geo base)
          (Measure.restrict_apply_univ (μ := μ) (s := R.event))
  rw [hw',he']
  have hav : (∫ p : ExposureOutcome ι layout.sites, readScore (R.readHidden p.1) ∂μ.restrict R.event) =
      (μ R.event).toReal * ∫ x, readScore x ∂R.uniformFilling :=
    completedRecord_readHidden_integral R q hq mass hcap readScore
  rw [hav]
  let score' := score H base
  let e : R.Filling ≃ (↥(inside ∩ H) → Pairing) :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [hi])).arrowCongr (Equiv.refl Pairing)
  have hcalc : (∫ p, readScore p ∂R.uniformFilling) = ∫ p, score' p ∂uniformOn Set.univ := by
    let : Nonempty (↥(inside ∩ H) → Pairing) := ⟨fun _ ↦ .straight⟩
    rw [FreshExposureRecord.uniformFilling,integral_uniformFinite_eq_average,integral_uniformFinite_eq_average]
    change (∑ p, score' (e p)) / _ = _
    rw [e.sum_comp score',Fintype.card_congr e]
  rw [hcalc,mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact hmean H base

/-- Sum the fixed completed-output slab scores under the actual
finite-exposure law. Every positive-mass physical record uses its
original hidden pairing law, after the selected insertion is forgotten. -/
theorem finiteExposure_completedDepthSlabs_le {ι : Type*} [Fintype ι]
    (layout : NominationRecord ι) (sites : Finset Vertex) (hsites : layout.sites = sites)
    (exterior : Config) (inside : Finset Vertex)
    (T : ClockTest ι) (center : ι → Point) (d : ℝ)
    (hinside : T.inside = (inside : Set Vertex))
    (hdist : T.distance = fun i k ↦ dist (center i) (center k))
    (hd : 1 ≤ d) (hspacing : ∀ i k, i ≠ k → 20*d ≤ dist (center i) (center k))
    (hnear : ∀ i x, x ∈ (layout.tile i).sites → dist (center i) x.toPoint ≤ d)
    (hS : T.start ≤ T.time) (hmono : Monotone T.threshold) (hg : 0 ≤ T.threshold T.time)
    (hα : 0 ≤ T.alpha) (hαsmall : T.alpha ≤ 1/4)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (unit : Fin 256) (rows : Finset ℤ) (n : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ y ∈ (layout.tile i).sites,
      (layout.tile i).siteMass q mass (fill sites exterior p) y) ≤ 1) :
    let μ := finiteExposureLaw sites exterior layout.tile q hq mass hcap
    let sample (o : ExposureOutcome ι sites) := SquareSample.fromExposure sites
      inside exterior Finset.univ T.distance T.threshold T.start T.time T.alpha o
    let ω (o : ExposureOutcome ι sites) := fill sites exterior o.1
    (∫ o, ∑ k ∈ rows, completedDepthScore inside (sample o).active geo axis
      (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region n (ω o) ∂μ) ≤
    (300 * transportLineBound * (2 + (n : ℝ) * geo.weak / 4)) *
      ∫ o, D (inside := inside) (active := (sample o).active) geo (ω o) ∂μ := by
  let C : ℝ := 300 * transportLineBound * (2 + (n : ℝ) * geo.weak / 4)
  let score (active : Finset Vertex) (base : Config) (p : ↥(inside ∩ active) → Pairing) :=
    ∑ k ∈ rows, physicalDepthFillingScore (inside := inside) (active := active) geo axis
      (transportDepthSlab r v unit k) (transportSlabDepth v unit k) region base n p
  have hmean (active : Finset Vertex) (base : Config) :
      (∫ p, score active base p ∂uniformOn Set.univ) ≤ C * D (inside := inside) (active := active) geo base :=
    (depthFillingSlabs_uniform_le inside active geo axis region base r v hv unit rows n).trans_eq (by
      unfold C
      ring)
  exact finiteExposure_completedScore_le layout sites hsites exterior inside T center d hinside hdist hd
    hspacing hnear hS hmono hg hα hαsmall geo C score hmean q hq mass hcap

end Lorentz.Transport
