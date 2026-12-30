module

public import Lorentz.Transport.PhysicalEnergy
public import Lorentz.NetworkEnergyOccupancy

@[expose] public section

namespace Lorentz.Transport

open Network Network.PhysicalEnergy Lorentz.Exposure ExposedWire
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι : Type*}

/-- A sampled nomination drawn from the actual kernel belongs to its tile. -/
theorem nominationsLaw_ae_mem_tile [Fintype ι] (tile : ι → NominationTile)
    (q : ℝ) (mass : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q mass ω y) ≤ 1) :
    ∀ᵐ n ∂nominationsLaw tile q mass ω hcap, ∀ i v, n i = some v → v ∈ (tile i).sites := by
  rw [ae_all_iff]
  intro i
  let μ := ((tile i).law q mass ω (hcap i)).toMeasure
  have hm : MeasurePreserving (fun n : ι → Option Vertex => n i)
      (nominationsLaw tile q mass ω hcap) μ :=
    measurePreserving_eval (fun j => ((tile j).law q mass ω (hcap j)).toMeasure) i
  refine hm.quasiMeasurePreserving.ae (p := fun n => ∀ v, n = some v → v ∈ (tile i).sites) ?_
  rw [ae_iff]
  apply (PMF.toMeasure_apply_eq_zero_iff _ (by trivial)).mpr
  refine Set.disjoint_left.mpr fun n hsupport hn => ?_
  apply (PMF.mem_support_iff _ _).mp hsupport
  rw [NominationTile.law_apply]
  cases n with
  | none => simp at hn
  | some v =>
    have hv : v ∉ (tile i).sites := fun hv => hn (fun w h => (Option.some.inj h) ▸ hv)
    exact ite_eq_right (fun h => hv ((tile i).choices_subset ω h))

/-- Tile support holds under the actual joint configuration, nomination and
clock law, before applying any activity test. -/
theorem finiteExposureLaw_ae_mem_tile [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1) :
    ∀ᵐ o ∂finiteExposureLaw sites exterior tile q hq mass hcap,
      ∀ i v, o.2.1 i = some v → v ∈ (tile i).sites := by
  let P : (ι → Option Vertex) → Prop := fun n => ∀ i v, n i = some v → v ∈ (tile i).sites
  have hP : MeasurableSet {n | ¬P n} :=
    (Set.to_countable _).measurableSet
  rw [ae_iff, finiteExposureLaw]
  have hset : {o : ExposureOutcome ι sites | ¬P o.2.1} =
      Set.univ ×ˢ ({n | ¬P n} ×ˢ Set.univ) := by ext o; simp
  change (_ : Measure (ExposureOutcome ι sites)) {o | ¬P o.2.1} = 0
  rw [hset, Measure.bind_apply (MeasurableSet.univ.prod (hP.prod MeasurableSet.univ))
    (measurable_of_finite _).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all _
  intro x
  dsimp only [Pi.zero_apply]
  rw [Measure.prod_prod, Measure.prod_prod]
  have h := nominationsLaw_ae_mem_tile tile q mass (fill sites exterior x) (hcap x)
  rw [ae_iff] at h
  change nominationsLaw tile q mass (fill sites exterior x) (hcap x) {n | ¬P n} = 0 at h
  simp [h]

/-- The center window covering a region can be taken to be exactly the
nomination tiles meeting it. -/
def resamplingRegionTiles [DecidableEq ι] (window : Finset ι) (tile : ι → NominationTile)
    (region : Finset Vertex) : Finset ι :=
  window.filter fun i => ((tile i).sites ∩ region).Nonempty

/-- The actual active population of a region is bounded by the number of
potential centers in its tile window, even if activity uses distant tests. -/
theorem sampledActiveRegion_card_le [DecidableEq ι] (window : Finset ι) (tile : ι → NominationTile)
    (clocks : ι ⊕ ι → ℝ) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (nomination : ι → Option Vertex) (ω : Config) (inside region : Finset Vertex)
    (hnom : ∀ i v, nomination i = some v → v ∈ (tile i).sites) :
    (sampledActiveVertices window clocks distance g S s α nomination ω inside ∩ region).card ≤
      potentialCenterCount (resamplingRegionTiles window tile region) s clocks := by
  classical
  let centers := (resamplingRegionTiles window tile region).filter (fun i =>
    Potential (fun j => clocks (.inl j)) s i)
  let proposed := fun i => (nomination i).elim (∅ : Finset Vertex) fun v => {v}
  have hsub : sampledActiveVertices window clocks distance g S s α nomination ω inside ∩ region ⊆
      centers.biUnion proposed := by
    intro v hv
    obtain ⟨hactive, hregion⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hactive
    have htest := (Finset.mem_filter.mp hi).2
    have hnom' : nomination i = some v := by
      cases h : nomination i with
      | none => simp [h] at hvi
      | some w =>
        have he : v = w := by simpa [h] using hvi
        simp [he]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, ⟨v, Finset.mem_inter.mpr ⟨hnom i v hnom', hregion⟩⟩⟩,
        htest.1.1⟩, hvi⟩
  calc
    _ ≤ (centers.biUnion proposed).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ centers, (proposed i).card := Finset.card_biUnion_le
    _ ≤ centers.card := by
      rw [← show (∑ _ ∈ centers, (1 : ℕ)) = centers.card by simp]
      exact Finset.sum_le_sum fun i _ => by cases h : nomination i <;> simp [proposed, h]
    _ = _ := rfl

/-- The actual local active count has the binomial tail of the potential
centers in the corresponding nomination-tile window. -/
theorem finiteExposureLaw_sampledActiveRegion_tail [Fintype ι] [DecidableEq ι]
    (sites inside region : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    finiteExposureLaw sites exterior tile q hq mass hcap
      {o | k ≤ ((SquareSample.fromExposure sites inside exterior window distance g S s α o).active ∩ region).card} ≤
      (1 + ENNReal.ofReal (Real.exp (-s))) ^ (resamplingRegionTiles window tile region).card / (2 : ℝ≥0∞) ^ k := by
  apply le_trans _ (finiteExposureLaw_potentialCenterCount_tail sites exterior tile q hq mass hcap
    (resamplingRegionTiles window tile region) hs k)
  apply measure_mono_ae
  filter_upwards [finiteExposureLaw_ae_mem_tile sites exterior tile q hq mass hcap] with o ho hk
  rw [SquareSample.fromExposure_active_eq] at hk
  exact hk.trans (sampledActiveRegion_card_le window tile o.2.2 distance g S s α o.2.1
    (fill sites exterior o.1) inside region ho)

/-- The potential-center tail gives the exponential exceptional mass at
any checked numerical mean and threshold budget. -/
theorem finiteExposureLaw_sampledActiveRegion_exp_tail [Fintype ι] [DecidableEq ι]
    (sites inside region : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) (hs : 0 ≤ s) (k : ℕ)
    (b : ℝ) (hbudget : ((resamplingRegionTiles window tile region).card : ℝ) * Real.exp (-s) + b ≤
      (k : ℝ) * Real.log 2) :
    finiteExposureLaw sites exterior tile q hq mass hcap
      {o | k ≤ ((SquareSample.fromExposure sites inside exterior window distance g S s α o).active ∩ region).card} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  apply (finiteExposureLaw_sampledActiveRegion_tail sites inside region exterior tile q hq mass hcap
    window distance g S s α hs k).trans
  apply (potentialCenterCount_tail_bound _ k s).trans
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hbudget]))

/-- Physical active-star score in one specified region of the cut square. -/
noncomputable def physicalRegionalStar {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (a : SquareSample inside) : ℝ :=
  ∑ x ∈ (Finset.univ : Finset (Active inside a.active)).filter (fun x => x.val ∈ region),
    H geo (a.field exterior) x

/-- The pointwise exceptional score is controlled by the finite number of
sampled centers and the fixed physical pin width. -/
theorem physicalRegionalStar_fromExposure_le (center : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (hmesh : (geo.mesh : ℝ) ≤ geo.side)
    (sites region : Finset Vertex) (exterior : Config) (window : Finset ι)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) (o : ExposureOutcome ι sites) :
    physicalRegionalStar geo exterior region
      (SquareSample.fromExposure sites (square center r) exterior window distance g S s α o) ≤
        128 * (window.card : ℝ) := by
  classical
  let sample := SquareSample.fromExposure sites (square center r) exterior window distance g S s α o
  have hcount : (square center r ∩ sample.active).card ≤ window.card := by
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    rw [show sample.active = _ from SquareSample.fromExposure_active_eq sites (square center r) exterior
      window distance g S s α o]
    apply (sampledActiveVertices_card_le window o.2.2 distance g S s α o.2.1
      (fill sites exterior o.1) (square center r)).trans
    exact Finset.card_filter_le _ _
  let sub := (Finset.univ : Finset (Active (square center r) sample.active)).filter
    (fun x => x.val ∈ region)
  have hc : sub.card ≤ window.card := by
    apply (Finset.card_filter_le _ _).trans
    rwa [Finset.card_univ, Fintype.card_coe]
  calc
    _ ≤ ∑ _x ∈ sub, (128 : ℝ) := by
      exact Finset.sum_le_sum (fun x _ => square_physicalEnergy_H_le geo (sample.field exterior) hside hmesh x)
    _ = (sub.card : ℝ) * 128 := by simp [nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm 128]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)

/-- A failed test on either member of the resampling coupling can be
charged at the actual physical star score on the original sample. The
bound applies to any measurable exceptional event on the seed space. -/
theorem physicalRegionalStar_exception_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Set Ω) (hB : MeasurableSet B) (center : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (hmesh : (geo.mesh : ℝ) ≤ geo.side)
    (sites region : Finset Vertex) (exterior : Config) (window : Finset ι)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) (outcome : Ω → ExposureOutcome ι sites) :
    (∫⁻ o, B.indicator (fun p => ENNReal.ofReal (physicalRegionalStar geo exterior region
      (SquareSample.fromExposure sites (square center r) exterior window distance g S s α (outcome p)))) o ∂μ) ≤
      ENNReal.ofReal (128 * (window.card : ℝ)) * μ B := by
  calc
    _ ≤ ∫⁻ o, B.indicator (fun _ => ENNReal.ofReal (128 * (window.card : ℝ))) o ∂μ := by
      apply lintegral_mono
      intro o
      by_cases ho : o ∈ B
      · simp only [Set.indicator_of_mem ho]
        exact ENNReal.ofReal_le_ofReal (physicalRegionalStar_fromExposure_le center r geo hside hmesh
          sites region exterior window distance g S s α (outcome o))
      · simp only [Set.indicator_of_notMem ho, le_refl]
    _ = _ := lintegral_indicator_const hB _

def endInRegion {inside active : Finset Vertex} (region : Finset Vertex)
    (v : ExposedVertex inside active) : Prop :=
  match v with
  | .inl a => a.val ∈ region
  | .inr _ => False

/-- Count each reduced keyed wire at most once in the region, regardless
of whether one or both of its active ends are in the region. -/
noncomputable def reducedRegionalOrdinaryEnergy {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (a : SquareSample inside) : ℝ := by
  classical
  let ω := a.field exterior
  exact ∑ axis : Bool, ∑ e : Wires inside a.active ω,
    if endInRegion region (tailVertex ω e) ∨ endInRegion region (headVertex ω e) then
      let p := endEquiv ω (e, false)
      let w := reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) (stableWireKey p ω)
      w.weight * w.step (commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis ω)) ^ 2
    else 0

open Classical in
private theorem sum_regional_active_indicator {inside active : Finset Vertex} (region : Finset Vertex)
    (v : ExposedVertex inside active) (cost : ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Active inside active)).filter (fun x => x.val ∈ region),
        if v = .inl x then cost else 0) =
      if endInRegion region v then cost else 0 := by
  classical
  cases v with
  | inl a =>
    rw [Finset.sum_filter]
    simp only [Sum.inl.injEq, endInRegion]
    rw [Finset.sum_eq_single a]
    · by_cases h : a.val ∈ region <;> simp [h]
    · intro x _ hx
      simp [hx.symm]
    · simp
  | inr b => simp [endInRegion]

/-- The actual 04b regional star score is bounded by twice the regional
reduced wire energy. The factor two is only for the two incidences. -/
theorem physicalRegionalStar_le_reducedRegional {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (a : SquareSample inside) :
    physicalRegionalStar geo exterior region a ≤ 2 * reducedRegionalOrdinaryEnergy geo exterior region a := by
  classical
  unfold physicalRegionalStar reducedRegionalOrdinaryEnergy H
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro axis _
  unfold activeStar
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_add_distrib, sum_regional_active_indicator, sum_regional_active_indicator]
  let ω := a.field exterior
  let u := minimizer (inside := inside) (active := a.active) geo axis ω
  let p := endEquiv ω (e, false)
  let w := reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) (stableWireKey p ω)
  have hn : 0 ≤ w.weight * w.step (commonPhysicalLabel geo u) ^ 2 :=
    mul_nonneg w.weight_nonneg (sq_nonneg _)
  have hin (v : ExposedVertex inside a.active) (hv : endInRegion region v) : v.isLeft := by
    cases v <;> simp_all [endInRegion]
  change (if endInRegion region (tailVertex ω e) then stepSq ω u e else 0) +
    (if endInRegion region (headVertex ω e) then stepSq ω u e else 0) ≤
    2 * (if endInRegion region (tailVertex ω e) ∨ endInRegion region (headVertex ω e) then
      w.weight * w.step (commonPhysicalLabel geo u) ^ 2 else 0)
  by_cases h₁ : endInRegion region (tailVertex ω e) <;> by_cases h₂ : endInRegion region (headVertex ω e)
  · have h := physical_minimizer_stepSq_le_reduced geo axis ω e (Or.inl (hin _ h₁))
    simpa [h₁, h₂, two_mul] using add_le_add h h
  · have h := physical_minimizer_stepSq_le_reduced geo axis ω e (Or.inl (hin _ h₁))
    simpa [h₁, h₂, two_mul] using add_le_add h hn
  · have h := physical_minimizer_stepSq_le_reduced geo axis ω e (Or.inr (hin _ h₂))
    simpa [h₁, h₂, two_mul] using add_le_add hn h
  · simp [h₁, h₂]

private theorem endInRegion_endVertex {inside active : Finset Vertex} (region : Finset Vertex)
    (a : WireEnd inside active) : endInRegion region (endVertex a) ↔ a.dart.tail ∈ inside ∩ region := by
  by_cases ha : a.dart.tail ∈ inside <;> simp [endVertex, endInRegion, ha, activeLocation]

open Classical in
/-- The spatially restricted energy uses the same physical wire selection
in the canonical exposed graph and in the common keyed graph. -/
theorem reducedRegionalOrdinaryEnergy_eq_keys {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (a : SquareSample inside) :
    let ω := a.field exterior
    let keys := (reducedResamplingKeys inside a.active ω).filter (resamplingKeyInRegion inside region)
    reducedRegionalOrdinaryEnergy geo exterior region a =
      ∑ axis : Bool, energy (fun k : keys =>
        reducedResamplingWire inside (resamplingBoundaryLabel geo axis) k.val)
        (commonPhysicalLabel geo (minimizer (active := a.active) geo axis ω)) := by
  dsimp only
  unfold reducedRegionalOrdinaryEnergy
  apply Finset.sum_congr rfl
  intro axis _
  rw [energy_supportedKeys, Finset.sum_filter,
    Finset.sum_subtype (reducedResamplingKeys inside a.active (a.field exterior)) (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv (stableWireKeyEquiv (a.field exterior))
  intro e
  rw [stableWireKeyEquiv_val, (physical_wireEnds (a.field exterior) e).1, (physical_wireEnds (a.field exterior) e).2]
  simp only [endInRegion_endVertex, resamplingKeyInRegion_at_key]

open Classical in
/-- The deterministic good-sample comparison on the two actual physical
minimizers. The trial budget uses the old regional ordinary energy and
the physical grid budget in its enlarged region. -/
theorem physicalLocalResampling_good_comparison {squareCenter boxCenter : Vertex} {r : ℕ}
    {active₀ active₁ changed scoreRegion : Finset Vertex} {ω₀ ω₁ : Config}
    (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak) (m : ℕ) (radius span : ℝ)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hregion : ∀ x ∈ changed, dist boxCenter.toPoint x.toPoint ≤ radius)
    (hgood₀ : ∀ a : WireEnd (square squareCenter r) active₀, ¬a.hasSpan ω₀ 0 1 span)
    (hgood₁ : ∀ a : WireEnd (square squareCenter r) active₁, ¬a.hasSpan ω₁ 0 1 span)
    (hmesh : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ))
    (hscore : ∀ x ∈ scoreRegion, x ∈ square squareCenter r ∧ dist boxCenter.toPoint x.toPoint ≤ radius + span) :
    let inside := square squareCenter r
    let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
    let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
    let keys₀ := reducedResamplingKeys inside active₀ ω₀
    let keys₁ := reducedResamplingKeys inside active₁ ω₁
    let wire := reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis)
    let Q₀ := fun k : ↥(keys₀.filter (resamplingKeyInRegion inside region)) => wire k.val
    let Q₁ := fun k : ↥(keys₁.filter (resamplingKeyInRegion inside scoreRegion)) => wire k.val
    let w₀ := commonPhysicalLabel geo (minimizer (inside := inside) (active := active₀) geo axis ω₀)
    let w₁ := commonPhysicalLabel geo (minimizer (inside := inside) (active := active₁) geo axis ω₁)
    let A := energy Q₀ w₀ + physicalResamplingBudget geo axis inside z (m + 2) w₀
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 ((8 * ((active₀ ∩ region).card : ℝ) + 4 * ((active₁ ∩ region).card : ℝ)) * T)
    energy Q₁ w₁ ≤ (2 + 10 * K) * A := by
  classical
  dsimp only
  let inside := square squareCenter r
  let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
  let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
  let keys₀ := reducedResamplingKeys inside active₀ ω₀
  let keys₁ := reducedResamplingKeys inside active₁ ω₁
  let pin := resamplingBoundaryLabel geo axis
  let wire := reducedResamplingWire (G := Vertex) inside pin
  let base := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
    (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg
  let C := base.join (fun k : ↥(keys₀ ∩ keys₁) => wire k.val)
  let D₀ := fun k : ↥(keys₀ \ keys₁) => wire k.val
  let D₁ := fun k : ↥(keys₁ \ keys₀) => wire k.val
  let S₀ := keys₀.filter (resamplingKeyInRegion inside region)
  let S₁ := keys₁.filter (resamplingKeyInRegion inside scoreRegion)
  let Q₀ := fun k : S₀ => wire k.val
  let Q₁ := fun k : S₁ => wire k.val
  let w₀ := commonPhysicalLabel geo (minimizer (inside := inside) (active := active₀) geo axis ω₀)
  let w₁ := commonPhysicalLabel geo (minimizer (inside := inside) (active := active₁) geo axis ω₁)
  let P := physicalResamplingBudget geo axis inside z (m + 2) w₀
  let A := energy Q₀ w₀ + P
  let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
  let K := max 1 ((8 * ((active₀ ∩ region).card : ℝ) + 4 * ((active₁ ∩ region).card : ℝ)) * T)
  change energy Q₁ w₁ ≤ (2 + 10 * K) * A
  have hT : 0 ≤ T := by
    have hlog : 0 ≤ Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold T
    positivity
  have hP : 0 ≤ P := by
    have hg : 0 ≤ regionalResamplingGridEnergy geo axis inside z (m + 2) w₀ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _)
    have hc : 0 ≤ regionalResamplingConnections geo (square z (m + 2)) w₀ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)
    unfold P physicalResamplingBudget
    positivity
  have hA : 0 ≤ A := add_nonneg (energy_nonneg _ _) hP
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hK₀ : (8 * ((active₀ ∩ region).card : ℝ)) * T ≤ K := by
    apply (mul_le_mul_of_nonneg_right _ hT).trans (le_max_right _ _)
    exact le_add_of_nonneg_right (by positivity)
  have hK₁ : (4 * ((active₁ ∩ region).card : ℝ)) * T ≤ K := by
    apply (mul_le_mul_of_nonneg_right _ hT).trans (le_max_right _ _)
    exact le_add_of_nonneg_left (by positivity)
  have hh₀ : IsHarmonic (C.join D₀) w₀ :=
    resamplingHarmonic_split_keys base wire keys₀ keys₁ w₀ (physical_minimizer_common_harmonic geo axis ω₀)
  have hh₁ : IsHarmonic (C.join D₁) w₁ := by
    have h := resamplingHarmonic_split_keys base wire keys₁ keys₀ w₁
      (physical_minimizer_common_harmonic geo axis ω₁)
    rw [Finset.inter_comm keys₁ keys₀] at h
    exact h
  have hD₀ : energy D₀ w₀ ≤ A := by
    change energy (fun k : ↥(keys₀ \ keys₁) => wire k.val) w₀ ≤ _
    rw [physicalChanged_energy_eq_support]
    apply le_trans _ (le_add_of_nonneg_right hP)
    change energy (fun k : reducedChangedSupport inside active₀ active₁ ω₀ ω₁ => wire k.val) w₀ ≤
      energy (fun k : S₀ => wire k.val) w₀
    rw [energy_supportedKeys, energy_supportedKeys]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => mul_nonneg (wire k).weight_nonneg (sq_nonneg _))
    intro k hk
    obtain ⟨hdiff, hpos⟩ := (mem_reducedChangedSupport_iff (G := Vertex) pin).mp hk
    obtain ⟨a, ha, hl, hr⟩ := resampledChangedKey_local_endpoints boxCenter.toPoint radius span
      hfield hactive hregion hgood₀ hdiff
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hdiff).1, ?_⟩
    rw [← ha, resamplingKeyInRegion_at_key]
    rw [← ha, reducedResamplingWire_weight_at_key] at hpos
    by_cases h₀ : a.dart.tail ∈ inside
    · exact Or.inl (Finset.mem_inter.mpr ⟨h₀, Finset.mem_filter.mpr ⟨h₀, hl⟩⟩)
    · have h₁ : (a.other ω₀).dart.tail ∈ inside := by
        by_contra hn
        simp [reducedWireWeight, h₀, hn] at hpos
      exact Or.inr (Finset.mem_inter.mpr ⟨h₁, Finset.mem_filter.mpr ⟨h₁, hr⟩⟩)
  have hD₁ : energy D₁ w₀ ≤ K * A := by
    calc
      _ ≤ ((4 * ((active₁ ∩ region).card : ℝ)) * T) * P := by
        rw [mul_assoc]
        exact physicalChanged_energy_le_local_active_count geo axis hweak m radius span w₀
          (fun x hx => (hfield x hx).symm) (fun x hx => (hactive x hx).symm) hregion hgood₁ hmesh
      _ ≤ K * A := mul_le_mul hK₁ (le_add_of_nonneg_left (energy_nonneg _ _)) hP hK
  let f := fun v => w₁ v - w₀ v
  have hhom : variationEnergy D₀ f ≤ K * variationEnergy (C.join D₁) f := by
    calc
      _ ≤ ((8 * ((active₀ ∩ region).card : ℝ)) * T) * variationEnergy base f :=
        physicalChanged_variation_le_common_base geo axis hweak m radius span f
          hfield hactive hregion hgood₀ hmesh
      _ ≤ K * variationEnergy (C.join D₁) f := by
        apply mul_le_mul hK₀ _ (variationEnergy_nonneg _ _) hK
        simp only [C, variationEnergy_join]
        linarith only [variationEnergy_nonneg (fun k : ↥(keys₀ ∩ keys₁) => wire k.val) f,
          variationEnergy_nonneg D₁ f]
  have hscoreSub : scoreRegion ⊆ region := fun x hx => Finset.mem_filter.mpr (hscore x hx)
  have htrial : energy Q₁ w₀ ≤ (1 + K) * A := by
    have hd : Disjoint S₀ (keys₁ \ keys₀) := by
      exact Finset.disjoint_left.mpr (fun _ hk₀ hk₁ => (Finset.mem_sdiff.mp hk₁).2 (Finset.mem_filter.mp hk₀).1)
    have hsub : S₁ ⊆ S₀ ∪ (keys₁ \ keys₀) := by
      intro k hk
      obtain ⟨h₁, hs⟩ := Finset.mem_filter.mp hk
      by_cases h₀ : k ∈ keys₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h₀, resamplingKeyInRegion_mono hscoreSub hs⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h₁, h₀⟩)
    have hb : energy Q₁ w₀ ≤ energy Q₀ w₀ + energy D₁ w₀ := by
      change energy (fun k : S₁ => wire k.val) w₀ ≤
        energy (fun k : S₀ => wire k.val) w₀ + energy (fun k : ↥(keys₁ \ keys₀) => wire k.val) w₀
      rw [energy_supportedKeys, energy_supportedKeys, energy_supportedKeys, ← Finset.sum_union hd]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (wire k).weight_nonneg (sq_nonneg _))
    linarith only [hb, hD₁, hP, show A = energy Q₀ w₀ + P from rfl]
  have hlocal : variationEnergy Q₁ f ≤ variationEnergy (C.join D₁) f := by
    have hh := resamplingVariation_split_keys base wire keys₁ keys₀ f
    rw [Finset.inter_comm keys₁ keys₀] at hh
    change variationEnergy (base.join (fun k : keys₁ => wire k.val)) f =
      variationEnergy (C.join D₁) f at hh
    rw [← hh, variationEnergy_join]
    apply le_trans _ (le_add_of_nonneg_left (variationEnergy_nonneg _ _))
    change variationEnergy (fun k : S₁ => wire k.val) f ≤ variationEnergy (fun k : keys₁ => wire k.val) f
    rw [variationEnergy_supportedKeys, variationEnergy_supportedKeys]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _))
  have h := localEnergy_le_of_harmonic_resampling C D₀ D₁ Q₁ hh₀ hh₁ hA hK hD₀ hD₁ hhom htrial hlocal
  convert h using 1
  ring

/-- Local comparison budget on a checked finite energy sample. It includes
all ordinary wires touching the enlarged region, both grid coordinates,
weak connections, and the explicit additive grid extension cost. -/
noncomputable def physicalRegionalTrialBudget {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (cellCenter : Vertex)
    (m : ℕ) (a : SquareSample inside) : ℝ :=
  reducedRegionalOrdinaryEnergy geo exterior region a + ∑ axis : Bool,
    physicalResamplingBudget geo axis inside cellCenter m
      (commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis (a.field exterior)))

/-- The actual active stars on a good original sample are bounded by the
regional energy of the resampled sample. The coefficient records both
local active counts and the logarithmic patch cost. -/
theorem physicalRegionalStar_good_comparison {squareCenter boxCenter : Vertex} {r : ℕ}
    {changed scoreRegion : Finset Vertex}
    (geo : Geometry) (exterior : Config) (hweak : 0 < geo.weak) (m : ℕ) (radius span : ℝ)
    (a₀ a₁ : SquareSample (square squareCenter r))
    (hfield : ∀ x ∉ changed, a₀.field exterior x = a₁.field exterior x)
    (hactive : ∀ x ∉ changed, x ∈ a₀.active ↔ x ∈ a₁.active)
    (hregion : ∀ x ∈ changed, dist boxCenter.toPoint x.toPoint ≤ radius)
    (hgood₀ : ∀ a : WireEnd (square squareCenter r) a₀.active, ¬a.hasSpan (a₀.field exterior) 0 1 span)
    (hgood₁ : ∀ a : WireEnd (square squareCenter r) a₁.active, ¬a.hasSpan (a₁.field exterior) 0 1 span)
    (hmesh : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ))
    (hscore : ∀ x ∈ scoreRegion, x ∈ square squareCenter r ∧ dist boxCenter.toPoint x.toPoint ≤ radius + span) :
    let inside := square squareCenter r
    let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
    let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 ((8 * ((a₀.active ∩ region).card : ℝ) + 4 * ((a₁.active ∩ region).card : ℝ)) * T)
    physicalRegionalStar geo exterior scoreRegion a₁ ≤
      (4 + 20 * K) * physicalRegionalTrialBudget geo exterior region z (m + 2) a₀ := by
  classical
  dsimp only
  let inside := square squareCenter r
  let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
  let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
  let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
  let K := max 1 ((8 * ((a₀.active ∩ region).card : ℝ) + 4 * ((a₁.active ∩ region).card : ℝ)) * T)
  change _ ≤ (4 + 20 * K) * physicalRegionalTrialBudget geo exterior region z (m + 2) a₀
  apply (physicalRegionalStar_le_reducedRegional geo exterior scoreRegion a₁).trans
  apply le_of_le_of_eq (mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2 : ℝ)))
    (by ring : 2 * ((2 + 10 * K) * physicalRegionalTrialBudget geo exterior region z (m + 2) a₀) = _)
  rw [physicalRegionalTrialBudget, reducedRegionalOrdinaryEnergy_eq_keys, reducedRegionalOrdinaryEnergy_eq_keys,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun axis _ =>
    physicalLocalResampling_good_comparison geo axis hweak m radius span hfield hactive hregion
      hgood₀ hgood₁ hmesh hscore

/-- The actual finite-exposure local comparison for an event of the original
local seed block. A measurable exceptional set in the coupling contributes
its mass times the square's uniform physical star bound. -/
theorem finiteExposureResampling_physicalRegion_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (mass : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q mass ω x) ≤ 1)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed]
    (bad : Set ((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val))
    (hbad : MeasurableSet bad) (ξ : ℝ≥0∞)
    (hprob : (Measure.pi fun j : {j // localSeed j} =>
      resamplingCoordinateLaw tile q hq mass exterior hcap j.val) bad ≤ ξ)
    (event : Set (ExposureOutcome ι sites)) (hevent : MeasurableSet event)
    (B : Set (((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val) ×
      (((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val) ×
        ((j : {j // ¬localSeed j}) → ResamplingCoordinate.value tile j.val)))) (hB : MeasurableSet B)
    (squareCenter boxCenter : Vertex) (r m : ℕ) (geo : Geometry) (radius span : ℝ)
    (scoreRegion : Finset Vertex) (N : ℕ)
    (hweak : 0 < geo.weak) (hside : geo.side = 2 * (r : ℝ) + 1)
    (hmesh : (geo.mesh : ℝ) ≤ geo.side) (hreach : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ))
    (hscore : ∀ x ∈ scoreRegion, x ∈ square squareCenter r ∧ dist boxCenter.toPoint x.toPoint ≤ radius + span)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α)
    (hlocal : let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
      let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
      ∀ p, decode p ∈ event ↔ p.1 ∈ bad)
    (hgood : let inside := square squareCenter r
      let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
      let sample := SquareSample.fromExposure sites inside exterior window distance g S s α
      let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
      let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
      ∀ p ∉ B,
        let a₀ := sample (decode p.2)
        let a₁ := sample (decode (p.1, p.2.2))
        ((a₀.active ∩ region).card ≤ N ∧ (a₁.active ∩ region).card ≤ N) ∧
        (∀ a : WireEnd inside a₀.active, ¬a.hasSpan (a₀.field exterior) 0 1 span) ∧
        (∀ a : WireEnd inside a₁.active, ¬a.hasSpan (a₁.field exterior) 0 1 span) ∧
        ∃ changed : Finset Vertex,
          (∀ x ∈ changed, dist boxCenter.toPoint x.toPoint ≤ radius) ∧
          (∀ x ∉ changed, a₀.field exterior x = a₁.field exterior x) ∧
          (∀ x ∉ changed, x ∈ a₀.active ↔ x ∈ a₁.active)) :
    let inside := square squareCenter r
    let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
    let coarseCenter := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
    let sample := SquareSample.fromExposure sites inside exterior window distance g S s α
    let μ := resamplingCoordinateLaw (sites := sites) tile q hq mass exterior hcap
    let localLaw := Measure.pi fun j : {j // localSeed j} => μ j.val
    let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} => μ j.val
    let law := finiteExposureLaw sites exterior tile q hq mass (fun x => hcap (fill sites exterior x))
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 (12 * (N : ℝ) * T)
    (∫⁻ o, event.indicator (fun p => ENNReal.ofReal (physicalRegionalStar geo exterior scoreRegion (sample p))) o ∂law) ≤
      (ENNReal.ofReal (4 + 20 * K) * ξ) *
        (∫⁻ o, ENNReal.ofReal (physicalRegionalTrialBudget geo exterior region coarseCenter (m + 2) (sample o)) ∂law) +
      ENNReal.ofReal (128 * (window.card : ℝ)) * (localLaw.prod (localLaw.prod exteriorLaw)) B := by
  classical
  dsimp only
  let inside := square squareCenter r
  let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
  let coarseCenter := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
  let sample := SquareSample.fromExposure sites inside exterior window distance g S s α
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq mass exterior hcap
  let localLaw := Measure.pi fun j : {j // localSeed j} => μ j.val
  let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} => μ j.val
  let coupled := localLaw.prod (localLaw.prod exteriorLaw)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
  let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
  let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
  let K := max 1 (12 * (N : ℝ) * T)
  let H := fun o => ENNReal.ofReal (physicalRegionalStar geo exterior scoreRegion (sample o))
  let A := fun o => ENNReal.ofReal (physicalRegionalTrialBudget geo exterior region coarseCenter (m + 2) (sample o))
  let error := B.indicator (fun p => H (decode (p.1, p.2.2)))
  have hsample : Measurable sample :=
    SquareSample.measurable_fromExposure sites inside exterior window distance g S s α hstart hmono hg hα
  have hH : Measurable H := (measurable_of_finite
    (fun a : SquareSample inside => ENNReal.ofReal (physicalRegionalStar geo exterior scoreRegion a))).comp hsample
  have hA : Measurable A := (measurable_of_finite
    (fun a : SquareSample inside => ENNReal.ofReal
      (physicalRegionalTrialBudget geo exterior region coarseCenter (m + 2) a))).comp hsample
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ 4 + 20 * K := by positivity
  have hT : 0 ≤ T := by
    have hlog : 0 ≤ Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold T
    positivity
  have hdata : (∀ p, decode p ∈ event ↔ p.1 ∈ bad) ∧
      ∀ p, p.1 ∈ bad → H (decode (p.1, p.2.2)) ≤ ENNReal.ofReal (4 + 20 * K) * A (decode p.2) + error p := by
    refine ⟨hlocal, fun p _ => ?_⟩
    by_cases hp : p ∈ B
    · rw [show error p = H (decode (p.1, p.2.2)) from Set.indicator_of_mem hp _]
      exact le_add_of_nonneg_left bot_le
    · rw [show error p = 0 from Set.indicator_of_notMem hp _, add_zero, ← ENNReal.ofReal_mul hC]
      obtain ⟨⟨hn₀, hn₁⟩, hw₀, hw₁, changed, hchanged, hf, ha⟩ := hgood p hp
      have hv := physicalRegionalStar_good_comparison geo exterior hweak m radius span
        (sample (decode p.2)) (sample (decode (p.1, p.2.2))) hf ha hchanged hw₀ hw₁ hreach hscore
      dsimp only at hv
      let R := physicalRegionalTrialBudget geo exterior region coarseCenter (m + 2) (sample (decode p.2))
      have hR : 0 ≤ R := by
        have hord : 0 ≤ reducedRegionalOrdinaryEnergy geo exterior region (sample (decode p.2)) := by
          rw [reducedRegionalOrdinaryEnergy_eq_keys]
          exact Finset.sum_nonneg fun _ _ => energy_nonneg _ _
        unfold R physicalRegionalTrialBudget
        apply add_nonneg hord (Finset.sum_nonneg fun axis _ => ?_)
        let u := commonPhysicalLabel geo (minimizer (inside := inside)
          (active := (sample (decode p.2)).active) geo axis ((sample (decode p.2)).field exterior))
        change 0 ≤ physicalResamplingBudget geo axis inside coarseCenter (m + 2) u
        have hgrid : 0 ≤ regionalResamplingGridEnergy geo axis inside coarseCenter (m + 2) u :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _)
        have hconn : 0 ≤ regionalResamplingConnections geo (square coarseCenter (m + 2)) u :=
          Finset.sum_nonneg fun _ _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)
        unfold physicalResamplingBudget
        positivity
      have hN₀ : ((sample (decode p.2)).active ∩ region).card ≤ N := hn₀
      have hN₁ : ((sample (decode (p.1, p.2.2))).active ∩ region).card ≤ N := hn₁
      have hN : 8 * (((sample (decode p.2)).active ∩ region).card : ℝ) +
          4 * (((sample (decode (p.1, p.2.2))).active ∩ region).card : ℝ) ≤ 12 * (N : ℝ) := by
        have h₀ : (((sample (decode p.2)).active ∩ region).card : ℝ) ≤ N := by exact_mod_cast hN₀
        have h₁ : (((sample (decode (p.1, p.2.2))).active ∩ region).card : ℝ) ≤ N := by exact_mod_cast hN₁
        linarith only [h₀, h₁]
      apply ENNReal.ofReal_le_ofReal
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ hR)
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (20 : ℝ)))
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hN hT)
  have h := finiteExposureResampling_local_comparison sites tile q hq mass exterior hcap localSeed bad hbad
    event hevent H A hH hA error (ENNReal.ofReal (4 + 20 * K)) ξ hprob hdata
  apply h.trans (add_le_add le_rfl _)
  exact physicalRegionalStar_exception_le coupled B hB squareCenter r geo hside hmesh sites scoreRegion exterior
    window distance g S s α (fun p => decode (p.1, p.2.2))

/-- The actual finite comparison coefficient is of order `M^16` under the
chosen count and logarithmic patch budgets. -/
theorem physicalRegionalComparison_power {M G C : ℝ} (hM : 1 ≤ M) (hG : 0 ≤ G)
    (geo : Geometry) (m N : ℕ) (hweak : geo.weak = (M ^ 2)⁻¹)
    (hcount : (N : ℝ) ≤ C * M ^ 14)
    (hgrid : 6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24 ≤ G * M) :
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 (12 * (N : ℝ) * T)
    4 + 20 * K ≤ (4 + 20 * max 1 (12 * C * (3 * (4 + G)))) * M ^ 16 := by
  dsimp only
  rw [hweak, inv_inv]
  let logPart : ℝ := 6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24
  have hcount' : 12 * (N : ℝ) ≤ (12 * C) * M ^ 14 := by linarith only [hcount]
  have hT := changedWire_resampling_power (M := M) (A := 1) (count := 12 * (N : ℝ))
    (pointError := 1) (C := 12 * C) (P := 1) (G := G) (grid := logPart)
    hM zero_le_one (by positivity) zero_le_one hG hcount' le_rfl hgrid
  simp only [max_eq_right zero_le_one, mul_one, one_add_one_eq_two] at hT
  change 4 + 20 * max 1 (12 * (N : ℝ) * (3 * (2 * (M ^ 2 + 1) + logPart))) ≤ _
  have hM16 : 1 ≤ M ^ 16 := one_le_pow₀ hM
  have hk : max 1 (12 * (N : ℝ) * (3 * (2 * (M ^ 2 + 1) + logPart))) ≤
      max 1 (12 * C * (3 * (4 + G))) * M ^ 16 := by
    apply max_le
    · exact (by simpa only [one_mul] using hM16 : 1 ≤ 1 * M ^ 16).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hM16))
    · apply hT.trans
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hM16)
      convert le_max_right (1 : ℝ) (12 * C * (3 * (4 + G))) using 1
      ring
  nlinarith only [hk, hM16]

/-- The union of a measurable failure test on either member of the local
resampling coupling costs at most twice its mass under the actual finite
exposure law. The two members share their exterior seeds. -/
theorem finiteExposureResampling_two_sample_failure_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (mass : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q mass ω x) ≤ 1)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed]
    (F : Set (ExposureOutcome ι sites)) (hF : MeasurableSet F) :
    let μ := resamplingCoordinateLaw (sites := sites) tile q hq mass exterior hcap
    let localLaw := Measure.pi fun j : {j // localSeed j} => μ j.val
    let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} => μ j.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
    let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
    let law := finiteExposureLaw sites exterior tile q hq mass (fun x => hcap (fill sites exterior x))
    (localLaw.prod (localLaw.prod exteriorLaw))
      {p | decode (p.1, p.2.2) ∈ F ∨ decode p.2 ∈ F} ≤ 2 * law F := by
  dsimp only
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq mass exterior hcap
  let localLaw := Measure.pi fun j : {j // localSeed j} => μ j.val
  let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} => μ j.val
  let coupled := localLaw.prod (localLaw.prod exteriorLaw)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
  let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
  let law := finiteExposureLaw sites exterior tile q hq mass (fun x => hcap (fill sites exterior x))
  let L := (j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val
  let R := (j : {j // ¬localSeed j}) → ResamplingCoordinate.value tile j.val
  let oldBlock (p : L × (L × R)) : L × R := (p.1, p.2.2)
  have hblock : Measurable oldBlock := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hdecode : Measurable decode := (measurable_readResamplingSample exterior).comp
    ((resamplingSampleEquiv tile).measurable.comp split.symm.measurable)
  have hmap : (localLaw.prod exteriorLaw).map decode = law :=
    exposureLaw_from_resamplingBlocks sites tile q hq mass exterior hcap localSeed
  have hold : coupled.map oldBlock = localLaw.prod exteriorLaw := by
    change Measure.map (Prod.map id Prod.snd) (localLaw.prod (localLaw.prod exteriorLaw)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hnew : coupled.map (Prod.snd : L × (L × R) → L × R) = localLaw.prod exteriorLaw := by
    change (localLaw.prod (localLaw.prod exteriorLaw)).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hm₀ : coupled ((decode ∘ oldBlock) ⁻¹' F) = law F := by
    rw [← Measure.map_apply (hdecode.comp hblock) hF, ← Measure.map_map hdecode hblock, hold, hmap]
  have hm₁ : coupled ((decode ∘ (Prod.snd : L × (L × R) → L × R)) ⁻¹' F) = law F := by
    rw [← Measure.map_apply (hdecode.comp measurable_snd) hF, ← Measure.map_map hdecode measurable_snd,
      hnew, hmap]
  change coupled (((decode ∘ oldBlock) ⁻¹' F) ∪ ((decode ∘ (Prod.snd : L × (L × R) → L × R)) ⁻¹' F)) ≤ _
  exact (measure_union_le _ _).trans_eq (by rw [hm₀, hm₁, two_mul])

end Lorentz.Transport
