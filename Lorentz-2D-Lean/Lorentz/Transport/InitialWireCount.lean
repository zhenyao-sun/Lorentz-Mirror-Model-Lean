module

public import Lorentz.NetworkEnergyOccupancy
public import Lorentz.ExposureEntranceIteration
public import Lorentz.ScaleParameterEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network.ExposedWire Network.PhysicalEnergy MeasureTheory
open scoped ENNReal

private theorem fullWire_hasSpan_of_not_diameterAtMost {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) {t : ℝ} (h : ¬ diameterAtMost t (a.trace ω)) :
    a.hasSpan ω 0 1 t := by
  unfold diameterAtMost at h
  push Not at h
  obtain ⟨d,hd,e,he,u,hu,v,hv,hsep⟩ := h
  have pointMem (a' : Dart) (ha' : a' ∈ a.trace ω) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
      a'.point p ∈ TraceSegment.trimmedPoints (a.trace ω) 0 1 := by
    obtain ⟨i,hi,heq⟩ := List.getElem_of_mem ha'
    exact ⟨⟨i,hi⟩,p,by simpa [TraceSegment.lower,TraceSegment.upper] using hp,
      by rw [List.get_eq_getElem,heq]⟩
  exact ⟨d.point u,pointMem d hd u hu,e.point v,pointMem e he v hv,hsep.le⟩

/-- The deterministic endpoint cover controls the actual number of long
ordinary wires, with one orientation for each wire, by the total number
of last entrances. There is no extra density or volume prefactor. -/
theorem longWireCount_le_sum_coreEntrance (origin : Vertex) (R : ℕ)
    (active : Finset Vertex) (ω : Config) (planeActive : Set Vertex)
    {r : ℕ} (hr : 4 ≤ r) {threshold : ℝ} (ht : 20 * (r : ℝ) ≤ threshold)
    (hcut : ∀ x ∈ spliceInterior (square origin R) active, x ∉ planeActive) :
    longWireCount (square origin R) active ω threshold ≤
      ∑ c ∈ wireCoverCenters origin R r,
        (coreEntranceStarts (square c r) ω (square c (r/2)) planeActive).card := by
  classical
  let wires := (Finset.univ : Finset (Wires (square origin R) active ω)).filter fun e ↦
    ¬ diameterAtMost threshold ((endEquiv ω (e,false)).trace ω)
  let A (e : wires) := endEquiv ω (e.val,false)
  let centers := wireCoverCenters origin R r
  let S (c : centers) := coreEntranceStarts (square c.val r) ω (square c.val (r/2)) planeActive
  have hentry (e : wires) : ∃ (c : centers) (stub : CutStub (square c.val r)) (i : ℕ),
      stub ∈ S c ∧ i < (A e).stopIndex ω ∧ stub.dart = (successor ω)^[i] (A e).dart := by
    obtain ⟨c,hc,hnear⟩ := mem_wireCoverCenters_cover
      ((A e).lastDart_head_mem_enlarged_square ω) (r := r)
    have hl := fullWire_hasSpan_of_not_diameterAtMost (A e) ω (Finset.mem_filter.mp e.property).2
    obtain ⟨u,hu,v,hv,hs⟩ := hl
    have hspan : (A e).hasSpan ω 0 1 (20 * (r : ℝ)) := ⟨u,hu,v,hv,ht.trans hs⟩
    obtain ⟨stub,i,hi,hd,hreach⟩ := (A e).longWire_has_coreEntrance ω c hr planeActive
      hcut le_rfl le_rfl hspan hnear
    exact ⟨⟨c,hc⟩,stub,i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hreach⟩,hi,hd⟩
  choose c stub i hs hi hd using hentry
  let enc (e : wires) : Σ k : centers, S k := ⟨c e,⟨stub e,hs e⟩⟩
  have hinj : Function.Injective enc := by
    intro e f hef
    have hport : (stub e).dart = (stub f).dart :=
      congrArg (fun k : Σ c : centers, S c ↦ k.2.val.dart) hef
    rw [hd e,hd f] at hport
    have hA := (A e).eq_of_eq_internal_dart (A f) ω (hi e) (hi f) hport
    have he := (endEquiv ω).injective hA
    exact Subtype.ext (congrArg Prod.fst he)
  change wires.card ≤ _
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_sigma, Fintype.card_coe] at hcard
  simp only [S,Fintype.card_coe] at hcard
  change wires.card ≤ ∑ x ∈ centers.attach,
    (coreEntranceStarts (square x.val r) ω (square x.val (r/2)) planeActive).card at hcard
  rw [Finset.sum_attach centers (fun x : Vertex ↦
    (coreEntranceStarts (square x r) ω (square x (r/2)) planeActive).card)] at hcard
  exact hcard

/-- The mean-count form of the physical wire bound, before taking the
probability of any wire or imposing the large regional depth scale. -/
theorem lintegral_sampleLongWireCount_le {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ]
    (D : ClockTest ι) (exterior : Config) (origin : Vertex) (R N step : ℕ) (hsmall : 4 ≤ N * step)
    (threshold : ℝ) (hthreshold : 20 * ((N * step : ℕ) : ℝ) ≤ threshold)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (cutActive : ExposureOutcome ι sites → Finset Vertex)
    (hcut : ∀ z, ∀ x ∈ spliceInterior (square origin R) (cutActive z),
      x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅)
    (bound : ℝ) (hmean : ∀ v ∈ wireCoverCenters origin R (N * step),
      sampleEntranceMean μ D exterior v (N * step) ((N / 2) * step) ≤ bound) :
    (∫⁻ z, (longWireCount (square origin R) (cutActive z)
      (fill sites exterior z.1) threshold : ℝ≥0∞) ∂μ) ≤
      ((wireCoverCenters origin R (N * step)).card : ℝ≥0∞) * ENNReal.ofReal bound := by
  classical
  let r := N * step
  let depth := (N / 2) * step
  let active (z : ExposureOutcome ι sites) : Set Vertex :=
    entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅
  let count (v : Vertex) (z : ExposureOutcome ι sites) : ℝ≥0∞ :=
    depthEntranceCount v r depth (fill sites exterior z.1) (active z)
  have hdepth : depth ≤ r - r/2 := by
    have hmul : depth * 2 ≤ r := by
      simpa only [r, depth, mul_assoc, mul_comm 2 step] using
        Nat.mul_le_mul_right step (Nat.div_mul_le_self N 2)
    have hhalf := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
    omega
  have hco (v : Vertex) (z : ExposureOutcome ι sites) :
      (coreEntranceStarts (square v r) (fill sites exterior z.1) (square v (r / 2)) (active z)).card ≤
        depthEntranceCount v r depth (fill sites exterior z.1) (active z) := by
    apply Finset.card_le_card
    intro start ha
    obtain ⟨i, hi, hp⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, square_mono v (by omega) hi, hp⟩
  have hmeas (v : Vertex) : Measurable (count v) := by
    unfold count depthEntranceCount coreEntranceStarts
    rw [show (fun z : ExposureOutcome ι sites ↦
      ((Finset.univ.filter fun start : CutStub (square v r) ↦
        reachesCore start (fill sites exterior z.1) (square v (r-depth)) (active z)).card : ℝ≥0∞)) =
        (fun z ↦ ∑ start : CutStub (square v r), if
          reachesCore start (fill sites exterior z.1) (square v (r-depth)) (active z)
          then (1 : ℝ≥0∞) else 0) from by
        funext z
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]]
    exact Finset.measurable_sum _ (fun start _ ↦ Measurable.ite
      (measurableSet_sample_reachesCore D exterior start (square v (r-depth)) hTime hmono hg hα)
      measurable_const measurable_const)
  calc
    _ ≤ ∫⁻ z, ∑ v ∈ wireCoverCenters origin R r, count v z ∂μ := by
      apply lintegral_mono
      intro z
      have h := (longWireCount_le_sum_coreEntrance origin R (cutActive z)
        (fill sites exterior z.1) (active z) hsmall hthreshold (hcut z)).trans
          (Finset.sum_le_sum (fun v _ ↦ hco v z))
      simpa only [count, Nat.cast_sum] using (Nat.cast_le.mpr h : (_ : ℝ≥0∞) ≤ _)
    _ = ∑ v ∈ wireCoverCenters origin R r, ∫⁻ z, count v z ∂μ := by
      exact lintegral_finsetSum _ (fun v _ ↦ hmeas v)
    _ ≤ ∑ _ ∈ wireCoverCenters origin R r, ENNReal.ofReal bound := by
      apply Finset.sum_le_sum
      intro v hv
      change (∫⁻ z, (depthEntranceCount v r depth (fill sites exterior z.1) (active z) : ℝ≥0∞) ∂μ) ≤ _
      rw [lintegral_sampleDepthEntranceCount μ D exterior v r depth hTime hmono hg hα]
      exact ENNReal.ofReal_le_ofReal (hmean v hv)
    _ = _ := by simp [nsmul_eq_mul, r]


/-- The initial time is matched exactly to the last moderate packing
scale. This does not use the regional scale choice at later times. -/
theorem initialWire_matching_intensity (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ) :
    Real.exp (-ScaleParameterBudget.startTime q hq n j) *
        (ScaleParameterBudget.initialRadius q hq n j / ScaleParameterBudget.mesh q hq n j)^2 =
      κ q hq (ScaleParameterBudget.selectedIndex q hq n j) := by
  rw [ScaleParameterBudget.exp_neg_startTime_spatial]
  have hr : 0 < ScaleParameterBudget.initialRadius q hq n j := by
    unfold ScaleParameterBudget.initialRadius
    positivity
  have hd : 0 < ScaleParameterBudget.mesh q hq n j := by
    unfold ScaleParameterBudget.mesh
    positivity
  field_simp

/-- At the initial working scale, the dyadic expected-wire test is
exactly the threshold used by the initial energy estimate. -/
theorem initialWire_dyadic_threshold (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j l : ℕ) :
    20 * (((4 * 2^l) * 2^(ScaleParameterBudget.selectedIndex q hq n j) : ℕ) : ℝ) =
      diameterScale (ScaleParameterBudget.shortDiameter q hq n j) l := by
  unfold diameterScale ScaleParameterBudget.shortDiameter ScaleParameterBudget.initialRadius
  push_cast
  ring


end Lorentz.Transport
