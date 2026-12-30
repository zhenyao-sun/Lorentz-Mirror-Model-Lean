module

public import Lorentz.UniqueRay.StoppedArrival
public import Lorentz.UniqueRay.FreshTest

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped ENNReal

def bridgeRecordTest (sites : Finset Vertex) (f : ParticleState → ℝ)
    (n r : ℕ) (key : ArrivalKey) : Set Config :=
  let e := key.2.1
  Bridge.straight.successTest sites f e.head e.direction (key.1 + 2) n r ∪
    Bridge.lateral.successTest sites f e.head e.direction (key.1 + 2) n r

theorem measurableSet_bridgeRecordTest (sites : Finset Vertex) {f : ParticleState → ℝ}
    (hm : Measurable f) (n r : ℕ) (key : ArrivalKey) :
    MeasurableSet (bridgeRecordTest sites f n r key) := by
  have h (b : Bridge) : MeasurableSet (b.successTest sites f key.2.1.head
      key.2.1.direction (key.1 + 2) n r) :=
    (measurableSet_patternCylinder _ _).inter (measurableSet_freshNonpositiveTest sites hm _ _ _ _ _)
  exact (h .straight).union (h .lateral)

def stoppedBridgeTest (root : Dart) (radius : ℕ) (extra sites : Finset Vertex)
    (f : ParticleState → ℝ) (n r : ℕ) : Set Config :=
  stoppedTest root (square 0 radius) extra (bridgeRecordTest sites f n r)

/-- Apply the conditional bridge bounds on each realized stopped record,
then sum them over all records refining the initial observations. -/
theorem iidLaw_stoppedBridge_bounds (q : ℝ) (hq : 0 < q ∧ q < 1)
    {root : Dart} {radius : ℕ} (hroot : root.tail ∈ square 0 radius)
    {extra : Finset Vertex} (hextra : extra ⊆ square 0 radius)
    (sites : Finset Vertex) {f : ParticleState → ℝ} (hm : Measurable f)
    (hf : ObservesOnly sites f) {A : Set Config} (hA : MeasurableSet A)
    (hloc : ∀ ω ω', (∀ y ∈ extra, ω y = ω' y) → (ω ∈ A ↔ ω' ∈ A)) (n r : ℕ) :
    let μ := iidLaw q hq
    let H := arrivalHit root (square 0 radius)
    let B := stoppedBridgeTest root radius extra sites f n r
    let conf := μ (halfPlaneConfined 0 .east n r)
    let lo := min (ENNReal.ofReal (1 - q)) (ENNReal.ofReal (q / 2) ^ 2) * conf
    let hi := (ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * conf
    μ (A ∩ H) * lo ≤ μ (A ∩ B) ∧ μ (A ∩ B) ≤ μ (A ∩ H) * hi := by
  intro μ H B conf lo hi
  have hrecord (key : ArrivalKey) :
      let fiber := A ∩ arrivalFiber root (square 0 radius) extra key
      μ fiber * lo ≤ μ (fiber ∩ bridgeRecordTest sites f n r key) ∧
        μ (fiber ∩ bridgeRecordTest sites f n r key) ≤ μ fiber * hi := by
    intro fiber
    by_cases hne : fiber.Nonempty
    · obtain ⟨ω, hω, hhit, hkey⟩ := hne
      have heq : arrivalFiber root (square 0 radius) extra key =
          patternCylinder (arrivalReadSites ω root key.1 ∪ extra) ω := by
        calc
          _ = arrivalFiber root (square 0 radius) extra (arrivalKey ω root extra key.1) :=
            congrArg (arrivalFiber root (square 0 radius) extra) hkey.symm
          _ = _ := arrivalFiber_eq_cylinder hhit
      have hsub : arrivalFiber root (square 0 radius) extra key ⊆ A := by
        intro ω' hin
        rw [heq] at hin
        exact (hloc ω ω' (fun x hx ↦ (hin x (Finset.mem_union_right _ hx)).symm)).mp hω
      have hsame : fiber = patternCylinder (arrivalReadSites ω root key.1 ∪ extra) ω := by
        change A ∩ arrivalFiber root (square 0 radius) extra key = _
        rw [Set.inter_eq_right.mpr hsub, heq]
      have hcut := hhit.bridge_fresh_of_square hroot extra hextra
      have hd : key.2.1 = (successor ω)^[key.1] root := by
        have hd := congrArg (fun k : ArrivalKey ↦ k.2.1) hkey
        exact hd.symm
      rw [hsame]
      have hh := iidLaw_record_successTest_bounds q hq sites hm hf key.2.1.head key.2.1.direction
        (key.1 + 2) n r (arrivalReadSites ω root key.1 ∪ extra) ω
        (by rw [hd]; exact hcut.1) (by rw [hd]; exact hcut.2)
      simpa only [μ, lo, hi, conf, bridgeRecordTest, iidLaw_halfPlaneConfined_east_origin q hq] using hh
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  exact measure_stoppedTest_bounds μ root (square 0 radius) extra hA
    (measurableSet_bridgeRecordTest sites hm n r)
    (fun key ↦ (hrecord key).1) (fun key ↦ (hrecord key).2)

theorem nonperiodic_subset_arrivalHit (root : Dart) (inside : Finset Vertex) :
    {ω | ¬ Periodic ω root} ⊆ arrivalHit root inside := by
  intro ω hω
  obtain ⟨n, hn⟩ := nonperiodic_exists_exit ω root inside hω
  classical
  have hex : ∃ i, ((successor ω)^[i] root).head ∉ inside := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ ?_⟩
  exact not_not.mp (Nat.find_min hex hj)

def particleStoppedBridge (radius : ℕ) (extra sites : Finset Vertex)
    (f : ParticleState → ℝ) (n r : ℕ) : Set ParticleState :=
  {s | s.1 ∈ stoppedBridgeTest (⟨0, s.2⟩ : Dart) radius extra sites f n r}

theorem measurableSet_particleStoppedBridge (radius : ℕ) (extra sites : Finset Vertex)
    {f : ParticleState → ℝ} (hm : Measurable f) (n r : ℕ) :
    MeasurableSet (particleStoppedBridge radius extra sites f n r) := by
  have he : particleStoppedBridge radius extra sites f n r =
      ⋃ d : Direction, Prod.snd ⁻¹' {d} ∩
        Prod.fst ⁻¹' stoppedBridgeTest (⟨0, d⟩ : Dart) radius extra sites f n r := by
    ext s
    simp [particleStoppedBridge]
  rw [he]
  exact MeasurableSet.iUnion fun d ↦ ((measurableSet_singleton _).preimage measurable_snd).inter
    ((measurableSet_stoppedTest _ _ _ (measurableSet_bridgeRecordTest sites hm n r)).preimage
      measurable_fst)

theorem particleLaw_sections (q : ℝ) (hq : 0 < q ∧ q < 1) {E : Set ParticleState}
    (hE : MeasurableSet E) :
    particleLaw q hq E =
      (4 : ℝ≥0∞)⁻¹ * ∑ d : Direction, iidLaw q hq ((fun ω : Config ↦ (ω, d)) ⁻¹' E) := by
  rw [particleLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  apply congrArg ((4 : ℝ≥0∞)⁻¹ * ·)
  exact Finset.sum_congr rfl (fun d _ ↦
    Measure.map_apply (measurable_id.prodMk measurable_const) hE)

theorem particleLaw_stoppedBridge_bounds (q : ℝ) (hq : 0 < q ∧ q < 1) {radius : ℕ}
    {extra : Finset Vertex} (hextra : extra ⊆ square 0 radius)
    (sites : Finset Vertex) {f : ParticleState → ℝ} (hm : Measurable f) (hf : ObservesOnly sites f)
    {A : Set ParticleState} (hA : MeasurableSet A)
    (hloc : ∀ s t : ParticleState, s.2 = t.2 → (∀ y ∈ extra, s.1 y = t.1 y) →
      (s ∈ A ↔ t ∈ A)) (n r : ℕ) :
    let μ := particleLaw q hq
    let E := particleStoppedBridge radius extra sites f n r
    let conf := iidLaw q hq (halfPlaneConfined 0 .east n r)
    let lo := min (ENNReal.ofReal (1 - q)) (ENNReal.ofReal (q / 2) ^ 2) * conf
    let hi := (ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) ^ 2) * conf
    μ (A ∩ rootSurvival) * lo ≤ μ (A ∩ E) ∧ μ (A ∩ E) ≤ μ A * hi := by
  intro μ E conf lo hi
  let lift (d : Direction) (ω : Config) := (ω, d)
  let root (d : Direction) : Dart := ⟨0, d⟩
  have hsec (d : Direction) :
      iidLaw q hq (lift d ⁻¹' (A ∩ rootSurvival)) * lo ≤ iidLaw q hq (lift d ⁻¹' (A ∩ E)) ∧
        iidLaw q hq (lift d ⁻¹' (A ∩ E)) ≤ iidLaw q hq (lift d ⁻¹' A) * hi := by
    have hh := iidLaw_stoppedBridge_bounds q hq
      (show (root d).tail ∈ square 0 radius by simp [root, square]) hextra sites hm hf
      (hA.preimage (measurable_id.prodMk measurable_const : Measurable (lift d)))
      (fun ω ω' h ↦ hloc (ω, d) (ω', d) rfl h) n r
    have hsurv : lift d ⁻¹' rootSurvival ⊆ arrivalHit (root d) (square 0 radius) :=
      nonperiodic_subset_arrivalHit (root d) _
    exact ⟨(mul_le_mul_of_nonneg_right (measure_mono (Set.inter_subset_inter_right _ hsurv))
        zero_le).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (measure_mono Set.inter_subset_left) zero_le)⟩
  have hE : MeasurableSet E := measurableSet_particleStoppedBridge _ _ _ hm _ _
  change particleLaw q hq (A ∩ rootSurvival) * lo ≤ particleLaw q hq (A ∩ E) ∧
    particleLaw q hq (A ∩ E) ≤ particleLaw q hq A * hi
  rw [particleLaw_sections q hq (hA.inter measurableSet_rootSurvival),
    particleLaw_sections q hq (hA.inter hE), particleLaw_sections q hq hA, mul_assoc, mul_assoc,
    Finset.sum_mul, Finset.sum_mul]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ (hsec d).1) zero_le,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ (hsec d).2) zero_le⟩

theorem stoppedBridgeTest_extra_irrel (root : Dart) (radius : ℕ)
    (extra extra' sites : Finset Vertex) (f : ParticleState → ℝ) (n r : ℕ) :
    stoppedBridgeTest root radius extra sites f n r =
      stoppedBridgeTest root radius extra' sites f n r := by
  ext ω
  suffices forward : ∀ a b : Finset Vertex,
      ω ∈ stoppedBridgeTest root radius a sites f n r →
      ω ∈ stoppedBridgeTest root radius b sites f n r from
    ⟨forward extra extra', forward extra' extra⟩
  intro a b h
  obtain ⟨key, ⟨hhit, hkey⟩, htest⟩ := Set.mem_iUnion.mp h
  refine Set.mem_iUnion.mpr ⟨arrivalKey ω root b key.1, ⟨hhit, rfl⟩, ?_⟩
  rw [← hkey] at htest
  exact htest

theorem particleStoppedBridge_extra_irrel (radius : ℕ) (extra extra' sites : Finset Vertex)
    (f : ParticleState → ℝ) (n r : ℕ) :
    particleStoppedBridge radius extra sites f n r = particleStoppedBridge radius extra' sites f n r := by
  ext s
  change s.1 ∈ stoppedBridgeTest (⟨0, s.2⟩ : Dart) radius extra sites f n r ↔
    s.1 ∈ stoppedBridgeTest (⟨0, s.2⟩ : Dart) radius extra' sites f n r
  rw [stoppedBridgeTest_extra_irrel (⟨0, s.2⟩ : Dart) radius extra extra' sites f n r]

end Lorentz.UniqueRay
