import LorentzMirror.Homogenization.SignedErgodicity.SourceObservedErgodicity
import LorentzMirror.Homogenization.SignedErgodicity.LatticeMeasureAverage

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Retention Moments.CutVolume ClippedProbeScale

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- Exact quadratic and integrable mean ergodic statements for
spatial cube averages. The corners are arbitrary deterministic
functions of side length, including the centered-cube choice. -/
structure LatticeBlockMeanConclusions {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : Site d → α → α) : Prop where
  square (corner : ℕ → Site d) (f : α → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun k => eLpNorm (fun x => latticeMeasureAverage T
      (cellSites (corner (k+1)) (k+1)) f x-∫ y, f y ∂μ) 2 μ) atTop (𝓝 0)
  integrable (corner : ℕ → Site d) (f : α → ℝ) (hf : Integrable f μ) :
    Tendsto (fun k => ∫ z, |latticeMeasureAverage T (cellSites (corner (k+1)) (k+1)) f z -
      ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0)

theorem unsignedZero_blockMeans (hd : 0 < d) (p : ℝ) :
    LatticeBlockMeanConclusions (unsignedZeroLaw b d p)
      (translateZeroGeometry (B := B)) := by
  have hT (q : Site d) : MeasurePreserving (translateZeroGeometry (B := B) q)
      (unsignedZeroLaw b d p) (unsignedZeroLaw b d p) :=
    translateZeroGeometry_preserves p q
  have hadd (q r : Site d) (z : RootedZeroCutSample b d) :
      translateZeroGeometry (B := B) r (translateZeroGeometry (B := B) q z) =
        translateZeroGeometry (B := B) (q+r) z :=
    translateZeroGeometry_add r q z
  let μ := unsignedZeroLaw b d p
  exact ⟨tendsto_latticeMeasureAverage_L2 μ _ hT hadd
      (fun E => unsignedZero_invariant_aeconst (B := B) hd p (E := E)),
    tendsto_latticeMeasureAverage_L1 μ _ hT hadd
      (fun E => unsignedZero_invariant_aeconst (B := B) hd p (E := E))⟩

theorem observedZero_blockMeans (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (herg : ∀ A : Set (RootedZeroSignedSample b d), MeasurableSet A →
      (∀ q, shiftZeroObserved (B := B) q ⁻¹' A =ᵐ[zeroObservedLaw b d p rank] A) →
        ((∀ᵐ z ∂zeroObservedLaw b d p rank, z ∈ A) ∨
         (∀ᵐ z ∂zeroObservedLaw b d p rank, z ∉ A))) :
    LatticeBlockMeanConclusions (zeroObservedLaw b d p rank) (shiftZeroObserved (B := B)) := by
  let μ := zeroObservedLaw b d p rank
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  have hobs : MeasurePreserving (observeZeroSigns (b := b) rank) (rootedZeroSignedLaw b d p) μ :=
    observeZeroSigns_preserves p rank hr
  let : IsProbabilityMeasure μ := by
    rw [← hobs.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hobs.measurable.aemeasurable).mpr inferInstance
  have hT (q : Site d) : MeasurePreserving (shiftZeroObserved (B := B) q) μ μ :=
    shiftZeroObserved_preserves p q rank hr
  exact ⟨tendsto_latticeMeasureAverage_L2 μ _ hT (fun q r => shiftZeroObserved_add r q) herg,
    tendsto_latticeMeasureAverage_L1 μ _ hT (fun q r => shiftZeroObserved_add r q) herg⟩

/-- The source hierarchy supplies both unsigned and signed block mean
ergodic conclusions on one choice of the physical parameters. -/
theorem exists_odd_sourceObservedBlockMeans (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        LatticeBlockMeanConclusions (unsignedZeroLaw b (n+3) p)
          (translateZeroGeometry (B := box p)) ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank)
            (shiftZeroObserved (B := box p)) := by
  obtain ⟨b,ho,hb,s,hs,hp⟩ := exists_odd_sourceObservedErgodic n
  refine ⟨b,ho,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb
  exact ⟨unsignedZero_blockMeans (by omega) p,
    fun rank hr => observedZero_blockMeans p rank hr ((@hp hB hb) rank hr)⟩

/-- Centered cubes ([-R,R]^d) are included in the square-integrable
block result. -/
theorem LatticeBlockMeanConclusions.centered_square {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : Site d → α → α} (h : LatticeBlockMeanConclusions μ T)
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun R : ℕ => eLpNorm (fun x => latticeMeasureAverage T
      (cellSites (fun _ => -(R : ℤ)) (2*R+1)) f x-∫ y, f y ∂μ) 2 μ) atTop (𝓝 0) := by
  have hR : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop_mono (fun R => by change R ≤ 2*R; omega) tendsto_id
  apply ((h.square (fun R _ => -((R/2 : ℕ) : ℤ)) f hf).comp hR).congr
  intro R
  simp only [Function.comp_apply,show (2*R+1)/2 = R by omega]

/-- Centered cubes ([-R,R]^d) are included in the integrable block
result used for stationary potential increments and fluxes. -/
theorem LatticeBlockMeanConclusions.centered_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : Site d → α → α} (h : LatticeBlockMeanConclusions μ T)
    (f : α → ℝ) (hf : Integrable f μ) :
    Tendsto (fun R : ℕ => ∫ z, |latticeMeasureAverage T (cellSites (fun _ => -(R : ℤ)) (2*R+1))
      f z-∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  have hR : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop_mono (fun R => by change R ≤ 2*R; omega) tendsto_id
  apply ((h.integrable (fun R _ => -((R/2 : ℕ) : ℤ)) f hf).comp hR).congr
  intro R
  simp only [Function.comp_apply,show (2*R+1)/2 = R by omega]

end LorentzMirror.Homogenization
