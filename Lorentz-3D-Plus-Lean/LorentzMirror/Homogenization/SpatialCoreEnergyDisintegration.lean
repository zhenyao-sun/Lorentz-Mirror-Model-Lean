import LorentzMirror.Homogenization.SpatialSlotEnergyTransport
import LorentzMirror.Homogenization.SpatialFiniteSlotMeasurable
import LorentzMirror.Homogenization.UniformCellAverage
import LorentzMirror.Homogenization.SpatialTerminalDensity

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)

noncomputable def rootedFiniteCesaroCoreEnergy (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d)
    (z : RootedSignedSample b d) : ℝ :=
  Complex.normSq (chartGroundedCesaroCoreGradient
    (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) (midpointFourierPayoff k ε) N a)

theorem measurable_rootedFiniteCesaroCoreEnergy (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d) :
    Measurable (rootedFiniteCesaroCoreEnergy (B := B) (b := b) L M K slope rank hr n N k ε a) :=
  Complex.continuous_normSq.measurable.comp
    (measurable_rootedSpatialCesaroCoreGradient (B := B) L M K slope rank hr n N (midpointFourierPayoff k ε) a)

noncomputable def centeredCesaroCoreEnergy (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d × (State d → Bool)) : ℝ :=
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1.1 y).2
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K slope (fun y => (z.1.1 y).1) ω z.1.2 n
  Complex.normSq (finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox core x)
    (sharedPhysicalPathSigns U (translate x ω) rank hr z.2) (midpointFourierPayoff k ε) N (.inl a))

theorem centeredCesaroCoreEnergy_eq_rooted (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d)
    (digits : Fin d × ℕ → Fin b) (z : MarkedCutSample d × (State d → Bool)) :
    let c := digitAmbientRoot (fun j j' => digits (j,j')) n
    centeredCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a c z =
      rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a
        ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2) := by
  intro c
  let x := ambientCellCorner B c
  let U := rebaseVolume (CutVolume.mk (cube d (B*b^n)) z.1.2) x
  let ω := fun y => (z.1.1 y).2
  let mark := fun y => (z.1.1 y).1
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K slope mark ω z.1.2 n
  let K' := finiteMarkedGridCore (B := B) L M K slope (fun y => mark (x+y))
    (translate x ω) (fun j j' => digits (j,j')) (z.1.2 ∘ shiftBond x) n
  have hK : K' = rebaseBox core x :=
    finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope mark ω z.1.2 (fun j j' => digits (j,j')) n
  let s := sharedPhysicalPathSigns U (translate x ω) rank hr z.2
  change Complex.normSq (finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox core x) s
    (midpointFourierPayoff k ε) N (.inl a)) =
    Complex.normSq (chartGroundedCesaroCoreGradient
      (physicalPortWalkChart U (translate x ω) K' (U.orientationFromSigns (translate x ω) K' s))
      (midpointFourierPayoff k ε) N a)
  rw [hK,finiteGroundedCesaroSlotGradient_core]

theorem measurable_centeredCesaroCoreEnergy (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d)
    (c : AmbientCell d (b^n)) :
    Measurable (centeredCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a c) := by
  obtain ⟨digits,hd⟩ := digitAmbientRoot_surjective n c
  have ht := (translateMarkedCutSample_preserves 0 0 (ambientCellCorner B c)).measurable
  have hs : Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2)) :=
    (measurable_const.prodMk (ht.comp measurable_fst)).prodMk measurable_snd
  convert (measurable_rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a).comp hs using 1
  funext z
  have h := centeredCesaroCoreEnergy_eq_rooted (B := B) L M K slope rank hr n N k ε a digits z
  dsimp only at h
  change digitAmbientRoot (fun j j' => digits (j,j')) n = c at hd
  rwa [hd] at h

theorem centeredCesaroCoreEnergy_integrable_signs (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d) :
    Integrable (fun bits => centeredCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a c
      (z,bits)) (commonSignLaw d) := by
  let x := ambientCellCorner B c
  let U := rebaseVolume (CutVolume.mk (cube d (B*b^n)) z.2) x
  let ω := fun y => (z.1 y).2
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K slope (fun y => (z.1 y).1) ω z.2 n
  let S := sharedPhysicalPathSigns U (translate x ω) rank hr
  let F (s : U.PathSigns (translate x ω)) :=
    Complex.normSq (finiteGroundedCesaroSlotGradient U (translate x ω) (rebaseBox core x) s
      (midpointFourierPayoff k ε) N (.inl a))
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns U _ rank hr)
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsFiniteMeasure ((commonSignLaw d).map S) := (commonSignLaw d).isFiniteMeasure_map S
  have hf : Integrable F ((commonSignLaw d).map S) :=
    (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  exact (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable hs.aemeasurable).mp hf

/-- Exact rooted Fourier-slot energy on the actual full law, disintegrated
over the uniform ambient digit, matching/cut field, and common signs. -/
theorem rootedFiniteCesaroCoreEnergy_lintegral_eq_cellAverage
    (n N : ℕ) (k : Space d) (ε : ℝ) (a : State d) (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a z)
      ∂rootedSignedLaw b d p rate) =
    ∫⁻ z : MarkedCutSample d, ENNReal.ofReal
      ((∑ c : AmbientCell d (b^n), ∫ bits,
        centeredCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a c (z,bits) ∂commonSignLaw d) /
        Fintype.card (AmbientCell d (b^n))) ∂markedCutSampleLaw d p rate := by
  let F := centeredCesaroCoreEnergy (B := B) (b := b) L M K slope rank hr n N k ε a
  have hF : Measurable (Function.uncurry F) :=
    measurable_from_prod_countable_right (fun c =>
      measurable_centeredCesaroCoreEnergy (B := B) (b := b) L M K slope rank hr n N k ε a c)
  let hm := uncenterSignedSample_preserves (d := d) (B := B) (b := b) n p rate
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let J (v : AmbientCell d (b^n) × MarkedCutSample d × (State d → Bool)) := ENNReal.ofReal (F v.1 v.2)
  have hJ : Measurable J := hF.ennreal_ofReal
  rw [← lintegral_uniformCell_signAverage (markedCutSampleLaw d p rate) (commonSignLaw d)
    F hF (centeredCesaroCoreEnergy_integrable_signs (B := B) L M K slope rank hr n N k ε a)
    (fun c z => Complex.normSq_nonneg _), ← hm.map_eq]
  change _ = ∫⁻ v, J v ∂_
  rw [lintegral_map hJ hm.measurable]
  apply lintegral_congr
  rintro ⟨⟨digits,field⟩,bits⟩
  let c := digitAmbientRoot (fun j j' => digits (j,j')) n
  let x := ambientCellCorner B c
  have h := centeredCesaroCoreEnergy_eq_rooted (B := B) L M K slope rank hr n N k ε a digits
    (translateMarkedCutSample (-x) field,bits)
  dsimp only at h
  change F c (translateMarkedCutSample (-x) field,bits) =
    rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a
      ((digits,translateMarkedCutSample x (translateMarkedCutSample (-x) field)),bits) at h
  rw [translateMarkedCutSample_cancel] at h
  exact congrArg ENNReal.ofReal h.symm

/-- The actual finite rooted square is bounded by terminal intensity
and the finite walk averaging error. -/
theorem rootedFiniteCesaroCoreEnergy_lintegral_le
    (n N : ℕ) (hN : N ≠ 0) (k : Space d) (ε : ℝ) (a : State d) (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteCesaroCoreEnergy (B := B) L M K slope rank hr n N k ε a z)
      ∂rootedSignedLaw b d p rate) ≤
    ENNReal.ofReal ((B : ℝ)^d *
      (2 * ((LorentzMirror.Affine.exteriorPortCount (cube d (B*b^n)) : ℝ) / (cube d (B*b^n)).card +
          ((2*d : ℕ) : ℝ) * (rate : ℝ)) + 8 * (d : ℝ) / N)) := by
  let sites := cube d (B*b^n)
  let g (cut : PhysicalBond d → Bool) :=
    (B : ℝ)^d * (2 * latticeTerminalDensity sites cut + 8 * (d : ℝ) / N)
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  letI : IsProbabilityMeasure (latticeCutLaw d rate) := by unfold latticeCutLaw; infer_instance
  have hgi : Integrable g (latticeCutLaw d rate) :=
    (((integrable_latticeTerminalDensity sites rate).const_mul 2).add (integrable_const _)).const_mul _
  have hgn (cut : PhysicalBond d → Bool) : 0 ≤ g cut := by
    unfold g latticeTerminalDensity
    positivity
  have hproj : MeasurePreserving Prod.snd (markedCutSampleLaw d p rate) (latticeCutLaw d rate) :=
    measurePreserving_snd
  rw [rootedFiniteCesaroCoreEnergy_lintegral_eq_cellAverage (B := B) L M K slope rank hr]
  calc
    _ ≤ ∫⁻ z : MarkedCutSample d, ENNReal.ofReal (g z.2) ∂markedCutSampleLaw d p rate := by
      apply lintegral_mono
      intro z
      let V := CutVolume.mk sites z.2
      let ω := fun y => (z.1 y).2
      let core := uncenteredMarkedGridCore (B := B) (b := b) L M K slope
        (fun y => (z.1 y).1) ω z.2 n
      apply ENNReal.ofReal_le_ofReal
      simpa only [g,latticeTerminalDensity,mul_div_assoc,centeredCesaroCoreEnergy] using ambientCesaroFourierEnergy_integral_signs_le V (NeZero.pos B)
        (pow_pos (NeZero.pos b) n) rfl ω core rank hr k ε N hN (.inl a)
    _ = ENNReal.ofReal (∫ cut, g cut ∂latticeCutLaw d rate) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hgn)]
      have hgMap : AEMeasurable (ENNReal.ofReal ∘ g) ((markedCutSampleLaw d p rate).map Prod.snd) := by
        rw [hproj.map_eq]
        exact hgi.aemeasurable.ennreal_ofReal
      change (∫⁻ z, (ENNReal.ofReal ∘ g) (Prod.snd z) ∂_) = _
      rw [← lintegral_map' hgMap hproj.measurable.aemeasurable,hproj.map_eq]
      rfl
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [g,integral_const_mul]
      rw [integral_add ((integrable_latticeTerminalDensity sites rate).const_mul 2)
        (integrable_const _),integral_const_mul,integral_const]
      simp only [probReal_univ,one_smul]
      gcongr
      exact latticeTerminalDensity_cube_integral_le d (B*b^n) rate

end LorentzMirror.Homogenization
