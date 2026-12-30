import LorentzMirror.Homogenization.RootedHeatShift
import LorentzMirror.Homogenization.RootedCurrentDivergenceLimit
import LorentzMirror.Homogenization.RootedResolventMeasurable
import LorentzMirror.Homogenization.UniformCellAverage

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- For a frozen marked-and-cut volume and a fixed change of root, the
original common-sign conditional averages of the corresponding
outward incidence errors coincide. -/
theorem rebaseIncidenceError_integral_signs
    (V : CutVolume d) (x : Site d) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    (∫ bits, finiteIncidenceCurrentError (rebaseVolume V x) (translate x ω) (rebaseBox K x)
      (sharedPhysicalPathSigns (rebaseVolume V x) (translate x ω) rank hr bits) a i N coeff M
      ∂commonSignLaw d) =
    ∫ bits, finiteIncidenceCurrentError V ω K
      (sharedPhysicalPathSigns V ω rank hr bits) (shiftState x a) i N coeff M
      ∂commonSignLaw d := by
  let U := rebaseVolume V x
  let η := translate x ω
  let E := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω)
  let g (s : V.PathSigns ω) := finiteIncidenceCurrentError V ω K s (shiftState x a) i N coeff M
  let f₁ := E ∘ sharedPhysicalPathSigns U η rank hr
  let f₂ := sharedPhysicalPathSigns V ω rank hr
  have hm (W : CutVolume d) (ζ : Environment d) :
      Measurable (sharedPhysicalPathSigns W ζ rank hr) :=
    measurable_to_countable' (measurableSet_sharedPhysicalPathSigns W ζ rank hr)
  have hf₁ : Measurable f₁ := (measurable_of_countable E).comp (hm U η)
  have hf₂ : Measurable f₂ := hm V ω
  have hg : Measurable g := measurable_of_countable _
  have hmap : (commonSignLaw d).map f₁ = (commonSignLaw d).map f₂ :=
    commonSignLaw_pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) rank rank hr hr
  calc
    _ = ∫ bits, g (f₁ bits) ∂commonSignLaw d := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun bits =>
        rebaseFiniteIncidenceCurrentError V x ω K _ a i N coeff M)
    _ = ∫ s, g s ∂(commonSignLaw d).map f₁ := (integral_map hf₁.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ s, g s ∂(commonSignLaw d).map f₂ := by rw [hmap]
    _ = _ := integral_map hf₂.aemeasurable hg.aestronglyMeasurable

/-- After conditioning on the original marked-and-cut field, the
fixed-offset average of the recentered errors is bounded by the
normalized physical arrow error with factor twice the base volume. -/
theorem ambientRebasedIncidenceError_integral_signs_le
    (V : CutVolume d) {m : ℕ} (hm : 0 < m) (hv : V.sites = cube d (B*m))
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ((∑ c : AmbientCell d m,
      let x := ambientCellCorner B c
      let U := rebaseVolume V x
      ∫ bits, finiteIncidenceCurrentError U (translate x ω) (rebaseBox K x)
        (sharedPhysicalPathSigns U (translate x ω) rank hr bits) a i N coeff M
        ∂commonSignLaw d) / Fintype.card (AmbientCell d m)) ≤
    (2*(B : ℝ)^d) * ((∫ bits,
      let s := sharedPhysicalPathSigns V ω rank hr bits
      let O := V.orientationFromSigns ω K s
      ∑ e, physicalArrowCurrentError V ω K O i N coeff M e ∂commonSignLaw d) / V.sites.card) := by
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let μ := commonSignLaw d
  let F (c : AmbientCell d m) (s : V.PathSigns ω) :=
    finiteIncidenceCurrentError V ω K s (shiftState (ambientCellCorner B c) a) i N coeff M
  let G (s : V.PathSigns ω) :=
    ∑ e, physicalArrowCurrentError V ω K (V.orientationFromSigns ω K s) i N coeff M e
  let S := sharedPhysicalPathSigns V ω rank hr
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  letI : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hf (c : AmbientCell d m) : Integrable (fun bits => F c (S bits)) μ := by
    have h : Integrable (F c) (μ.map S) :=
      (SimpleFunc.ofFinite (F c)).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable (F c)).aestronglyMeasurable hs.aemeasurable).mp h
  have hg : Integrable (fun bits => G (S bits)) μ := by
    have h : Integrable G (μ.map S) := (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable hs.aemeasurable).mp h
  simp_rw [rebaseIncidenceError_integral_signs]
  change ((∑ c, ∫ bits, F c (S bits) ∂μ) / _) ≤
    (2*(B : ℝ)^d) * ((∫ bits, G (S bits) ∂μ) / _)
  rw [← integral_finset_sum _ (fun c _ => hf c),← integral_div]
  conv_rhs => rw [← integral_div,← integral_const_mul]
  refine integral_mono ((integrable_finset_sum _ (fun c _ => hf c)).div_const _) ((hg.div_const _).const_mul _) ?_
  intro bits
  exact ambientFixedPortCurrentError_le V ω K (S bits) (NeZero.pos B) hm hv a i N coeff hM

/-- The measurable square used in the rooted approximation estimate. -/
noncomputable def rootedIncidenceCurrentError
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    (z : RootedSignedSample b d) : ℝ :=
  (rootedFiniteResolventAt (B := B) lineCap trailCap incompleteCap expansion rank hr n a i z -
    clipIncidenceCurrent M (rootedFinitePolynomialAt (B := B) lineCap trailCap
      incompleteCap expansion rank hr n a i N coeff z))^2

theorem measurable_rootedIncidenceCurrentError
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    Measurable (rootedIncidenceCurrentError (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank hr n a i N coeff M) := by
  unfold rootedIncidenceCurrentError
  exact ((measurable_rootedFiniteResolventAt (B := B) lineCap trailCap incompleteCap expansion
    rank hr n a i).sub ((lipschitz_clipIncidenceCurrent M).continuous.measurable.comp
    (measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff))).pow_const _

noncomputable def centeredIncidenceError
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d × (State d → Bool)) : ℝ :=
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1.1 y).2
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    (fun y => (z.1.1 y).1) ω z.1.2 n
  finiteIncidenceCurrentError U (translate x ω) (rebaseBox K x)
    (sharedPhysicalPathSigns U (translate x ω) rank hr z.2) a i N coeff M

theorem centeredIncidenceError_integrable_signs
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d) :
    Integrable (fun bits => centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff M c (z,bits)) (commonSignLaw d) := by
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1 y).2
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    (fun y => (z.1 y).1) ω z.2 n
  let S := sharedPhysicalPathSigns U (translate x ω) rank hr
  let F (s : U.PathSigns (translate x ω)) :=
    finiteIncidenceCurrentError U (translate x ω) (rebaseBox K x) s a i N coeff M
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns U _ rank hr)
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsFiniteMeasure ((commonSignLaw d).map S) := (commonSignLaw d).isFiniteMeasure_map S
  have hf : Integrable F ((commonSignLaw d).map S) :=
    (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  exact (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable hs.aemeasurable).mp hf

theorem centeredIncidenceError_eq_rooted
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (digits : Fin d × ℕ → Fin b) (z : MarkedCutSample d × (State d → Bool)) :
    let c := digitAmbientRoot (fun j k => digits (j,k)) n
    centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff M c z =
      rootedIncidenceCurrentError (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff M
        ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2) := by
  intro c
  let x := ambientCellCorner B c
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let U := rebaseVolume V x
  let ω := fun y => (z.1.1 y).2
  let mark := fun y => (z.1.1 y).1
  let K := uncenteredMarkedGridCore (B := B) (b := b) lineCap trailCap incompleteCap expansion
    mark ω z.1.2 n
  let S := sharedPhysicalPathSigns U (translate x ω) rank hr z.2
  let K' := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (fun y => mark (x+y)) (translate x ω) (fun j k => digits (j,k)) (z.1.2 ∘ shiftBond x) n
  have hK : K' = rebaseBox K x :=
    finiteMarkedGridCore_eq_rebase_uncentered (B := B) lineCap trailCap incompleteCap
      expansion mark ω z.1.2 (fun j k => digits (j,k)) n
  unfold rootedIncidenceCurrentError rootedFiniteResolventAt rootedFinitePolynomialAt
  change finiteIncidenceCurrentError U (translate x ω) (rebaseBox K x) S a i N coeff M =
    ((if a.2 ∈ finiteCurrentPorts U (translate x ω) S K' a.1 then
      finiteNamedIncidenceCurrent U (translate x ω) K'
        (finitePhysicalCoordinatePotential U (translate x ω) K' S i) a else 0) -
     clipIncidenceCurrent M (if a.2 ∈ finiteCurrentPorts U (translate x ω) S K' a.1 then
      (finiteNamedPolynomialCurrent U (translate x ω) S K' i N coeff (.inl a)).getD 0 else 0))^2
  rw [← hK]
  unfold finiteIncidenceCurrentError
  split_ifs
  · rfl
  · have h := clipIncidenceCurrent_neg hM 0
    have hz : clipIncidenceCurrent M 0 = 0 := by
      simp only [neg_zero] at h
      linarith
    simp [hz]

theorem measurable_centeredIncidenceError
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (c : AmbientCell d (b^n)) :
    Measurable (centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion rank hr
      n a i N coeff M c) := by
  obtain ⟨digits,hd⟩ := digitAmbientRoot_surjective n c
  have ht : Measurable (translateMarkedCutSample (ambientCellCorner B c)) :=
    (translateMarkedCutSample_preserves 0 0 (ambientCellCorner B c)).measurable
  have hs : Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2)) :=
    (measurable_const.prodMk (ht.comp measurable_fst)).prodMk measurable_snd
  have h := (measurable_rootedIncidenceCurrentError (B := B) lineCap trailCap incompleteCap
    expansion rank hr n a i N coeff M).comp hs
  convert h using 1
  funext z
  have he := centeredIncidenceError_eq_rooted (B := B) lineCap trailCap incompleteCap expansion
    rank hr n a i N coeff hM digits z
  dsimp only at he
  change digitAmbientRoot (fun j k => digits (j,k)) n = c at hd
  rw [hd] at he
  exact he

/-- Exact rooted-to-centered transport of the nonnegative expectation.
There is no preliminary integrability requirement. -/
theorem rootedIncidenceCurrentError_lintegral_eq_centered
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedIncidenceCurrentError (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank hr n a i N coeff M z)
      ∂rootedSignedLaw b d p rate) =
    ∫⁻ z, ENNReal.ofReal (centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff M z.1 z.2)
      ∂((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod (commonSignLaw d))) := by
  let F (z : AmbientCell d (b^n) × MarkedCutSample d × (State d → Bool)) :=
    ENNReal.ofReal (centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff M z.1 z.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro c
    exact (measurable_centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i N coeff hM c).ennreal_ofReal
  let e (z : RootedSignedSample b d) :=
    let c := digitAmbientRoot (sampleDigits z.1) n
    (c,translateMarkedCutSample (-ambientCellCorner B c) z.1.2,z.2)
  have he := uncenterSignedSample_preserves (d := d) (B := B) (b := b) n p rate
  change _ = ∫⁻ z, F z ∂_
  rw [← he.map_eq,lintegral_map hF he.measurable]
  apply lintegral_congr
  rintro ⟨⟨digits,field⟩,bits⟩
  let c := digitAmbientRoot (fun j k => digits (j,k)) n
  let x := ambientCellCorner B c
  have h := centeredIncidenceError_eq_rooted (B := B) lineCap trailCap incompleteCap
    expansion rank hr n a i N coeff hM digits (translateMarkedCutSample (-x) field,bits)
  dsimp only at h
  change centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion rank hr
    n a i N coeff M c (translateMarkedCutSample (-x) field,bits) =
      rootedIncidenceCurrentError (B := B) lineCap trailCap incompleteCap expansion rank hr
        n a i N coeff M ((digits,translateMarkedCutSample x (translateMarkedCutSample (-x) field)),bits) at h
  rw [translateMarkedCutSample_cancel] at h
  exact congrArg ENNReal.ofReal h.symm

/-- A conditional Lebesgue expectation over the original frozen field.
The inner value is the actual finite cell average of sign expectations. -/
theorem rootedIncidenceCurrentError_lintegral_eq_cellAverage
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedIncidenceCurrentError (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank hr n a i N coeff M z)
      ∂rootedSignedLaw b d p rate) =
    ∫⁻ z : MarkedCutSample d, ENNReal.ofReal (
      (∑ c : AmbientCell d (b^n), ∫ bits, centeredIncidenceError (B := B) lineCap trailCap
        incompleteCap expansion rank hr n a i N coeff M c (z,bits) ∂commonSignLaw d) /
        Fintype.card (AmbientCell d (b^n))) ∂markedCutSampleLaw d p rate := by
  rw [rootedIncidenceCurrentError_lintegral_eq_centered lineCap trailCap incompleteCap expansion rank hr n a i N coeff hM p rate]
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let f := centeredIncidenceError (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr n a i N coeff M
  have hf (c : AmbientCell d (b^n)) : Measurable (f c) :=
    measurable_centeredIncidenceError (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff hM c
  exact lintegral_uniformCell_signAverage (markedCutSampleLaw d p rate) (commonSignLaw d) f
    (measurable_from_prod_countable_right hf)
    (fun c z => centeredIncidenceError_integrable_signs lineCap trailCap incompleteCap expansion rank hr n a i N coeff M c z)
    (fun c z => finiteIncidenceCurrentError_nonneg _ _ _ _ _ _ _ _ _)

end LorentzMirror.Homogenization
