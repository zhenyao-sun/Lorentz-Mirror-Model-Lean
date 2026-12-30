import LorentzMirror.Homogenization.PhysicalFluxObservedCylinder

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Convert the observed L² cutoff estimate to the squared-moment
error used by the spatial weak pairing. -/
theorem sqrt_integral_norm_sq_eq_toReal_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℂ) (hF : Measurable F) (hFi : MemLp F 2 μ) :
    Real.sqrt (∫ z, ‖F z‖^2 ∂μ) = (eLpNorm F 2 μ).toReal := by
  have hh := lintegral_sq_ofReal_eq_eLpNorm_sq μ (fun z => ‖F z‖) hF.norm
  rw [eLpNorm_norm _ hF.aestronglyMeasurable] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hFi)
    (Eventually.of_forall fun z => sq_nonneg ‖F z‖)] at hh
  have he := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg ‖F z‖),ENNReal.toReal_pow] at he
  rw [he,Real.sqrt_sq ENNReal.toReal_nonneg]

/-- Rounding a bounded physical observation costs at most its mesh
size in L² on either original probability law. Since the fibers are
countable observed tests, the two errors can use the same extraction. -/
theorem exists_roundedDepartureCylinder (C : RealDepartureCylinder b d) (η : ℝ) (hη : 0 < η) :
    ∃ (L : Finset ℤ) (g : RootedZeroSignedSample b d → ℤ),
      Measurable g ∧ (∀ z, g z ∈ L) ∧ (∀ v : ℤ, {z | g z = v} ∈ observedSignCylinders (b := b) (d := d)) ∧
      ∀ (L M K h p : ℝ) (rate : I) (rank : State d → ℕ),
        let F (z : RootedSignedSample b d) := η *
          (g (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) : ℝ)
        let F₀ (z : RootedZeroSignedSample b d) := η * (g (zeroDepartureView (B := B) L M K h z) : ℝ)
        Measurable F ∧ Measurable F₀ ∧
        eLpNorm (C.positiveObserved (B := B) L M K h-F) 2 (positiveObservedLaw b d p rate rank) ≤
          ENNReal.ofReal η ∧
        eLpNorm (C.zeroObserved (B := B) L M K h-F₀) 2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal η := by
  obtain ⟨L,g,hg,hL,herr,hc⟩ := exists_finite_cylinder_levels C.labels C.eval C.measurable_eval
    C.bound C.bounded η hη
  let G (z : RootedZeroSignedSample b d) := g (z.1,C.labels.restrict z.2)
  have hG : Measurable G := hg.comp (measurable_fst.prodMk (C.labels.measurable_restrict.comp measurable_snd))
  refine ⟨L,G,hG,(fun z => hL _),(fun v => hc v),?_⟩
  intro L M K h p rate rank F F₀
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let ν₀ := zeroObservedLaw b d p rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨by
    have he := observePositiveSigns_preserves (b := b) p rate rank
    change (positiveObservedLaw b d p rate rank) Set.univ = 1
    rw [← he.map_eq,Measure.map_apply he.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let _ : IsProbabilityMeasure ν₀ := by unfold ν₀ zeroObservedLaw rootedZeroSignedLaw; infer_instance
  have hFm : Measurable F := measurable_const.mul
    ((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp
      (hG.comp (measurable_forgetRootedCuts.prodMk
        (measurable_pi_iff.mpr fun a => measurable_positiveObservedOutgoing (B := B) L M K h a))))
  have hF₀m : Measurable F₀ := measurable_const.mul
    ((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp
      (hG.comp (measurable_zeroDepartureView (B := B) L M K h)))
  refine ⟨hFm,hF₀m,?_,?_⟩
  · have h := eLpNorm_le_of_ae_bound (μ := ν) (p := 2)
      ((C.measurable_positiveObserved (B := B) L M K h).sub hFm).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        change ‖C.positiveObserved (B := B) L M K h z-F z‖ ≤ η
        rw [Real.norm_eq_abs]
        exact herr _)
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using h
  · have h := eLpNorm_le_of_ae_bound (μ := ν₀) (p := 2)
      ((C.measurable_zeroObserved (B := B) L M K h).sub hF₀m).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        change ‖C.zeroObserved (B := B) L M K h z-F₀ z‖ ≤ η
        rw [Real.norm_eq_abs]
        exact herr _)
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using h

/-- One countable family of physical coefficient cylinders yields a
single admissible set of tests before the common weak field is
extracted. Quantization keeps the positive and zero L² errors
uniform on the original measures. -/
theorem exists_roundedDepartureFamily
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (F : ℕ → RootedSignedSample b d → ℝ) (F₀ : RootedZeroSignedSample b d → ℝ)
    (C : ℕ → RealDepartureCylinder b d) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j)
    (hF : ∀ j, ∀ᶠ n in atTop, eLpNorm (F n - (C j).positiveObserved (B := B) L M K h)
      2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (ρ j))
    (hF₀ : ∀ j, eLpNorm (F₀ - (C j).zeroObserved (B := B) L M K h)
      2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (ρ j)) :
    ∃ (g : ℕ → RootedZeroSignedSample b d → ℤ) (S : ℕ → Finset ℤ)
      (E : Set (Set (RootedZeroSignedSample b d))),
      E.Countable ∧ E ⊆ observedSignCylinders (b := b) (d := d) ∧
      (∀ j z, g j z ∈ S j) ∧ (∀ j v, {z | g j z = v} ∈ E) ∧
      (∀ j, ∀ᶠ n in atTop, eLpNorm (fun z => F n z - ρ j *
        (g j (forgetRootedCuts z,fun t => positiveObservedOutgoing (B := B) L M K h t z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2*ρ j)) ∧
      (∀ j, eLpNorm (fun z => F₀ z - ρ j *
        (g j (zeroDepartureView (B := B) L M K h z) : ℝ)) 2 (zeroObservedLaw b d p rank) ≤
        ENNReal.ofReal (2*ρ j)) := by
  choose S g hg hs hc he using fun j => exists_roundedDepartureCylinder (B := B) (C j) (ρ j) (hρ j)
  let E := Set.range (fun a : ℕ × ℤ => {z | g a.1 z = a.2})
  refine ⟨g,S,E,Set.countable_range _,?_,hs,(fun j v => ⟨(j,v),rfl⟩),?_,?_⟩
  · rintro _ ⟨⟨j,v⟩,rfl⟩
    exact hc j v
  · intro j
    filter_upwards [hF j] with n hn
    let G (z : RootedSignedSample b d) := ρ j *
      (g j (forgetRootedCuts z,fun t => positiveObservedOutgoing (B := B) L M K h t z) : ℝ)
    let H := (C j).positiveObserved (B := B) L M K h
    change eLpNorm (F n-G) 2 (positiveObservedLaw b d p (rates n) rank) ≤ _
    rw [show F n-G = (F n-H)+(H-G) by abel,two_mul,ENNReal.ofReal_add (hρ j).le (hρ j).le]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add hn (he j L M K h p (rates n) rank).2.2.1)
  · intro j
    let G₀ (z : RootedZeroSignedSample b d) := ρ j * (g j (zeroDepartureView (B := B) L M K h z) : ℝ)
    let H₀ := (C j).zeroObserved (B := B) L M K h
    change eLpNorm (F₀-G₀) 2 (zeroObservedLaw b d p rank) ≤ _
    rw [show F₀-G₀ = (F₀-H₀)+(H₀-G₀) by abel,two_mul,ENNReal.ofReal_add (hρ j).le (hρ j).le]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add (hF₀ j) (he j L M K h p (rates 0) rank).2.2.2)


end LorentzMirror.Homogenization
