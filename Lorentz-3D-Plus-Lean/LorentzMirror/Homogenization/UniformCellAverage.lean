import LorentzMirror.Homogenization.RootedCutoffLaw
import LorentzMirror.Homogenization.RootedScoreProjection

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- An independent common-sign tape has exactly the original uniform
ambient-cell and translated marked-and-cut distribution. -/
theorem uncenterSignedSample_preserves (n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving
      (fun z : RootedSignedSample b d =>
        let c := digitAmbientRoot (sampleDigits z.1) n
        (c,translateMarkedCutSample (-ambientCellCorner B c) z.1.2,z.2))
      (rootedSignedLaw b d p rate)
      ((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod (commonSignLaw d))) := by
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact uncenterMarkedSample_preserves (B := B) (commonSignLaw d) n p rate

theorem lintegral_uniformCell_signAverage
    {C X S : Type*} [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] [MeasurableSpace S] (E : Measure X) (T : Measure S)
    [IsFiniteMeasure E] [IsFiniteMeasure T]
    (f : C → X × S → ℝ)
    (hF : Measurable (Function.uncurry f))
    (hi : ∀ c z, Integrable (fun bits => f c (z,bits)) T)
    (hn : ∀ c z, 0 ≤ f c z) :
    let ν := uniformOn (Set.univ : Set C)
    (∫⁻ z, ENNReal.ofReal (f z.1 z.2) ∂ν.prod (E.prod T)) =
    ∫⁻ z, ENNReal.ofReal ((∑ c, ∫ bits, f c (z,bits) ∂T) / Fintype.card C) ∂E := by
  intro ν
  let H (y : (C × X) × S) := ENNReal.ofReal (f y.1.1 (y.1.2,y.2))
  let A := measurePreserving_prodAssoc ν E T
  have hH : Measurable H := hF.ennreal_ofReal.comp A.measurable
  let J (z : C × X × S) := ENNReal.ofReal (f z.1 z.2)
  have hJ : Measurable J := hF.ennreal_ofReal
  change (∫⁻ z, J z ∂ν.prod (E.prod T)) = _
  rw [← A.map_eq,lintegral_map hJ A.measurable]
  change (∫⁻ y, H y ∂(ν.prod E).prod T) = _
  rw [lintegral_prod H hH.aemeasurable,
    lintegral_prod_symm _ (hH.lintegral_prod_right').aemeasurable]
  apply lintegral_congr
  intro z
  have hν : ν = (↑(Fintype.card (C)) : ℝ≥0∞)⁻¹ • Measure.count := by
    apply Measure.ext
    intro s hs
    rw [show ν s = Measure.count s / Fintype.card (C) from uniformOn_univ,
      Measure.smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  rw [hν,lintegral_smul_measure,lintegral_count,tsum_fintype]
  simp only [H,smul_eq_mul]
  have hconvert (c : C) : (∫⁻ bits, ENNReal.ofReal (f c (z,bits)) ∂T) =
      ENNReal.ofReal (∫ bits, f c (z,bits) ∂T) :=
    (ofReal_integral_eq_lintegral_ofReal (hi c z) (Filter.Eventually.of_forall (fun bits => hn c (z,bits)))).symm
  simp_rw [hconvert]
  let g (c : C) := ∫ bits, f c (z,bits) ∂T
  have hg (c : C) : 0 ≤ g c := integral_nonneg (fun bits => hn c (z,bits))
  have hsum (S : Finset (C)) :
      ∑ c ∈ S, ENNReal.ofReal (g c) = ENNReal.ofReal (∑ c ∈ S, g c) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih =>
      rw [Finset.sum_insert hc,Finset.sum_insert hc,ih,ENNReal.ofReal_add (hg c)]
      exact Finset.sum_nonneg (fun c _ => hg c)
  change (_ : ℝ≥0∞) * (∑ c, ENNReal.ofReal (g c)) =
    ENNReal.ofReal ((∑ c, g c) / Fintype.card (C))
  rw [hsum,mul_comm,ENNReal.ofReal_div_of_pos]
  · simp [div_eq_mul_inv]
  · exact_mod_cast Fintype.card_pos (α := C)

end LorentzMirror.Homogenization
