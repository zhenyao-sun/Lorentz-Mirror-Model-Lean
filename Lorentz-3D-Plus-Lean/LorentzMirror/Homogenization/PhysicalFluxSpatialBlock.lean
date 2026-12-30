import LorentzMirror.Homogenization.PhysicalFluxHeadWeights
import LorentzMirror.Homogenization.PhysicalFluxAnchorOffset
import LorentzMirror.Homogenization.PhysicalFluxBlockTest

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- Shift a bounded coefficient by a fixed whole-cell offset before
block averaging. This is an original-law error estimate, with the
same sample multiplier on both weighted physical sums. -/
theorem physicalFlux_actualAnchor_shift_error_le
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (v : Site (n+3)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (rank : State (n+3) → ℕ) (hi : Function.Injective rank)
      (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
      (k : Space (n+3)) (ref : Port (n+3)) (S : Finset (Site (n+3)))
      (Z : RootedSignedSample b (n+3) → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
      (F : Site (n+3) → RootedSignedSample b (n+3) → ℂ) (hF : ∀ q, Measurable (F q))
      (ψ : Site (n+3) → ℂ) (hψ : ∀ q ∉ S, ψ q = 0)
      (C P R : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ q z, ‖F q z‖ ≤ C) (hP : 0 ≤ P)
      (hψb : ∀ q, ‖ψ q‖ ≤ P) (hψs : ∀ q, ‖ψ (q-v)-ψ q‖ ≤ R*ε),
      let μ := rootedSignedLaw b (n+3) p rate
      let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
      let W := S ∪ S.map (Equiv.addRight v).toEmbedding
      ε^(n+3) * ‖∫ z, Z z * ((∑ q ∈ S, ψ q * U q z * F (q+v) z) -
        ∑ q ∈ S, ψ q * U q z * F q z) ∂μ‖ ≤
        (ε^(n+3) * W.card) * (C * (R+P*E)) * ε := by
  obtain ⟨E,hE,hshift⟩ := exists_positiveAnchorOffset_mean_le (B := B) hb L K M h p hcap hsize hpos
    r hr hw (-v)
  refine ⟨E.toReal,ENNReal.toReal_nonneg,?_⟩
  intro rank hi rate ε hε hrate k ref S Z hZ hZb F hF ψ hψ C Q R hC₀ hC hQ hψb hψs μ U W
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hm (q : Site (n+3)) : Measurable (U q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
  have hbU (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
      (fun a => (norm_midpointFourierPayoff k ε a).le) z
  let G (q : Site (n+3)) (z : RootedSignedSample b (n+3)) := ‖U (q-v) z-U q z‖
  have hiG (q : Site (n+3)) : Integrable (G q) μ := Integrable.of_bound
    ((hm (q-v)).sub (hm q)).norm.aestronglyMeasurable 2
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith only [hbU (q-v) z,hbU q z]))
  have hG (q : Site (n+3)) : (∫ z, G q z ∂μ) ≤ ε * E.toReal := by
    have hh := hshift rate ε hε hrate k rank hi ref q
    change (∫⁻ z, ENNReal.ofReal ‖U q z-U (q-v) z‖ ∂μ) ≤ ENNReal.ofReal ε * E at hh
    simp_rw [norm_sub_rev (U q _)] at hh
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.le] at he
    change (∫ z, G q z ∂μ) ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      (hiG q).aestronglyMeasurable]
    exact he
  let X (z : RootedSignedSample b (n+3)) := Z z * ((∑ q ∈ S, ψ q * U q z * F (q+v) z) -
    ∑ q ∈ S, ψ q * U q z * F q z)
  let Y (q : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
    C * (‖ψ (q-v)-ψ q‖ + ‖ψ q‖ * G q z)
  have hY (q : Site (n+3)) : Integrable (Y q) μ :=
    ((integrable_const _).add ((hiG q).const_mul _)).const_mul _
  have hYm (q : Site (n+3)) : (∫ z, Y q z ∂μ) ≤ C * (R+Q*E.toReal) * ε := by
    change (∫ z, C*(‖ψ (q-v)-ψ q‖ + ‖ψ q‖ * G q z) ∂μ) ≤ _
    rw [integral_const_mul,integral_add (integrable_const _) ((hiG q).const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul]
    calc
      _ ≤ C * (R*ε + Q*(ε*E.toReal)) := mul_le_mul_of_nonneg_left
        (add_le_add (hψs q) (mul_le_mul (hψb q) (hG q)
           (integral_nonneg fun _ => norm_nonneg _) hQ)) hC₀
      _ = _ := by ring
  have hx : Measurable X := hZ.mul ((Finset.measurable_sum S fun q _ =>
      (measurable_const.mul (hm q)).mul (hF (q+v))).sub
      (Finset.measurable_sum S fun q _ => (measurable_const.mul (hm q)).mul (hF q)))
  have hxy (z : RootedSignedSample b (n+3)) : ‖X z‖ ≤ ∑ q ∈ W, Y q z := by
    have hh := spatial_shift_pairing_bound S v ψ (fun q => U q z) (fun q => F q z) (Z z) C hψ
      (hZb z) (fun q => hbU q z) (fun q => hC q z)
    let W' := @Union.union (Finset (Site (n+3))) (@Finset.instUnion (Site (n+3)) (Classical.decEq _)) S (S.map (Equiv.addRight v).toEmbedding)
    have hw' : W' = W := by
      ext q
      simp only [W',W,Finset.mem_union]
    change ‖X z‖ ≤ ∑ q ∈ W', Y q z at hh
    rwa [hw'] at hh
  have hy := integrable_finsetSum W (fun q _ => hY q)
  have hxi := hy.mono' hx.aestronglyMeasurable (Eventually.of_forall hxy)
  change ε^(n+3) * ‖∫ z, X z ∂μ‖ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hε.le _))
  calc
    _ ≤ ε^(n+3) * (∫ z, ∑ q ∈ W, Y q z ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono hxi.norm hy hxy) (pow_nonneg hε.le _)
    _ ≤ ε^(n+3) * ∑ _q ∈ W, C * (R+Q*E.toReal) * ε := by
      rw [integral_finsetSum W (fun q _ => hY q)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hYm q) (pow_nonneg hε.le _)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- Test the actual positive-law block discrepancy against the
original anchored field. The block is chosen before the cut limit,
and the multiplier remains the same at every phase and cell. -/
theorem physicalFlux_actualAnchor_block_discrepancy_le {d : ℕ}
    (L M K h p : ℝ) (rank : State d → ℕ) (hi : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hp : 0 < (rate : ℝ)) (ε : ℝ) (hε : 0 ≤ ε)
    (k : Space d) (ref : Port d) (S T : Finset (Site d))
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (f : RootedSignedSample b d → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C)
    (ψ : Site d → ℂ) (Q : ℝ) (hQ : 0 ≤ Q) (hψb : ∀ q ∈ S, ‖ψ q‖ ≤ Q) :
    let μ := rootedSignedLaw b d p rate
    let ν := positiveObservedLaw b d p rate rank
    let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
    let F := latticeMeasureAverage (shiftPositiveObserved (B := B)) T f
    let obs q := shiftPositiveObserved (B := B) q ∘ observePositiveSigns rank
    ε^d * ‖∫ z, Z z * ∑ q ∈ S, ψ q * U q z * ((F (obs q z) : ℝ) : ℂ) ∂μ‖ ≤
      (ε^d * S.card) * Q * (∫ z, |F z| ∂ν) := by
  intro μ ν U F obs
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have ho (q : Site d) : MeasurePreserving (obs q) μ ν :=
    (shiftPositiveObserved_preserves (B := B) p rate hp hb q rank hi).comp
      (observePositiveSigns_preserves p rate rank)
  have hT (q : Site d) : MeasurePreserving (shiftPositiveObserved (B := B) q) ν ν :=
    shiftPositiveObserved_preserves p rate hp hb q rank hi
  have hfi : Integrable f ν := by
    let _ : IsProbabilityMeasure ν :=
      ⟨(observePositiveSigns_preserves (b := b) p rate rank).measure_preimage
        MeasurableSet.univ.nullMeasurableSet ▸ by simp⟩
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hFm : Measurable F := measurable_const.mul (Finset.measurable_sum T
    fun q _ => hf.comp (hT q).measurable)
  have hFi : Integrable F ν :=
    (integrable_finsetSum T fun q _ => (hT q).integrable_comp_of_integrable hfi).const_mul _
  let G (q : Site d) (z : RootedSignedSample b d) : ℂ := (F (obs q z) : ℂ)
  have hGm (q : Site d) : Measurable (G q) := Complex.continuous_ofReal.measurable.comp
    (hFm.comp (ho q).measurable)
  have hGi (q : Site d) : Integrable (fun z => ‖G q z‖) μ := by
    simpa only [G,Complex.norm_real,Real.norm_eq_abs,Function.comp_def] using
      (ho q).integrable_comp_of_integrable hFi.abs
  have hcost (q : Site d) : (∫ z, ‖G q z‖ ∂μ) = ∫ z, |F z| ∂ν := by
    simp only [G,Complex.norm_real,Real.norm_eq_abs]
    rw [← (ho q).map_eq]
    exact (integral_map (ho q).measurable.aemeasurable (continuous_abs.measurable.comp hFm).aestronglyMeasurable).symm
  have hU (q : Site d) (z : RootedSignedSample b d) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
      (fun t => (norm_midpointFourierPayoff k ε t).le) z
  have hm (q : Site d) : Measurable (U q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
  have hM : Measurable (fun z => Z z * ∑ q ∈ S, ψ q * U q z * G q z) :=
    hZ.mul (Finset.measurable_sum _ fun q _ => (measurable_const.mul (hm q)).mul (hGm q))
  exact physicalFlux_block_pairing_error μ S ψ Z U G ε d hε hZb hU
    (fun q _ => hGi q) hM.aestronglyMeasurable Q _ hψb
    (fun q _ => (hcost q).le) hQ (integral_nonneg fun _ => abs_nonneg _)


end LorentzMirror.Homogenization
