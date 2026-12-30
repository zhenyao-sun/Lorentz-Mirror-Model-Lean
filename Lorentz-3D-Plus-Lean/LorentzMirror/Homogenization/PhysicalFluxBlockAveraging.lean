import LorentzMirror.Homogenization.PhysicalFluxSpatialBlock
import LorentzMirror.Homogenization.SpatialDepartureShift

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Exact averaging identity on the physical cell chart, with the
same original multiplier and anchor values in every translated
sum. -/
theorem physicalFlux_anchorBlock_difference_eq
    (S T : Finset (Site d)) (hT : T.Nonempty)
    (ψ U : Site d → ℂ) (Z : ℂ) (f : RootedSignedSample b d → ℝ)
    (z : RootedSignedSample b d) :
    let F q : ℂ := f (shiftPositiveObserved (B := B) q z)
    let G q : ℂ := latticeMeasureAverage (shiftPositiveObserved (B := B)) T f
      (shiftPositiveObserved (B := B) q z)
    Z * ((∑ q ∈ S, ψ q * U q * G q) - ∑ q ∈ S, ψ q * U q * F q) =
      ((T.card : ℂ)⁻¹) * ∑ v ∈ T,
        Z * ((∑ q ∈ S, ψ q * U q * F (q+v)) - ∑ q ∈ S, ψ q * U q * F q) := by
  intro F G
  have hcard : (T.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have hG (q : Site d) : G q = ((T.card : ℂ)⁻¹) * ∑ v ∈ T, F (q+v) := by
    simp only [G,F,latticeMeasureAverage,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,Complex.ofReal_sum,shiftPositiveObserved_add]
  let A (v : Site d) := ∑ q ∈ S, ψ q * U q * F (q+v)
  let D := ∑ q ∈ S, ψ q * U q * F q
  have hsum : (∑ q ∈ S, ψ q * U q * G q) = ((T.card : ℂ)⁻¹) * ∑ v ∈ T, A v := by
    simp_rw [hG,← mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm (s := S) (t := T)]
    apply Finset.sum_congr rfl
    intro v _
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ac_rfl)
  change Z * ((∑ q ∈ S, ψ q * U q * G q) - D) =
    ((T.card : ℂ)⁻¹) * ∑ v ∈ T, Z * (A v - D)
  rw [hsum,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  field_simp [hcard]


/-- Passing to a fixed spatial block costs order ε in the normalized
anchor-weighted physical pairing. The error uses only the actual
anchor comparison at the finitely many offsets of the block. -/
theorem physicalFlux_actualAnchor_blockReplacement_le {n : ℕ}
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (T : Finset (Site (n+3))) (hT : T.Nonempty)
    (C Q V : ℝ) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (R : Site (n+3) → ℝ) (hR : ∀ v, 0 ≤ R v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (rank : State (n+3) → ℕ) (hi : Function.Injective rank)
      (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
      (k : Space (n+3)) (ref : Port (n+3)) (S : Finset (Site (n+3))),
      (ε^(n+3) * S.card ≤ V) →
      ∀ (Z : RootedSignedSample b (n+3) → ℂ), Measurable Z → (∀ z, ‖Z z‖ ≤ 1) →
      ∀ (f : RootedSignedSample b (n+3) → ℝ), Measurable f → (∀ z, ‖f z‖ ≤ C) →
      ∀ (ψ : Site (n+3) → ℂ), (∀ q ∉ S, ψ q = 0) → (∀ q, ‖ψ q‖ ≤ Q) →
        (∀ v ∈ T, ∀ q, ‖ψ (q-v)-ψ q‖ ≤ R v*ε) →
      let μ := rootedSignedLaw b (n+3) p rate
      let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
      let obs q := shiftPositiveObserved (B := B) q ∘ observePositiveSigns rank
      let F q z : ℂ := f (obs q z)
      let G q z : ℂ := latticeMeasureAverage (shiftPositiveObserved (B := B)) T f (obs q z)
      ε^(n+3) * ‖∫ z, Z z * ((∑ q ∈ S, ψ q * U q z * G q z) -
        ∑ q ∈ S, ψ q * U q z * F q z) ∂μ‖ ≤ E * ε := by
  choose E hE hshift using fun v : Site (n+3) => physicalFlux_actualAnchor_shift_error_le
    (B := B) hb L K M h p hcap hsize hpos r hr hw v
  let A (v : Site (n+3)) := (2*V) * (C*(R v+Q*E v))
  let err := (T.card : ℝ)⁻¹ * ∑ v ∈ T, A v
  have hA (v : Site (n+3)) : 0 ≤ A v := by
    unfold A
    exact mul_nonneg (by positivity)
      (mul_nonneg hC (add_nonneg (hR v) (mul_nonneg hQ (hE v))))
  refine ⟨err,mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hA v),?_⟩
  intro rank hi rate ε hε hrate k ref S hS Z hZ hZb f hf hfb ψ hs hψb hψs μ U obs F G
  have hp : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε _
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  have hmF (q : Site (n+3)) : Measurable (F q) :=
    Complex.continuous_ofReal.measurable.comp (hf.comp
      ((shiftPositiveObserved_preserves (B := B) p rate hp (by omega : 1 < b) q rank hi).measurable.comp
        (measurable_observePositiveSigns rank)))
  have hF (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖F q z‖ ≤ C := by
    change ‖((f (obs q z) : ℝ) : ℂ)‖ ≤ C
    simpa only [Complex.norm_real] using hfb (obs q z)
  have hmU (q : Site (n+3)) : Measurable (U q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
  have hU (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
      (fun t => (norm_midpointFourierPayoff k ε t).le) z
  let X (v : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
    Z z * ((∑ q ∈ S, ψ q * U q z * F (q+v) z) - ∑ q ∈ S, ψ q * U q z * F q z)
  have hI (v : Site (n+3)) : Integrable (X v) μ := by
    let H (v : Site (n+3)) (q : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
      ψ q * U q z * F (q+v) z
    have hi (v q : Site (n+3)) : Integrable (H v q) μ := by
      apply Integrable.of_bound
        ((measurable_const.mul (hmU q)).mul (hmF (q+v))).aestronglyMeasurable (Q*C)
      exact Eventually.of_forall fun z => by
        change ‖ψ q * U q z * F (q+v) z‖ ≤ Q*C
        simp only [norm_mul]
        exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hU q z)).trans (hψb q))
          (hF _ _) (norm_nonneg _) hQ
    let Y (w : Site (n+3)) (z : RootedSignedSample b (n+3)) := ∑ q ∈ S, H w q z
    have hy (w : Site (n+3)) : Integrable (Y w) μ := integrable_finsetSum S fun q _ => hi w q
    have hex : X v = fun z => Z z * (Y v z - Y 0 z) := by
      funext z
      simp [X,Y,H]
    rw [hex]
    exact (hy v |>.sub (hy 0)).bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall hZb)
  have hX (v : Site (n+3)) (hv : v ∈ T) : ε^(n+3) * ‖∫ z, X v z ∂μ‖ ≤ A v * ε := by
    have h := hshift v rank hi rate ε hε hrate k ref S Z hZ hZb F hmF ψ hs
      C Q (R v) hC hF hQ hψb (hψs v hv)
    let W := S ∪ S.map (Equiv.addRight v).toEmbedding
    have hW : (W.card : ℝ) ≤ (S.card : ℝ) + S.card := by
      exact_mod_cast (Finset.card_union_le S (S.map (Equiv.addRight v).toEmbedding)).trans_eq
        (by rw [Finset.card_map])
    have hWV : ε^(n+3) * W.card ≤ 2*V := by
      calc
        _ ≤ ε^(n+3) * ((S.card : ℝ) + S.card) := mul_le_mul_of_nonneg_left hW (pow_nonneg hε.le _)
        _ = 2 * (ε^(n+3) * S.card) := by ring
        _ ≤ _ := by gcongr
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hWV (mul_nonneg hC (add_nonneg (hR v) (mul_nonneg hQ (hE v))))) hε.le)
  have hpoint (z : RootedSignedSample b (n+3)) :
      Z z * ((∑ q ∈ S, ψ q * U q z * G q z) - ∑ q ∈ S, ψ q * U q z * F q z) =
        ((T.card : ℂ)⁻¹) * ∑ v ∈ T, X v z :=
    physicalFlux_anchorBlock_difference_eq (B := B) S T hT ψ (fun q => U q z)
      (Z z) f (observePositiveSigns rank z)
  simp_rw [hpoint,integral_const_mul,integral_finsetSum T (fun v _ => hI v),norm_mul,norm_inv,
    Complex.norm_natCast]
  calc
    _ ≤ (T.card : ℝ)⁻¹ * ∑ v ∈ T, ε^(n+3) * ‖∫ z, X v z ∂μ‖ := by
      rw [← Finset.mul_sum,← mul_assoc,mul_comm (ε^(n+3)),mul_assoc]
      gcongr
      exact norm_sum_le _ _
    _ ≤ (T.card : ℝ)⁻¹ * ∑ v ∈ T, A v * ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hX) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; exact (mul_assoc _ _ _).symm


end LorentzMirror.Homogenization
