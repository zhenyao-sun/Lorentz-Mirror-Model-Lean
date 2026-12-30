import LorentzMirror.Homogenization.CommonDepartureWeakField
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : ℕ → Type*} [∀ m, Fintype (P m)] [∀ m, Fintype (A m)]
variable [∀ m, MeasurableSpace (A m)] [∀ m, MeasurableSingletonClass (A m)]

/-- A test at a fixed coarse observation reads the same actual signed
graph at every refinement. Normalization on the refinement loses at
most the positive-cut mass of its uncut-null atoms. -/
theorem refinedDeparture_pairing_error_le
    (D : ∀ m, DeparturePartition b d (P m) (A m)) (j m : ℕ) (forget : A m → A j)
    (L M K slope : ℝ)
    (hplus : ∀ z, forget ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ z, forget ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d)
    (c : A j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖(∑ i, c i * spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p rate ε k a Z (x,i)) -
        ∫ z, c ((D j).zero (B := B) L M K slope z) *
          normalizedDepartureSlotField (B := B) (D m) L M K slope rank p rate ε k a Z (x,z)
            ∂zeroObservedLaw b d p rank‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt ((D m).discardedMass (B := B) L M K slope rank p rate * C^2) := by
  have hh := normalizedDepartureSlotField_pairing_error_le (B := B) (D m)
    L M K slope rank hr hb p rate ε hε hrate k a Z hZ hZb x (c ∘ forget) C hC (fun i => hc (forget i))
  have he :
      (∑ i, (c ∘ forget) i * spatialDepartureAtomExpectation (B := B) (D m) L M K slope
        rank p rate ε k a Z (x,i)) =
      ∑ i, c i * spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p rate ε k a Z (x,i) := by
    rw [spatialDepartureAtomExpectation_pairing (B := B) (D m) L M K slope rank p rate ε hε k a Z hZ hZb x _,
      spatialDepartureAtomExpectation_pairing (B := B) (D j) L M K slope rank p rate ε hε k a Z hZ hZb x c]
    simp only [Function.comp_apply,hplus]
  rw [he] at hh
  simpa only [Function.comp_apply,hzero] using hh

/-- Along the selected common subsequence, the refinement error tends
to zero at every physical cell, with a bound independent of the cell. -/
theorem refinedDeparture_pairing_error_tendsto
    (D : ∀ m, DeparturePartition b d (P m) (A m)) (j : ℕ)
    (forget : ∀ m, j ≤ m → A m → A j) (L M K slope : ℝ)
    (hplus : ∀ m (h : j ≤ m) z, forget m h ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ m (h : j ≤ m) z, forget m h ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
      atTop (𝓝 0))
    (k : Space d) (a : PhysicalDart d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) (x : Space d)
    (c : A j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    Tendsto (fun n =>
      ‖(∑ i, c i * spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
          (rates (r n)) (ε (r n)) k a (Z (r n)) (x,i)) -
        ∫ z, c ((D j).zero (B := B) L M K slope z) *
          normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
            (rates (r n)) (ε (r n)) k a (Z (r n)) (x,z) ∂zeroObservedLaw b d p rank‖)
    atTop (𝓝 0) := by
  have hj : ∀ᶠ n in atTop, j ≤ m n := hm.tendsto_atTop.eventually (eventually_ge_atTop j)
  have hlim := (((Real.continuous_sqrt.continuousAt.tendsto).comp
    (hnull.mul_const (C^2))).const_mul (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)))
  have hlim' : Tendsto (fun n => Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
      Real.sqrt ((D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)) * C^2))
      atTop (𝓝 0) := by simpa only [Function.comp_apply,zero_mul,Real.sqrt_zero,mul_zero] using hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim'
  filter_upwards [hj] with n hn
  exact refinedDeparture_pairing_error_le (B := B) D j (m n) (forget (m n) hn) L M K slope
    (hplus (m n) hn) (hzero (m n) hn) rank hr hb p (rates (r n)) (ε (r n))
    (hε (r n)) (hrate (r n)) k a (Z (r n)) (hZ (r n)) (hZb (r n)) x c C hC hc

set_option maxHeartbeats 1000000 in
/-- The normalized product-law limit represents the original positive
physical atom test after any bounded measurable spatial weighting.
The cutoff and refining subsequences are the ones used for the anchor
expectation and do not depend on the spatial weight or coarse test. -/
theorem refinedDeparture_tested_limit
    (D : ∀ m, DeparturePartition b d (P m) (A m)) (j : ℕ)
    (forget : ∀ m, j ≤ m → A m → A j) (L M K slope : ℝ)
    (hplus : ∀ m (h : j ≤ m) z, forget m h ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ m (h : j ≤ m) z, forget m h ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (k : Space d) (a : PhysicalDart d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod μ₀)),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
        (c : A j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C),
        Tendsto (fun n => ∫ x, ψ x * star (∑ i, star (c i) *
          spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
            (rates (r n)) (ε (r n)) k a (Z (r n)) (x,i)) ∂τ) atTop
          (𝓝 (∫ v, star (w v) * (ψ v.1 * c ((D j).zero (B := B) L M K slope v.2)) ∂τ.prod μ₀)) := by
  intro μ₀ W w hw ψ hψ Mψ hψb c C hC hc
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  let test (v : Space d × RootedZeroSignedSample b d) :=
    ψ v.1 * c ((D j).zero (B := B) L M K slope v.2)
  have htest : MemLp test 2 (τ.prod μ₀) := by
    have hmeas : Measurable test := (hψ.comp measurable_fst).mul
      ((measurable_of_finite c).comp (((D j).measurable_zero (B := B) L M K slope).comp measurable_snd))
    exact MemLp.of_bound hmeas.aestronglyMeasurable (Mψ * C)
      (Eventually.of_forall fun v => by
        rw [show test v = _ from rfl, norm_mul]
        exact mul_le_mul (hψb _) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (hψb v.1)))
  have hweak : Tendsto (fun n => ∫ v, star (W n v) * test v ∂τ.prod μ₀)
      atTop (𝓝 (∫ v, star (w v) * test v ∂τ.prod μ₀)) := by
    have ht := MemLp.coeFn_toLp htest
    have hwtest := hw (htest.toLp test)
    rw [L2.inner_def] at hwtest
    have he : (∫ v, inner ℂ (w v) (htest.toLp test v) ∂τ.prod μ₀) =
        ∫ v, star (w v) * test v ∂τ.prod μ₀ := by
      apply integral_congr_ae
      filter_upwards [ht] with v hv
      rw [hv]
      exact mul_comm _ _
    rw [he] at hwtest
    refine hwtest.congr fun n => ?_
    apply integral_congr_ae
    filter_upwards [ht] with v hv using by rw [hv]
  let Atom n x i := spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
    (rates (r n)) (ε (r n)) k a (Z (r n)) (x,i)
  let F n x := ψ x * star (∑ i, star (c i) * Atom n x i)
  let G n x := ∫ z, star (W n (x,z)) * test (x,z) ∂μ₀
  have hW (n : ℕ) : MemLp (W n) 2 (τ.prod μ₀) :=
    memLp_normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank hr hb p
      (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) τ k a (Z (r n)) (hZ (r n)) (hZb (r n))
  have hprod (n : ℕ) : Integrable (fun v => star (W n v) * test v) (τ.prod μ₀) :=
    (hW n).star.integrable_mul htest
  have hG (n : ℕ) : Integrable (G n) τ := (hprod n).integral_prod_left
  have hFin (n : ℕ) : Integrable (F n) τ := by
    have hA (i : A j) : Measurable (fun x => Atom n x i) :=
      (measurable_spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
        (rates (r n)) (ε (r n)) k a (Z (r n))).comp (measurable_id.prodMk measurable_const)
    have hmeas : Measurable (F n) :=
      hψ.mul (Complex.continuous_conj.measurable.comp
        (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hA i)))
    let E := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mψ * (Fintype.card (A j) * (C * E))) ?_
    refine Eventually.of_forall fun x => ?_
    change ‖ψ x * star (∑ i, star (c i) * Atom n x i)‖ ≤ _
    rw [norm_mul,norm_star]
    refine mul_le_mul (hψb x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
    calc
      _ ≤ ∑ i, ‖star (c i) * Atom n x i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : A j, C * E := Finset.sum_le_sum fun i _ => by
        rw [norm_mul,norm_star]
        exact mul_le_mul (hc i)
          (norm_spatialDepartureAtomExpectation_le (B := B) (D j) L M K slope rank hr hb p
            (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k a (Z (r n)) (hZ (r n)) (hZb (r n)) (x,i))
          (norm_nonneg _) hC
      _ = _ := by simp
  have hGform (n : ℕ) (x : Space d) :
      G n x = ψ x * star (∫ z, star (c ((D j).zero (B := B) L M K slope z)) *
        W n (x,z) ∂μ₀) := by
    have hconj (f : RootedZeroSignedSample b d → ℂ) :
        star (∫ z, f z ∂μ₀) = ∫ z, star (f z) ∂μ₀ :=
      (integral_conj (μ := μ₀) (f := f)).symm
    rw [hconj, ← integral_const_mul]
    unfold G
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [test,star_mul,star_star]; ring
  have hdiff : Tendsto (fun n => (∫ x, F n x ∂τ) - ∫ x, G n x ∂τ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let E := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
    let err n := E * Real.sqrt ((D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)) * C^2)
    have hlim : Tendsto err atTop (𝓝 0) := by
      simpa only [err,Function.comp_apply,zero_mul,Real.sqrt_zero,mul_zero] using
        (((Real.continuous_sqrt.continuousAt.tendsto).comp (hnull.mul_const (C^2))).const_mul E)
    have hlim' : Tendsto (fun n => (Mψ * err n) * τ.real univ) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (hlim.const_mul Mψ).mul_const (τ.real univ)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim'
    filter_upwards [hm.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hn
    rw [← integral_sub (hFin n) (hG n)]
    apply norm_integral_le_of_norm_le_const
    refine Eventually.of_forall fun x => ?_
    rw [hGform]
    change ‖ψ x * star (∑ i, star (c i) * Atom n x i) -
      ψ x * star (∫ z, star (c ((D j).zero (B := B) L M K slope z)) * W n (x,z) ∂μ₀)‖ ≤ _
    rw [← mul_sub, ← star_sub, norm_mul, norm_star]
    exact mul_le_mul (hψb x)
      (refinedDeparture_pairing_error_le (B := B) D j (m n) (forget (m n) hn) L M K slope
        (hplus (m n) hn) (hzero (m n) hn) rank hr hb p (rates (r n)) (ε (r n))
        (hε (r n)) (hrate (r n)) k a (Z (r n)) (hZ (r n)) (hZb (r n))
        x (fun i => star (c i)) C hC (fun i => by simpa only [norm_star] using hc i))
      (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
  have hg := hweak.congr fun n => integral_prod _ (hprod n)
  simpa only [sub_add_cancel,zero_add,F,G] using hdiff.add hg

end LorentzMirror.Homogenization
