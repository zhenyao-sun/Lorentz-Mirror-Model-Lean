import LorentzMirror.Homogenization.SpatialCyclePairing
import LorentzMirror.Homogenization.RefinedDeparturePairing

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 420000 in
/-- The finite named cycle vanishes against every bounded spatial test
and coarse departure test supported on the actual cycle event. -/
theorem PhysicalCycle.refinedDeparture_tested_eq_zero
    (C : PhysicalCycle d) (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (j : ℕ)
    (forget : ∀ m, j ≤ m → AA m → AA j) (L M K slope : ℝ)
    (hplus : ∀ m (h : j ≤ m) z, forget m h ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ m (h : j ≤ m) z, forget m h ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (port : Port d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let slot (i : ℕ) : PhysicalDart d := .inl (C.slot i)
    let W i n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (slot i) (Z (r n))
    ∀ (w : ℕ → Lp ℂ 2 (τ.prod μ₀)),
      (∀ i (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W i n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w i) g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
        (c : AA j → ℂ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hc : ∀ i, ‖c i‖ ≤ M₀)
        (hsupp : ∀ z, c ((D j).positive (B := B) L M K slope z) ≠ 0 →
          C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
            (fun a => positiveObservedOutgoing (B := B) L M K slope a z)),
      (∑ i ∈ Finset.range C.length, C.sign i * ∫ v, star (w i v) *
        (ψ v.1 * c ((D j).zero (B := B) L M K slope v.2)) ∂τ.prod μ₀) = 0 := by
  intro μ₀ slot W w hw ψ hψ Mψ hψb c M₀ hM₀ hc hsupp
  let Atom i n x a := spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
    (rates (r n)) (ε (r n)) k (slot i) (Z (r n)) (x,a)
  let F i n x := ψ x * star (∑ a, star (c a) * Atom i n x a)
  have htest (i : ℕ) := refinedDeparture_tested_limit (B := B) D j forget L M K slope
    hplus hzero rank hr hb p rates ε hε hrate r m hm hnull τ k (slot i) Z hZ hZb
    (w i) (hw i) ψ hψ Mψ hψb c M₀ hM₀ hc
  have hsum := tendsto_finsetSum (Finset.range C.length) fun i _ => (htest i).const_mul (C.sign i)
  have hF (i n : ℕ) : Integrable (F i n) τ := by
    have hA (a : AA j) : Measurable (fun x => Atom i n x a) :=
      (measurable_spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
        (rates (r n)) (ε (r n)) k (slot i) (Z (r n))).comp (measurable_id.prodMk measurable_const)
    have hmeas : Measurable (F i n) := hψ.mul (Complex.continuous_conj.measurable.comp
      (Finset.measurable_fun_sum _ fun a _ => measurable_const.mul (hA a)))
    let E := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mψ * (Fintype.card (AA j) * (M₀ * E))) ?_
    refine Eventually.of_forall fun x => ?_
    change ‖ψ x * star (∑ a, star (c a) * Atom i n x a)‖ ≤ _
    rw [norm_mul,norm_star]
    refine mul_le_mul (hψb x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
    calc
      _ ≤ ∑ a, ‖star (c a) * Atom i n x a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : AA j, M₀ * E := Finset.sum_le_sum fun a _ => by
        rw [norm_mul,norm_star]
        exact mul_le_mul (hc a)
          (norm_spatialDepartureAtomExpectation_le (B := B) (D j) L M K slope rank hr hb p
            (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k (slot i) (Z (r n))
            (hZ (r n)) (hZb (r n)) (x,a)) (norm_nonneg _) hM₀
      _ = _ := by simp
  let bad n := (positiveObservedLaw b d p (rates n) rank).real (C.badHeads (B := B) L M K slope)
  let E := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  let R n := (C.length : ℝ) * (E * Real.sqrt (bad (r n) * M₀^2))
  have hpos n : 0 < (rates n : ℝ) := by rw [hrate]; exact pow_pos (hε n) _
  have hbad : Tendsto (fun n => bad (r n)) atTop (𝓝 0) :=
    (C.badHeads_real_tendsto_zero (B := B) L M K slope p rank hb
      hmiss rates hpos hlim port).comp hr'.tendsto_atTop
  have hvanish : Tendsto (fun n => ∑ i ∈ Finset.range C.length, C.sign i * ∫ x, F i n x ∂τ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => Mψ * R n * τ.real univ)
    · apply Eventually.of_forall
      intro n
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun i _ => (hF i n).const_mul (C.sign i))]
      apply norm_integral_le_of_norm_le_const
      apply Eventually.of_forall
      intro x
      have hs (i : ℕ) : star (C.sign i) = C.sign i := by unfold PhysicalCycle.sign; split <;> simp
      have he (i : ℕ) : C.sign i * F i n x =
          ψ x * star (C.sign i * ∑ a, star (c a) * Atom i n x a) := by
        rw [show F i n x = _ from rfl,star_mul,hs]
        ring
      simp_rw [he, ← Finset.mul_sum, ← star_sum]
      rw [norm_mul,norm_star]
      refine mul_le_mul (hψb x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
      exact C.norm_spatialDeparturePairing_le (B := B) (D j) L M K slope rank hr hb p
        (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k (Z (r n)) (hZ (r n)) (hZb (r n)) x
        (fun a => star (c a)) M₀ hM₀ (fun a => by simpa only [norm_star] using hc a)
        (fun z hz => hsupp z (fun h => hz (by rw [h,star_zero])))
    · have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp (hbad.mul_const (M₀^2))
      have hR : Tendsto R atTop (𝓝 0) := by
        simpa only [R,Function.comp_apply,zero_mul,Real.sqrt_zero,mul_zero] using
          (hroot.const_mul E).const_mul (C.length : ℝ)
      simpa only [mul_zero,zero_mul] using (hR.const_mul Mψ).mul_const (τ.real univ)
  exact tendsto_nhds_unique hsum hvanish

end LorentzMirror.Homogenization
