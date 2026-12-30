import LorentzMirror.Homogenization.SpatialTranslateL1

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : ℕ → Type*} [∀ j, Fintype (P j)] [∀ j, Fintype (A j)]
variable [∀ j, MeasurableSpace (A j)] [∀ j, MeasurableSingletonClass (A j)]

set_option maxHeartbeats 800000 in
/-- A physical-origin shift survives the common subsequence as a
shift of the actual departure readout. The two fields and the two
tests use the same multiplier, partition and subsequence. -/
theorem spatialDepartureWeakCovariance_tested
    (D : ∀ j, DeparturePartition b d (P j) (A j)) (j : ℕ)
    (forget : ∀ m, j ≤ m → A m → A j) (L M K h : ℝ)
    (hplus : ∀ m (hm : j ≤ m) z, forget m hm ((D m).positive (B := B) L M K h z) =
      (D j).positive (B := B) L M K h z)
    (hzero : ∀ m (hm : j ≤ m) z, forget m hm ((D m).zero (B := B) L M K h z) =
      (D j).zero (B := B) L M K h z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (V : Set (Space d)) (hV : MeasurableSet V) (hfin : volume V ≠ ⊤)
    (k : Space d) (a : PhysicalDart d) (q : Site d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (E : Set (RootedZeroSignedSample b d)) (c c' : A j → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hcR : ∀ s, ‖c s‖ ≤ R) (hc'R : ∀ s, ‖c' s‖ ≤ R)
    (hc : ∀ z, c ((D j).positive (B := B) L M K h z) =
      if (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E then 1 else 0)
    (hc' : ∀ z, c' ((D j).positive (B := B) L M K h z) =
      if shiftZeroObserved (B := B) q
        (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E then 1 else 0)
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
    (hs : ∀ x ∉ V, ψ x = 0) :
    let τ := (volume : Measure (Space d)).restrict V
    let μ₀ := zeroObservedLaw b d p rank
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ w : PhysicalDart d → Lp ℂ 2 (τ.prod μ₀),
      (∀ a (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w a) g))) →
      (∫ v, star (w a v) * (ψ v.1 * star (c ((D j).zero (B := B) L M K h v.2))) ∂τ.prod μ₀) =
        ∫ v, star (w (shiftDart (cellOffset B q) a) v) *
          (ψ v.1 * star (c' ((D j).zero (B := B) L M K h v.2))) ∂τ.prod μ₀ := by
  intro τ μ₀ W w hw
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hfin
  let s := shiftDart (cellOffset B q) a
  let F (a : PhysicalDart d) (c : A j → ℂ) (n : ℕ) (x : Space d) :=
    star (∑ u, c u * spatialDepartureAtomExpectation (B := B) (D j) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n)) (x,u))
  have H (a : PhysicalDart d) (c : A j → ℂ) (hc : ∀ u, ‖c u‖ ≤ R) :=
    refinedDeparture_tested_limit (B := B) D j forget L M K h hplus hzero rank hr hb p rates ε hε hrate r m hm hnull
      τ k a Z hZ hZb (w a) (hw a) ψ hψ Mψ hψb (fun u => star (c u)) R hR
        (fun u => by simpa only [norm_star] using hc u)
  have hleft := H a c hcR
  have hright := H s c' hc'R
  simp only [star_star] at hleft hright
  let t (n : ℕ) := (ε (r n) * (B : ℝ)) • realSite q
  have ht (n : ℕ) (x : Space d) : F a c n (x + t n) = F s c' n x := by
    have hp : 0 < (rates (r n) : ℝ) := by rw [hrate]; exact pow_pos (hε _) _
    unfold F
    rw [spatialDepartureCylinder_pairing_shift (B := B) (D j) L M K h p (rates (r n)) hp
      (ε (r n)) (hε _) rank hr hb k a q x (Z (r n)) (hZ _) (hZb _) E c c' hc hc']
  have hFm (n : ℕ) : Measurable (F a c n) :=
    Complex.continuous_conj.measurable.comp (Finset.measurable_fun_sum _ fun u _ =>
      measurable_const.mul ((measurable_spatialDepartureAtomExpectation (B := B) (D j) L M K h rank p
        (rates (r n)) (ε (r n)) k a (Z (r n))).comp (measurable_id.prodMk measurable_const)))
  let K₀ := Fintype.card (A j) * (R * Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1))
  have hFb (n : ℕ) (x : Space d) : ‖F a c n x‖ ≤ K₀ := by
    unfold F
    rw [norm_star]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : A j,
      R * Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) (Finset.sum_le_sum fun u _ => ?_) ?_)
    · rw [norm_mul]
      exact mul_le_mul (hcR u) (norm_spatialDepartureAtomExpectation_le (B := B) (D j) L M K h rank hr hb
        p (rates (r n)) (ε (r n)) (hε _) (hrate _) k a (Z (r n)) (hZ _) (hZb _) (x,u)) (norm_nonneg _) hR
    · simp [K₀]
  have hψI : Integrable ψ (volume : Measure (Space d)) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      (Integrable.of_bound (μ := τ) hψ.aestronglyMeasurable Mψ (Eventually.of_forall hψb)) hs
  have htlim : Tendsto t atTop (𝓝 0) := by
    have he := ((hlim.comp hr'.tendsto_atTop).mul_const (B : ℝ)).smul
      (tendsto_const_nhds (x := realSite q))
    simpa [t,Function.comp_apply] using he
  have hshift := spatialShiftIntegral_tendsto V hV ψ hψI hs (F a c) hFm K₀ hFb t htlim
  have hdiff : Tendsto (fun n => (∫ x, ψ x * F s c' n x ∂τ) - ∫ x, ψ x * F a c n x ∂τ) atTop (𝓝 0) := by
    refine hshift.congr fun n => ?_
    have hp : (∫ x, ψ x * F a c n (x+t n) ∂τ) = ∫ x, ψ x * F s c' n x ∂τ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (ψ x * ·) (ht n x)
    rw [hp]
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hright.sub hleft) hdiff)).symm

end LorentzMirror.Homogenization
