import LorentzMirror.Homogenization.SpatialWeakStarBound

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 230000 in
/-- Almost surely at every prescribed lattice star, the actual common
weak field has zero outgoing sum. This uses the uncut original signed
law and the original positive-cut terminal-intensity estimate. -/
theorem commonDeparture_ae_star_eq_zero
    (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hεlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (y : AmbientCell d B) (port : Port d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let slot (a : Port d) : PhysicalDart d := .inl (walkCellState 0 (y,a))
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (slot a) (Z (r n))
    ∀ (w : Port d → Lp ℂ 2 (τ.prod μ₀)),
      (∀ a (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ᵐ v ∂τ.prod μ₀, (∑ a : Port d, w a v) = 0 := by
  intro μ₀ slot W w hw
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  let ν := τ.prod μ₀
  let H (n : ℕ) (v : Space d × RootedZeroSignedSample b d) := ∑ a : Port d, W a n v
  let u : Lp ℂ 2 ν := ∑ a, w a
  have hW (n : ℕ) (a : Port d) : MemLp (W a n) 2 ν :=
    memLp_normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank hr hb p
      (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) τ k (slot a) (Z (r n)) (hZ (r n)) (hZb (r n))
  have hI (n : ℕ) : Integrable (H n) ν :=
    integrable_finsetSum _ fun a _ => (hW n a).integrable (by norm_num)
  have hlim : Tendsto (fun n => ∫ v, ‖H n v‖ ∂ν) atTop (𝓝 0) := by
    let C := (Fintype.card (WalkCellPort d B) : ℝ)
    refine squeeze_zero (g := fun n => (C * ε (r n)) * τ.real univ) (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [integral_prod _ (hI n).norm]
      exact (integral_mono (hI n).norm.integral_prod_left (integrable_const (C * ε (r n)))
        (fun x => normalizedDepartureStar_integral_norm_le (B := B) (D (m n)) L M K slope
          rank hr hb p (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k (Z (r n))
          (hZ (r n)) (hZb (r n)) x y port)).trans_eq
        (by rw [integral_const,smul_eq_mul,mul_comm])
    · have he : Tendsto (fun n => ε (r n)) atTop (𝓝 0) := hεlim.comp hr'.tendsto_atTop
      simpa only [mul_zero,zero_mul] using (he.const_mul C).mul_const (τ.real univ)
  have hp (g : Lp ℂ 2 ν) : Tendsto (fun n => ∫ v, star (H n v) * g v ∂ν)
      atTop (𝓝 (inner ℂ u g)) := by
    have hs := tendsto_finsetSum Finset.univ fun a _ => hw a g
    rw [show inner ℂ u g = ∑ a, inner ℂ (w a) g by rw [show u = ∑ a, w a from rfl,sum_inner]]
    refine hs.congr fun n => ?_
    have hg (a : Port d) : Integrable (fun v => star (W a n v) * g v) ν :=
      (hW n a).star.integrable_mul (Lp.memLp g)
    rw [← integral_finsetSum Finset.univ (fun a _ => hg a)]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by simp only [H,star_sum,Finset.sum_mul]
  have hu := weakLp_ae_zero_of_integral_norm_zero ν H hI u hlim hp
  filter_upwards [hu,Lp.coeFn_fun_finsetSum Finset.univ w] with v hv hsum
  exact hsum.symm.trans hv

end LorentzMirror.Homogenization
