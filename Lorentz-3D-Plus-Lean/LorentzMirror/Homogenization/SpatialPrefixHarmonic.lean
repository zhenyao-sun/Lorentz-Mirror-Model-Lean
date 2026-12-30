import LorentzMirror.Homogenization.FullHarmonicWalk
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

noncomputable def chartPrefixMean (A : PortWalkChart d) (f : State d → ℂ)
    (k : ℕ) (a : PhysicalDart d) : ℂ :=
  ∫ coins, chartExitPrefix A a f k coins ∂walkCoinLaw d

noncomputable def chartCesaroMean (A : PortWalkChart d) (f : State d → ℂ)
    (M : ℕ) (a : PhysicalDart d) : ℂ :=
  (∑ k ∈ Finset.range M, chartPrefixMean A f k a) / (M : ℂ)

theorem chartPrefixMean_succ (A : PortWalkChart d) (f : State d → ℂ)
    (k : ℕ) (x : Site d) (p : Port d) (hx : (A.outgoing x).Nonempty) :
    chartPrefixMean A f (k+1) (.inl (x,p)) =
      (∑ q ∈ A.outgoing x, chartPrefixMean A f k (A.jumpEnd (x,q))) /
        ((A.outgoing x).card : ℂ) := by
  unfold chartPrefixMean
  rw [chartWalkPrefix_first_step]
  exact chartNextHead_average A x p (fun a => chartPrefixMean A f k a) hx

/-- The Cesàro field has an exact telescoping harmonic defect on
each physical star. This lets finite-prefix energy bounds pass
through exhaustion even if absorption at an interior start is pending. -/
theorem chartCesaroMean_star_defect (A : PortWalkChart d) (f : State d → ℂ)
    (M : ℕ) (x : Site d) (p : Port d) (hx : (A.outgoing x).Nonempty) :
    (∑ q ∈ A.outgoing x,
      (chartCesaroMean A f M (A.jumpEnd (x,q)) - chartCesaroMean A f M (.inl (x,p)))) =
      ((A.outgoing x).card : ℂ) *
        (chartPrefixMean A f M (.inl (x,p)) - chartPrefixMean A f 0 (.inl (x,p))) / (M : ℂ) := by
  have hcard : ((A.outgoing x).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hx).ne'
  have hs (k : ℕ) :
      (∑ q ∈ A.outgoing x, chartPrefixMean A f k (A.jumpEnd (x,q))) =
        ((A.outgoing x).card : ℂ) * chartPrefixMean A f (k+1) (.inl (x,p)) := by
    rw [mul_comm]
    exact ((eq_div_iff hcard).mp (chartPrefixMean_succ A f k x p hx)).symm
  simp only [chartCesaroMean, ← sub_div, ← Finset.sum_div]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  calc
    _ = ∑ k ∈ Finset.range M, ((A.outgoing x).card : ℂ) *
        (chartPrefixMean A f (k+1) (.inl (x,p)) - chartPrefixMean A f k (.inl (x,p))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_sub_distrib, hs, Finset.sum_const, nsmul_eq_mul, mul_sub]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => chartPrefixMean A f k (.inl (x,p))) M]

theorem chartCesaroMean_tendsto (A : PortWalkChart d) (f : State d → ℂ)
    (a : PhysicalDart d) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ z, ‖f z‖ ≤ R) :
    Tendsto (fun M => chartCesaroMean A f M a) atTop (𝓝 (chartWalkMean A a f)) := by
  have h : Tendsto (fun k => chartPrefixMean A f k a) atTop (𝓝 (chartWalkMean A a f)) :=
    chartWalkMean_tendsto_prefix A a f hR hf
  convert h.cesaro_smul using 1
  funext n
  simp [chartCesaroMean,div_eq_mul_inv,mul_comm]

/-- Fixed-time prefixes, and hence each fixed Cesàro average, converge
under stabilization of the named first-return chart. -/
theorem chartPrefixMean_tendsto_stabilizes (A : PortWalkChart d) (Aₙ : ℕ → PortWalkChart d)
    (a : PhysicalDart d) (aₙ : ℕ → PhysicalDart d)
    (hstart : ∀ᶠ n in atTop, aₙ n = a)
    (hout : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x)
    (hend : ∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop,
      (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p))
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (k : ℕ) :
    Tendsto (fun n => chartPrefixMean (Aₙ n) f k (aₙ n)) atTop
      (𝓝 (chartPrefixMean A f k a)) := by
  unfold chartPrefixMean
  apply tendsto_integral_of_dominated_convergence (fun _ => R)
  · exact fun n => (measurable_chartExitPrefix (Aₙ n) (aₙ n) f k).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ (chartExitPrefix_norm_le (Aₙ n) (aₙ n) f hR hf k)
  · exact ae_of_all _ fun coins => tendsto_nhds_of_eventually_eq
      ((A.headAt_eventually_eq Aₙ a aₙ coins hstart hout hend k).mono
        (fun n hn => congrArg (Sum.elim (fun _ => 0) f) (hn k le_rfl)))

theorem norm_chartPrefixMean_le (A : PortWalkChart d) (f : State d → ℂ)
    (k : ℕ) (a : PhysicalDart d) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ‖chartPrefixMean A f k a‖ ≤ R := by
  unfold chartPrefixMean
  simpa using norm_integral_le_of_norm_le_const (μ := walkCoinLaw d)
    (ae_of_all _ (chartExitPrefix_norm_le A a f hR hf k))

theorem norm_chartCesaroMean_le_one (A : PortWalkChart d) (f : State d → ℂ)
    (M : ℕ) (a : PhysicalDart d) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖chartCesaroMean A f M a‖ ≤ 1 := by
  by_cases hm : M = 0
  · simp [chartCesaroMean,hm]
  rw [chartCesaroMean,norm_div,Complex.norm_natCast]
  apply (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero hm : (0 : ℝ) < M)).mpr
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.range M) (fun k _ =>
    norm_chartPrefixMean_le A f k a zero_le_one hf))

theorem chartPrefixMean_zero_interior (A : PortWalkChart d) (f : State d → ℂ) (a : State d) :
    chartPrefixMean A f 0 (.inl a) = 0 := by
  simp [chartPrefixMean,chartExitPrefix,PortWalkChart.headAt]

theorem chartCesaroMean_congr_incoming (A : PortWalkChart d) (f : State d → ℂ)
    (M : ℕ) (x : Site d) (p q : Port d) (hx : (A.outgoing x).Nonempty) :
    chartCesaroMean A f M (.inl (x,p)) = chartCesaroMean A f M (.inl (x,q)) := by
  unfold chartCesaroMean
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases k with
  | zero => simp only [chartPrefixMean_zero_interior]
  | succ k => rw [chartPrefixMean_succ A f k x p hx,chartPrefixMean_succ A f k x q hx]

theorem chartCesaroMean_terminal (A : PortWalkChart d) (f : State d → ℂ)
    (M : ℕ) (hM : M ≠ 0) (t : State d) : chartCesaroMean A f M (.inr t) = f t := by
  have hprefix (k : ℕ) : chartPrefixMean A f k (.inr t) = f t := by
    induction k with
    | zero => simp [chartPrefixMean,chartExitPrefix,PortWalkChart.headAt]
    | succ k ih =>
      unfold chartPrefixMean at ih ⊢
      rw [chartWalkPrefix_first_step]
      simp only [PortWalkChart.nextHead,ih,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (by rw [Fintype.card_fin]; exact_mod_cast Nat.factorial_ne_zero _)
  simp only [chartCesaroMean,hprefix,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hM)

end LorentzMirror.Homogenization
