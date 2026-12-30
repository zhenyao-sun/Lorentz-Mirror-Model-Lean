import LorentzMirror.Homogenization.SpatialBackwardDerivative
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory Set
open scoped Classical NNReal Topology

namespace LorentzMirror.Homogenization

/-- Distributional backward-test passage on the same scalar weak
subsequence. The cutoff is a finite spatial window containing the
test and all its mesh shifts. -/
theorem spatialWeakBackwardSlope_tendsto {d : ℕ}
    (S : Set (Space d)) (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤)
    (U : ℕ → Space d → ℂ) (hU : ∀ n, Measurable (U n)) (hUb : ∀ n x, ‖U n x‖ ≤ 1)
    (ψ D : Space d → ℂ) {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (Mψ M : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (hD : Measurable D) (hDb : ∀ x, ‖D x‖ ≤ M)
    (v : Space d) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ => ψ (x - t • v)) (D x) 0)
    (hs : ∀ x ∉ S, ψ x = 0) (hss : ∀ n x, x ∉ S → ψ (x - ε n • v) = 0) :
    let τ := (volume : Measure (Space d)).restrict S
    ∀ u : Lp ℂ 2 τ,
      (∀ g : Lp ℂ 2 τ, Tendsto (fun n => ∫ x, star (U n x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) →
      Tendsto (fun n => ∫ x, ψ x * ((star (U n (x + ε n • v)) - star (U n x)) / (ε n : ℂ)) ∂τ)
        atTop (𝓝 (∫ x, D x * star (u x) ∂τ)) := by
  intro τ u hu
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hSfin
  have hψI : Integrable ψ (volume : Measure (Space d)) := by
    have hi : Integrable ψ τ := Integrable.of_bound hψ.continuous.measurable.aestronglyMeasurable Mψ
      (Eventually.of_forall hψb)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hi hs
  let Q (n : ℕ) (x : Space d) := (ψ (x - ε n • v) - ψ x) / (ε n : ℂ)
  let A (n : ℕ) (x : Space d) := ψ x * ((star (U n (x + ε n • v)) - star (U n x)) / (ε n : ℂ))
  let B (n : ℕ) (x : Space d) := Q n x * star (U n x)
  have hzeroA (n : ℕ) (x : Space d) (hx : x ∉ S) : A n x = 0 := by simp [A,hs x hx]
  have hzeroB (n : ℕ) (x : Space d) (hx : x ∉ S) : B n x = 0 := by simp [B,Q,hs x hx,hss n x hx]
  have hspace (f : Space d → ℂ) (hz : ∀ x ∉ S, f x = 0) :
      (∫ x, f x ∂τ) = ∫ x, f x := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx,hz]
  have hparts (n : ℕ) : (∫ x, A n x ∂τ) = ∫ x, B n x ∂τ := by
    rw [hspace _ (hzeroA n),hspace _ (hzeroB n)]
    exact spatialAnchorDifference_integral_eq_backwardTest (ε n) (ε n • v) (fun x => star (U n x))
      ψ (Complex.continuous_conj.measurable.comp (hU n)) hψI 1 (by simpa using hUb n)
  have hQ n : Measurable (Q n) :=
    ((hψ.continuous.measurable.comp (measurable_id.sub_const _)).sub hψ.continuous.measurable).div_const _
  have hD₂ : MemLp D 2 τ := MemLp.of_bound hD.aestronglyMeasurable M (Eventually.of_forall hDb)
  have hh : inner ℂ u (hD₂.toLp D) = ∫ x, D x * star (u x) ∂τ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD₂.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have hconv : Tendsto (fun n => ∫ x, D x * star (U n x) ∂τ) atTop
      (𝓝 (∫ x, D x * star (u x) ∂τ)) := by
    have ht := hu (hD₂.toLp D)
    rw [hh] at ht
    refine ht.congr fun n => ?_
    apply integral_congr_ae
    filter_upwards [hD₂.coeFn_toLp] with x hx
    rw [hx,mul_comm]
  have hL := spatialBackwardDifference_L1 τ ψ D hD hψ v ε hε hlim hderiv M hDb
  have hQI (n : ℕ) : Integrable (Q n) τ := by
    apply Integrable.of_bound (hQ n).aestronglyMeasurable (2*Mψ/ε n)
    exact Eventually.of_forall fun x => by
      change ‖(ψ (x - ε n • v) - ψ x) / (ε n : ℂ)‖ ≤ _
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hε n).le]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hψb x,hψb (x - ε n • v)])) (hε n).le
  have hbnd (n : ℕ) : ‖(∫ x, B n x ∂τ) - (∫ x, D x * star (U n x) ∂τ)‖ ≤ ∫ x, ‖Q n x - D x‖ ∂τ := by
    have hi (f : Space d → ℂ) (hf : Integrable f τ) : Integrable (fun x => f x * star (U n x)) τ :=
      hf.mul_bdd (Complex.continuous_conj.measurable.comp (hU n)).aestronglyMeasurable
        (c := 1) (by simpa using Eventually.of_forall (hUb n))
    rw [← integral_sub (hi _ (hQI n)) (hi _ (hD₂.integrable (by norm_num)))]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ((hi _ (hQI n)).sub (hi _ (hD₂.integrable (by norm_num)))).norm
      ((hQI n).sub (hD₂.integrable (by norm_num))).norm fun x => ?_
    change ‖Q n x * star (U n x) - D x * star (U n x)‖ ≤ ‖Q n x - D x‖
    rw [← sub_mul,norm_mul,norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hUb n x)
  have herr : Tendsto (fun n => (∫ x, B n x ∂τ) - ∫ x, D x * star (U n x) ∂τ) atTop (𝓝 0) :=
    squeeze_zero_norm hbnd hL
  have hc := herr.add hconv
  rw [zero_add] at hc
  exact hc.congr fun n => by simpa only [sub_add_cancel] using (hparts n).symm

end LorentzMirror.Homogenization
