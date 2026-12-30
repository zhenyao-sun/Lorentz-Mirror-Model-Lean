import LorentzMirror.Homogenization.SpatialWeakShiftTest
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

/-- The translation error vanishes in spatial L¹, including for
indicators of arbitrary measurable subsets of the observation window. -/
theorem spatialTranslate_sub_L1_tendsto {d : ℕ} (ψ : Space d → ℂ) (hψ : Integrable ψ)
    (t : ℕ → Space d) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖ψ (x - t n) - ψ x‖) atTop (𝓝 0) := by
  let H (u : Space d) : C(Space d, Space d) := ⟨fun x => x - u, continuous_id.sub continuous_const⟩
  have hH : Continuous H := ContinuousMap.continuous_of_continuous_uncurry H
    (continuous_snd.sub continuous_fst)
  have hpres (u : Space d) : MeasurePreserving (H u) volume volume :=
    measurePreserving_add_right volume (-u)
  have hψ₁ := memLp_one_iff_integrable.mpr hψ
  let f := hψ₁.toLp ψ
  have hh := tendsto_const_nhds.compMeasurePreservingLp (f := fun _ : ℕ => f)
    ((hH.continuousAt (x := 0)).tendsto.comp ht) (fun n => hpres (t n)) (hpres 0) (by norm_num)
  have hid : Lp.compMeasurePreserving (H 0) (hpres 0) f = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hpres 0)] with x hx
    simpa [H] using hx
  rw [hid] at hh
  have hn := (hh.sub (tendsto_const_nhds (x := f))).norm
  rw [sub_self,norm_zero] at hn
  refine hn.congr fun n => ?_
  let g := Lp.compMeasurePreserving (H (t n)) (hpres (t n)) f - f
  have hg : (g : Space d → ℂ) =ᵐ[volume] fun x => ψ (x - t n) - ψ x := by
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (H (t n)) (hpres (t n)) f) f,
      Lp.coeFn_compMeasurePreserving f (hpres (t n)),hψ₁.coeFn_toLp,
      (hpres (t n)).quasiMeasurePreserving.ae_eq_comp hψ₁.coeFn_toLp] with x ha hb hc hd
    change (g : Space d → ℂ) x = _
    rw [ha]
    simp only [Pi.sub_apply,Function.comp_apply] at hb ha hd ⊢
    rw [hb,hc,hd]
    rfl
  change ‖g‖ = _
  let G (x : Space d) := ψ (x - t n) - ψ x
  have hG : AEStronglyMeasurable G volume := ((hψ.comp_sub_right (t n)).sub hψ).aestronglyMeasurable
  change ‖g‖ = ∫ x, ‖G x‖
  rw [Lp.norm_def,eLpNorm_congr_ae hg,eLpNorm_one_eq_lintegral_enorm hG,
    integral_norm_eq_lintegral_enorm hG]

/-- Spatial reindexing against any bounded measurable test on a finite
physical window. The translated test is integrated over ambient space,
so its support does not need to stay inside the window at each rate. -/
theorem spatialShiftIntegral_tendsto {d : ℕ} (S : Set (Space d)) (hS : MeasurableSet S)
    (ψ : Space d → ℂ) (hψ : Integrable ψ) (hψ0 : ∀ x ∉ S, ψ x = 0)
    (F : ℕ → Space d → ℂ) (hF : ∀ n, Measurable (F n)) (K : ℝ)
    (hK : ∀ n x, ‖F n x‖ ≤ K) (t : ℕ → Space d) (ht : Tendsto t atTop (𝓝 0)) :
    let τ := (volume : Measure (Space d)).restrict S
    Tendsto (fun n => (∫ x, ψ x * F n (x+t n) ∂τ) - ∫ x, ψ x * F n x ∂τ) atTop (𝓝 0) := by
  intro τ
  have hv (f : Space d → ℂ) (hf : ∀ x ∉ S, f x = 0) :
      (∫ x, f x ∂τ) = ∫ x, f x := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx,hf]
  apply squeeze_zero_norm (a := fun n => K * ∫ x, ‖ψ (x-t n) - ψ x‖)
  · intro n
    rw [hv _ (fun x hx => by simp [hψ0 x hx]),hv _ (fun x hx => by simp [hψ0 x hx])]
    have he : (∫ x, ψ x * F n (x+t n)) = ∫ x, ψ (x-t n) * F n x := by
      rw [← integral_add_right_eq_self (fun x => ψ (x-t n) * F n x) (t n) (μ := volume)]
      simp only [add_sub_cancel_right]
    rw [he]
    have hi (f : Space d → ℂ) (hf : Integrable f) : Integrable (fun x => f x * F n x) :=
      hf.mul_bdd (hF n).aestronglyMeasurable (c := K) (Eventually.of_forall (hK n))
    rw [← integral_sub (hi _ (hψ.comp_sub_right _)) (hi _ hψ)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hi _ (hψ.comp_sub_right _)).sub (hi _ hψ)).norm
      (((hψ.comp_sub_right _).sub hψ).norm.const_mul K) fun x => ?_
    change ‖ψ (x-t n) * F n x - ψ x * F n x‖ ≤ K * ‖ψ (x-t n) - ψ x‖
    rw [← sub_mul,norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK _ _) (norm_nonneg _)
  · simpa only [mul_zero] using (spatialTranslate_sub_L1_tendsto ψ hψ t ht).const_mul K

end LorentzMirror.Homogenization
