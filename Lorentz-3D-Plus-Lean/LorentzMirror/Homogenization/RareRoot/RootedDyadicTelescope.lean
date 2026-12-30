import LorentzMirror.Homogenization.RareRoot.RootedDyadicScaleCost
import LorentzMirror.Homogenization.RareRoot.RootedRouteGoodEvents

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter Finset
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

/-- A common good event is removed once, after summing the expected
successive costs. Both endpoint decorations have norm at most one. -/
theorem dyadic_lintegral_telescope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G) (M : ℕ → Ω → ℂ)
    (hm : ∀ j, Measurable (M j)) (hb : ∀ j z, ‖M j z‖ ≤ 1)
    (N : ℕ) (cost : ℕ → ℝ) (hc : ∀ j < N, 0 ≤ cost j)
    (hstep : ∀ j < N, (∫⁻ z, G.indicator (fun z => ENNReal.ofReal ‖M (j+1) z - M j z‖) z ∂μ)
      ≤ ENNReal.ofReal (cost j)) :
    (∫⁻ z, ENNReal.ofReal ‖M N z - M 0 z‖ ∂μ) ≤
      ENNReal.ofReal (∑ j ∈ range N, cost j) + 2 * μ Gᶜ := by
  let f (j : ℕ) := G.indicator (fun z => ENNReal.ofReal ‖M (j+1) z - M j z‖)
  let e := Gᶜ.indicator (fun _ => (2 : ℝ≥0∞))
  have hf (j : ℕ) : Measurable (f j) :=
    (ENNReal.measurable_ofReal.comp (((hm (j+1)).sub (hm j)).norm)).indicator hG
  have hnorm (z : Ω) (j : ℕ) : ‖M j z - M 0 z‖ ≤ ∑ i ∈ range j, ‖M (i+1) z - M i z‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,← sub_add_sub_cancel (M (j+1) z) (M j z) (M 0 z)]
      exact (norm_add_le _ _).trans (by linarith)
  calc
    _ ≤ ∫⁻ z, (∑ j ∈ range N, f j z) + e z ∂μ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ G
      · simp only [f,e,Set.indicator_of_mem hz,Set.indicator_of_notMem (show z ∉ Gᶜ from by simpa using hz),
          add_zero,← ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hnorm z N)
      · have hle : ‖M N z - M 0 z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hb N z,hb 0 z])
        have he : ENNReal.ofReal ‖M N z - M 0 z‖ ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal hle
        simpa [f,e,hz] using he
    _ = (∑ j ∈ range N, ∫⁻ z, f j z ∂μ) + 2 * μ Gᶜ := by
      rw [lintegral_add_left (Finset.measurable_sum _ (fun j _ => hf j)),
        lintegral_finsetSum _ (fun j _ => hf j),show e = Gᶜ.indicator (fun _ => (2 : ℝ≥0∞)) from rfl,
        lintegral_indicator_const hG.compl]
    _ ≤ _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => hc j (mem_range.mp hj))]
      exact add_le_add (sum_le_sum fun j hj => hstep j (mem_range.mp hj)) le_rfl

/-- Exact sum of the one-scale costs with an arbitrary final radius
between the last two dyadic radii. -/
theorem rooted_dyadic_sum_cost (d : ℕ) (hd : 2 < d) (R N : ℕ) (hR : 0 < R)
    (C J ε : ℝ) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hε : 0 ≤ ε) :
    (∑ j ∈ range N, C * (Real.sqrt J *
      (((R*2^j : ℕ) : ℝ)^(1-(d:ℝ)/2) + ε*((R*2^j : ℕ) : ℝ)))) ≤
      C * Real.sqrt J *
        ((R:ℝ)^(1-(d:ℝ)/2) / (1-((2:ℝ)^(1-(d:ℝ)/2))) + ε*((R*2^N : ℕ) : ℝ)) := by
  let cost (j : ℕ) := C * (Real.sqrt J *
    (((R*2^j : ℕ) : ℝ)^(1-(d:ℝ)/2) + ε*((R*2^j : ℕ) : ℝ)))
  let accum (j : ℕ) := ∑ i ∈ range j, cost i
  have hr := rooted_dyadic_scale hd (show (0:ℝ)<R by exact_mod_cast hR)
  have hcost j : 0 ≤ cost j := by dsimp [cost]; positivity
  have hstep (j : ℕ) (_ : j < N) :
      ‖accum (j+1) - accum j‖ ≤ C * Real.sqrt J *
        ((R:ℝ)^(1-(d:ℝ)/2) * ((2:ℝ)^(1-(d:ℝ)/2))^j + (ε*R) * (2:ℝ)^j) := by
    unfold accum
    rw [sum_range_succ,add_sub_cancel_left,Real.norm_of_nonneg (hcost j)]
    unfold cost
    push_cast
    rw [(hr j).1]
    ring_nf
    rfl
  have hh := rooted_dyadic_telescope accum N (C := C*Real.sqrt J)
    (A := (R:ℝ)^(1-(d:ℝ)/2)) (B := ε*R) (by positivity) (by positivity) (by positivity)
    (hr 0).2.1.le (hr 0).2.2 hstep
  have hn : 0 ≤ accum N := sum_nonneg fun i _ => hcost i
  change accum N ≤ _
  simpa [accum,Real.norm_of_nonneg hn,mul_assoc] using hh

end LorentzMirror.Homogenization
