import LorentzMirror.Homogenization.PhysicalFluxHeadFreezing
import LorentzMirror.Homogenization.PhysicalFluxActualCellProduct

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The physical head-to-anchor and fixed-offset estimates pass
through each genuine cell-port sum under the same multiplier. -/
theorem physicalFluxCoreHead_difference_tendsto
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space d) (ref : Port d) (a : State d) (T : ℕ → Finset (Site d))
    (ψ : Space d → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (W V : ℝ) (hW : 0 ≤ W) (hV : 0 ≤ V) (hψb : ∀ x, ‖ψ x‖ ≤ W)
    (hT : ∀ l, (ε l)^d * (T l).card ≤ V)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1)
    (F : ℕ → Site d → RootedSignedSample b d → ℝ) (hF : ∀ l q, Measurable (F l q))
    (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (hi : ∀ l q, Integrable (F l q) (rootedSignedLaw b d p (rates l)))
    (hK : ∀ l q, (∫ z, |F l q z| ∂rootedSignedLaw b d p (rates l)) ≤ K₁) :
    let μ l := rootedSignedLaw b d p (rates l)
    let f l := midpointFourierPayoff k (ε l)
    let U l := spatialAnchorValue (B := B) L M K h rank (f l) ref
    let Y l q := rootedFluxCoreHeadValue (B := B) L M K h rank (f l) (shiftState (cellOffset B q) a)
    let C₁ l := ∫⁻ z, (ENNReal.ofReal (ε l))^d * ∑ q ∈ T l,
      ENNReal.ofReal ‖(F l q z : ℂ) * (Y l q z - U l q z)‖ ∂μ l
    Tendsto C₁ atTop (𝓝 0) →
    Tendsto (fun l =>
      ((ε l)^d : ℝ) • (∫ z, Z l z * ∑ q ∈ T l,
        ψ (ε l • rootedDartPosition (.inl (shiftState (cellOffset B q) a))) * (F l q z : ℂ) * Y l q z ∂μ l) -
      ((ε l)^d : ℝ) • (∫ z, Z l z * ∑ q ∈ T l,
        ψ (ε l • realSite (cellOffset B q)) * (F l q z : ℂ) * U l q z ∂μ l)) atTop (𝓝 0) := by
  intro μ f U Y C₁ hC₁
  have ht : Tendsto (fun l => (ENNReal.ofReal W * C₁ l).toReal) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := W))).tendsto 0).comp hC₁
    simp only [Function.comp_def,mul_zero] at h
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h)
  have he : Tendsto (fun l => V * ((C : ℝ) * ‖rootedDartPosition (.inl a)‖ * ε l) * K₁) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (((hlim.const_mul ((C : ℝ) *
      ‖rootedDartPosition (.inl a)‖)).const_mul V).mul_const K₁)
  apply squeeze_zero_norm' _ (by simpa only [zero_add] using ht.add he)
  filter_upwards [hC₁.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with l hl
  exact physicalFluxCoreHead_freezing_error_le (B := B) L M K h p rank (rates l) (ε l) (hε l) k ref a
    (T l) ψ C hψ W V hW hV hψb (hT l) (Z l) (hZ l) (hZb l) (F l) (hF l)
    K₁ hK₁ (hi l) (hK l) hl.ne

end LorentzMirror.Homogenization
