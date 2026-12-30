import LorentzMirror.Homogenization.PhysicalPortAmplitudeStatement
import LorentzMirror.Homogenization.PredictionSameVariance
import LorentzMirror.Moments.SourceMomentConsequences
import LorentzMirror.Foundation.BrownianVector

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology

namespace LorentzMirror.Homogenization

open Moments Retention.ClippedProbeScale
noncomputable section

set_option maxHeartbeats 500000 in
/-- The source amplitude yields the common physical inputs of 06af,
using the proved small-density moments and escape positivity. -/
theorem commonPhysicalLimits_of_portAmplitudes (h : PhysicalPortAmplitudeLimit) :
    ∀ n : ℕ, ∃ v : ℝ → ℝ, ∀ᶠ p : ℝ in 𝓝[>] 0,
      0 ≤ v p ∧ PhysicalStoppedFourier p (by omega : 0 < n+3) (v p) ∧
      ∃ B b : ℕ, 0 < B ∧ 2 ≤ b ∧ HasOrderedEnergyLimit p B b (0 : Fin (n+3))
        (((n+3 : ℕ) : ℝ)*(environmentLaw (n+3) p).real (escapeEvent (by omega : 0 < n+3))*v p) := by
  intro n
  let d := n+3
  let hd : 0 < d := by omega
  obtain ⟨D,hD⟩ := h n
  obtain ⟨b₀,_,hb₀,hM⟩ := exists_odd_uniformCutMoment_eventually n
  let v (p : ℝ) := effectiveVariance d p ((environmentLaw d p).real (escapeEvent hd)) (D p)
  refine ⟨v,?_⟩
  filter_upwards [hD,hM,sourceEscape_positive_eventually n,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hpD hpM hpesc hp
  obtain ⟨hD₀,B,b,hB,hb,L,M,K,slope,rank,boxes,hr,hex,h28⟩ := hpD
  letI : NeZero B := ⟨hB.ne'⟩
  letI : NeZero b := ⟨by omega⟩
  let θ := (environmentLaw d p).real (escapeEvent hd)
  have hθ : 0 < θ := ENNReal.toReal_pos hpesc.ne' (measure_ne_top _ _)
  have hv : 0 ≤ v p := by
    change 0 ≤ (2*p*D p)/((d:ℝ)*θ)
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.1.le) hD₀)
      (mul_nonneg (Nat.cast_nonneg _) hθ.le)
  have hbox : 0 < box p := by obtain ⟨k,hk⟩ := odd_box p; omega
  have hb₂ : 2 ≤ b₀ := by omega
  let W := BrownianVector.law d
  have hW := BrownianVector.isStandardBrownianLaw d
  obtain ⟨hs,_,_,henergy⟩ := physicalPath_and_orderedEnergy_of_allPortAmplitudes (B := B) (b := b)
    L M K slope rank hr hbox hb₂ hb p hp.1 hp.2.le hd hpesc.ne' hpM boxes hex W hW (D p) hD₀ h28
  refine ⟨hv,hs,box p,b₀,hbox,hb₂,?_⟩
  have hcoeff : (d:ℝ)*θ*v p = 2*p*D p := by
    have hne : (d:ℝ)*θ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hθ.ne'
    change ((d:ℝ)*θ) * ((2*p*D p)/((d:ℝ)*θ)) = 2*p*D p
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hne]
  change HasOrderedEnergyLimit p (box p) b₀ (0 : Fin d) ((d:ℝ)*θ*v p)
  rw [hcoeff]
  exact henergy 0

end
end LorentzMirror.Homogenization
