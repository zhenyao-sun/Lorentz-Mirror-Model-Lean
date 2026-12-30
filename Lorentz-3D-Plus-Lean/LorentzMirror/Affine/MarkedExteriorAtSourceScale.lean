import LorentzMirror.Affine.MarkedExteriorAveraging
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention.ClippedProbeScale

/-- The tagged exterior term of (38) on the original marked and cut
law at the literal source scales. Branching is the same choice as
for the finite endpoint moments. The bound is uniform in the anchor,
top height, cut rate, and search depth. -/
theorem eventually_markedExteriorFailure_at_source (d₀ : ℕ) :
    ∃ b : ℕ, Odd b ∧ 16*(3^(d₀+3)+2) ≤ b ∧ 4*(d₀+3)*(12+30*(d₀+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q rate : I), (q : ℝ) = p →
      ∀ (anchor : Site (d₀+3)) (top K cutoff : ℕ), 0 < top → 1 < cutoff →
      let sites := CutVolume.cellSites anchor (box p*b^top)
      let A := originalMarkedExteriorFailure (sites := sites) cutoff K
      let D : ℝ := (d₀+3 : ℕ)
      (∫ z, A.indicator (1 : MarkedRootSample sites → ℝ) z
          ∂cond (finiteRootLaw sites q rate) (finiteRootMarked sites)) ≤
        ((2*D-1)^3 * (2*D+1) * (2*D+2)) *
          (((2*D-1)^2 * (2*D+1))^K * p^(1/20 : ℝ)) := by
  obtain ⟨b,hodd,hsize,hgap,c,hc,hw⟩ := exists_odd_momentFullBoxWitnessBound d₀
  have hb : 0 < b := (show 0 < 16*(3^(d₀+3)+2) by positivity).trans_le hsize
  refine ⟨b,hodd,hsize,hgap,c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num),hw] with p hp hW
  intro q rate hq anchor top K cutoff htop hcut
  have hp0 : 0 < p := hp.1
  let B := box p
  let κ := -(2*Real.log p)
  haveI : NeZero B := ⟨by obtain ⟨j,hj⟩ := odd_box p; dsimp [B]; omega⟩
  have hq0 : 0 < (q : ℝ) := hq.symm ▸ hp.1
  have he : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp.1]
  have hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [he,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ hp.1.le hp.2.le 2
    norm_num at hsq ⊢
    linarith
  have htail : Real.exp (-κ) ≤ (q : ℝ)^(21/20 : ℝ) := by
    rw [he,hq,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hp.1 (by linarith [hp.2])
    norm_num
  have hL : (lineMarkQuota p : ℝ) ≤ 2*(q : ℝ)*B := by
    rw [hq]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hp0.le) (Nat.cast_nonneg B))
  have hK : (expansionSliceQuota p : ℝ) ≤ (q : ℝ)^(1/20 : ℝ)*B := by
    rw [hq]
    exact Nat.floor_le (mul_nonneg (Real.rpow_nonneg hp0.le _) (Nat.cast_nonneg B))
  have hW' : FullBoxWitnessBound anchor B b top q (lineMarkQuota p) (expansionSliceQuota p)
      (sourceTrailMarkQuota (d₀+3) p) (c*p*(B:ℝ)) (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [he,hq]
    exact hW anchor top
  have haxis : Nonempty (Fin (d₀+3)) := ⟨⟨0,by omega⟩⟩
  simpa only [hq] using fullBox_markedExteriorFailure_sourcePower (by omega : 2 ≤ d₀+3)
    haxis anchor q rate hq0 htop hb (lineMarkQuota p) (expansionSliceQuota p)
    (sourceTrailMarkQuota (d₀+3) p) K cutoff hcut (c*p*(B:ℝ)) κ hL hK hsmall htail hW'

end LorentzMirror.Affine.Raw
