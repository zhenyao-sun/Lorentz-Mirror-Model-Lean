import LorentzMirror.Escape.Coefficient.BridgeError
import LorentzMirror.Escape.Coefficient.RegularSqueeze
import LorentzMirror.Escape.Coefficient.UnrestrictedBridgeLimit
import LorentzMirror.Escape.Coefficient.CappedRegularSum

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

private theorem longBridgePhysical_rate {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) (n : ℕ) :
    Tendsto (fun p : ℝ => longBridgeMass h₀ n (cutoff p) (turnParameter d p) / p)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := 2*((d : ℝ)-1)/(2*(d : ℝ)-1)
  let k := 2*(n+2)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (by linarith) (by linarith)
  have hparam (p : ℝ) : turnParameter d p = c*p := by
    unfold turnParameter turnWeight c
    ring
  have hcap : ∀ᶠ p : ℝ in 𝓝[>] 0, k ≤ cutoff p := by
    have hlog := Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(k:ℝ)-1))
    filter_upwards [hlog,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hlog hp
    have h₁ := (cutoff_mul_bounds hp.1).1
    rw [one_div,Real.log_inv,neg_sq] at h₁
    have h₂ : p*(cutoff p : ℝ) ≤ cutoff p := by
      simpa using mul_le_mul_of_nonneg_right hp.2.le (Nat.cast_nonneg (α := ℝ) (cutoff p))
    have h₃ : (k:ℝ) ≤ cutoff p := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h₃
  let G := fun p : ℝ => 2^k * (((d:ℝ)-1)/16) *
    Real.exp (-(c*p/2) * ((cutoff p / 2-k : ℕ):ℝ))
  apply squeeze_zero' (g := G)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
    apply div_nonneg _ hp.1.le
    apply tsum_nonneg
    intro b
    split
    · exact mul_nonneg (wordMass_nonneg ht.le (htp.trans hp.2.le) _)
        (wordMass_nonneg ht.le (htp.trans hp.2.le) _)
    · exact le_rfl
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),hcap] with p hp hR
    obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
    apply (div_le_iff₀ hp.1).mpr
    have hb := longBridgeMass_le h₀ ht (htp.trans hp.2.le) hR
    refine hb.trans ?_
    have hex : Real.exp (-(turnParameter d p/2) * ((cutoff p-k : ℕ):ℝ)) ≤
        Real.exp (-(c*p/2) * ((cutoff p / 2-k : ℕ):ℝ)) := by
      rw [hparam]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (by
        exact_mod_cast Nat.sub_le_sub_right (Nat.div_le_self (cutoff p) 2) k) (neg_nonpos.mpr (div_nonneg (mul_nonneg hc.le hp.1.le) (by norm_num)))
    dsimp only [G]
    change _ ≤ 2^k * (((d:ℝ)-1)/16)*_ * p
    have ha : (0:ℝ) ≤ (d:ℝ)-1 := by linarith
    have ht₀ := ht.le
    have h1 := mul_le_mul_of_nonneg_left hex (show (0:ℝ) ≤ 2^k by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show turnParameter d p/16 ≤ p/16 by linarith) ha
    have hm := mul_le_mul h1 h2 (mul_nonneg ha (by positivity)) (by positivity)
    simpa only [mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv] using hm
  · simpa [G] using (wordLengthCutoff_decay hc k).const_mul (2^k * (((d:ℝ)-1)/16))

/-- The difference between the full independent bridge sum and the actual
geometrically admissible short words vanishes after division by p. -/
theorem discardedBridge_rate {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) (n : ℕ) :
    Tendsto (fun p : ℝ =>
      ((∑' b : RawBridgeWord h₀ n, b.mass (turnParameter d p)) -
        admissibleBridgeMass h₀ n (cutoff p) (turnParameter d p)) / p)
      (𝓝[>] 0) (𝓝 0) := by
  let C := ((d:ℝ)-1) * (((n+2:ℕ):ℝ)^2 / 8)
  have hlim : Tendsto (fun p : ℝ => C*p + longBridgeMass h₀ n (cutoff p) (turnParameter d p)/p)
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.const_mul C).add (longBridgePhysical_rate hd h₀ n)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    let t := turnParameter d p
    obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
    have ht' := htp.trans hp.2.le
    let f := fun b : RawBridgeWord h₀ n => b.mass t
    let g := {b : RawBridgeWord h₀ n | b.Admissible ∧ b.totalLength ≤ cutoff p}.indicator f
    have hf := (rawBridgeWord_mass_hasSum h₀ ht ht' n).summable
    have hf₀ (b : RawBridgeWord h₀ n) : 0 ≤ f b :=
      mul_nonneg (wordMass_nonneg ht.le ht' _) (wordMass_nonneg ht.le ht' _)
    have hle (b : RawBridgeWord h₀ n) : g b ≤ f b := by
      unfold g Set.indicator
      split
      · rfl
      · exact hf₀ b
    have hg : Summable g := Summable.of_nonneg_of_le
      (fun b => by unfold g Set.indicator; split; exact hf₀ b; exact le_rfl) hle hf
    exact div_nonneg (sub_nonneg.mpr (hg.tsum_le_tsum hle hf)) hp.1.le
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
    have ht' := htp.trans hp.2.le
    have hb := div_le_div_of_nonneg_right (bridge_discarded_mass_le (n := n) (R := cutoff p) h₀ ht ht') hp.1.le
    refine hb.trans ?_
    rw [add_div]
    apply add_le_add_left
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hh := pow_le_pow_left₀ ht.le htp 2
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (by linarith) (by positivity)
    apply (div_le_iff₀ hp.1).mpr
    calc
      _ = C * turnParameter d p ^ 2 := by dsimp [C]; ring
      _ ≤ C * p ^ 2 := mul_le_mul_of_nonneg_left hh hC
      _ = C * p * p := by ring

theorem regularProbability_ratio_limit {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) (n : ℕ) :
    Tendsto (fun p : ℝ => regularProbability h₀ p n / p)
      (𝓝[>] 0) (𝓝 (regularCoefficient d n)) := by
  have hbase := unrestrictedPhysicalBridge_limit hd h₀ n
  have herr := (discardedBridge_rate hd h₀ n).div_const (((d:ℝ)-1)^(2*(n+2)))
  have had := hbase.sub herr
  simp only [zero_div,sub_zero] at had
  have hb : Tendsto (normalizedAdmissible h₀ n) (𝓝[>] 0) (𝓝 (regularCoefficient d n)) := by
    apply had.congr
    intro p
    simp [normalizedAdmissible,div_eq_mul_inv]
    ring
  have hcorr := physical_crossing_pow_limit d (((n+2:ℕ):ℝ)^2) 0 (fun _ => (n+2)^2)
    (Eventually.of_forall fun p => by simp)
  have hu := hb.mul hcorr
  simp only [mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    exact (regularProbability_le_geometricCorrection hd h₀ hp n).1
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    exact (regularProbability_le_geometricCorrection hd h₀ hp n).2

theorem shortReturn_limit {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) :
    Tendsto (fun p : ℝ => shortReturnProbability h₀ p / p)
      (𝓝[>] 0) (𝓝 (closureConstant d)) :=
  shortReturn_limit_of_fixedClass hd h₀ (regularProbability_ratio_limit hd h₀)

end LorentzMirror.Escape.Coefficient
