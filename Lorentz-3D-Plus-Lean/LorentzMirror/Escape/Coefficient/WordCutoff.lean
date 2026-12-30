import LorentzMirror.Escape.Coefficient.WordTail
import LorentzMirror.Escape.Coefficient.CapAsymptotics

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

/-- The exponential half-rate estimate tends to zero at the exact physical
cutoff even after reserving any fixed number of unit run lengths. -/
theorem wordLengthCutoff_decay {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun p : ℝ => Real.exp (-(c*p/2) * ((cutoff p / 2 - k : ℕ) : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
  let B : ℝ := 2 * k + 1
  let L : ℝ := 4 / c + B + 1
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-L))
  apply squeeze_zero' (g := id)
  · exact Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  · filter_upwards [hlog,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hl hp
    let M : ℕ := cutoff p / 2 - k
    have hc' : 0 < 4/c := by positivity
    have hL : 1 < L := by dsimp [L]; linarith [show 0 ≤ B by dsimp [B]; positivity]
    have hl' : 1 ≤ -Real.log p := by linarith
    have hparams : 4/c + B ≤ -Real.log p := by linarith [hl]
    have h₁ := mul_le_mul_of_nonneg_right hparams (show 0 ≤ -Real.log p by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ B by dsimp [B]; positivity)
    have hsq : (4/c)*(-Real.log p) + B ≤ (Real.log p)^2 := by nlinarith
    have hM : cutoff p ≤ 2*M + (2*k+1) := by
      dsimp [M]
      omega
    have hM' : (cutoff p : ℝ) ≤ 2 * (M : ℝ) + B := by dsimp [B]; exact_mod_cast hM
    have hpc := mul_le_mul_of_nonneg_left hM' hp.1.le
    have hpb := mul_le_mul_of_nonneg_right hp.2.le (show 0 ≤ B by dsimp [B]; positivity)
    have hcut := (cutoff_mul_bounds hp.1).1
    rw [one_div, Real.log_inv, neg_sq] at hcut
    have ht : (4/c)*(-Real.log p) ≤ 2*p*M := by nlinarith
    have hco := mul_le_mul_of_nonneg_left ht (show 0 ≤ c/4 by positivity)
    have hs : c/4 * (4/c) = 1 := by field_simp
    rw [← mul_assoc,hs,one_mul] at hco
    change Real.exp (-(c*p/2) * (M : ℝ)) ≤ p
    calc
      _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr (by nlinarith [hco])
      _ = p := Real.exp_log hp.1
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

end LorentzMirror.Escape.Coefficient
