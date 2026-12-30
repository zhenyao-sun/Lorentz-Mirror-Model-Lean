import LorentzMirror.Escape.Coefficient.BridgeDescriptions
import LorentzMirror.Escape.Coefficient.RegularEnvelope

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

theorem turnParameter_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (turnParameter d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (turnParameter d) := by
      unfold turnParameter turnWeight
      fun_prop
    have h0 : turnParameter d 0 = 0 := by simp [turnParameter,turnWeight]
    simpa [h0] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp
    exact (turnParameter_pos_le hd hp).1

/-- The normalized unrestricted physical bridge sum has the coefficient
obtained from the counted positive and negative compositions. -/
theorem unrestrictedPhysicalBridge_limit {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) (n : ℕ) :
    Tendsto (fun p : ℝ =>
      (∑' b : RawBridgeWord h₀ n, b.mass (turnParameter d p)) /
        ((d : ℝ)-1)^(2*(n+2)) / p)
      (𝓝[>] 0) (𝓝 (regularCoefficient d n)) := by
  have h := (unrestrictedRegularRatio_limit d n).comp (turnParameter_nhdsGT_zero hd)
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
  let t := turnParameter d p
  obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
  have ht' : t ≤ 1 := htp.trans hp.2.le
  have ht'' : t < 1 := htp.trans_lt hp.2
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (d : ℝ)-1 ≠ 0 := by linarith
  have hden : 2*(d : ℝ)-1 ≠ 0 := by linarith
  change unrestrictedRegularRatio d n t =
    (∑' b : RawBridgeWord h₀ n, b.mass t) / ((d : ℝ)-1)^(2*(n+2)) / p
  rw [(rawBridgeWord_mass_hasSum h₀ ht ht' n).tsum_eq,
    bridgeMoment_eq_descriptionLengthMass ht ht' n,descriptionLengthMass_eq t ht'' n,
    bridgeMass_eq_descriptionMass ht ht' n,descriptionMass_eq t ht'' n]
  unfold unrestrictedRegularRatio
  rw [div_pow,one_pow,← pow_mul,show 2*(n+2)=2*(n+1)+2 by omega,pow_add]
  dsimp [t,turnParameter,turnWeight]
  field_simp [hp.1.ne']

end

end LorentzMirror.Escape.Coefficient
