import LorentzMirror.Escape.Coefficient.AdmissibleBridgeLaw
import LorentzMirror.Escape.Coefficient.RegularEnvelope

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def normalizedAdmissible {d : ℕ} (hd : 0 < d) (n : ℕ) (p : ℝ) : ℝ :=
  admissibleBridgeMass hd n (cutoff p) (turnParameter d p) / ((d : ℝ)-1)^(2*(n+2)) / p

theorem regularProbability_le_geometricCorrection {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d)
    {p : ℝ} (hp : p ∈ Ioo 0 1) (n : ℕ) :
    normalizedAdmissible h₀ n p ≤ regularProbability h₀ p n / p ∧
      regularProbability h₀ p n / p ≤ normalizedAdmissible h₀ n p *
        (crossingWeight d p / straightWeight d p ^ 2)^((n+2)^2) := by
  classical
  let t := turnParameter d p
  let D := ((d : ℝ)-1)^(2*(n+2))
  let C := crossingWeight d p / straightWeight d p^2
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := pow_pos (by linarith) _
  obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
  have ht' : t ≤ 1 := htp.trans hp.2.le
  have hh : 0 < straightWeight d p := by
    rw [straightWeight_eq_one_sub_turnParameter (by omega : 2 ≤ d)]
    linarith [hp.2]
  have hC : 1 ≤ C := crossing_over_straight_ge_one hd hp
  let w := fun b : PhysicalWord h₀ n => wordMass t b.first * wordMass t b.second
  let f := fun b : PhysicalWord h₀ n => if b.schedule.period ≤ cutoff p then w b/D else 0
  let g := fun b : PhysicalWord h₀ n => f b * C^b.schedule.crossingSites.card
  have hw (b : PhysicalWord h₀ n) : 0 ≤ w b :=
    mul_nonneg (wordMass_nonneg ht.le ht' _) (wordMass_nonneg ht.le ht' _)
  have hs := (rawBridgeWord_mass_hasSum h₀ ht ht' n).summable.comp_injective PhysicalWord.toRaw_injective
  change Summable w at hs
  have hf₀ (b : PhysicalWord h₀ n) : 0 ≤ f b := by unfold f; split; exact div_nonneg (hw b) hD.le; exact le_rfl
  have hf : Summable f := Summable.of_nonneg_of_le hf₀
    (fun b => by unfold f; split; rfl; exact div_nonneg (hw b) hD.le) (hs.div_const D)
  have hfg (b : PhysicalWord h₀ n) : f b ≤ g b :=
    le_mul_of_one_le_right (hf₀ b) (one_le_pow₀ hC)
  have hdom (b : PhysicalWord h₀ n) : g b ≤ f b * C^((n+2)^2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC b.crossingCount_le) (hf₀ b)
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun b => (hf₀ b).trans (hfg b)) hdom (hf.mul_right _)
  have hlow := hf.tsum_le_tsum hfg hg
  have hhigh := hg.tsum_le_tsum hdom (hf.mul_right (C^((n+2)^2)))
  rw [tsum_mul_right] at hhigh
  have sumeq : (∑' b, f b) = admissibleBridgeMass h₀ n (cutoff p) t / D := by
    rw [admissibleBridgeMass_eq_wordSum]
    simp only [f,← tsum_div_const]
    apply tsum_congr
    intro b
    split <;> simp [w]
  have sumphys : (∑' b, g b) = regularProbability h₀ p n := by
    rw [regularProbability_eq_wordSum h₀ (by omega) ⟨hp.1.le,hp.2.le⟩ hh.ne']
    apply tsum_congr
    intro b
    unfold g f
    split <;> simp [w,t,D,C]
  rw [sumeq,sumphys] at hlow hhigh
  exact ⟨div_le_div_of_nonneg_right hlow hp.1.le,
    by simpa [normalizedAdmissible,t,D,C,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      div_le_div_of_nonneg_right hhigh hp.1.le⟩

end

end LorentzMirror.Escape.Coefficient
