import LorentzMirror.Escape.Coefficient.RawBridgeLaw
import LorentzMirror.Escape.Coefficient.CrossingLimit
import LorentzMirror.Escape.Coefficient.RegularCap

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

theorem turnParameter_pos_le {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) :
    0 < turnParameter d p ∧ turnParameter d p ≤ p := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (0:ℝ) < 2*(d:ℝ)-1 := by linarith
  unfold turnParameter turnWeight
  constructor
  · exact mul_pos (by linarith) (div_pos hp hb)
  · calc
      2 * ((d:ℝ)-1) * (p/(2*(d:ℝ)-1)) ≤ (2*(d:ℝ)-1) * (p/(2*(d:ℝ)-1)) := by
        gcongr
        linarith
      _ = p := by field_simp

theorem crossing_over_straight_ge_one {d : ℕ} (hd : 3 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo 0 1) : 1 ≤ crossingWeight d p / straightWeight d p ^ 2 := by
  let a := 2*(d:ℝ)-1
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 2 < a := by dsimp [a]; linarith
  have hs : straightWeight d p = (1-p) + p/a := rfl
  have hg : crossingWeight d p = (1-p) + p/(a*(a-2)) := by
    unfold crossingWeight
    congr 2
    dsimp [a]
    ring
  have hpos : 0 < 1-p := sub_pos.mpr hp.2
  have h₀ : 0 < p/a := div_pos hp.1 (by linarith)
  have hsq : 0 < straightWeight d p ^ 2 := by rw [hs]; positivity
  apply (le_div_iff₀ hsq).mpr
  rw [one_mul,hs,hg]
  have hden : 0 < a*(a-2) := mul_pos (by linarith) (by linarith)
  have hq : 1/a^2 ≤ 1/(a*(a-2)) := by
    apply one_div_le_one_div_of_le hden
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq hp.1.le
  have hconv : ((1-p)+p/a)^2 ≤ (1-p)+p*(1/a^2) := by
    have he : (1-p)+p*(1/a^2)-((1-p)+p/a)^2 = p*(1-p)*(1-1/a)^2 := by
      field_simp
      ring
    rw [← sub_nonneg,he]
    exact mul_nonneg (mul_nonneg hp.1.le hpos.le) (sq_nonneg _)
  exact hconv.trans (show _ ≤ _ by
    linarith [show p*(1/a^2) ≤ p/(a*(a-2)) from by simpa only [mul_one_div] using hmul])

theorem eventually_crossing_cap_le_two (d : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      (crossingWeight d p / straightWeight d p ^ 2) ^ (shortMarkCap p)^2 ≤ 2 := by
  have hcap : ∀ᶠ p : ℝ in 𝓝[>] 0, (↑((shortMarkCap p)^2) : ℝ) ≤ 196 * |Real.log p|^4 := by
    filter_upwards [eventually_shortMarkCap_le] with p hp
    have he := pow_le_pow_left₀ (show 0 ≤ (shortMarkCap p : ℝ) by positivity) hp 2
    push_cast
    calc
      _ ≤ (14*|Real.log p|^2)^2 := he
      _ = _ := by ring
  have h := physical_crossing_pow_limit d 196 4 (fun p => (shortMarkCap p)^2) hcap
  exact (h.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))).mono fun _ h => h.le


private theorem cutoff_mul_tsum_le {α : Type*} {F : α → ℝ} {P : α → Prop}
    [DecidablePred P] {Q : α → ℝ} (hF : Summable F) (hF₀ : 0 ≤ F)
    (hQ₀ : 0 ≤ Q) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hQ : ∀ a, Q a ≤ C) :
    (∑' a, if P a then F a / D * Q a else 0) ≤ (C/D) * ∑' a, F a := by
  let G := fun a => if P a then F a / D * Q a else 0
  have hG₀ (a : α) : 0 ≤ G a := by
    unfold G
    split
    · exact mul_nonneg (div_nonneg (hF₀ a) hD.le) (hQ₀ a)
    · exact le_rfl
  have hle (a : α) : G a ≤ (C/D) * F a := by
    unfold G
    split
    · calc
        _ ≤ (F a / D) * C := mul_le_mul_of_nonneg_left (hQ a) (div_nonneg (hF₀ a) hD.le)
        _ = _ := by ring
    · exact mul_nonneg (div_nonneg hC hD.le) (hF₀ a)
  have hg : Summable G := Summable.of_nonneg_of_le hG₀ hle (hF.mul_left _)
  rw [← tsum_mul_left]
  exact hg.tsum_le_tsum hle (hF.mul_left _)

set_option maxHeartbeats 600000 in
theorem regularProbability_le_of_crossing_bound {d n : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d)
    {p : ℝ} (hp : p ∈ Ioo 0 1) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ b : PhysicalWord h₀ n,
      (crossingWeight d p / straightWeight d p ^ 2)^b.schedule.crossingSites.card ≤ C) :
    regularProbability h₀ p n ≤ (C / ((d : ℝ)-1)^(2*(n+2))) *
      (((d : ℝ)-1) * (bridgeMoment (turnParameter d p) n / 2 * bridgeMass (turnParameter d p) n)) := by
  classical
  let a := (d : ℝ)-1
  let t := turnParameter d p
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha₀ : 0 < a := by dsimp [a]; linarith
  obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
  have ht' : t ≤ 1 := htp.trans hp.2.le
  have hh : 0 < straightWeight d p := by
    rw [straightWeight_eq_one_sub_turnParameter (by omega : 2 ≤ d)]
    linarith [hp.2]
  let w := fun b : PhysicalWord h₀ n => wordMass t b.first * wordMass t b.second
  have hw₀ (b : PhysicalWord h₀ n) : 0 ≤ w b := mul_nonneg (wordMass_nonneg ht.le ht' _) (wordMass_nonneg ht.le ht' _)
  have hew (b : PhysicalWord h₀ n) : b.toRaw.mass t = w b := rfl
  have hs := (rawBridgeWord_mass_hasSum h₀ ht ht' n).summable.comp_injective PhysicalWord.toRaw_injective
  change Summable w at hs
  let D := a^(2*(n+2))
  let Q (b : PhysicalWord h₀ n) := (crossingWeight d p / straightWeight d p ^ 2)^b.schedule.crossingSites.card
  have hD : 0 < D := pow_pos ha₀ _
  have hQ₀ : 0 ≤ Q := fun b => pow_nonneg (by linarith [crossing_over_straight_ge_one hd hp]) _
  have he : regularProbability h₀ p n =
      ∑' b : PhysicalWord h₀ n, if b.schedule.period ≤ cutoff p then w b / D * Q b else 0 :=
    regularProbability_eq_wordSum (n := n) (p := p) h₀ (by omega : 2 ≤ d) ⟨hp.1.le,hp.2.le⟩ hh.ne'
  have hsum := cutoff_mul_tsum_le (P := fun b : PhysicalWord h₀ n => b.schedule.period ≤ cutoff p)
    hs hw₀ hQ₀ hC hD hc
  have hb : (∑' b : PhysicalWord h₀ n, w b) ≤ a * (bridgeMoment t n / 2 * bridgeMass t n) :=
    physicalWord_baseMass_le h₀ ht ht' n
  rw [he]
  exact hsum.trans (mul_le_mul_of_nonneg_left hb (div_nonneg hC hD.le))

/-- The geometric majorant is applied only to the retained turn classes. -/
theorem eventually_capped_regularProbability_le {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ n : ℕ, 2*(n+2) ≤ shortMarkCap p →
      regularProbability h₀ p n / p ≤ (1/4 : ℝ)^n := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),eventually_crossing_cap_le_two d]
    with p hp hcross n hn
  let a := (d : ℝ)-1
  let t := turnParameter d p
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have ha₀ : 0 < a := by linarith
  obtain ⟨ht,htp⟩ := turnParameter_pos_le hd hp.1
  have ht' : t ≤ 1 := htp.trans hp.2.le
  have hr := crossing_over_straight_ge_one hd hp
  have hcap (b : PhysicalWord h₀ n) :
      (crossingWeight d p / straightWeight d p ^ 2)^b.schedule.crossingSites.card ≤ 2 := by
    apply (pow_le_pow_right₀ hr ?_).trans hcross
    exact b.crossingCount_le.trans (Nat.pow_le_pow_left (by omega) _)
  have hphys := regularProbability_le_of_crossing_bound hd h₀ hp 2 (by norm_num) hcap
  have hbm₀ : 0 ≤ bridgeMass t n := signedSum_nonneg ht.le ht' _ _
  have hbridge := mul_le_mul (show bridgeMoment t n / 2 ≤ 1/4 by linarith [bridgeMoment_le ht ht' n])
    (signedSum_le ht ht' (n+1) 0) hbm₀ (by norm_num : 0 ≤ (1/4 : ℝ))
  change bridgeMoment t n / 2 * bridgeMass t n ≤ _ at hbridge
  have ht₂ : bridgeMoment t n / 2 * bridgeMass t n ≤ p / 8 := by linarith
  have hbound : regularProbability h₀ p n ≤ 2/a^(2*(n+2)) * (a*(p/8)) :=
    hphys.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₂ ha₀.le) (by positivity))
  have hpow : (2:ℝ)^(2*n) ≤ a^(2*n) := pow_le_pow_left₀ (by norm_num) ha _
  have hpow' : a*(2:ℝ)^(2*n) ≤ a^(2*(n+2)) := by
    rw [show 2*(n+2)=2*n+4 by omega,pow_add]
    calc
      _ ≤ a*a^(2*n) := mul_le_mul_of_nonneg_left hpow ha₀.le
      _ ≤ a^(2*n)*a^4 := by
        rw [mul_comm a]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha₀.le _)
        simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ a by linarith) (show 1 ≤ 4 by omega)
  have hpow₂ : a ≤ (1/4 : ℝ)^n * a^(2*(n+2)) := by
    have hp' : (2:ℝ)^(2*n) * (1/4 : ℝ)^n = 1 := by
      rw [pow_mul,← mul_pow]
      norm_num
    have h := mul_le_mul_of_nonneg_right hpow' (show 0 ≤ (1/4 : ℝ)^n by positivity)
    rw [mul_assoc, hp',mul_one] at h
    simpa only [mul_comm] using h
  refine (div_le_iff₀ hp.1).mpr (hbound.trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < a^(2*(n+2)) by positivity)]
  have h := mul_le_mul_of_nonneg_right hpow₂ hp.1.le
  nlinarith [mul_nonneg ha₀.le hp.1.le]

end

end LorentzMirror.Escape.Coefficient
