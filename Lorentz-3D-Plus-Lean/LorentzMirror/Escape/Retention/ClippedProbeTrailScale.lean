import LorentzMirror.Escape.Retention.PhysicalTrailMarkBound
import LorentzMirror.Escape.Retention.ClippedProbeLogScales

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal Topology

/-- Allowing any of the 2d signed departures at a marked arrival gives
this dimension-dependent constant in the local trail quota. -/
def trailBranchFactor (d : ℕ) : ℝ := (2*(d:ℝ))^d

def trailEncounterConstant (d : ℕ) : ℝ := d*(12*trailBranchFactor d+1)

/-- The number of directed bonds in a triple cell grows at most
exponentially in the logarithmic density, uniformly in the cell. -/
theorem tripleCellCapacity_le_exp_log (d B N : ℕ) {H p : ℝ} (hp : 0 < p)
    (hH2 : 2 ≤ H) (hlog : H = -Real.log p) (hB : p*(B:ℝ) ≤ 4*H^4)
    (hN : N ≤ 2*d*(3*B)^d) :
    (N:ℝ) ≤ Real.exp (((10*d:ℕ):ℝ)*H) := by
  have h4 : (4:ℝ) ≤ Real.exp (2*H) := by linarith [Real.add_one_le_exp (2*H)]
  have h3 : (3:ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
  have hpow : H^4 ≤ (Real.exp H)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp H]) _
  have hp' : p*Real.exp H = 1 := by
    rw [hlog,Real.exp_neg,Real.exp_log hp]
    exact mul_inv_cancel₀ hp.ne'
  have hB' : (B:ℝ) ≤ Real.exp (7*H) := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ 4*H^4 := hB
      _ ≤ Real.exp (2*H)*(Real.exp H)^4 := mul_le_mul h4 hpow (by positivity) (by positivity)
      _ = Real.exp (6*H) := by
        rw [← Real.exp_nat_mul,← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [show 7*H = H+6*H by ring,Real.exp_add,← mul_assoc,hp',one_mul]
  have hd : (2*(d:ℝ)) ≤ Real.exp (2*d*H) := by
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ H by linarith) (show 0 ≤ 2*(d:ℝ) by positivity)
    linarith [Real.add_one_le_exp (2*d*H)]
  calc
    (N:ℝ) ≤ (2*d)*(3*(B:ℝ))^d := by exact_mod_cast hN
    _ ≤ Real.exp (2*d*H)*(Real.exp H*Real.exp (7*H))^d := by
      exact mul_le_mul hd (pow_le_pow_left₀ (by positivity)
        (mul_le_mul h3 hB' (by positivity) (by positivity)) _) (by positivity) (by positivity)
    _ = Real.exp (((10*d:ℕ):ℝ)*H) := by
      rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
      push_cast
      congr 1
      ring

private theorem trailStart_count_le (d B N : ℕ) {H p : ℝ} (hp : 0 < p)
    (hH : ((10*d : ℕ):ℝ)+2 ≤ H) (hlog : H = -Real.log p)
    (hB : p*(B:ℝ) ≤ 4*H^4) (hm : H^4 ≤ p*(B:ℝ))
    (hN : N ≤ 2*d*(3*B)^d) :
    (N:ℝ) ≤ Real.exp (p*(B:ℝ)) := by
  have hH2 : 2 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) (10*d)]
  have hlogN : (((10*d:ℕ):ℝ))*H ≤ p*(B:ℝ) := by
    have hle : ((10*d:ℕ):ℝ)*H ≤ H*H :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hquad : H*H ≤ H^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ H) 2
      nlinarith only [h,sq_nonneg (H^2-1),mul_nonneg (show 0 ≤ H^2-1 by nlinarith) (sq_nonneg H)]
    exact hle.trans (hquad.trans hm)
  exact (tripleCellCapacity_le_exp_log d B N hp hH2 hlog hB hN).trans
    (Real.exp_le_exp.mpr hlogN)

/-- The local first-test exception for the trail part. The bound is
uniform in the chosen start set within the directed-bond capacity of
a triple cell. It counts all physical bond-simple trails of the given
length that transmit straight at blanks. -/
theorem measure_excessTrailEncounters_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p in 𝓝[>] 0, ∀ starts : Finset (State d),
      starts.card ≤ 2*d*(3*box p)^d →
      markedEnvironmentLaw d p {η | ∃ m ≤ box p+1, ∃ trail : LinkedBondTrail d m,
        trail.state 0 ∈ starts ∧ trailEncounterConstant d*p*(box p:ℝ) <
          ((trail.markedTimes η m).card:ℝ) ∧
        ∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
          (trail.state t.succ).2 = (trail.state t.castSucc).2} ≤
      ENNReal.ofReal (Real.exp (-p*(box p:ℝ))) := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop ((((10*d:ℕ):ℝ))+2))]
    with p hp hp1 hH starts hstarts
  change 0 < p at hp
  let B := box p
  let C := trailBranchFactor d
  let k : ℕ := ⌈6*(p*C)*(B+1)⌉₊
  have hH2 : 2 ≤ logDensity p := by linarith [Nat.cast_nonneg (α := ℝ) (10*d)]
  obtain ⟨_,_,hm,hB⟩ := room hp hp1.2.le hH2
  have hm1 : 1 ≤ p*(B:ℝ) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hH2 4
    norm_num at hpow
    linarith
  have hB1 : 1 ≤ (B:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hp1.2.le (Nat.cast_nonneg (α := ℝ) B)
    linarith
  have hC2 : 2 ≤ C := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have h := le_self_pow₀ (show (1:ℝ) ≤ 2*d by linarith) (show d ≠ 0 by omega)
    exact (show (2:ℝ) ≤ 2*d by linarith).trans h
  have hC0 : 0 ≤ C := by linarith
  have hcap : (k:ℝ) ≤ (12*C+1)*(p*(B:ℝ)) := by
    have he : (k:ℝ) < 6*(p*C)*(B+1)+1 := Nat.ceil_lt_add_one (by positivity)
    have hsmall := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 6*(p*C) by positivity)
    nlinarith only [he,hsmall,hm1]
  refine (measure_mono ?_).trans
    ((measure_exists_linkedBondTrail_marks_le starts ⟨hp.le,hp1.2.le⟩ (B+1) k).trans ?_)
  · rintro η ⟨m,hm',trail,hs,hcount,hblank⟩
    refine ⟨m,hm',trail,hs,?_ ,hblank⟩
    by_contra! he
    have hmarks := trail.markedTimes_card_le η
    have hmarks' : ((trail.markedTimes η m).card:ℝ) ≤
        (d:ℝ)*(trail.distinctMarks η m).card := by exact_mod_cast hmarks
    have hk' : ((trail.distinctMarks η m).card:ℝ) ≤ k := by exact_mod_cast he.le
    have h := mul_le_mul_of_nonneg_left (hk'.trans hcap) (Nat.cast_nonneg (α := ℝ) d)
    unfold trailEncounterConstant at hcount
    dsimp [C,B] at h
    nlinarith only [h,hcount,hmarks']
  have hmass := binomial_mark_tail (B+1) k
    (p := p*C) (by positivity) (by push_cast; exact Nat.le_ceil _)
  have hs := trailStart_count_le d B starts.card hp hH rfl (hB.trans (by nlinarith [sq_nonneg (logDensity p ^ 2)])) hm hstarts
  have hscale : p*(B:ℝ)-(p*C)*((B+1:ℕ):ℝ) ≤ -p*(B:ℝ) := by
    have he := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ p*(B:ℝ) by positivity)
    push_cast
    nlinarith only [he,mul_nonneg hp.le hC0]
  have heq : (starts.card:ℝ≥0∞) * ((2*d:ℕ):ℝ≥0∞)^(d*k) *
      ENNReal.ofReal (((B+1).choose k:ℝ)*p^k) =
      ENNReal.ofReal ((starts.card:ℝ)*(((B+1).choose k:ℝ)*(p*C)^k)) := by
    have hC : ENNReal.ofReal C = ((2*d:ℕ):ℝ≥0∞)^d := by
      rw [show C = (((2*d:ℕ):ℝ))^d by simp [C,trailBranchFactor],
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    rw [pow_mul,← hC,← ENNReal.ofReal_pow hC0,← ENNReal.ofReal_natCast starts.card,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (p*(B:ℝ))*Real.exp (-(p*C)*((B+1:ℕ):ℝ)) :=
      mul_le_mul hs hmass (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

end LorentzMirror.Retention.ClippedProbeScale
