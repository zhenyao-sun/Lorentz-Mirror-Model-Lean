import LorentzMirror.Affine.SourceEnergyIdentification
import LorentzMirror.Affine.SourceBudgetPowers

open Filter Set
open scoped Classical Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

noncomputable section

/-- Scalar power bounds for the common fourth-moment and depth factors. -/
private theorem eventually_budget_factors (d b : ℕ) (s c ε : ℝ)
    (hd : 3 ≤ d) (hs : 0 < s) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hε : 0 < ε) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let K := Affine.depth c p
      let B := box p
      sourceFourthBudget d B b p ≤ C₁*p^(-ε) ∧
      ((K : ℝ)+1)^4 ≤ C₂*p^(-ε) ∧
      (projectedCellCosts d (lineMarkQuota p) (s*p*(B:ℝ))).1 ≤ C₃*p^(-ε) := by
  let D : ℝ := d
  let a : ℝ := 4+(2*3^d : ℕ)*2
  let f := 2*(b : ℝ)^2
  let C := 2*D*(f+2)^4+128*D*a*(b : ℝ)^4*f^4
  let J := 48+6912*D^2/s^2
  have hC : 0 ≤ C := by dsimp [C,D,a,f]; positivity
  have hJ : 0 ≤ J := by dsimp [J,D]; positivity
  refine ⟨C*4^4,2^4,J*4^2,by positivity,by norm_num,by positivity,?_⟩
  filter_upwards [eventually_source_mark_poly 4 ε hε,eventually_source_mark_poly 2 ε hε,
    Affine.eventually_log_rpow_le 4 hε,logDensity_tendsto.eventually_ge_atTop 1,
    Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hM4 hM2 hlog hH hp
  intro K B
  have hp0 := hp.1
  have hm0 : 0 ≤ p*(B:ℝ) := by positivity
  have hm : 1 ≤ p*(B:ℝ) := (one_le_pow₀ hH).trans (box_mul_bounds hp.1).1
  have hL : (lineMarkQuota p : ℝ) ≤ 2*(p*(B : ℝ)) := by
    unfold lineMarkQuota
    rw [mul_assoc]
    exact Nat.floor_le (by positivity)
  have hK : (K : ℝ) ≤ logDensity p :=
    (Nat.floor_le (show 0 ≤ c*logDensity p by positivity)).trans
      (mul_le_of_le_one_left (by linarith) hc1)
  have hK4 : ((K : ℝ)+1)^4 ≤ (2*logDensity p)^4 := by
    gcongr
    linarith
  rw [mul_pow] at hK4
  have hlog4 : logDensity p^4 ≤ p^(-ε) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,Real.rpow_natCast] at hlog
    simpa only [logDensity,abs_of_nonpos (Real.log_nonpos hp.1.le hp.2.le)] using hlog
  refine ⟨(sourceFourthBudget_le d B b p hp.1 hp.2.le).trans ?_,
    hK4.trans (mul_le_mul_of_nonneg_left hlog4 (by norm_num)),?_⟩
  · rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left hM4 hC
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+3 := ⟨d-3,by omega⟩
    apply (sourceResidualMultiplier_le n B (lineMarkQuota p) s p hs hm hL).trans
    calc
      _ ≤ J*(p*(B : ℝ)+1)^2 := by dsimp only [J,D]; gcongr; linarith
      _ ≤ _ := by rw [mul_assoc J]; exact mul_le_mul_of_nonneg_left hM2 hJ

/-- In the range used by the weighted route estimate, the chronological
replay mass is bounded by a fixed positive power of density. -/
private theorem eventually_source_replay_power (d : ℕ) (c : ℝ) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hgap : c*Real.log ((2*(d : ℝ)+1)^3) < 1/80) :
    ∃ C ≥ 0, ∀ᶠ p : ℝ in 𝓝[>] 0, sourceReplayBudget d (Affine.depth c p) p ≤ C*p^(3/80 : ℝ) := by
  let D : ℝ := d
  let A := (D+1)*(1+2*D)^2+(1+2*D)+1
  let B := (2*D+1)*(2*D+2)
  let C := (2*D-1)^3*(2*D+1)*(2*D+2)
  let G := (2*D+1)^3
  have hD : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC : 0 ≤ C := by
    dsimp [C,D]
    have h : 0 ≤ 2*(d : ℝ)-1 := by linarith
    positivity
  have hG : 1 ≤ G := by apply one_le_pow₀; dsimp [D]; linarith
  refine ⟨A+B+C,by dsimp [A,B,D]; positivity,?_⟩
  have hpower := Affine.eventually_exploration_power (c := c) (C := G)
    (beta := 1/20) (gamma := 3/80) 0 hc hG (by dsimp [G,D]; linarith)
  filter_upwards [hpower,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hpow hp
  have hh := sourceReplayBudget_le d (Affine.depth c p) (by omega) p (mem_Ioi.mp hp).le
  refine hh.trans ?_
  rw [mul_assoc]
  have hn : 0 ≤ A+B+C := by dsimp [A,B,D]; positivity
  apply mul_le_mul_of_nonneg_left _ hn
  simpa only [Real.rpow_zero,mul_one] using hpow

private theorem sqrt_pair_power {p a b x y A B : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ≤ A*p^a) (hy : y ≤ B*p^b) :
    √x*√y ≤ (√A*√B)*p^((a+b)/2) := by
  calc
    _ ≤ √(A*p^a)*√(B*p^b) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hA,Real.sqrt_mul hB,
        show √A*√(p^a)*(√B*√(p^b)) = (√A*√B)*(√(p^a)*√(p^b)) by ring,
        ← Real.sqrt_mul (Real.rpow_nonneg hp.le _),← Real.rpow_add hp,Real.sqrt_eq_rpow (p^(a+b)),
        ← Real.rpow_mul hp.le]
      congr 2
      ring

set_option maxHeartbeats 1700000 in
/-- Absorb the explicit scalar error of the checked ordered energy
comparison into a single strictly positive density power. -/
theorem eventually_source_rootBudget_power (d b : ℕ) (hd : 3 ≤ d)
    (s c γ T U : ℝ) (hs : 0 < s) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ : 0 < γ) (hgap : γ < 1/80-c*Real.log ((2*(d : ℝ)+1)^3))
    (hT : 0 ≤ T) (hU : 0 ≤ U) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let K := Affine.depth c p
      let k := (d : ℝ)*diluteVariance d
      let A := (projectedCellCosts d (lineMarkQuota p) (s*p*(B:ℝ))).1
      let E := sourceTrialError d B b K p + sourceIdealBias d K p
      let V := 4*(A*sourceResidualError d B b K p+T*p+U*p^γ)
      E/√k+2*√V ≤ C*p^α := by
  let D : ℝ := d
  let decay := c*Real.log D/2
  let δ := min (1/100 : ℝ) (min γ (decay/2))
  let ε := δ/4
  have hD : (3 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hdecay : 0 < decay := by dsimp [decay]; exact div_pos (mul_pos hc (Real.log_pos (by linarith))) (by norm_num)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hγ (by positivity))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ₁ : δ ≤ 1/100 := min_le_left _ _
  have hδγ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hδdecay : δ ≤ decay/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hgap' : c*Real.log ((2*D+1)^3) < 1/80 := by dsimp [D]; linarith
  obtain ⟨C₁,C₂,C₃,hC₁,hC₂,hC₃,hfac⟩ := eventually_budget_factors d b s c ε hd hs hc.le hc1 hε
  obtain ⟨R,hR,hr⟩ := eventually_source_replay_power d c hd hc.le hgap'
  let ρ : ℝ := 1/(2*D-1)
  let q := (√D)⁻¹
  let F := 2+1/(1-D*ρ^2)
  have hρ : D*ρ^2 < 1 := by
    dsimp [ρ]
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_iff₀ (sq_pos_of_pos (by linarith)),one_mul]
    nlinarith only [hD,sq_nonneg (D-2)]
  have hF : 0 ≤ F := add_nonneg (by norm_num) (one_div_nonneg.mpr (sub_nonneg.mpr hρ.le))
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hq1 : q < 1 := by
    have hsD := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) < D by linarith)
    rw [Real.sqrt_one] at hsD
    exact inv_lt_one_of_one_lt₀ hsD
  let L := (Fintype.card (Port d) : ℝ)^2*(3 : ℝ)^4*5^5
  let X := 2*(D*136*C₂*C₁+2*L*C₂)
  let Y := 16*D^3*C₂*C₁
  let Z := D^2*F*D^(1/2 : ℝ)
  let W := (1/(D-1)+2*D*(F/(1-q)))*D^(1/2 : ℝ)
  let Ce := √R*√X+W+1
  let Cv := 4*(C₃*(Z+√R*√Y)+T+U)
  let k := D*diluteVariance d
  have hk : 0 < k := by
    dsimp [k,diluteVariance,D]
    exact mul_pos (by simpa [D] using hD0)
      (div_pos (by dsimp [D] at hD; linarith) (mul_pos (by simpa [D] using hD0) (by dsimp [D] at hD; linarith)))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hW : 0 ≤ W := by
    dsimp [W]
    have ha : 0 ≤ D-1 := by linarith
    have hb : 0 ≤ 1-q := by linarith
    positivity
  have hX : 0 ≤ X := by dsimp [X,L]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  refine ⟨Ce/√k+2*√Cv,δ/2,by positivity,by positivity,by linarith,?_⟩
  filter_upwards [hfac,hr,Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hfac hr hp
  intro B K k' A E V
  have hp0 := hp.1
  have hmono {a b : ℝ} (hab : a ≤ b) : p^b ≤ p^a :=
    Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2.le hab
  have hpε : 1 ≤ p^(-ε) := by simpa using hmono (show -ε ≤ 0 by linarith)
  have hp2ε : p^(-ε) ≤ p^(-2*ε) := hmono (by linarith)
  have hpδ : p ≤ p^δ := by simpa using hmono (show δ ≤ 1 by linarith)
  obtain ⟨hQ,hK,hA⟩ := hfac
  let J := ((K : ℝ)+1)^4
  let Q := sourceFourthBudget d B b p
  have hK4 : (K : ℝ)^4 ≤ J := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hJ1 : 1 ≤ J := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hQ0 : 0 ≤ Q := by dsimp [Q,sourceFourthBudget]; positivity
  have hJQ : J*Q ≤ (C₂*C₁)*p^(-2*ε) := by
    calc
      _ ≤ (C₂*p^(-ε))*(C₁*p^(-ε)) := mul_le_mul hK hQ hQ0 (by positivity)
      _ = _ := by
        rw [show (C₂*p^(-ε))*(C₁*p^(-ε)) = (C₂*C₁)*(p^(-ε)*p^(-ε)) by ring,
          ← Real.rpow_add hp.1]
        congr 1
        ring
  have hTrial : 2*(D*(8+128*(K : ℝ)^4)*Q+L*((K : ℝ)^4+1)) ≤ X*p^(-2*ε) := by
    have h₁ : D*(8+128*(K : ℝ)^4)*Q ≤ D*136*(C₂*C₁)*p^(-2*ε) := by
      have hh : 8+128*(K : ℝ)^4 ≤ 136*J := by linarith only [hK4,hJ1]
      calc
        _ ≤ D*(136*J)*Q := by gcongr
        _ ≤ _ := by rw [show D*(136*J)*Q = D*136*(J*Q) by ring,mul_assoc (D*136)]
                    exact mul_le_mul_of_nonneg_left hJQ (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hp2ε hC₂)) (show 0 ≤ 2*L by positivity)
    have h₃ : L*((K : ℝ)^4+1) ≤ 2*L*J := by
      have hh : (K : ℝ)^4+1 ≤ 2*J := by linarith only [hK4,hJ1]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ L by positivity)]
    dsimp only [X]
    nlinarith only [h₁,h₂,h₃]
  have hRes : 8*D^3*(((K : ℝ)+1)^4+(K : ℝ)^4)*Q ≤ Y*p^(-2*ε) := by
    calc
      _ ≤ 8*D^3*(2*J)*Q := by gcongr; linarith
      _ ≤ _ := by rw [show 8*D^3*(2*J)*Q = (16*D^3)*(J*Q) by ring]; dsimp only [Y]; rw [show 16*D^3*C₂*C₁ = (16*D^3)*(C₂*C₁) by ring,mul_assoc (16*D^3)]
                  exact mul_le_mul_of_nonneg_left hJQ (by positivity : 0 ≤ 16*D^3)
  let a := ((3/80 : ℝ)-2*ε)/2
  have ha : δ ≤ a-ε := by dsimp [a,ε]; linarith
  have htrialBudget : sourceTrialError d B b K p ≤ (√R*√X)*p^δ := by
    apply (show sourceTrialError d B b K p ≤ (√R*√X)*p^a from ?_).trans
      (mul_le_mul_of_nonneg_left (hmono (show δ ≤ a by linarith)) (by positivity))
    have h := sqrt_pair_power hp.1 hR hX hr hTrial
    dsimp only [a,sourceTrialError,D,L,Q] at h ⊢
    convert h using 2 <;> ring
  have hq := sourceIdealCutoff_le hd (c := c) hp.1
  have hcut : q^K ≤ D^(1/2 : ℝ)*p^decay := hq
  have hqeq : 1/D = q*q := by
    dsimp [q]
    rw [← mul_inv,(Real.mul_self_sqrt hD0.le),one_div]
  have hgeom : 1/D^K ≤ q^K := by
    rw [← one_pow K,← div_pow,hqeq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hq0 hq1.le) _
  have hidealR : D^2*(F/D^K) ≤ Z*p^decay := by
    calc
      _ = (D^2*F)*(1/D^K) := by ring
      _ ≤ (D^2*F)*(D^(1/2 : ℝ)*p^decay) :=
        mul_le_mul_of_nonneg_left (hgeom.trans hcut) (by positivity)
      _ = _ := by dsimp [Z]; ring
  have hresBudget : sourceResidualError d B b K p ≤ Z*p^decay+(√R*√Y)*p^a := by
    unfold sourceResidualError
    have h := sqrt_pair_power hp.1 hR hY hr hRes
    exact add_le_add hidealR (by simpa only [a,sub_eq_add_neg,neg_mul,D,Q] using h)
  have hWeighted : A*sourceResidualError d B b K p ≤ (C₃*(Z+√R*√Y))*p^δ := by
    have hRes0 := sourceResidualError_nonneg d B b K hd p
    calc
      _ ≤ (C₃*p^(-ε))*(Z*p^decay+(√R*√Y)*p^a) :=
        mul_le_mul hA hresBudget hRes0 (by positivity)
      _ = C₃*(Z*p^(decay-ε)+(√R*√Y)*p^(a-ε)) := by
        rw [show decay-ε = -ε+decay by ring,show a-ε = -ε+a by ring,Real.rpow_add hp.1,Real.rpow_add hp.1]
        ring
      _ ≤ _ := by
        rw [mul_assoc C₃,add_mul]
        apply mul_le_mul_of_nonneg_left _ hC₃
        exact add_le_add (mul_le_mul_of_nonneg_left (hmono (by dsimp [ε]; linarith)) hZ)
          (mul_le_mul_of_nonneg_left (hmono ha) (by positivity))
  have hideal : sourceIdealBias d K p ≤ (W+1)*p^δ := by
    have hCoeff : 0 ≤ 1/(D-1)+2*D*(F/(1-q)) := by
      have h₁ : 0 ≤ D-1 := by linarith
      have h₂ : 0 ≤ 1-q := by linarith
      positivity
    calc
      _ ≤ W*p^decay+p := by
        unfold sourceIdealBias
        rw [show W*p^decay = (1/(D-1)+2*D*(F/(1-q)))*(D^(1/2 : ℝ)*p^decay) by dsimp [W]; ring]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hcut hCoeff) _
      _ ≤ _ := by rw [add_mul,one_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hmono (by linarith)) hW) hpδ
  have hE : E ≤ Ce*p^δ := by dsimp [E,Ce]; nlinarith only [htrialBudget,hideal]
  have hV : V ≤ Cv*p^δ := by
    have hT' := mul_le_mul_of_nonneg_left hpδ hT
    have hU' := mul_le_mul_of_nonneg_left (hmono hδγ) hU
    dsimp only [V,Cv]
    nlinarith only [hWeighted,hT',hU']
  calc
    _ ≤ (Ce*p^δ)/√k + 2*√(Cv*p^δ) :=
      add_le_add (div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (by norm_num))
    _ ≤ _ := by
      rw [Real.sqrt_mul hCv,Real.sqrt_eq_rpow (p^δ),← Real.rpow_mul hp.1.le,
        show δ*(1/2) = δ/2 by ring]
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono (show δ/2 ≤ δ by linarith)) hCe)
        (Real.sqrt_nonneg k)
      calc
        _ ≤ (Ce*p^(δ/2))/√k + 2*(√Cv*p^(δ/2)) := add_le_add_left h _
        _ = _ := by ring


end
end LorentzMirror.Affine.Raw
