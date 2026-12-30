import LorentzMirror.Affine.Depth
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface

open Filter Set
open LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale
open LorentzMirror.Moments
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

/-- The flag-trial quota required by (24) fits alongside the already
fixed original-law slice and trail caps on the source hierarchy. -/
theorem physicalRareRoot_budget_eventually (d b : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let K := expansionSliceQuota p
      let M := sourceTrailMarkQuota d p
      let N := B/(12*d)
      6 ≤ B ∧ 2*d*N+(2*(M+1))*K ≤ B/3+1 ∧
        2*(K : ℝ) < B ∧ (K : ℝ)+1 < B ∧
        1+Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N := by
  let A := max (trailEncounterConstant d : ℝ) 1
  let J := Fintype.card (Matching d)
  let G := 1+Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ)
  let H := max 6 ((12*(d : ℝ))*(J*G+1)+6)
  have hA : 1 ≤ A := le_max_right _ _
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hJ : 0 < (J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpw : Tendsto (fun p : ℝ => p^(1/40:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    hId.rpow_const_nhds_zero (by norm_num)
  have hζ : Tendsto spacingZeta (𝓝[>] 0) (𝓝 0) :=
    hId.rpow_const_nhds_zero (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    LorentzMirror.Affine.eventually_log_rpow_le 4 (show (0:ℝ) < 1/40 by norm_num),
    hpw.eventually_lt_const (show 0 < 1/(48*A) by positivity),
    hζ.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
    logDensity_tendsto.eventually_ge_atTop H] with p hp hmark hp40 hz hlog
  intro B K M N
  have hH : 6 ≤ logDensity p := (le_max_left ..).trans hlog
  have hpow : logDensity p ≤ logDensity p ^ 4 := by
    have hlo : (1 : ℝ) ≤ logDensity p := by linarith
    simpa using pow_le_pow_right₀ hlo (show (1 : ℕ) ≤ 4 by decide)
  have hpB := (box_mul_bounds hp.1).1
  have hB' : (6 : ℝ) ≤ B := by
    have hle : p*(B:ℝ) ≤ B := mul_le_of_le_one_left (Nat.cast_nonneg _) hp.2.le
    exact hH.trans (hpow.trans (hpB.trans hle))
  have hB : 6 ≤ B := by exact_mod_cast hB'
  have hM : (M:ℝ)+1 ≤ A*(p*(B:ℝ)+1) := by
    have hTrail : 0 ≤ trailEncounterConstant d := by unfold trailEncounterConstant trailBranchFactor; positivity
    have hM' : (M : ℝ) ≤ (trailEncounterConstant d : ℝ)*p*(B:ℝ) :=
      Nat.floor_le (mul_nonneg (mul_nonneg hTrail hp.1.le) (Nat.cast_nonneg B))
    have hAm := mul_le_mul_of_nonneg_right (le_max_left (trailEncounterConstant d : ℝ) 1)
      (mul_nonneg hp.1.le (Nat.cast_nonneg B))
    rw [mul_assoc] at hM'
    linarith [mul_add A (p*(B:ℝ)) 1]
  have hK : (K:ℝ) ≤ spacingZeta p*(B:ℝ) := Nat.floor_le (mul_nonneg (Real.rpow_nonneg hp.1.le _) (Nat.cast_nonneg B))
  have hmark' : p*(B:ℝ)+1 ≤ 4*p^(-(1/40):ℝ) := by
    have hlog' : logDensity p^4 ≤ p^(-(1/40):ℝ) := by
      norm_num [Real.rpow_natCast,abs_of_nonpos (Real.log_nonpos hp.1.le hp.2.le),logDensity] at hmark ⊢
      exact hmark
    have h1 : (1:ℝ) ≤ logDensity p ^ 4 := by linarith [hpow]
    linarith [(box_mul_bounds hp.1).2,hp.2]
  have hmζ : (M+1 : ℝ)*spacingZeta p ≤ 1/12 := by
    calc
      _ ≤ (A*(4*p^(-(1/40):ℝ)))*spacingZeta p :=
        mul_le_mul_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_left hmark' (by linarith)))
          (Real.rpow_nonneg hp.1.le _)
      _ = (4*A)*p^(1/40:ℝ) := by
        unfold spacingZeta
        rw [show A*(4*p^(-(1/40):ℝ))*p^(1/20:ℝ) =
          (4*A)*(p^(-(1/40):ℝ)*p^(1/20:ℝ)) by ring, ← Real.rpow_add hp.1]
        congr 2
        norm_num
      _ ≤ 1/12 := by
        have hu : 48*A*p^(1/40:ℝ) < 1 := by
          have hu := (lt_div_iff₀ (show 0 < 48*A by positivity)).mp hp40
          simpa only [mul_comm] using hu
        linarith
  have hslice : 2*((M:ℝ)+1)*(K:ℝ) ≤ (B:ℝ)/6 := by
    calc
      _ ≤ (2*((M:ℝ)+1))*(spacingZeta p*(B:ℝ)) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 2*(((M:ℝ)+1)*spacingZeta p)*(B:ℝ) := by ring
      _ ≤ (B:ℝ)/6 := by
        have hu := mul_le_mul_of_nonneg_right hmζ (Nat.cast_nonneg B)
        linarith
  have hNatUpper := Nat.div_mul_le_self B (12*d)
  change N*(12*d) ≤ B at hNatUpper
  have htrials : (N:ℝ)*(12*(d:ℝ)) ≤ B := by exact_mod_cast hNatUpper
  have hbudget : 2*d*N+(2*(M+1))*K ≤ B/3+1 := by
    have hq : 3*(2*d*N+(2*(M+1))*K) ≤ B := by
      exact_mod_cast (show (3:ℝ)*(2*(d:ℝ)*N+(2*((M:ℝ)+1))*K) ≤ B by
        linarith only [htrials,hslice])
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by simpa only [Nat.mul_comm] using hq)
      |>.trans (Nat.le_succ _)
  have hs : (K:ℝ) ≤ (B:ℝ)/4 :=
    hK.trans (by have hh := mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg B); linarith)
  refine ⟨hB,hbudget,by linarith,by linarith,?_⟩
  have hrem := Nat.mod_lt B (show 0 < 12*d by omega)
  have hdecomp := Nat.div_add_mod B (12*d)
  have hlN : (B:ℝ) ≤ (12*(d:ℝ))*((N:ℝ)+1) := by
    have hNat : B ≤ (12*d)*(N+1) := by
      change (12*d)*N+B%(12*d) = B at hdecomp
      rw [Nat.mul_add,Nat.mul_one]
      omega
    exact_mod_cast hNat
  have hl : p*(B:ℝ) ≤ (12*(d:ℝ))*(p*(N:ℝ)+p) := by
    convert mul_le_mul_of_nonneg_left hlN hp.1.le using 1 <;> ring
  have hlogLarge : (12*(d:ℝ))*(J*G+1)+6 ≤ logDensity p :=
    (le_max_right 6 _).trans hlog
  have hlarge : (12*(d:ℝ))*(J*G+1) ≤ p*(B:ℝ) := by linarith
  have hcost : (J:ℝ)*G ≤ p*(N:ℝ) := by
    have hu : (12*(d:ℝ))*(J*G+1) ≤ (12*(d:ℝ))*(p*(N:ℝ)+p) := hlarge.trans hl
    have hcancel := (mul_le_mul_iff_right₀ (show 0 < 12*(d:ℝ) by positivity)).mp hu
    linarith [hp.2]
  have hflag : (flagLowerMass d p).toReal = p/J := by
    rw [flagLowerMass,density_of_mem ⟨hp.1.le,hp.2.le⟩,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.1.le,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv]
  change G ≤ _
  rw [hflag,div_mul_eq_mul_div]
  exact (le_div_iff₀ hJ).mpr (by simpa only [mul_comm G (J:ℝ)] using hcost)

/-- All numerical and witness inputs to the physical rare-root
comparison hold at the very same original source parameters used in
the ordered energy and moment bounds. -/
theorem exists_odd_physicalRareRootSource_eventually (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let L := lineMarkQuota p
      let K := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let N := B/(12*(n+3))
      let h := c*p*(B:ℝ)
      let κ := -(2*Real.log p)
      0 < p ∧ 0 < density p ∧ 6 ≤ B ∧
      2*(n+3)*N+(2*(M+1))*K ≤ B/3+1 ∧
      2*(K:ℝ) < B ∧ (K:ℝ)+1 < B ∧ 0 < h ∧ 0 < κ ∧
      ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 ∧
      1+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤ (flagLowerMass (n+3) p).toReal*N ∧
      ∀ (q : Site (n+3)) top, ∀ [NeZero B],
        FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) := by
  obtain ⟨b,hodd,hsize,hgap,c,hc,hw⟩ := exists_odd_momentFullBoxWitnessBound n
  refine ⟨b,hodd,hsize,hgap,c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num),hw,
    physicalRareRoot_budget_eventually (n+3) b (by omega)] with p hp hw hbudget
  intro B L K M N h κ
  obtain ⟨hB,hN,hK,hsizeK,hcost⟩ := hbudget
  have hp1 : p ≤ 1 := by linarith [hp.2]
  have hρ : 0 < density p := by rw [density_of_mem ⟨hp.1.le,hp1⟩]; exact hp.1
  have hh : 0 < h := mul_pos (mul_pos hc hp.1) (by exact_mod_cast (by omega : 0 < B))
  have hκ : 0 < κ := by dsimp only [κ]; linarith [Real.log_neg hp.1 (by linarith [hp.2])]
  have he : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp.1]
  have hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [he,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ hp.1.le hp.2.le 2
    norm_num at hsq ⊢
    linarith
  refine ⟨hp.1,hρ,hB,hN,hK,hsizeK,hh,hκ,hsmall,hcost,?_⟩
  intro q top inst
  rw [he]
  exact hw q top

end LorentzMirror.Homogenization
