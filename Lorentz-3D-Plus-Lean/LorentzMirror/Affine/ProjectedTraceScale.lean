import LorentzMirror.Affine.SourceProjectedTrace

open Filter
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale

/-- The explicit ordered trace budget is bounded by the source
`m^5 / B^(d-1)` cost. The constants are independent of density
and the finite-box height. -/
theorem sourceTraceOrderedBound_le_geometric (n b : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (B L K : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      1 ≤ p*(B:ℝ) → (L:ℝ) ≤ 2*(p*(B:ℝ)) → 4*K ≤ B →
      sourceTraceOrderedBound n B b L K (s*p*(B:ℝ)) p ≤
        T * (p*(B:ℝ))^5 / (B:ℝ)^(n+2) := by
  let d : ℝ := (n+3 : ℕ)
  let F := projectedCellFactor n b
  let A₀ : ℝ := 8*2*3 + 128*d^2*2*3^3/s^2
  let Q₀ : ℝ := 8*2 + 128*d^2*2*3^2/s^2
  let C₀ : ℝ := 2*(1+4*(2*d)*A₀)
  let H₀ : ℝ := 2*F*(10*Q₀+20)
  let a : ℝ := 4 + (2*3^(n+3) : ℕ)*2
  let J₀ : ℝ := (2*(b:ℝ)^2+2)^2*(2*d) + 16*d*(2*(b:ℝ)^2)^2*(2*a*(b:ℝ)^2)
  have hF : 0 ≤ F := by dsimp [F,projectedCellFactor]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀,d]; positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀,d]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,d]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀,d,a]; positivity
  refine ⟨C₀*H₀*J₀,by positivity,?_⟩
  intro B L K p hp hp1 hm₁ hL hK
  let m := p*(B:ℝ)
  let slope := s*p*(B:ℝ)
  let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
  let A := (projectedCellCosts (n+3) L slope).1
  let Q := (projectedCellCosts (n+3) L slope).2
  let C := 2*(1+4*((2*(n+3) : ℕ) : ℝ)*A)
  let H := F*((10*Q+20)/face)
  let W := 2*b*B
  let short := (p*(((W*b : ℕ) : ℝ)+2))^2
  let long := (2*p)^2 * (4*d * (((W*b : ℕ) : ℝ)^2 * (2*a*(b : ℝ)^2*(p^2)^2)))
  have hm : 0 < m := by dsimp [m]; linarith
  have hm₁' : 1 ≤ m := hm₁
  have hL' : (L:ℝ)+1 ≤ 3*m := by linarith
  have hB : 0 < (B:ℝ) := (mul_pos_iff_of_pos_left hp).mp hm
  have he : slope = s*m := by dsimp [slope,m]; ring
  have hsl : 0 < slope := by rw [he]; exact mul_pos hs hm
  have hA : A ≤ A₀*m^2 := by
    calc
      A ≤ 8*(2*m)*(3*m)+128*d^2*(2*m)*(3*m)^3/slope^2 := by
        dsimp [A,projectedCellCosts,d]
        gcongr
      _ = A₀*m^2 := by
        rw [he]
        dsimp [A₀]
        field_simp [hs.ne',hm.ne']
  have hQ : Q ≤ Q₀*m := by
    calc
      Q ≤ 8*(2*m)+128*d^2*(2*m)*(3*m)^2/slope^2 := by
        dsimp [Q,projectedCellCosts,d]
        gcongr
      _ = Q₀*m := by
        rw [he]
        dsimp [Q₀]
        field_simp [hs.ne',hm.ne']
  have hface : (B:ℝ)^(n+2)/2 ≤ face := by
    have hpow : B^(n+3-1) = B*B^(n+1) := by
      rw [show n+3-1 = (n+1)+1 by omega,pow_succ']
    have hle : 2*(K*B^(n+3-2)) ≤ B^(n+3-1) := by
      rw [hpow,show n+3-2 = n+1 by omega,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hK' : 4*(K:ℝ) ≤ B := by exact_mod_cast hK
    dsimp only [face]
    rw [Nat.cast_sub hle,hpow,show n+3-2 = n+1 by omega,show n+2 = (n+1)+1 by omega,pow_succ']
    push_cast
    have hh := mul_nonneg (show 0 ≤ (B:ℝ)/2-2*K by linarith) (show 0 ≤ (B:ℝ)^(n+1) by positivity)
    nlinarith only [hh]
  have hface' : 0 < (face:ℝ) := (by positivity : 0 < (B:ℝ)^(n+2)/2).trans_le hface
  have hC : C ≤ C₀*m^2 := by
    have hd : (0:ℝ) ≤ 4*(2*d) := by dsimp [d]; positivity
    have h1 := one_le_pow₀ hm₁' (n := 2)
    dsimp only [C]
    rw [Nat.cast_mul]
    change 2*(1+4*(2*d)*A) ≤ _
    dsimp only [C₀]
    nlinarith only [h1,mul_le_mul_of_nonneg_left hA hd]
  have hH : H ≤ H₀*m/(B:ℝ)^(n+2) := by
    have hQ' : 10*Q+20 ≤ (10*Q₀+20)*m := by linarith only [hQ,hm₁']
    calc
      H ≤ F*(((10*Q₀+20)*m)/((B:ℝ)^(n+2)/2)) := by
        apply mul_le_mul_of_nonneg_left _ hF
        exact div_le_div₀ (by positivity) hQ' (by positivity) hface
      _ = _ := by dsimp [H₀]; ring
  have hshort : short ≤ (2*(b:ℝ)^2+2)^2*m^2 := by
    have hW : p*(((W*b : ℕ) : ℝ)+2) ≤ (2*(b:ℝ)^2+2)*m := by
      dsimp [W,m]
      push_cast
      linarith only [show p ≤ m from hp1.trans hm₁']
    exact (pow_le_pow_left₀ (by positivity) hW 2).trans_eq (by rw [mul_pow])
  have hlong : long/p ≤ 16*d*(2*(b:ℝ)^2)^2*(2*a*(b:ℝ)^2)*m^2 := by
    have hp3 : p^3 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hp1 3
    have h := mul_le_mul_of_nonneg_left hp3
      (show 0 ≤ 16*d*(2*(b:ℝ)^2)^2*(2*a*(b:ℝ)^2)*m^2 by dsimp [d,a]; positivity)
    calc
      long/p = (16*d*(2*(b:ℝ)^2)^2*(2*a*(b:ℝ)^2)*m^2)*p^3 := by
        dsimp [long,W,m]
        push_cast
        field_simp [hp.ne']
        ring
      _ ≤ _ := by simpa only [mul_one] using h
  have hJ : (short*(2*d*p)+long)/p ≤ J₀*m^2 := by
    rw [add_div,show short*(2*d*p)/p = short*(2*d) by field_simp [hp.ne']]
    have hh := mul_le_mul_of_nonneg_right hshort (show 0 ≤ 2*d by dsimp [d]; positivity)
    dsimp only [J₀]
    nlinarith only [hh,hlong]
  have h0 : 0 ≤ C := by dsimp [C,A,projectedCellCosts]; positivity
  have h1 : 0 ≤ H := by dsimp [H,Q,projectedCellCosts]; positivity
  have h2 : 0 ≤ (short*(2*d*p)+long)/p := by dsimp [short,long,d,a]; positivity
  change C*H*((short*(2*d*p)+long)/p) ≤ _
  calc
    _ ≤ (C₀*m^2)*(H₀*m/(B:ℝ)^(n+2))*(J₀*m^2) :=
      mul_le_mul (mul_le_mul hC hH h1 (by positivity)) hJ h2 (by positivity)
    _ = _ := by ring

/-- The `m^5 / B^(d-1)` error is at most a constant times `p`
in every allowed dimension at the original least odd box scale. -/
theorem sourceTraceOrderedBound_le_density_eventually (n b : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      sourceTraceOrderedBound n B b (lineMarkQuota p) (expansionSliceQuota p) (s*p*(B:ℝ)) p ≤ T*p := by
  obtain ⟨T,hT,hgeom⟩ := sourceTraceOrderedBound_le_geometric n b s hs
  refine ⟨27*T,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),logDensity_tendsto.eventually_ge_atTop 1,
    eventually_log_rpow_le 12 (by norm_num : (0:ℝ) < 1),
    fullBoxJumpScale_eventually (n+3) b (by omega)] with p hp hlog hpoly hscale
  intro B
  let m := p*(B:ℝ)
  have hm₁ : 1 ≤ m := (one_le_pow₀ hlog).trans (box_mul_bounds hp.1).1
  have hm : 0 < m := (by norm_num : (0:ℝ)<1).trans_le hm₁
  have hB₁ : 1 ≤ (B:ℝ) := hm₁.trans (mul_le_of_le_one_left (by positivity) hp.2.le)
  have hB : 0 < (B:ℝ) := by linarith
  have hL : (lineMarkQuota p : ℝ) ≤ 2*m := by
    unfold lineMarkQuota
    rw [mul_assoc]
    exact Nat.floor_le (by positivity)
  have hK : 4*expansionSliceQuota p ≤ B := by
    obtain ⟨_,hloss,_⟩ := hscale
    have hcoef : 4 ≤ 12*(lineMarkQuota p+1) := by omega
    exact (Nat.mul_le_mul_right (expansionSliceQuota p) hcoef).trans hloss
  have hm₄ : m ≤ 3*logDensity p^4 := by
    have hh := (box_mul_bounds hp.1).2
    change m ≤ logDensity p^4+2*p at hh
    linarith only [hh,hp.2,one_le_pow₀ hlog (n := 4)]
  have hp12 : logDensity p^12 ≤ p⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hp.1.le hp.2.le),
      show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_neg hp.1.le,
      Real.rpow_one] at hpoly
    exact hpoly
  have hmCube : m^3 ≤ 27*p⁻¹ := by
    calc
      _ ≤ (3*logDensity p^4)^3 := pow_le_pow_left₀ hm.le hm₄ 3
      _ = 27*logDensity p^12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp12 (by norm_num)
  calc
    _ ≤ T*m^5/(B:ℝ)^(n+2) := hgeom B _ _ p hp.1 hp.2.le hm₁ hL hK
    _ ≤ T*m^5/(B:ℝ)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hB₁ (by omega))
    _ = T*m^3*p^2 := by dsimp [m]; field_simp [hB.ne']
    _ ≤ T*(27*p⁻¹)*p^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmCube hT) (by positivity)
    _ = 27*T*p := by field_simp [hp.1.ne']


/-- On any common source hierarchy furnished by the original witness
estimate, the physical projected trace costs at most a constant times
the density in the volume-then-cut order. -/
theorem eventually_ordered_fullBoxProjectedTrace_le_density_of_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∃ T : ℝ, 0 ≤ T ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor
        ((show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb) (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ))
      HasOrderedFullBoxTrace (B := B) anchor b (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ)) sites select p axis (T*p) := by
  obtain ⟨T,hT,hscale⟩ := sourceTraceOrderedBound_le_density_eventually n b s hs
  refine ⟨T,hT,?_⟩
  filter_upwards [hscale,eventually_ordered_fullBoxProjectedTrace_of_witness n b hb hb' s hs witness]
    with p hp hc
  intro _ anchor axis B sites select
  obtain ⟨P,hphysical,hP⟩ := hc anchor axis
  refine ⟨P,hphysical,fun cuts rate hr eps heps => ?_⟩
  exact (hP cuts rate hr eps heps).mono fun _ hi =>
    hi.mono fun _ hv => hv.trans (add_le_add_left hp eps)

/-- The source witness exists under the original frozen law, so no
additional probabilistic input is needed for the projected trace. -/
theorem eventually_ordered_fullBoxProjectedTrace_le_density (n : ℕ) :
    ∃ (b : ℕ) (hb : 16*(3^(n+3)+2) ≤ b),
      Odd b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ s T : ℝ, 0 < s ∧ 0 ≤ T ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor
        ((show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb) (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ))
      HasOrderedFullBoxTrace (B := B) anchor b (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(B:ℝ)) sites select p axis (T*p) := by
  obtain ⟨b,hodd,hb,hb',s,hs,hw⟩ := exists_odd_momentFullBoxWitnessBound n
  obtain ⟨T,hT,h⟩ := eventually_ordered_fullBoxProjectedTrace_le_density_of_witness n b hb hb' s hs hw
  exact ⟨b,hb,hodd,hb',s,T,hs,hT,h⟩

end LorentzMirror.Affine.Raw
