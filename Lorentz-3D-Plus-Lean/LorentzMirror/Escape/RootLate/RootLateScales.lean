import LorentzMirror.Escape.RootLate.LongRootPhysicalBlock

open Filter
open scoped Topology

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- The exact all-time exploration cap and its predictable mark cap. -/
noncomputable def rootLateHorizon (p : ℝ) : ℕ := ⌈(-Real.log p)^16/p⌉₊

noncomputable def rootLateMarkCap (p : ℝ) : ℕ := ⌈2*p*(rootLateHorizon p)⌉₊

noncomputable def rootOpeningRows (d B : ℕ) (p : ℝ) : ℕ :=
  rootLateHorizon p/B+5*d*rootLateMarkCap p+3

noncomputable def rootOpeningBad (d B : ℕ) (p : ℝ) : ℕ :=
  let U := rootOpeningRows d B p
  let V := rootLateMarkCap p+1
  (V+U*(U+V*d))*Fintype.card (Port d)

noncomputable def rootInitialSeedRows (d B : ℕ) (p : ℝ) : ℕ :=
  rootOpeningRows d B p+(rootLateMarkCap p+d+1)*d

noncomputable def rootPostSeedTurns (p : ℝ) : ℕ := ⌈2*p*LongRootScale.clock p⌉₊

noncomputable def rootPostSeedRows (d B : ℕ) (p : ℝ) : ℕ :=
  rootInitialSeedRows d B p+(2+d)*rootPostSeedTurns p+2

noncomputable def rootPostSeedRepeatCap (d B : ℕ) (p : ℝ) : ℕ :=
  rootPostSeedRows d B p*rootPostSeedRows d B p*Fintype.card (Port d)+1

private theorem polynomial_log_weight (k : ℕ) :
    Tendsto (fun p : ℝ => (-Real.log p)^k*p) (𝓝[>] 0) (𝓝 0) := by
  have hh := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hh).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  change 0 < p at hp
  change (-Real.log p)^k * Real.exp (- -Real.log p) = _
  rw [neg_neg,Real.exp_log hp]

theorem rootLate_cap_bounds_eventually (d : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ B : ℕ, (-Real.log p)^4 ≤ p*B → p*B ≤ 2*(-Real.log p)^4 →
      2*(rootOpeningRows d B p+rootLateMarkCap p+2) ≤ seedScale p ∧
      2*rootOpeningBad d B p ≤ seedScale p ∧
      (2*d+3)*seedScale p ≤ LongRootScale.clock p ∧
      B/4+1 < B ∧ 3*((B/4 : ℕ):ℤ) ≤ (B:ℤ)-1 ∧
      6*((2*seedScale p+1:ℕ):ℤ) ≤ (B:ℤ)-1 ∧
      let H := -Real.log p
      let n := LongRootScale.clock p
      let S := seedAtomConstant d
      let U := rootPostSeedRows d B p
      ((1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(B/4+1)+(1+p)^n/(2:ℝ)^(rootPostSeedTurns p+1) +
        6*((rootPostSeedTurns p:ℝ)+1)*(U:ℝ)*p+2*p*rootPostSeedRepeatCap d B p+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1)) ≤ 1/2 := by
  let A : ℝ := 5+45*d
  let D : ℝ := A+(10+d)*d+5*(2+d)+2
  let E : ℝ := (10+A*(A+10*d))*Fintype.card (Port d)
  let K : ℝ := D+D^2*Fintype.card (Port d)+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hh := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hSeed := (polynomial_log_weight 16).const_mul (2*(A+11))
  have hBad := (polynomial_log_weight 32).const_mul (2*E)
  simp only [mul_zero] at hSeed hBad
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num),
    hh.eventually (eventually_ge_atTop ((2:ℝ)*(2*d+3)+40)),
    hSeed.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    hBad.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    longSeed_coefficient_eventually_half d (seedAtomConstant d) K (by unfold seedAtomConstant; positivity) hK]
    with p hp hp1 hH hBudget hWindow hHalf
  change 0 < p at hp
  let H := -Real.log p
  let M := LongRootScale.clock p
  let T := rootLateHorizon p
  let V := rootLateMarkCap p
  let turns := rootPostSeedTurns p
  let L := seedScale p
  have hp' : p ∈ Set.Ioc (0:ℝ) (1/3) := ⟨hp,hp1.2.le⟩
  have hp1' : p ≤ 1 := hp1.2.le.trans (by norm_num)
  have hH' : 2*(2*(d:ℝ)+3)+40 ≤ H := hH
  have hH1 : 1 ≤ H := by linarith
  have hH4 : H ≤ H^4 := by
    conv_lhs => rw [← pow_one H]
    exact pow_le_pow_right₀ hH1 (by decide)
  have hH14 : H ≤ H^14 := by
    conv_lhs => rw [← pow_one H]
    exact pow_le_pow_right₀ hH1 (by decide)
  have one14 : 1 ≤ H^14 := one_le_pow₀ hH1
  have one16 : 1 ≤ H^16 := one_le_pow₀ hH1
  have one32 : 1 ≤ H^32 := one_le_pow₀ hH1
  have h1416 : H^14 ≤ H^16 := pow_le_pow_right₀ hH1 (by decide)
  have h1632 : H^16 ≤ H^32 := pow_le_pow_right₀ hH1 (by decide)
  have hceil (k : ℕ) : p*(⌈H^k/p⌉₊:ℝ) ≤ H^k+1 := by
    have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ H^k/p by positivity)).le hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at h
    linarith
  have hT : p*(T:ℝ) ≤ 2*H^16 := by
    have h : p*(T:ℝ) ≤ H^16+1 := hceil 16
    linarith
  have hM : p*(M:ℝ) ≤ 2*H^14 := by
    have h : p*(M:ℝ) ≤ H^14+1 := hceil 14
    linarith
  have hV : (V:ℝ) ≤ 5*H^16 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*p*(T:ℝ) by positivity)
    change (V:ℝ) < 2*p*T+1 at h
    linarith
  have hturn : (turns:ℝ) ≤ 5*H^14 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*p*(M:ℝ) by positivity)
    change (turns:ℝ) < 2*p*M+1 at h
    linarith
  have hseed : (1:ℝ) ≤ p*(L:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (1/p)) hp.le
    rwa [mul_one_div_cancel hp.ne'] at h
  have hMlo : H^14 ≤ p*(M:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (H^14/p)) hp.le
    rwa [mul_div_cancel₀ _ hp.ne'] at h
  have hL : p*(L:ℝ) ≤ 2 := (seedScale_bounds hp').2.1
  intro B hB hB'
  let rows := rootOpeningRows d B p
  have hB1 : 1 ≤ p*(B:ℝ) := (one_le_pow₀ hH1).trans hB
  have hBd : ((T/B:ℕ):ℝ) ≤ 2*H^16 := by
    have he : ((T/B:ℕ):ℝ)*(p*B) ≤ p*T := by
      have hc : (((T/B)*B:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.div_mul_le_self T B
      push_cast at hc
      calc
        _ = p*(((T/B:ℕ):ℝ)*B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hp.le
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hB1).trans (he.trans hT)
  have hrows : (rows:ℝ) ≤ A*H^16 := by
    dsimp [rows,rootOpeningRows,A]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg d)]
  have hpostRows : (rootPostSeedRows d B p : ℝ) ≤ D*H^16 := by
    dsimp [rootPostSeedRows,rootInitialSeedRows,D]
    push_cast
    change (rows:ℝ)+((V:ℝ)+d+1)*d+(2+d)*(turns:ℝ)+2 ≤ _
    have ht : (turns:ℝ) ≤ 5*H^16 := hturn.trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2+(d:ℝ)),
      mul_le_mul_of_nonneg_left one16 (show 0 ≤ (d:ℝ)^2+d+2 by positivity)]
  have hre : (rootPostSeedRepeatCap d B p : ℝ) ≤ K*H^32 := by
    dsimp [rootPostSeedRepeatCap,K]
    push_cast
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (rootPostSeedRows d B p)) hpostRows 2
    have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Port d)))
    rw [mul_pow,← pow_mul] at hh
    have he : (rootPostSeedRows d B p : ℝ)*(rootPostSeedRows d B p : ℝ)*
        Fintype.card (Port d) ≤ D^2*H^32*Fintype.card (Port d) := by simpa [pow_two] using hh
    have hf := hpostRows.trans (mul_le_mul_of_nonneg_left h1632 hD)
    calc
      _ ≤ D^2*H^32*Fintype.card (Port d)+1 := by linarith only [he]
      _ ≤ _ := by nlinarith only [one32,show 0 ≤ D*H^32 by positivity]
  have hbad : (rootOpeningBad d B p : ℝ) ≤ E*H^32 := by
    dsimp [rootOpeningBad,E]
    push_cast
    change (((V:ℝ)+1)+(rows:ℝ)*((rows:ℝ)+((V:ℝ)+1)*d))*Fintype.card (Port d) ≤ _
    have hV' : (V:ℝ)+1 ≤ 10*H^16 := by linarith
    have hh : (rows:ℝ)+((V:ℝ)+1)*d ≤ (A+10*d)*H^16 := by
      nlinarith [mul_le_mul_of_nonneg_right hV' (Nat.cast_nonneg d)]
    have he := mul_le_mul hrows hh (by positivity) (by positivity)
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hU : (V:ℝ)+1 ≤ 10*H^32 := hV'.trans (mul_le_mul_of_nonneg_left h1632 (by norm_num))
    have he' : (rows:ℝ)*((rows:ℝ)+((V:ℝ)+1)*d) ≤ A*(A+10*d)*H^32 :=
      he.trans_eq (by ring)
    nlinarith only [hU,he']
  have hlarge : (B:ℝ) ≥ 41 := by
    have he : p*(B:ℝ) ≤ B := by
      simpa using mul_le_mul_of_nonneg_right hp1' (Nat.cast_nonneg B)
    linarith
  have hDK : D ≤ K := by
    dsimp [K]
    have hnn : 0 ≤ D^2*(Fintype.card (Port d):ℝ) := by positivity
    linarith
  have hUk := hpostRows.trans (mul_le_mul_of_nonneg_right hDK (by positivity : 0 ≤ H^16))
  refine ⟨?_,?_,?_,?_,?_,?_, hHalf B _ _ hB hB' hUk hre⟩
  · have h : 2*((rows:ℝ)+V+2) ≤ 2*(A+11)*H^16 := by linarith
    have he := mul_le_mul_of_nonneg_right h hp.le
    have he' : 2*((rows:ℝ)+V+2) ≤ L := by nlinarith only [he,hBudget,hseed]
    exact_mod_cast he'
  · have he := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 2*p by positivity)
    have he' : (2:ℝ)*rootOpeningBad d B p ≤ L := by nlinarith only [he,hWindow,hseed]
    exact_mod_cast he'
  · have he := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(d:ℝ)+3 by positivity)
    have h : (2*(d:ℝ)+3)*L ≤ M := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [he,hMlo,hH',hH14]
    exact_mod_cast h
  · have he : 41 ≤ B := by exact_mod_cast hlarge
    omega
  · have he : 41 ≤ B := by exact_mod_cast hlarge
    omega
  · have he : 6*(2*(L:ℝ)+1) ≤ B-1 := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [hL,hB,hH4,hH',hp1']
    exact_mod_cast he

noncomputable def rootLate_scale (Q : LongRootBox d B) {p κ : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/3))
    (hd : 2 ≤ d) (hκ : 0 < κ) (hH : 1024*rootResolventConstant d κ+2 ≤ -Real.log p)
    (hB : (-Real.log p)^4 ≤ p*B) (hB' : p*B ≤ 2*(-Real.log p)^4)
    (hB1 : 1 ≤ p*B)
    (j : Fin d) (arms : Finset (Row Q.positive j))
    (hkill : ∀ r ∈ arms, (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move
      (rowPoint Q.positive j
        ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order j)
        r ⟨B-1,by have := Q.positive; omega⟩,
        ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).port j).opposite) = none)
    (hground : (κ/(p*B))*Fintype.card (Grid d B) ≤ (RoutedRows.groundSites Q.positive j arms).card)
    (hcap : B/4+1 < B) (hroom : 3*((B/4 : ℕ):ℤ) ≤ (B:ℤ)-1)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ (B:ℤ)-1)
    (hhalf :
      let H := -Real.log p
      let n := LongRootScale.clock p
      let S := seedAtomConstant d
      let U := rootPostSeedRows d B p
      (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(B/4+1)+(1+p)^n/(2:ℝ)^(rootPostSeedTurns p+1) +
        6*((rootPostSeedTurns p:ℝ)+1)*(U:ℝ)*p+2*p*rootPostSeedRepeatCap d B p+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1) ≤ 1/2) :
    LongRootScale Q p where
  hd := hd
  hp := hp
  alpha := κ/(p*B)
  kappa := κ
  alpha_pos := div_pos hκ (by linarith)
  kappa_pos := hκ
  large := hH
  pB_lower := hB1
  pB_upper := hB'
  coverage := le_rfl
  direction := j
  arms := arms
  kill := hkill
  ground := hground
  cap := B/4
  turnCap := rootPostSeedTurns p
  repeatCap := rootPostSeedRepeatCap d B p
  rowsCap := rootInitialSeedRows d B p
  cap_lt := hcap
  room := by rw [Q.width] at hroom; simpa using hroom
  seedRoom := by rw [Q.width] at hwidth; simpa using hwidth
  repeatBound := le_rfl
  half := hhalf

end LorentzMirror.Escape.RootLate
