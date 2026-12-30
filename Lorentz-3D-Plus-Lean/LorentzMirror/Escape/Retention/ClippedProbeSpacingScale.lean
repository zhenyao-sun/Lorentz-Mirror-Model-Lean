import LorentzMirror.Escape.Retention.ClippedProbeLogErrors
import LorentzMirror.Escape.Retention.PhysicalLineSpacing
import Mathlib.Data.Nat.Choose.Sum

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter Asymptotics MeasureTheory
open scoped Classical Topology ENNReal BigOperators

noncomputable def spacingZeta (p : ℝ) : ℝ := p^(1/20:ℝ)

noncomputable def spacingRadius (p : ℝ) : ℕ := ⌊p^(-(9/10):ℝ)⌋₊

/-- Rounding down ensures that more than the permitted
number of incomplete lines contains two full spacing quotas. -/
noncomputable def spacingQuota (p : ℝ) : ℕ := ⌊spacingZeta p*(box p:ℝ)/2⌋₊

private theorem log_fraction_eventually_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, logDensity p ^ n * p^c ≤ ε := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n:ℝ) (neg_neg_of_pos hc)).bound hε
  filter_upwards [self_mem_nhdsWithin,logDensity_tendsto.eventually (eventually_ge_atTop (0:ℝ)),h]
    with p hp hH hh
  change 0 < p at hp
  have hl : Real.log p ≤ 0 := by change 0 ≤ -Real.log p at hH; linarith
  have h' : logDensity p ^ n ≤ ε*(p^c)⁻¹ := by
    simpa [Real.norm_eq_abs,Real.rpow_natCast,abs_of_nonpos hl,logDensity,
      Real.rpow_neg hp.le, abs_of_nonneg (Real.rpow_nonneg hp.le c)] using hh
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hp c)).mp (by simpa [div_eq_mul_inv] using h')

/-- The exact spacing cutoffs of the physical incomplete-line test.
They give both a small Bernoulli spacing cost and enough inactive
arrivals to count as the source's plane defect. -/
theorem fullLine_spacing_cutoffs_eventually :
    ∀ᶠ p in 𝓝[>] 0,
      let ζ := spacingZeta p
      let r := spacingRadius p
      let a := spacingQuota p
      let B := box p
      r ≤ B ∧ ζ*(B:ℝ)/4 ≤ a ∧
      2*(r:ℝ)*p+((B:ℝ)+1)*r*p^2 ≤ ζ/32 ∧
      p^(1/5:ℝ)*(B:ℝ)^2+(B:ℝ) ≤ (a:ℝ)*r := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (2:ℝ)),
    log_fraction_eventually_le (c := 1/20) (by norm_num) (ε := 1/256) (by norm_num) 4]
    with p hp hp1 hH hsmall
  change 0 < p at hp
  intro ζ r a B
  let H := logDensity p
  have hζ : 0 < ζ := Real.rpow_pos_of_pos hp _
  have hζpow (n : ℕ) : ζ^n = p^((1/20:ℝ)*(n:ℝ)) := by
    change (p^(1/20:ℝ))^n = _
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
  have hζ2 : ζ^2 = p^(1/10:ℝ) := by
    rw [hζpow,show (1/20:ℝ)*((2:ℕ):ℝ) = 1/10 by norm_num]
  have hζ4 : ζ^4 = p^(1/5:ℝ) := by
    rw [hζpow,show (1/20:ℝ)*((4:ℕ):ℝ) = 1/5 by norm_num]
  have hζ20 : ζ^20 = p := by simpa using hζpow 20
  have hζp : p ≤ ζ := by
    rw [← hζ20]
    simpa using pow_le_pow_of_le_one hζ.le (Real.rpow_le_one hp.le hp1.2.le (by norm_num)) (show 1 ≤ 20 by decide)
  have hζH : H^4*ζ ≤ 1/256 := hsmall
  have hH4 : 16 ≤ H^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hH 4
    norm_num at hh
    exact hh
  have hζhalf : ζ ≤ 1/2 := by
    nlinarith only [hζH,hH4,mul_nonneg (show 0 ≤ H^4-16 by linarith) hζ.le]
  obtain ⟨_,_,hB,hB'⟩ := room hp hp1.2.le hH
  have hBpos : 0 < (B:ℝ) := by
    by_contra! he
    nlinarith only [hB,hH4,mul_nonpos_of_nonneg_of_nonpos hp.le he]
  have hζB : 4 ≤ ζ*(B:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hζp hBpos.le
    nlinarith only [hh,hB,hH4]
  have ha : ζ*(B:ℝ)/4 ≤ a := by
    have hh : ζ*(B:ℝ)/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hζB]
  have hpr : p*p^(-(9/10):ℝ) = ζ^2 := by
    rw [hζ2]
    calc
      _ = p^(1:ℝ)*p^(-(9/10):ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hr0 : 0 ≤ p^(-(9/10):ℝ) := Real.rpow_nonneg hp.le _
  have hrdef : r = ⌊p^(-(9/10):ℝ)⌋₊ := rfl
  have hrhi : p*(r:ℝ) ≤ ζ^2 := by
    rw [hrdef,← hpr]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hr0) hp.le
  have hrlo : ζ^2/2 ≤ p*(r:ℝ) := by
    have hpow : ζ^18 ≤ ζ := by
      simpa using pow_le_pow_of_le_one hζ.le (by linarith : ζ ≤ 1) (show 1 ≤ 18 by decide)
    have hh : p ≤ ζ^2/2 := by
      rw [← hζ20]
      have he := mul_le_mul_of_nonneg_right (hpow.trans hζhalf) (sq_nonneg ζ)
      nlinarith only [he,show ζ^18*ζ^2 = ζ^20 by ring]
    have he := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (p^(-(9/10):ℝ))).le hp.le
    rw [hpr,← hrdef] at he
    nlinarith only [he,hh]
  have hrB : r ≤ B := by
    have hh : ζ^2 ≤ 1 := pow_le_one₀ hζ.le (by linarith)
    have hge : 1 ≤ p*(B:ℝ) := by linarith only [hB,hH4]
    have he := le_of_mul_le_mul_left (hrhi.trans (hh.trans hge)) hp
    exact_mod_cast he
  have hB1 : 1 ≤ (B:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hp1.2.le hBpos.le
    nlinarith only [h,hB,hH4]
  have hζ4p : p ≤ ζ^4 := by
    rw [← hζ20]
    exact pow_le_pow_of_le_one hζ.le (by linarith) (by decide)
  have hBζ4 : (B:ℝ) ≤ ζ^4*(B:ℝ)^2 := by
    have he := mul_le_mul_of_nonneg_right hζ4p hBpos.le
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ ζ^4*(B:ℝ) by nlinarith only [he,hB,hH4])
      hBpos.le
    nlinarith only [h]
  refine ⟨hrB,ha,?_,?_⟩
  · have hBox : p*((B:ℝ)+1) ≤ 4*H^4 := by
      have he := mul_le_mul_of_nonneg_left hB1 hp.le
      nlinarith only [he,hB']
    have hh := mul_le_mul hBox hrhi (by positivity) (by positivity)
    have he := mul_le_mul_of_nonneg_right hζH (show 0 ≤ 8*ζ by positivity)
    have hh' := mul_le_mul_of_nonneg_right (show 1 ≤ H^4 by linarith) (sq_nonneg ζ)
    nlinarith only [hh,he,hh',hrhi]
  · rw [← hζ4]
    refine (show ζ^4*(B:ℝ)^2+(B:ℝ) ≤ 2*ζ^4*(B:ℝ)^2 by nlinarith only [hBζ4]).trans ?_
    apply le_of_mul_le_mul_right _ hp
    have hg := mul_le_mul ha hrlo (by positivity) (by positivity)
    have hh := mul_le_mul_of_nonneg_left hB' (show 0 ≤ 2*ζ^4*(B:ℝ) by positivity)
    have he := mul_le_mul_of_nonneg_right hζH (show 0 ≤ 4*(B:ℝ)*ζ^3 by positivity)
    have hj := mul_nonneg (show 0 ≤ (B:ℝ)*ζ^3 by positivity) (show (0:ℝ) ≤ 1/8-4/256 by norm_num)
    nlinarith only [hg,hh,he,hj]

/-- The cutoff bounds when only the sampled incoming bonds are tested. -/
theorem spacing_cutoffs_eventually :
    ∀ᶠ p in 𝓝[>] 0,
      let ζ := spacingZeta p
      let r := spacingRadius p
      let a := spacingQuota p
      let B := box p
      r ≤ B ∧ ζ*(B:ℝ)/4 ≤ a ∧
      2*(r:ℝ)*p+(B:ℝ)*r*p^2 ≤ ζ/32 ∧
      p^(1/5:ℝ)*(B:ℝ)^2 ≤ (a:ℝ)*r := by
  filter_upwards [self_mem_nhdsWithin,fullLine_spacing_cutoffs_eventually] with p hp hs
  change 0 < p at hp
  intro ζ r a B
  obtain ⟨hr,ha,hq,hD⟩ := hs
  exact ⟨hr,ha,(by nlinarith only [hq,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg p)]),
    (by linarith [Nat.cast_nonneg (α := ℝ) B])⟩

end LorentzMirror.Retention.ClippedProbeScale

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators

private theorem choose_mul_pow_le_exp (n a : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (n.choose a:ℝ)*q^a ≤ Real.exp (2*(n:ℝ)*q-(a:ℝ)*Real.log 2) := by
  by_cases ha : a ≤ n
  · have hsum : (2*q)^a*(n.choose a:ℝ) ≤ (2*q+1)^n := by
      rw [add_pow]
      simp only [one_pow,mul_one]
      exact Finset.single_le_sum (fun i _ => mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by omega : a < n+1))
    have hexp : (2*q+1)^n ≤ Real.exp (2*(n:ℝ)*q) := by
      rw [show 2*(n:ℝ)*q = (n:ℝ)*(2*q) by ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^a by positivity)
    calc
      (2:ℝ)^a*((n.choose a:ℝ)*q^a) = (2*q)^a*(n.choose a:ℝ) := by rw [mul_pow]; ring
      _ ≤ Real.exp (2*(n:ℝ)*q) := hsum.trans hexp
      _ = (2:ℝ)^a*Real.exp (2*(n:ℝ)*q-(a:ℝ)*Real.log 2) := by
        rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)),← Real.exp_nat_mul,← Real.exp_add,
          Real.exp_log (by norm_num : 0 < (2:ℝ))]
        congr 1
        ring
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    exact Real.exp_nonneg _

/-- The original marked-field spacing exception for one specified
physical plane is exponentially small in (pB). The event counts
incomplete rows and all their inactive directed incoming bonds. -/
theorem physicalSpacing_without_defect_eventually :
    ∀ᶠ p in 𝓝[>] 0, ∀ d : ℕ, ∀ (kept : Set (PhysicalBond d)), kept.Finite →
      ∀ (axis : Fin d) (position : ℤ) (rows : Finset {x : Site d // x axis = position}),
        rows.card ≤ box p →
        let B := box p
        let miss (η : Site d → Bool × Matching d) (x : {x : Site d // x axis = position}) :=
          (Finset.range B).filter (fun t => ¬Active (fun z => (η z).2) kept
            (lineBond x.val (axis,true) t))
        markedEnvironmentLaw d p
          {η | spacingZeta p*(B:ℝ) < ((rows.filter fun x => (miss η x).Nonempty).card:ℝ) ∧
            ((rows.biUnion fun x => (miss η x).image
              (fun t => lineBond x.val (axis,true) t)).card:ℝ) <
              p^(1/5:ℝ)*(B:ℝ)^2} ≤ ENNReal.ofReal (Real.exp (-p*(B:ℝ)/16)) := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    spacing_cutoffs_eventually] with p hp hp1 hs
  change 0 < p at hp
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.le,hp1.2.le⟩
  intro d kept hk axis position rows hn B miss
  let ζ := spacingZeta p
  let r := spacingRadius p
  let a := spacingQuota p
  let q := 2*(r:ℝ)*p+(B:ℝ)*r*p^2
  obtain ⟨hr,ha,hq,hdens⟩ := hs
  have hf : 2*(a:ℝ) ≤ ζ*(B:ℝ) := by
    have hζ : 0 ≤ ζ := Real.rpow_nonneg hp.le _
    have h := Nat.floor_le (show 0 ≤ ζ*(B:ℝ)/2 by positivity)
    change (a:ℝ) ≤ ζ*(B:ℝ)/2 at h
    linarith
  have hsub : {η | ζ*(B:ℝ) < ((rows.filter fun x => (miss η x).Nonempty).card:ℝ) ∧
      ((rows.biUnion fun x => (miss η x).image (fun t => lineBond x.val (axis,true) t)).card:ℝ) <
       p^(1/5:ℝ)*(B:ℝ)^2} ⊆
      {η | 2*a ≤ (rows.filter fun x => (miss η x).Nonempty).card ∧
        (rows.biUnion fun x => (miss η x).image (fun t => lineBond x.val (axis,true) t)).card < a*r} := by
    rintro η ⟨hI,hD⟩
    exact ⟨by exact_mod_cast hf.trans hI.le, by exact_mod_cast hD.trans_le hdens⟩
  have hphys := (measure_mono hsub).trans
    (physicalPlane_incomplete_without_defect_le hp' kept hk axis position rows B r a hr)
  refine hphys.trans ?_
  have he : (2*(r:ℝ≥0∞)*ENNReal.ofReal p + (B:ℝ≥0∞)*r*(ENNReal.ofReal p)^2) =
      ENNReal.ofReal q := by
    unfold q
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2*(r:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := (B:ℝ)*r) (by positivity),ENNReal.ofReal_pow hp.le,
      ENNReal.ofReal_mul (p := (2:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := (B:ℝ)) (by positivity)]
    simp
  rw [he,← ENNReal.ofReal_pow (by dsimp [q]; positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (choose_mul_pow_le_exp rows.card a (by dsimp [q]; positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  have hrows : (rows.card:ℝ) ≤ B := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hζ0 : 0 ≤ ζ := Real.rpow_nonneg hp.le _
  have hζp : p ≤ ζ := by
    have he := Real.rpow_le_rpow_of_exponent_ge hp hp1.2.le (show (1/20:ℝ) ≤ 1 by norm_num)
    simpa [ζ,spacingZeta] using he
  have h1 := mul_le_mul hrows hq hq0 (Nat.cast_nonneg B)
  have h2 := mul_le_mul_of_nonneg_right hζp (Nat.cast_nonneg B)
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hl := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have h3 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg a)
  nlinarith only [h1,h2,h3,ha]


/-- A physical completeness test includes the outgoing port at the
far end of each row. The augmented spacing estimate pays for this
extra bond while still testing only the B incoming plane arrivals. -/
theorem physicalFullLineSpacing_without_incomingDefect_eventually :
    ∀ᶠ p in 𝓝[>] 0, ∀ d : ℕ, ∀ (kept : Set (PhysicalBond d)), kept.Finite →
      ∀ (axis : Fin d) (position : ℤ) (rows : Finset {x : Site d // x axis = position}),
        rows.card ≤ box p →
        let B := box p
        let miss (N : ℕ) (η : Site d → Bool × Matching d) (x : {x : Site d // x axis = position}) :=
          (Finset.range N).filter (fun t => ¬Active (fun z => (η z).2) kept
            (lineBond x.val (axis,true) t))
        markedEnvironmentLaw d p
          {η | spacingZeta p*(B:ℝ) < ((rows.filter fun x => (miss (B+1) η x).Nonempty).card:ℝ) ∧
            ((rows.biUnion fun x => (miss B η x).image
              (fun t => lineBond x.val (axis,true) t)).card:ℝ) <
              p^(1/5:ℝ)*(B:ℝ)^2} ≤ ENNReal.ofReal (Real.exp (-p*(B:ℝ)/16)) := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    fullLine_spacing_cutoffs_eventually] with p hp hp1 hs
  change 0 < p at hp
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.le,hp1.2.le⟩
  intro d kept hk axis position rows hn B miss
  let ζ := spacingZeta p
  let r := spacingRadius p
  let a := spacingQuota p
  let q := 2*(r:ℝ)*p+((B:ℝ)+1)*r*p^2
  obtain ⟨hr,ha,hq,hdens⟩ := hs
  have hf : 2*(a:ℝ) ≤ ζ*(B:ℝ) := by
    have hζ : 0 ≤ ζ := Real.rpow_nonneg hp.le _
    have h := Nat.floor_le (show 0 ≤ ζ*(B:ℝ)/2 by positivity)
    change (a:ℝ) ≤ ζ*(B:ℝ)/2 at h
    linarith
  let seen (N : ℕ) (η : Site d → Bool × Matching d) := rows.biUnion fun x =>
    (miss N η x).image fun t => lineBond x.val (axis,true) t
  have hcount (η : Site d → Bool × Matching d) : (seen (B+1) η).card ≤ (seen B η).card+B := by
    let extra := rows.image fun x => lineBond x.val (axis,true) B
    have hsub : seen (B+1) η ⊆ seen B η ∪ extra := by
      intro s hs
      obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨t,htmem,heq⟩ := Finset.mem_image.mp ht
      subst s
      obtain ⟨ht',hact⟩ := Finset.mem_filter.mp htmem
      have hi := Finset.mem_range.mp ht'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨x,hx,Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he,hact⟩,rfl⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans hn) _))
  have hsub : {η | ζ*(B:ℝ) < ((rows.filter fun x => (miss (B+1) η x).Nonempty).card:ℝ) ∧
      ((seen B η).card:ℝ) < p^(1/5:ℝ)*(B:ℝ)^2} ⊆
      {η | 2*a ≤ (rows.filter fun x => (miss (B+1) η x).Nonempty).card ∧
        (seen (B+1) η).card < a*r} := by
    rintro η ⟨hI,hD⟩
    have hh : ((seen (B+1) η).card:ℝ) ≤ (seen B η).card+B := by exact_mod_cast hcount η
    have hlt : ((seen (B+1) η).card:ℝ) < (a:ℝ)*r := by
      linarith only [hh,hD,hdens]
    exact ⟨by exact_mod_cast hf.trans hI.le, by exact_mod_cast hlt⟩
  have hphys := (measure_mono hsub).trans
    (physicalPlane_incomplete_without_defect_le hp' kept hk axis position rows (B+1) r a (by omega))
  refine hphys.trans ?_
  have he : (2*(r:ℝ≥0∞)*ENNReal.ofReal p + ((B+1:ℕ):ℝ≥0∞)*r*(ENNReal.ofReal p)^2) =
      ENNReal.ofReal q := by
    unfold q
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2*(r:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := ((B:ℝ)+1)*r) (by positivity),ENNReal.ofReal_pow hp.le,
      ENNReal.ofReal_mul (p := (2:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := (B:ℝ)+1) (by positivity)]
    simp [ENNReal.ofReal_add]
  rw [he,← ENNReal.ofReal_pow (by dsimp [q]; positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (choose_mul_pow_le_exp rows.card a (by dsimp [q]; positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  have hrows : (rows.card:ℝ) ≤ B := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hζ0 : 0 ≤ ζ := Real.rpow_nonneg hp.le _
  have hζp : p ≤ ζ := by
    have he := Real.rpow_le_rpow_of_exponent_ge hp hp1.2.le (show (1/20:ℝ) ≤ 1 by norm_num)
    simpa [ζ,spacingZeta] using he
  have h1 := mul_le_mul hrows hq hq0 (Nat.cast_nonneg B)
  have h2 := mul_le_mul_of_nonneg_right hζp (Nat.cast_nonneg B)
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hl := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have h3 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg a)
  nlinarith only [h1,h2,h3,ha]



/-- The local spacing event for a full physical row, with one extra
port to test completeness at the far end. It only reads the marks. -/
def fullPlaneSpacingFailure {d : ℕ} (p : ℝ) (axis : Fin d) (position : ℤ)
    (rows : Finset {x : Site d // x axis = position}) : Set (Site d → Bool × Matching d) :=
  {η | spacingQuota p ≤ (rows.filter fun x =>
    η ∈ physicalLineSpacingFailure x.val axis (box p+1) (spacingRadius p)).card}

theorem measure_fullPlaneSpacingFailure_eventually :
    ∀ᶠ p in 𝓝[>] 0, ∀ d : ℕ, ∀ (axis : Fin d) (position : ℤ)
      (rows : Finset {x : Site d // x axis = position}), rows.card ≤ box p →
      markedEnvironmentLaw d p (fullPlaneSpacingFailure p axis position rows) ≤
        ENNReal.ofReal (Real.exp (-p*(box p:ℝ)/16)) := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    fullLine_spacing_cutoffs_eventually] with p hp hp1 hs
  change 0 < p at hp
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.le,hp1.2.le⟩
  intro d axis position rows hn
  let B := box p
  let ζ := spacingZeta p
  let r := spacingRadius p
  let a := spacingQuota p
  let q := 2*(r:ℝ)*p+((B:ℝ)+1)*r*p^2
  obtain ⟨hr,ha,hq,hdens⟩ := hs
  refine (physicalLine_spacing_count_tail hp' axis position (B+1) r a rows).trans ?_
  have he : (2*(r:ℝ≥0∞)*ENNReal.ofReal p + ((B+1:ℕ):ℝ≥0∞)*r*(ENNReal.ofReal p)^2) =
      ENNReal.ofReal q := by
    unfold q
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2*(r:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := ((B:ℝ)+1)*r) (by positivity),ENNReal.ofReal_pow hp.le,
      ENNReal.ofReal_mul (p := (2:ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := (B:ℝ)+1) (by positivity)]
    simp [ENNReal.ofReal_add]
  rw [he,← ENNReal.ofReal_pow (by dsimp [q]; positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (choose_mul_pow_le_exp rows.card a (by dsimp [q]; positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  have hrows : (rows.card:ℝ) ≤ B := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hζ0 : 0 ≤ ζ := Real.rpow_nonneg hp.le _
  have hζp : p ≤ ζ := by
    have he := Real.rpow_le_rpow_of_exponent_ge hp hp1.2.le (show (1/20:ℝ) ≤ 1 by norm_num)
    simpa [ζ,spacingZeta] using he
  have h1 := mul_le_mul hrows hq hq0 (Nat.cast_nonneg B)
  have h2 := mul_le_mul_of_nonneg_right hζp (Nat.cast_nonneg B)
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hl := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have h3 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg a)
  nlinarith only [h1,h2,h3,ha]


end LorentzMirror.Retention.ClippedProbeScale
