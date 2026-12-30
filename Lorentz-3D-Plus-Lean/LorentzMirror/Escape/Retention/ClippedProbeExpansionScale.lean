import LorentzMirror.Escape.Retention.ClippedProbeTrailScale
import LorentzMirror.Escape.Retention.ClippedProbeSpacingScale
import LorentzMirror.Moments.SupersetExpansion

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter LorentzMirror.Moments
open scoped Classical Topology ENNReal

private noncomputable abbrev matchingCount (d : ℕ) := Fintype.card (Matching d)

noncomputable def expansionBlockLength (d : ℕ) (p : ℝ) : ℕ :=
  ⌈4*(matchingCount d:ℝ)/p⌉₊

def expansionDivisor (d : ℕ) : ℕ := 2*(4+8*d^2)*(d*d)

noncomputable def expansionSliceQuota (p : ℝ) : ℕ :=
  ⌊spacingZeta p*(box p:ℝ)⌋₊

noncomputable def lineMarkQuota (p : ℝ) : ℕ := ⌊2*p*(box p:ℝ)⌋₊

private theorem expansionBlock_blank_le (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    (1-flagLowerMass d p)^expansionBlockLength d p ≤ (16:ℝ≥0∞)⁻¹ := by
  let J := matchingCount d
  let q := p/(J:ℝ)
  have hJ : 0 < (J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : 0 ≤ q := div_nonneg hp.1.le hJ.le
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast Fintype.card_pos (α := Matching d)
  have hq1 : q ≤ 1 := (div_le_one hJ).mpr (hp.2.trans hJ1)
  have hflag : flagLowerMass d p = ENNReal.ofReal q := by
    rw [flagLowerMass,density_of_mem ⟨hp.1.le,hp.2⟩,show q = p/(J:ℝ) from rfl,
      ENNReal.ofReal_div_of_pos hJ,ENNReal.ofReal_natCast,div_eq_mul_inv]
  have hL : 4 ≤ q*(expansionBlockLength d p:ℝ) := by
    have h := (mul_ceil_div_bounds hp.1 (x := 4*(J:ℝ)) (by positivity)).1
    change 4*(J:ℝ) ≤ p*(expansionBlockLength d p:ℝ) at h
    dsimp [q]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hJ).mpr h
  have hpw : (1-q)^expansionBlockLength d p ≤ Real.exp (-4) := by
    calc
      _ ≤ (Real.exp (-q))^expansionBlockLength d p :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith [Real.add_one_le_exp (-q)]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        linarith
  have he : Real.exp (-4) ≤ (16:ℝ)⁻¹ := by
    rw [Real.exp_neg,inv_le_inv₀ (Real.exp_pos 4) (by norm_num : (0:ℝ) < 16)]
    have h : (2:ℝ)^4 ≤ (Real.exp 1)^4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    norm_num [← Real.exp_nat_mul] at h ⊢
    exact h
  rw [hflag,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hq,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hq1),
    ← show ENNReal.ofReal (16:ℝ) = (16:ℝ≥0∞) by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 16)]
  exact ENNReal.ofReal_le_ofReal (hpw.trans he)

private theorem half_pow (A : ℕ) :
    ((2:ℝ≥0∞)⁻¹)^A = ENNReal.ofReal (Real.exp (-(A:ℝ)*Real.log 2)) := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
    ← inv_pow,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num

set_option maxHeartbeats 1000000 in
/-- At the source's logarithmic cell size the conditional superset test
can use blocks of order 1/p and a linear number in pB per straight row.
The full number of line labels is included in the exponential budget. -/
theorem expansion_scales_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0,
        let B := box p
        let L := expansionBlockLength d p
        let K := expansionSliceQuota p
        let A := CutVolume.expansionBlocksPerLine d B L
        let M := lineMarkQuota p
        let H := (A/2 : ℕ)
        0 < L ∧ 2*(4+8*d^2)*(2*d*K) ≤ B ∧
        (1-flagLowerMass d p)^L ≤ (16:ℝ≥0∞)⁻¹ ∧
        ((d*B^(d-1):ℕ):ℝ≥0∞)*((2:ℝ≥0∞)⁻¹)^A ≤ (2:ℝ≥0∞)⁻¹ ∧
        (12*((d*B^(d-1):ℕ):ℝ≥0∞))*((2:ℝ≥0∞)⁻¹)^A ≤
          ENNReal.ofReal (Real.exp (-c*p*(B:ℝ))) ∧
        c*p*(B:ℝ)*(2*(H:ℝ)+(d*M:ℕ)) ≤ (H:ℝ)^2 := by
  let D := expansionDivisor d
  let J := matchingCount d
  let u : ℝ := 1/(10*(D:ℝ)*J)
  have hd0 : 0 < d := by omega
  have hD : 0 < (D:ℝ) := by dsimp [D,expansionDivisor]; positivity
  have hJ : 0 < (J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast Fintype.card_pos (α := Matching d)
  have hu : 0 < u := by dsimp [u]; positivity
  let v : ℝ := u^2/(16*(u+2*d+1))
  have hv : 0 < v := by dsimp [v]; positivity
  let c := min (u/4) v
  have hc : 0 < c := lt_min (by positivity) hv
  refine ⟨c,hc,?_⟩
  let C : ℕ := 2*(4+8*d^2)*(2*d)
  have hCp : 0 < (C:ℝ) := by positivity
  have hζ : Tendsto spacingZeta (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).rpow_const_nhds_zero
      (by norm_num : (0:ℝ) < 1/20)
  let T := max 2 (max (10*(D:ℝ)*J) ((((10*d:ℕ):ℝ)+3)/c+2))
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop T),
    hζ.eventually (gt_mem_nhds (show 0 < (C:ℝ)⁻¹ by positivity))]
    with p hp hp1 hT hζp
  change 0 < p at hp
  intro B L K A M H
  let z := logDensity p
  let m := p*(B:ℝ)
  have hz : 2 ≤ z := (le_max_left _ _).trans hT
  have ht : 10*(D:ℝ)*J ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have htc : (((10*d:ℕ):ℝ)+3)/c+2 ≤ z :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨_,_,hm,hm'⟩ := room hp hp1.2.le hz
  have hz4 : z*z ≤ z^4 := by
    have he : 1 ≤ z^2 := by nlinarith [sq_nonneg (z-2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg z)]
  have hm0 : 0 ≤ m := by positivity
  have hmz : z ≤ m := by nlinarith only [hz,hm,hz4,sq_nonneg (z-1)]
  have hmu : 1 ≤ u*m := by
    dsimp [u]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < 10*(D:ℝ)*J)).mpr (by simpa using ht.trans hmz)
  obtain ⟨hLlo,hLhi⟩ := mul_ceil_div_bounds hp (x := 4*(J:ℝ)) (by positivity)
  change 4*(J:ℝ) ≤ p*(L:ℝ) at hLlo
  change p*(L:ℝ) ≤ 4*(J:ℝ)+p at hLhi
  have hL : 0 < L := by
    by_contra! h
    have hzL : L = 0 := by omega
    rw [hzL,Nat.cast_zero,mul_zero] at hLlo
    linarith
  have hK : 2*(4+8*d^2)*(2*d*K) ≤ B := by
    have h := Nat.floor_le (show 0 ≤ spacingZeta p*(B:ℝ) by unfold spacingZeta; positivity)
    change (K:ℝ) ≤ spacingZeta p*(B:ℝ) at h
    have he : spacingZeta p ≤ (C:ℝ)⁻¹ := hζp.le
    have hg : (C:ℝ)*spacingZeta p ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left he hCp.le
      rwa [mul_inv_cancel₀ hCp.ne'] at hh
    have hi := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) B)
    have hj := mul_le_mul_of_nonneg_left h hCp.le
    have hk : C*K ≤ B := by exact_mod_cast show (C:ℝ)*K ≤ B by nlinarith only [hi,hj]
    simpa [C,mul_assoc] using hk
  have hAL : ((A:ℝ)+1)*((D:ℝ)*(L:ℝ)) > B := by
    have hh : B < (A+1)*(D*L) := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by exact_mod_cast hD) hL)).mp
      (Nat.lt_succ_self A)
    exact_mod_cast hh
  have hDLa : (D:ℝ)*(p*(L:ℝ)) ≤ 5*(D:ℝ)*J := by
    have he := mul_le_mul_of_nonneg_left (show p*(L:ℝ) ≤ 5*(J:ℝ) by linarith [hp1.2]) hD.le
    linarith
  have hAlo : u*m ≤ A := by
    have hlo := mul_lt_mul_of_pos_left hAL hp
    have he := mul_le_mul_of_nonneg_left hDLa (show 0 ≤ (A:ℝ)+1 by positivity)
    have ht := mul_le_mul_of_nonneg_left hmu (show 0 ≤ 5*(D:ℝ)*J by positivity)
    have heq : 5*(D:ℝ)*J*(u*m) = m/2 := by dsimp [u]; field_simp; ring
    rw [heq] at ht
    dsimp [u]
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ (show 0 < 10*(D:ℝ)*J by positivity)).mpr
    nlinarith only [hlo,he,ht]
  have hHlo : u*m/4 ≤ H := by
    have hdiv : A ≤ 2*H+1 := by
      have h := Nat.mod_lt A (by decide : 0 < 2)
      have h' := Nat.mod_add_div A 2
      change A % 2 + 2*H = A at h'
      omega
    have ha : (A:ℝ) ≤ 2*(H:ℝ)+1 := by exact_mod_cast hdiv
    have hz' : z ≥ 2 := hz
    have hstrength : 2 ≤ u*m := by
      have h := mul_le_mul_of_nonneg_left (show 2*(10*(D:ℝ)*J) ≤ m by
          nlinarith only [hz,ht,hm,hz4,mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ z by linarith)]) hu.le
      have he : u*(2*(10*(D:ℝ)*J)) = 2 := by dsimp [u]; field_simp
      linarith
    linarith
  have hM : (M:ℝ) ≤ 2*m := by
    change (⌊2*p*(B:ℝ)⌋₊:ℝ) ≤ _
    rw [show 2*m = 2*p*(B:ℝ) by dsimp [m]; ring]
    exact Nat.floor_le (by positivity)
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have hcard : d*B^(d-1) ≤ 2*d*(3*B)^d := by
    have Bpos : 0 < B := by
      by_contra! h
      have hb : B = 0 := by omega
      change z^4 ≤ p*(B:ℝ) at hm
      rw [hb] at hm
      norm_num at hm
      nlinarith only [hm,hz4,hz]
    have hdB : (B:ℕ)^ (d-1) ≤ B^d := Nat.pow_le_pow_right (by omega) (by omega)
    have hlarge : B^d ≤ (3*B)^d := Nat.pow_le_pow_left (by omega) _
    exact (Nat.mul_le_mul_left _ (hdB.trans hlarge)).trans
      (Nat.mul_le_mul_right _ (by omega : d ≤ 2*d))
  let N := d*B^(d-1)
  have hcap0 := tripleCellCapacity_le_exp_log d B N hp hz rfl
    (hm'.trans (by nlinarith [sq_nonneg (z^2)])) hcard
  have hcap : (12:ℝ)*(N:ℝ) ≤ Real.exp (c*m) := by
    have h₃ : (3:ℝ) ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have h₁₂ : (12:ℝ) ≤ Real.exp (3*z) := by
      have he := Real.exp_nat_mul z 3
      norm_num at he
      rw [he]
      exact (by norm_num : (12:ℝ) ≤ 3^3).trans (pow_le_pow_left₀ (by norm_num) h₃ _)
    have htz : (((10*d:ℕ):ℝ)+3) ≤ c*z := by
      have h := mul_le_mul_of_nonneg_right (show (((10*d:ℕ):ℝ)+3)/c ≤ z by linarith) hc.le
      rw [div_mul_cancel₀ _ hc.ne'] at h
      linarith
    have hmz' := mul_le_mul_of_nonneg_left (show z*z ≤ m by exact hz4.trans hm) hc.le
    calc
      _ ≤ Real.exp (3*z)*Real.exp (((10*d:ℕ):ℝ)*z) :=
        mul_le_mul h₁₂ hcap0 (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hmz',mul_le_mul_of_nonneg_right htz (show 0 ≤ z by linarith)]
  have hcm : c*m ≥ 1 := by
    have hh := mul_le_mul_of_nonneg_right htc hc.le
    rw [add_mul,div_mul_cancel₀ _ hc.ne'] at hh
    have hi := mul_le_mul_of_nonneg_left hmz hc.le
    linarith [Nat.cast_nonneg (α := ℝ) (10*d)]
  have hrate : 2*c*m ≤ (A:ℝ)*Real.log 2 := by
    have hcu := mul_le_mul_of_nonneg_right (min_le_left (u/4) v) hm0
    have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) A)
    linarith
  have htail : (12*(N:ℝ≥0∞))*((2:ℝ≥0∞)⁻¹)^A ≤ ENNReal.ofReal (Real.exp (-c*m)) := by
    rw [half_pow,← ENNReal.ofReal_natCast N,
      ← show ENNReal.ofReal (12:ℝ) = (12:ℝ≥0∞) from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (12:ℝ)),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (c*m)*Real.exp (-(A:ℝ)*Real.log 2) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨hL,hK,expansionBlock_blank_le d ⟨hp,hp1.2.le⟩,?_,?_,?_⟩
  · have hN : (N:ℝ≥0∞) ≤ 12*(N:ℝ≥0∞) := by
      calc
        _ = 1*(N:ℝ≥0∞) := (one_mul _).symm
        _ ≤ _ := by gcongr; norm_num
    have h : (N:ℝ≥0∞)*((2:ℝ≥0∞)⁻¹)^A ≤ (12*(N:ℝ≥0∞))*((2:ℝ≥0∞)⁻¹)^A := by gcongr
    refine (h.trans htail).trans ?_
    rw [← show ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -c*m = -(c*m) by ring,Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 2)]
    linarith [Real.add_one_le_exp (c*m)]
  · simpa [N,m,mul_assoc] using htail
  · have hmH : m ≤ 4*(H:ℝ)/u := (le_div_iff₀ hu).mpr (by nlinarith only [hHlo])
    have hMcast : ((d*M:ℕ):ℝ) ≤ 2*(d:ℝ)*m := by
      push_cast
      calc
        _ ≤ (d:ℝ)*(2*m) := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
        _ = _ := by ring
    have hpos : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
    have hcv : c ≤ v := min_le_right _ _
    have hcalc : c*(4*(H:ℝ)/u)*(2*(H:ℝ)+2*(d:ℝ)*(4*(H:ℝ)/u)) ≤ (H:ℝ)^2 := by
      have he : v*(4*(H:ℝ)/u)*(2*(H:ℝ)+2*(d:ℝ)*(4*(H:ℝ)/u)) ≤ (H:ℝ)^2 := by
        dsimp [v]
        field_simp
        nlinarith only [sq_nonneg (H:ℝ),mul_nonneg hu.le (sq_nonneg (H:ℝ))]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcv (by positivity)) (by positivity)) he
    rw [mul_assoc c p]
    change c*m*(2*(H:ℝ)+((d*M:ℕ):ℝ)) ≤ _
    have hden : 2*(H:ℝ)+((d*M:ℕ):ℝ) ≤ 2*(H:ℝ)+2*(d:ℝ)*(4*(H:ℝ)/u) := by
      have h := hMcast.trans (mul_le_mul_of_nonneg_left hmH (show 0 ≤ 2*(d:ℝ) by positivity))
      linarith only [h]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmH hc.le) hden (by positivity)
      (by positivity)).trans hcalc

end LorentzMirror.Retention.ClippedProbeScale
