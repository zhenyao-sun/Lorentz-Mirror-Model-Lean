import LorentzMirror.Affine.OrderedPhysicalFaceBudget
import LorentzMirror.Affine.WeightedFacePowerEnvelope
import LorentzMirror.Affine.SourceRouteScale
import LorentzMirror.Affine.FullBoxKineticParameters

open Filter Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale

noncomputable section

/-- On the exact source quotas the decoder computes at least the
witness decay. The strong witness therefore enters the route fourth
moment with its full exponent. -/
theorem eventually_source_route_parameters (n b : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let d := n+3
      let B := box p
      let L := lineMarkQuota p
      let slice := expansionSliceQuota p
      let M := sourceTrailMarkQuota d p
      let N := B/(12*d)
      let K := Affine.depth c p
      let r := (flagLowerMass d p).toReal * B/(48*d)
      let κ := -((d+2 : ℕ) : ℝ)*Real.log p
      0 < p ∧ p ≤ 1/8 ∧ 3 ≤ logDensity p ∧ 6 ≤ B ∧
      0 < K ∧ 1 ≤ p*(B:ℝ) ∧ (L : ℝ) ≤ 2*(p*(B:ℝ)) ∧
      4*slice ≤ B ∧ (slice : ℝ) ≤ p^(1/20 : ℝ)*B ∧
      2*d*N + 2*(M+1)*slice ≤ B/3+1 ∧ 0 < r ∧
      r + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N ∧
      Real.log 2 ≤ κ ∧ κ ≤ r ∧ Real.exp (-κ) = p^(d+2) ∧
      (b : ℝ)^(d+4)*Real.exp (-min r κ) ≤ 1/2 := by
  let d := n+3
  let J := Fintype.card (Matching d)
  let a : ℝ := 48*d*J
  let Z : ℝ := max 3 (max (c⁻¹) (max a (Real.log 2)))
  have ha : 0 < a := by
    have hJ := Fintype.card_pos (α := Matching d)
    dsimp [a,J,d]
    positivity
  have hlim : Tendsto (fun p : ℝ => (b : ℝ)^(d+4)*p^(d+2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun p : ℝ => (b : ℝ)^(d+4)*p^(d+2)) := by fun_prop
    have h' := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_pow (by omega : d+2 ≠ 0),mul_zero] using h'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
    logDensity_tendsto.eventually_ge_atTop Z,
    fullBoxJumpScale_of_cap_eventually d b (by dsimp [d]; omega)
      (trailEncounterConstant d) (by unfold trailEncounterConstant trailBranchFactor; positivity),
    hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with p hp hp8 hZ hJumps htail
  intro d' B L slice M N K r κ
  change 0 < p at hp
  have hp1 : p ≤ 1 := hp8.trans (by norm_num)
  have hlog : logDensity p = -Real.log p := rfl
  have hH3 : 3 ≤ logDensity p := (le_max_left _ _).trans hZ
  have hH1 : 1 ≤ logDensity p := (by norm_num : (1 : ℝ) ≤ 3).trans hH3
  have hHa : a ≤ logDensity p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hZ
  have hHc : c⁻¹ ≤ logDensity p := ((le_max_left _ _).trans (le_max_right _ _)).trans hZ
  have hH2 : Real.log 2 ≤ logDensity p :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hZ
  obtain ⟨hB24,hSlice,hroom,hr,hentropy⟩ := hJumps
  have hB6 : 6 ≤ B := by dsimp [d] at hB24; omega
  have hK : 0 < K := by
    apply Nat.floor_pos.mpr
    rw [← hlog]
    have h := mul_le_mul_of_nonneg_left hHc hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  have hm := (box_mul_bounds hp).1
  have hM1 : 1 ≤ p*(B:ℝ) := (one_le_pow₀ hH1).trans hm
  have hL : (L : ℝ) ≤ 2*(p*(B:ℝ)) := by
    dsimp only [L,lineMarkQuota]
    rw [mul_assoc]
    exact Nat.floor_le (by positivity)
  have hslice4 : 4*slice ≤ B := by
    exact (Nat.mul_le_mul_right slice (by omega : 4 ≤ 12*(M+1))).trans hSlice
  have hζ : (slice : ℝ) ≤ p^(1/20 : ℝ)*B := by
    exact Nat.floor_le (mul_nonneg (Real.rpow_nonneg hp.le _) (Nat.cast_nonneg _))
  have hmass : (flagLowerMass d p).toReal = p / J := by
    rw [flagLowerMass,density_of_mem ⟨hp.le,hp1⟩,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv]
  have hrLow : logDensity p^4/a ≤ r := by
    have h := div_le_div_of_nonneg_right hm ha.le
    refine h.trans_eq ?_
    dsimp only [r,d',a]
    rw [hmass]
    ring
  have hkForm : κ = (d+2 : ℕ)*logDensity p := by dsimp [κ,d']; rw [hlog]; ring
  have hk0 : Real.log 2 ≤ κ := by
    rw [hkForm]
    have hone : (1 : ℝ) ≤ (d+2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ d+2)
    have habs := mul_le_mul_of_nonneg_right hone (zero_le_one.trans hH1)
    exact hH2.trans (by simpa only [one_mul] using habs)
  have hkr : κ ≤ r := by
    rw [hkForm]
    apply le_trans _ hrLow
    apply (le_div_iff₀ ha).mpr
    have hD : (3 : ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega : 3 ≤ d)
    have hJ : (1 : ℝ) ≤ J := by exact_mod_cast Fintype.card_pos (α := Matching d)
    have h48 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 48*(d : ℝ) by positivity)
    have hdH : ((d+2 : ℕ) : ℝ) ≤ logDensity p := by
      push_cast
      dsimp only [a] at hHa
      linarith only [h48,hHa,hD]
    have h₁ := mul_le_mul_of_nonneg_right hdH (zero_le_one.trans hH1)
    have h₂ := mul_le_mul h₁ hHa ha.le (by positivity : 0 ≤ logDensity p*logDensity p)
    have h₃ := mul_le_mul_of_nonneg_left hH1 (by positivity : 0 ≤ logDensity p*logDensity p*logDensity p)
    nlinarith only [h₂,h₃]
  have hexp : Real.exp (-κ) = p^(d+2) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hp]
    congr 1
    change -(-((d+2 : ℕ) : ℝ)*Real.log p) = _
    ring
  refine ⟨hp,hp8,hH3,hB6,hK,hM1,hL,hslice4,hζ,hroom,hr,hentropy,hk0,hkr,hexp,?_⟩
  rwa [min_eq_right hkr,hexp]

end
end LorentzMirror.Affine.Raw
