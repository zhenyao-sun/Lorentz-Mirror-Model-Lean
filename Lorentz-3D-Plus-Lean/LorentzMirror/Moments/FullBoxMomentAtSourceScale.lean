import LorentzMirror.Moments.FullBoxUniformMoment
import LorentzMirror.Moments.FullBoxCovarianceScale

namespace LorentzMirror.Moments

open Filter LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale CutVolume
open scoped Topology ENNReal

/-- All numerical inputs of the finite endpoint estimate hold at the
source's least odd box scale. The remaining probability input is the
specified uncut ancestor witness on that same physical box. -/
theorem uniformCutMoment_eventually_of_source_witness_caps (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (a m s : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let L := ⌊a*p*(B:ℝ)⌋₊
      let K := expansionSliceQuota p
      let M := ⌊m*p*(B:ℝ)⌋₊
      let slope := s*p*(B:ℝ)
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero B],
        FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, UniformCutMomentEstimate (n+3) (box p) b p := by
  have hd : 0 < n+3 := by omega
  obtain ⟨hη,hconst⟩ := fullBoxCovarianceScale_eventually n b a s ha hs hb'
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),
    fullBoxJumpScale_of_cap_eventually (n+3) b hd m hm,hconst,witness] with p hp hp1 hJ hC hW
  change 0 < p at hp
  let B := box p
  let L := ⌊a*p*(B:ℝ)⌋₊
  let K := expansionSliceQuota p
  let M := ⌊m*p*(B:ℝ)⌋₊
  let slope := s*p*(B:ℝ)
  let κ := -(2*Real.log p)
  let N := B/(12*(n+3))
  let c := (flagLowerMass (n+3) p).toReal * B/(48*((n+3 : ℕ) : ℝ))
  obtain ⟨hB,_,hbudget,hc,hcost⟩ := hJ
  obtain ⟨hK,hslope,hface,hcov⟩ := hC
  have h6 : 6 ≤ B := by omega
  letI : NeZero B := ⟨by omega⟩
  have hp' : 0 < density p := by
    rwa [density_of_mem ⟨hp.le, hp1.2.le.trans (by norm_num)⟩]
  have hκ : 0 < κ := by
    dsimp [κ]
    have hp' : p < 1 := hp1.2.trans (by norm_num)
    linarith [Real.log_neg hp hp']
  have hExp : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp]
  have hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [hExp,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ hp.le hp1.2.le 2
    norm_num at h ⊢
    linarith
  have hWitness (x : Site (n+3)) (t : ℕ) :
      FullBoxWitnessBound x B b t p L K M slope (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hExp]
    exact hW x t
  exact uniformCutMoment_of_fullBox_uncut_witness n B b p hp' h6 hb L K M N slope c κ
    hc hκ hsmall hK hslope (CutVolume.transverseAxis (by omega))
    (CutVolume.transverseAxis_ne (by omega)) hbudget hcost hWitness hface hη hcov

/-- The source-scale estimate when the jump budget uses the line quota. -/
theorem uniformCutMoment_eventually_of_source_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let L := ⌊a*p*(B:ℝ)⌋₊
      let K := expansionSliceQuota p
      let M := lineMarkQuota p
      let slope := s*p*(B:ℝ)
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero B],
        FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, UniformCutMomentEstimate (n+3) (box p) b p :=
  uniformCutMoment_eventually_of_source_witness_caps n b hb hb' a 2 s ha (by norm_num) hs witness

end LorentzMirror.Moments
