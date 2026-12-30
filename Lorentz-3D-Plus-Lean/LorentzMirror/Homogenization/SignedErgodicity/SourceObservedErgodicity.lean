import LorentzMirror.Homogenization.SignedErgodicity.InvariantObservedEvent
import LorentzMirror.Homogenization.SourceRootedCurrent

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention ClippedProbeScale

/-- On the original source hierarchy, sufficiently small positive
density gives ergodicity of the uncut signed law. The selected odd
branching and expansion slope work for every injective sign rank. -/
theorem exists_odd_sourceObservedErgodic (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (A : Set (RootedZeroSignedSample b (n+3))), MeasurableSet A →
          (∀ q : Site (n+3),
            shiftZeroObserved (B := box p) q ⁻¹' A =ᵐ[zeroObservedLaw b (n+3) p rank] A) →
          (∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, z ∈ A) ∨
            (∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, z ∉ A) := by
  obtain ⟨b,hodd,hb,hb',s,hs,witness⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb₀ : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  refine ⟨b,hodd,by omega,s,hs,?_⟩
  let a : ℝ := 2
  let m : ℝ := trailEncounterConstant (n+3)
  have ha : 0 < a := by norm_num [a]
  have hm : 0 ≤ m := by unfold m trailEncounterConstant trailBranchFactor; positivity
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
  obtain ⟨hK,hslope,hface,_⟩ := hC
  have h6 : 6 ≤ B := by omega
  intro hB' hb' rank hr A hA hInv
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
  let transverse := CutVolume.transverseAxis (show 2 ≤ n+3 by omega)
  have hne := CutVolume.transverseAxis_ne (show 2 ≤ n+3 by omega)
  have hmiss (a : State (n+3)) :=
    rootedZeroCutMiss_measure_zero_of_witness p hp' h6 hb hd transverse hne
      L K M N hbudget slope c κ hc hκ hsmall hcost (fun top => hWitness _ top) a
  exact observedZero_invariant_aeconst (B := B) p slope 0 hb₀ L K M hK hslope hface hη
    transverse hne hmiss rank hr A hA hInv

end LorentzMirror.Homogenization
