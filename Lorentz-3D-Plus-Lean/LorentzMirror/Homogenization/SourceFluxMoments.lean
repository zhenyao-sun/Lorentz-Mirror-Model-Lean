import LorentzMirror.Homogenization.FiniteFluxMomentMarginal
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface
import LorentzMirror.Moments.FullBoxJumpScale

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention
open LorentzMirror.Retention.ClippedProbeScale

variable {d b B : ℕ} [NeZero B] [NeZero b]

/-- An actual infinite physical departure-arrow moment, uniform in the positive
cut rate, original port name and direction of the coordinate. -/
theorem rootedFluxMoment_of_fullBoxWitness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hw : ∀ n, FullBoxWitnessBound (fluxBoxAnchor B b n : Site d) B b n p L K M h
      (ENNReal.ofReal (Real.exp (-κ)))) (r : ℕ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
      ∀ (rate : I), 0 < (rate : ℝ) → ∀ (rank : State d → ℕ), Function.Injective rank →
        ∀ (a : PhysicalDart d) (i : Fin d),
          (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)
            ∂rootedSignedLaw b d p rate) ≤ A := by
  obtain ⟨R,_,hR⟩ := fluxProfileUnsignedMoment_integral_le p hp hB hb hd transverse offAxis
    L K M N hbudget h c κ hc hκ hsmall hcost r
  let A : ℝ≥0∞ := ENNReal.ofReal (((B : ℝ)^d * 2^r) * R)
  refine ⟨A,ENNReal.ofReal_lt_top,?_⟩
  intro rate hrate rank hr a i
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
    omega
  refine (rootedFluxSlotMoment_lintegral_le_liminf_of_measurable (B := B) (b := b)
    L M K h rank hr hb₀ a i r p rate hrate
    (fun n => measurable_rootedFiniteFluxSlotMoment L M K h rank hr n a i r)).trans ?_
  apply liminf_le_of_frequently_le'
  exact (Filter.Eventually.of_forall fun n =>
    rootedFluxSlotMoment_lintegral_le_of_profile_bound (B := B) (b := b)
      n L K M h rank hr a i r p rate R (hR n rate (hw n))).frequently


theorem rootedCoreFluxMoment_of_fullBoxWitness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hw : ∀ n, FullBoxWitnessBound (fluxBoxAnchor B b n : Site d) B b n p L K M h
      (ENNReal.ofReal (Real.exp (-κ)))) (r : ℕ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧
      ∀ (rate : I), 0 < (rate : ℝ) → ∀ (rank : State d → ℕ), Function.Injective rank →
        ∀ (a : State d) (i : Fin d),
          (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i r z)
            ∂rootedSignedLaw b d p rate) ≤ A := by
  obtain ⟨A,hA,h⟩ := rootedFluxMoment_of_fullBoxWitness p hp hB hb hd transverse offAxis
    L K M N hbudget h c κ hc hκ hsmall hcost hw r
  exact ⟨A,hA,fun rate hrate rank hr a i => h rate hrate rank hr (.inl a) i⟩

/-- Fourth moments at the very same source geometry selected by the
full-box witness, with one bound for all rates and physical departure slots. -/
theorem sourceFluxFourthMoment_eventually (n b : ℕ) (hb : 16*(3^(n+3)+2) ≤ b)
    (s : ℝ)
    (hw : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
        (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
      ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (rate : I), 0 < (rate : ℝ) →
        ∀ (rank : State (n+3) → ℕ), Function.Injective rank →
          ∀ (a : PhysicalDart (n+3)) (i : Fin (n+3)),
            (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank a i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A := by
  let m : ℝ := trailEncounterConstant (n+3)
  have hm : 0 ≤ m := by unfold m trailEncounterConstant trailBranchFactor; positivity
  have hd : 0 < n+3 := by omega
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num),
    fullBoxJumpScale_of_cap_eventually (n+3) b hd m hm,hw] with p hp hp1 hJ hW
  change 0 < p at hp
  let B := box p
  let K := expansionSliceQuota p
  let M := ⌊m*p*(B:ℝ)⌋₊
  let slope := s*p*(B:ℝ)
  let κ := -(2*Real.log p)
  let N := B/(12*(n+3))
  let c := (flagLowerMass (n+3) p).toReal * B/(48*((n+3 : ℕ) : ℝ))
  obtain ⟨hB,_,hbudget,hc,hcost⟩ := hJ
  have h6 : 6 ≤ B := by omega
  intro hB' hb'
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
      FullBoxWitnessBound x B b t p (lineMarkQuota p) K M slope (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hExp]
    exact hW x t
  exact rootedFluxMoment_of_fullBoxWitness p hp' h6 hb hd
    (CutVolume.transverseAxis (by omega)) (CutVolume.transverseAxis_ne (by omega))
    (lineMarkQuota p) K M N hbudget slope c κ hc hκ hsmall hcost (fun t => hWitness _ t) 4

theorem sourceCoreFluxFourthMoment_eventually (n b : ℕ) (hb : 16*(3^(n+3)+2) ≤ b)
    (s : ℝ)
    (hw : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
        (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
      ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (rate : I), 0 < (rate : ℝ) →
        ∀ (rank : State (n+3) → ℕ), Function.Injective rank →
          ∀ (a : State (n+3)) (i : Fin (n+3)),
            (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank (.inl a) i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A := by
  filter_upwards [sourceFluxFourthMoment_eventually n b hb s hw] with p hp
  intro hB' hb'
  obtain ⟨A,hA,h⟩ := hp
  exact ⟨A,hA,fun rate hrate rank hr a i => h rate hrate rank hr (.inl a) i⟩

end LorentzMirror.Homogenization
