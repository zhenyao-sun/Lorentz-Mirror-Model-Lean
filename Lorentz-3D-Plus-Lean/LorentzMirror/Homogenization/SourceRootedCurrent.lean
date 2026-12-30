import LorentzMirror.Homogenization.RootedZeroCurrentDivergence
import LorentzMirror.Homogenization.ZeroWalkJumpTail
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface
import LorentzMirror.Moments.FullBoxCovarianceScale
import LorentzMirror.Moments.FullBoxJumpScale

open Filter MeasureTheory LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume

/-- For the original source parameters, the actual rooted finite
resolvents converge strongly in (L^2) at every fixed positive cut
rate. The branching choice and the density interval are independent
of the root, coordinate, cut rate and common sign rank. At zero cut,
nonreturning rays reach the retained core and the actual coordinate
current is a strong square-integrable limit on the zero-cut law. -/
theorem sourceRootedCurrents_with_jumpSquare_of_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
        FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
          (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ))
          (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        (∀ (a : State (n+3)) (i : Fin (n+3)),
          (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := box p) (lineMarkQuota p)
            (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ)) a i z|^2)
              ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞) ∧
        (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
          (rootedZeroCutMiss (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
            (expansionSliceQuota p) (s*p*(box p:ℝ)) a) = 0) ∧
        (∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
            (J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p)),
            (∀ j, 0 ≤ clip j) ∧
            (∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
              rootedZeroPolynomialAt (B := box p) (b := b)
                (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
                (s*p*(box p:ℝ)) rank a i (order j) (coeff j)) - (J a i : _ → ℝ))
              2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0)) ∧
            (∀ a i, ∀ᵐ z ∂rootedZeroSignedLaw b (n+3) p, -(∑ q, J (a.1,q) i z) =
              rootedZeroForcingAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i z) ∧
            ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
              ∀ (rate : I) (hpos : 0 < (rate : ℝ)) a i,
                ∃ Jr : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
                  Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
                    top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
                    (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 Jr) ∧
                  ∀ j, eLpNorm ((Jr : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
                    rootedInfinitePolynomialAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                    (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i (order j) (coeff j))
                    2 (rootedSignedLaw b (n+3) p rate) ≤ δ j) ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)),
        ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 j) := by
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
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
  obtain ⟨hK,hslope,hface,hcov⟩ := hC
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
      FullBoxWitnessBound x B b t p L K M slope (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hExp]
    exact hW x t
  have hmiss (a : State (n+3)) :=
    rootedZeroCutMiss_measure_zero_of_witness p hp' h6 hb hd
      (CutVolume.transverseAxis (by omega)) (CutVolume.transverseAxis_ne (by omega))
      L K M N hbudget slope c κ hc hκ hsmall hcost (fun top => hWitness _ top) a
  have hposlim (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
      (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)) :=
    rootedFiniteResolventAt_tendsto_of_fullBoxWitness n B b p hp' h6 hb L K M N hbudget slope c κ
      hc hκ hsmall hcost hK hslope (CutVolume.transverseAxis (by omega)) (CutVolume.transverseAxis_ne (by omega))
      rank hr rate hpos a i (fun top => hWitness _ top) hη hface hcov
  have hsquare (a : State (n+3)) (i : Fin (n+3)) :=
    zeroGeometryDisplacement_square_lt_top_of_fullBoxWitness p hp' h6 hb hd
      (CutVolume.transverseAxis (by omega)) (CutVolume.transverseAxis_ne (by omega))
      L K M N hbudget slope c κ hc hκ hsmall hcost (fun top => hWitness _ top) a i
  refine ⟨hsquare,hmiss,?_,hposlim⟩
  · intro rank hr
    obtain ⟨order,coeff,clip,δ,hclip,hδ,hwindow⟩ :=
      rootedZeroCurrent_windows_of_fullBoxWitness n B b p hp' h6 hb L K M N hbudget slope c κ
        hc hκ hsmall hcost hK hslope (CutVolume.transverseAxis (by omega)) (CutVolume.transverseAxis_ne (by omega))
        rank hr (fun top => hWitness _ top) hη hface hcov
    have hex (a : State (n+3)) (i : Fin (n+3)) :=
      rootedZeroCurrent_exists (B := B) L K M slope rank hr hb₀ p hmiss a i order coeff clip hclip
        δ hδ (hwindow 0 a i)
    choose J hJ using hex
    refine ⟨order,coeff,clip,J,hclip,hJ,?_,δ,hδ,?_⟩
    · intro a i
      exact rootedZeroCurrent_divergence (B := B) L K M slope rank hr hb₀ p hmiss a i
        order coeff clip δ hδ (fun j q => hwindow 0 (a.1,q) i j) (fun q => J (a.1,q) i)
        (fun q => hJ (a.1,q) i)
    · intro rate hpos a i
      obtain ⟨Jr,hJr⟩ := hposlim rank hr rate hpos a i
      exact ⟨Jr,hJr,fun j => rootedResolventAt_window_error (B := B) L K M slope rank hr hb₀ p
        rate hpos a i (order j) (coeff j) (clip j) (hclip j) (δ j) Jr hJr (hwindow rate a i j)⟩

theorem exists_odd_sourceRootedCurrents_with_jumpSquare (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        (∀ (a : State (n+3)) (i : Fin (n+3)),
          (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := box p) (lineMarkQuota p)
            (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ)) a i z|^2)
              ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞) ∧
        (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
          (rootedZeroCutMiss (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
            (expansionSliceQuota p) (s*p*(box p:ℝ)) a) = 0) ∧
        (∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
            (J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p)),
            (∀ j, 0 ≤ clip j) ∧
            (∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
              rootedZeroPolynomialAt (B := box p) (b := b)
                (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
                (s*p*(box p:ℝ)) rank a i (order j) (coeff j)) - (J a i : _ → ℝ))
              2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0)) ∧
            (∀ a i, ∀ᵐ z ∂rootedZeroSignedLaw b (n+3) p, -(∑ q, J (a.1,q) i z) =
              rootedZeroForcingAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i z) ∧
            ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
              ∀ (rate : I) (hpos : 0 < (rate : ℝ)) a i,
                ∃ Jr : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
                  Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
                    top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
                    (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 Jr) ∧
                  ∀ j, eLpNorm ((Jr : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
                    rootedInfinitePolynomialAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                    (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i (order j) (coeff j))
                    2 (rootedSignedLaw b (n+3) p rate) ≤ δ j) ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)),
        ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 j) := by
  obtain ⟨b,hodd,hb,hb',s,hs,witness⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  exact ⟨b,hodd,hb₀,s,hs,sourceRootedCurrents_with_jumpSquare_of_witness n b hb hb' s hs witness⟩

theorem exists_odd_sourceRootedCurrents (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
          (rootedZeroCutMiss (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
            (expansionSliceQuota p) (s*p*(box p:ℝ)) a) = 0) ∧
        (∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
            (J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p)),
            (∀ j, 0 ≤ clip j) ∧
            (∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
              rootedZeroPolynomialAt (B := box p) (b := b)
                (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
                (s*p*(box p:ℝ)) rank a i (order j) (coeff j)) - (J a i : _ → ℝ))
              2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0)) ∧
            (∀ a i, ∀ᵐ z ∂rootedZeroSignedLaw b (n+3) p, -(∑ q, J (a.1,q) i z) =
              rootedZeroForcingAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i z) ∧
            ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
              ∀ (rate : I) (hpos : 0 < (rate : ℝ)) a i,
                ∃ Jr : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
                  Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
                    top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
                    (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 Jr) ∧
                  ∀ j, eLpNorm ((Jr : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
                    rootedInfinitePolynomialAt (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                    (expansionSliceQuota p) (s*p*(box p:ℝ)) rank a i (order j) (coeff j))
                    2 (rootedSignedLaw b (n+3) p rate) ≤ δ j) ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)),
        ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 j) := by
  obtain ⟨b,hodd,hb,s,hs,hp⟩ := exists_odd_sourceRootedCurrents_with_jumpSquare n
  refine ⟨b,hodd,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb
  exact (@hp hB hb).2

/-- For the original source parameters, the actual rooted finite
resolvents converge strongly in (L^2) at every fixed positive cut
rate. The branching choice and the density interval are independent
of the root, coordinate, cut rate and common sign rank. At zero cut,
nonreturning rays reach the retained core almost surely. -/
theorem exists_odd_sourceRootedCurrentAndZeroReached (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
          (rootedZeroCutMiss (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
            (expansionSliceQuota p) (s*p*(box p:ℝ)) a) = 0) ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)),
        ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 j) := by
  obtain ⟨b,hodd,hb,s,hs,hp⟩ := exists_odd_sourceRootedCurrents n
  refine ⟨b,hodd,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb
  exact ⟨(@hp hB hb).1,(@hp hB hb).2.2⟩

/-- For the original source parameters, the actual rooted finite
resolvents converge strongly in (L^2) at every fixed positive cut
rate. The branching choice and the density interval are independent
of the root, coordinate, cut rate and common sign rank. -/
theorem exists_odd_sourceRootedResolventAt_tendsto (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (a : State (n+3)) (i : Fin (n+3)),
        ∃ j : Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 j) := by
  obtain ⟨b,hodd,hb,s,hs,hp⟩ := exists_odd_sourceRootedCurrentAndZeroReached n
  refine ⟨b,hodd,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb
  exact (@hp hB hb).2

/-- On the same source interval, the named current on a complete
physical port star and its divergence source converge jointly in
the corresponding rooted square-integrable spaces. -/
theorem exists_odd_sourceRootedCurrent_and_divergence (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
          (rate : I) (hpos : 0 < (rate : ℝ)) (x : Site (n+3)) (i : Fin (n+3)),
        ∃ J : Port (n+3) → Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
          (∀ a, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr (x,a) i p rate).toLp _) atTop (𝓝 (J a))) ∧
          Tendsto (fun top => (rootedFiniteForcingAt_memLp (B := box p) (b := b)
            top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
            (s*p*(box p:ℝ)) rank hr x i p rate).toLp _) atTop (𝓝 (-(∑ a, J a))) := by
  obtain ⟨b,hodd,hb,s,hs,hp⟩ := exists_odd_sourceRootedResolventAt_tendsto n
  refine ⟨b,hodd,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb rank hr rate hpos x i
  choose J hJ using fun a : Port (n+3) => hp rank hr rate hpos (x,a) i
  exact ⟨J,hJ,rootedFiniteForcingAt_tendsto_of_current (B := box p)
    (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    (s*p*(box p:ℝ)) rank hr x i p rate J hJ⟩

end LorentzMirror.Homogenization
