import LorentzMirror.Homogenization.TerminalMassPalmRecenter
import LorentzMirror.Homogenization.PhysicalAnchorRareRoot
import LorentzMirror.Homogenization.TerminalMassNamedPayoff

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
set_option maxHeartbeats 1000000

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- The conditioning in the rare-root theorem and the gate of the
terminal mass are literally the same under the original signed law. -/
theorem doubleSourceSignedPalm_eq_terminalMassPalm {d : ℕ} (p : ℝ) (rate : I)
    (rank : State d → ℕ) (a : State d) :
    doubleSourceSignedPalm (b := b) p rate a rank =
      cond (rootedSignedLaw b d p rate) (terminalMassPalmGate rank a) := rfl

theorem rareRootCutRate_eq_quadraticTerminalCutRate (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    rareRootCutRate ε = quadraticTerminalCutRate ε hε hε₁ := by
  apply Subtype.ext
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    (show ε^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _,pow_le_one₀ hε.le hε₁⟩))

/-- Applying (24) to all finitely many residue roots controls the
normalized Palm error throughout a macroscopic box. The tolerance is
uniform over all physical cells, including those at negative coordinates. -/
theorem terminalBoxPalmError_fourier_ordered_zero
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (hθ : ∀ (r : PositiveRootSlot (n+3)), r.1 ∈ CutVolume.cellSites 0 B →
      environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site (n+3))) (hex : ∀ x, ∀ᶠ j in atTop, x ∈ boxes j)
    (k : Space (n+3)) (ref : Port (n+3)) (l u : Space (n+3)) (hlu : ∀ i, l i ≤ u i)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0)) :
    let rate j := quadraticTerminalCutRate (ε j) (hε j) (hle j)
    let f j := midpointFourierPayoff k (ε j)
    let U j (a : State (n+3)) (z : RootedSignedSample b (n+3)) :=
      reportedWalkMean a (f j) (rootedGraphReport (B := B) L M K h rank z)
    let A j (x : Site (n+3)) (δ : ℝ) (z : RootedSignedSample b (n+3)) :=
      terminalAnchorAverageField
        (fun q => spatialAnchorValue (B := B) L M K h rank (f j) ref q z)
        (ε j*(B:ℝ)) δ (terminalMassMeshPoint (ε j) x)
    ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop,
      terminalBoxPalmError p (ε j) (rate j) l u rank (U j) (fun x => A j x δ) < η := by
  intro rate f U A η hη
  have hb₁ : 1 < b := by
    have hb₂ := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  let d := n+3
  let cells := CutVolume.cellSites (0 : Site d) B
  let C := (d : ℝ) * (|terminalMassBoxVolume l u|+1)+1
  have hC : 0 < C := by unfold C; positivity
  let t := η/(2*C)
  have ht : 0 < t := by unfold t; positivity
  have hn : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hε⟩
  have hslots : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (x : cells) (i : Fin d) (side : Bool),
      ∀ᶠ j in atTop, ∫ s,
        ‖U j (plantedTerminalName (x.val,(i,true)) side) s -
          rootedAnchorMean (B := B) L M K h rank (f j) ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊ s‖
          ∂doubleSourceSignedPalm (b := b) p (rate j) (x.val,(i,true)) rank < t := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun i => eventually_all.mpr fun side => ?_
    let r : PositiveRootSlot d := (x.val,i)
    have H := rootedFourier_rareRootComparison (b := b) (B := B) p hp hB hb transverse hne
      L K M N hbudget h c κ hc hκ hcap hsize hpos hsmallκ hcost w r x.property
      (hθ r x.property) rank hr (fun j => k j) ref side (ENNReal.ofReal t) (ENNReal.ofReal_pos.mpr ht)
    filter_upwards [H] with δ hδ
    filter_upwards [hn.eventually hδ] with j hj
    let μ := doubleSourceSignedPalm (b := b) p (rate j) r.state rank
    have hprob : IsProbabilityMeasure (rootedSignedLaw b d p (rate j)) := by
      unfold rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
      infer_instance
    haveI : IsFiniteMeasure μ := by unfold μ doubleSourceSignedPalm; infer_instance
    let a := plantedTerminalName r.state side
    let g (z : RootedSignedSample b d) := rootedAnchorMean (B := B) L M K h rank (f j) ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊ z
    have hf₁ (s : State d) : ‖f j s‖ ≤ 1 := (norm_midpointFourierPayoff k (ε j) s).le
    have hUm := (measurable_reportedWalkMean a (f j)).comp
      (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
    have hgm : Measurable g :=
      measurable_rootedAnchorMean (B := B) (b := b) L M K h rank (f j) hf₁ ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊
    have hI : Integrable (fun z => ‖U j a z - g z‖) μ := by
      refine Integrable.of_bound (hUm.sub hgm).norm.aestronglyMeasurable 2 (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by
        linarith [reportedWalkMean_norm_le _ zero_le_one hf₁ a (rootedGraphReport (B := B) L M K h rank z),
          norm_rootedAnchorMean_le (B := B) L M K h rank (f j) hf₁ ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊ z])
    change (∫ z, ‖U j a z-g z‖ ∂μ) < t
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).1
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => norm_nonneg _)]
    have hs : a = r.state ∨ a = reverseState r.state := by
      cases side <;> simp [a,plantedTerminalName]
    have ha := rootedObservedWalkValue_source_eq_reportedWalkMean (B := B) (b := b)
      L M K h rank (f j) r.state a hs
    simpa only [groundedFourierPayoff_eq_midpointFourierPayoff,ha,
      rareRootCutRate_eq_quadraticTerminalCutRate (ε j) (hε j) (hle j), μ,g,U,f,a] using hj
  have hvol := terminalMassSites_scaled_card_tendsto ε hε hlim l u hlu
  have hvol' : ∀ᶠ j in atTop, (ε j)^d * (terminalMassSites (ε j) l u).card < |terminalMassBoxVolume l u|+1 :=
    hvol.eventually_lt_const (by linarith [le_abs_self (terminalMassBoxVolume l u)])
  filter_upwards [hslots] with δ hδ
  have hs := eventually_all.mpr (fun x : cells => eventually_all.mpr fun i : Fin d =>
    eventually_all.mpr fun side : Bool => hδ x i side)
  filter_upwards [hs,hvol'] with j hj hjvol
  have hslot (x : Site d) (i : Fin d) :
      terminalMassPalmError p (rate j) rank (x,(i,true)) (U j) (A j x δ) ≤ 2*t := by
    let q (l : Fin d) := x l/(B:ℤ)
    let r (l : Fin d) := x l % (B:ℤ)
    have hs := positiveRootSlot_eq_shift_cellResidue (B := B) x i
    have hrc : r ∈ cells := by
      classical
      change r ∈ CutVolume.cellSites (0 : Site d) B
      rw [CutVolume.cellSites,Finset.mem_image]
      refine ⟨fun l => ⟨(r l).toNat, by have := (hs.2 l).2; dsimp [r] at *; omega⟩,
        Finset.mem_univ _,?_⟩
      funext l
      have := (hs.2 l).1
      dsimp [r] at *
      omega
    have hM := terminalAnchorAverageField_eq_rootedAnchorMean_at_site (b := b)
      (B := B) L M K h rank (f j) ref (ε j) δ (hε j) x
    have hr' : (x,(i,true)) = shiftState (cellOffset B q) (r,(i,true)) := hs.1
    have hM' : A j x δ = rootedAnchorMean (B := B) L M K h rank (f j) ref q ⌊δ/(ε j*(B:ℝ))⌋₊ :=
      funext hM
    rw [hM',hr']
    have hshift := terminalMassPalmError_fourier_shift (B := B) (b := b)
      L M K h p (rate j) (pow_pos (hε j) 2) hb₁ rank hr boxes hex k (ε j) ref q
      ⌊δ/(ε j*(B:ℝ))⌋₊ (r,(i,true))
    rw [hshift]
    let ν := doubleSourceSignedPalm (b := b) p (rate j) (r,(i,true)) rank
    have hprob : IsProbabilityMeasure (rootedSignedLaw b d p (rate j)) := by
      unfold rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
      infer_instance
    haveI : IsFiniteMeasure ν := by unfold ν doubleSourceSignedPalm; infer_instance
    let g := rootedAnchorMean (B := B) (b := b) L M K h rank (f j) ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊
    have hf₁ (s : State d) : ‖f j s‖ ≤ 1 := (norm_midpointFourierPayoff k (ε j) s).le
    have hI (a : State d) : Integrable (fun z => ‖U j a z-g z‖) ν := by
      have hm := (measurable_reportedWalkMean a (f j)).comp
        (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
      refine Integrable.of_bound (hm.sub (measurable_rootedAnchorMean (B := B) (b := b) L M K h rank (f j) hf₁ ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊)).norm.aestronglyMeasurable
        2 (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by
        linarith [reportedWalkMean_norm_le _ zero_le_one hf₁ a (rootedGraphReport (B := B) L M K h rank z),
          norm_rootedAnchorMean_le (B := B) L M K h rank (f j) hf₁ ref 0 ⌊δ/(ε j*(B:ℝ))⌋₊ z])
    change (∫ z, ‖U j (r,(i,true)) z-g z‖ + ‖U j (reverseState (r,(i,true))) z-g z‖ ∂ν) ≤ _
    rw [integral_add (hI _) (hI _),two_mul]
    exact add_le_add (by simpa only [plantedTerminalName,ite_false, Bool.false_eq_true,g,ν] using (hj ⟨r,hrc⟩ i false).le)
      (by simpa only [plantedTerminalName,ite_true,g,ν] using (hj ⟨r,hrc⟩ i true).le)
  unfold terminalBoxPalmError
  calc
    _ ≤ (ε j)^d * ∑ _x ∈ terminalMassSites (ε j) l u, ∑ _i : Fin d, (2*t) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hslot x i)
        (pow_nonneg (hε j).le _)
    _ = ((ε j)^d * (terminalMassSites (ε j) l u).card) * (d:ℝ) * (2*t) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      ring
    _ ≤ (|terminalMassBoxVolume l u|+1) * (d:ℝ) * (2*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjvol.le (by positivity)) (by positivity)
    _ < η := by
      have ht' : 2*t*C = η := by unfold t; field_simp
      rw [← ht']
      unfold C
      nlinarith

end
end LorentzMirror.Homogenization
