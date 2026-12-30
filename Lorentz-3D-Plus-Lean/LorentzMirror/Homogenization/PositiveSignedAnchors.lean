import LorentzMirror.Homogenization.PositiveAnchorWindowMean
import LorentzMirror.Homogenization.PhysicalWaveSymmetry
import LorentzMirror.Homogenization.SignedAnchorSymmetry

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

/-- The actual transported and lexicographic anchors are connected
by an original comparison word in the transformed root geometry. -/
theorem ae_signedAnchor_eligible (hb : 3 ≤ b) (L M K h p : ℝ)
    (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h) (rate : I)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool) :
    ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
      let z' := signedPositiveSample B e flip z
      ∀ (q x y : Site (n+3)) (j k : ℕ),
        zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
          (sampleDigits z.1) q = some (j,x) →
        zeroCutAnchor (B := B) L M K h (sampleMark z'.1) (sampleMatching z'.1)
          (sampleDigits z'.1) (signedCellName e flip q) = some (k,y) →
        ∃ w, originalRouteEligible (B := B) L M K h (z'.1.1,z'.1.2.1)
          (signedCellName e flip q) (b^k) (signedCellSite B e flip x) y w := by
  let d := n+3
  let γ := gridDigitLaw b d
  let ξ := markedCutSampleLaw d p rate
  let ρ := rootedSignedLaw b d p rate
  let P := signedPositiveSample (b := b) B e flip
  have hP : MeasurePreserving P ρ ρ := signedPositiveSample_preserves B e flip p rate
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hg : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      ρ (γ.prod ξ) := measurePreserving_fst
  have hd : MeasurePreserving (fun z : RootedSignedSample b d => (P z).1.1) ρ γ :=
    measurePreserving_fst.comp (hg.comp hP)
  have hm : MeasurePreserving (fun z : RootedSignedSample b d => (P z).1.2.1)
      ρ (markedEnvironmentLaw d p) :=
    (measurePreserving_fst (μ := markedEnvironmentLaw d p) (ν := latticeCutLaw d rate)).comp
      (measurePreserving_snd.comp (hg.comp hP))
  filter_upwards [hd.quasiMeasurePreserving.ae
    (digitRootBox_exhausts_ae (B := B) (d := d) (by omega : 1 < b) (NeZero.pos B)),
    hm.quasiMeasurePreserving.ae (markedEnvironment_blank_ae d p)] with z hex hblank
  intro z' q x y j k hx hy
  exact zeroCutAnchor_signed_comparisonRoute hb e flip z.1.2.1 z.1.1
    q x y L M K h hcap hsize hpos j k hx hy hex hblank

/-- On the actual transformed positive-rate graph, changing from the
transported anchor to the relative lexicographic anchor costs its
named physical route energy and the actual cut-interruption term. -/
theorem ae_signedAnchor_grounded_window_le (hb : 3 ≤ b) (L M K h p : ℝ)
    (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rate : I) (hcut : 0 < (rate : ℝ))
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (f : State (n+3) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (ref : Port (n+3)) :
    ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
      let z' := signedPositiveSample B e flip z
      let rank' := rank ∘ (signedCellState B e flip).symm
      let u (x : Site (n+3)) := chartGroundedWalkMean
        (rootedInfiniteChart (B := B) L M K h rank' z') f (.inl (x,ref))
      let G (a : State (n+3)) := ‖rootedGroundedWalkGradient
        (B := B) L M K h rank' f (.inl a) z'‖
      ∀ (q x y : Site (n+3)) (j k : ℕ),
        zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
          (sampleDigits z.1) q = some (j,x) →
        zeroCutAnchor (B := B) L M K h (sampleMark z'.1) (sampleMatching z'.1)
          (sampleDigits z'.1) (signedCellName e flip q) = some (k,y) →
        let q' := signedCellName e flip q
        let S := anchorWindowSites B q' (b^k)
        ‖u (signedCellSite B e flip x) - u y‖ ≤
          2 * S.card * (∑ s ∈ S, ∑ a : Port (n+3), G (s,a)) +
          (anchorWindowInterruption B q' (b^k)).indicator (fun _ => (2 : ℝ)) z' := by
  let r := rank ∘ (signedCellState B e flip).symm
  have hir : Function.Injective r := hr.comp (signedCellState B e flip).symm.injective
  have hP := signedPositiveSample_preserves (b := b) B e flip p rate
  filter_upwards [ae_signedAnchor_eligible hb L M K h p hcap hsize hpos rate e flip,
    hP.quasiMeasurePreserving.ae (ae_originalRoute_grounded_window_le (B := B) L M K h r hir
      (by omega : 1 < b) p rate hcut f hf ref)] with z hroute hw
  intro z' rank' u G q x y j k hx hy q' S
  obtain ⟨word,hword⟩ := hroute q x y j k hx hy
  exact hw q' (signedCellSite B e flip x) y (b^k) word hword

/-- The actual pair readout. Both entries are living in the transformed
chart, and the height is that of the transformed lexicographic anchor. -/
noncomputable def signedAnchorPairRead (L M K h : ℝ)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool) (q : Site (n+3))
    (z : RootedSignedSample b (n+3)) : Option (ℕ × Site (n+3) × Site (n+3)) :=
  let z' := signedPositiveSample B e flip z
  match zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q,
    zeroCutAnchor (B := B) L M K h (sampleMark z'.1) (sampleMatching z'.1) (sampleDigits z'.1)
      (signedCellName e flip q) with
  | some (_,x), some (k,y) => some (k,signedCellSite B e flip x,y)
  | _, _ => none

/-- On any window admitting the actual pair readout at height at most
J, the transformed Fourier mean pays only the order-ε gradient budget
and the order-ε² cut budget of that deterministic window. -/
theorem lintegral_signedAnchor_grounded_window_le (hb : 3 ≤ b) (L M K h p : ℝ)
    (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space (n+3))
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (ref : Port (n+3))
    (q : Site (n+3)) (J : ℕ) (E : Set (RootedSignedSample b (n+3)))
    (hE : ∀ᵐ z ∂(rootedSignedLaw b (n+3) p rate).restrict E,
      ∃ j x y, signedAnchorPairRead (B := B) L M K h e flip q z = some (j,x,y) ∧ j ≤ J) :
    let d := n+3
    let R := b^J
    let μ := rootedSignedLaw b d p rate
    let rank' := rank ∘ (signedCellState B e flip).symm
    let P := signedPositiveSample (b := b) B e flip
    let u (z : RootedSignedSample b d) (x : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank' (P z)) (midpointFourierPayoff k ε) (.inl (x,ref))
    let err (z : RootedSignedSample b d) :=
      match signedAnchorPairRead (B := B) L M K h e flip q z with
      | some (_,x,y) => ‖u z x - u z y‖
      | none => 0
    (∫⁻ z in E, ENNReal.ofReal (err z) ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^
          (1/2 : ℝ) * (μ E)^(1/2 : ℝ)) +
      2 * ((anchorWindowSites B (signedCellName e flip q) R).card : ℝ≥0∞) * d * ENNReal.ofReal (ε^2) := by
  intro d R μ rank' P u err
  let a (z : RootedSignedSample b d) := (signedAnchorPairRead (B := B) L M K h e flip q z).getD (0,0,0)
  let X z := (a z).2.1
  let Y z := (a z).2.2
  have hP : MeasurePreserving P μ μ := signedPositiveSample_preserves B e flip p rate
  have hRank : Function.Injective rank' := hr.comp (signedCellState B e flip).symm.injective
  have hroute : ∀ᵐ z ∂μ.restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h ((P z).1.1,(P z).1.2.1)
        (signedCellName e flip q) R (X z) (Y z) w := by
    filter_upwards [ae_restrict_of_ae (ae_signedAnchor_eligible hb L M K h p hcap hsize hpos
      rate e flip),hE] with z h hz
    obtain ⟨j,x,y,ha,hj⟩ := hz
    have hxy : X z = x ∧ Y z = y := by simp [X,Y,a,ha]
    rw [hxy.1,hxy.2]
    dsimp only [signedAnchorPairRead] at ha
    split at ha
    · rename_i j₁ x₁ j₂ y₂ h₁ h₂
      have he : (j₂,signedCellSite B e flip x₁,y₂) = (j,x,y) := Option.some.inj ha
      have hx : signedCellSite B e flip x₁ = x := congrArg (fun r : ℕ × Site d × Site d => r.2.1) he
      have hy : y₂ = y := congrArg (fun r : ℕ × Site d × Site d => r.2.2) he
      have hj₂ : j₂ = j := congrArg Prod.fst he
      obtain ⟨w,hw⟩ := h q x₁ y₂ j₁ j₂ h₁ h₂
      refine ⟨w,?_⟩
      rw [← hx,← hy]
      have hR : (b^j₂ : ℕ) ≤ R := by
        rw [hj₂]
        exact Nat.pow_le_pow_right (by omega : 0 < b) hj
      refine ⟨hw.1,hw.2.1,fun a ha => ?_⟩
      obtain ⟨hp,hl,ht,hw,hrest⟩ := hw.2.2 a ha
      exact ⟨hp,hl,ht,fun m hm i => (hw m hm i).trans (by exact_mod_cast hR),hrest⟩
    · contradiction
  calc
    _ = ∫⁻ z in E, ENNReal.ofReal ‖u z (X z) - u z (Y z)‖ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hE] with z hz
      obtain ⟨j,x,y,hj,_⟩ := hz
      simp [err,X,Y,a,hj]
    _ ≤ _ := lintegral_originalRoute_grounded_window_le_map (B := B) L M K h rank' hRank
      (by omega : 1 < b) p rate ε hε hrate k ref (signedCellName e flip q) R E X Y P hP hroute

end LorentzMirror.Homogenization
