import LorentzMirror.Homogenization.PhysicalSlopeOscillation
import LorentzMirror.Homogenization.ZeroWalkDisplacementBound
import LorentzMirror.Homogenization.AncestorRouteExpense

open Filter MeasureTheory ProbabilityTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

variable {b B n : ℕ} [NeZero b] [NeZero B]

local instance slopeEndpointMeasurable : MeasurableSpace (Option (PhysicalDart (n+3))) := ⊤
local instance slopeEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart (n+3))) :=
  ⟨fun _ => trivial⟩

private theorem measurable_zeroWalkPotentialChoice_atSlope (L M K h : ℝ)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a)) :
    Measurable (Function.uncurry (zeroWalkPotentialChoice (B := B) L M K h F)) := by
  let read (z : ZeroWalkView b (n+3) B × Option (PhysicalDart (n+3))) : ℝ :=
    match z.2 with
    | some (.inl a) => F z.1.1 a.1 - F z.1.1 (walkCellSite B 0 z.1.2)
    | _ => 0
  have hf' : Measurable (Function.uncurry F) := measurable_from_prod_countable_left hf
  have hsite : Measurable (fun v : ZeroWalkView b (n+3) B => F v.1 (walkCellSite B 0 v.2)) :=
    hf'.comp (measurable_fst.prodMk ((measurable_of_countable (walkCellSite B 0)).comp measurable_snd))
  have hread : Measurable read := by
    apply measurable_from_prod_countable_left
    rintro (_ | a | a)
    · exact measurable_const
    · exact ((hf a.1).comp measurable_fst).sub hsite
    · exact measurable_const
  convert (hread.comp (measurable_fst.prodMk
    (measurable_zeroWalkChosenEndpoint (B := B) (b := b) (d := n+3) L M K h))) using 1
  funext x
  obtain ⟨v,q⟩ := x
  rcases he : zeroWalkChosenEndpoint L M K h v q with _ | (a|a) <;>
    simp [Function.uncurry,Function.comp_def,zeroWalkPotentialChoice,read,he]

private theorem zeroWalkPotentialChoice_atSlope_square_integrable (L M K h p : ℝ)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1) :
    Integrable (fun x => (zeroWalkPotentialChoice L M K h F x.1 x.2)^2)
      ((zeroWalkPalmLaw (B := B) (b := b) L M K h p rank) ⊗ₘ (zeroWalkPortKernel L M K h true)) := by
  let f := zeroWalkPotentialChoice (B := B) L M K h F
  have hF := measurable_zeroWalkPotentialChoice_atSlope (B := B) L M K h F hf
  refine zeroWalkChoice_square_integrable L M K h p rank hr true hMass f hF ?_
  let g (v : ZeroWalkView b (n+3) B) (q : Port (n+3)) :=
    if q ∈ zeroWalkPorts L M K h true v then f v (some q) else 0
  have hG : Measurable (Function.uncurry g) := by
    apply measurable_from_prod_countable_left
    intro q
    exact (hF.comp (measurable_id.prodMk (measurable_const (a := some q)))).ite
      (measurableSet_mem_zeroWalkPorts L M K h true q) measurable_const
  have hfin (t : AmbientCell (n+3) B) (q : Port (n+3)) :
      (∫⁻ z, ENNReal.ofReal (|g (z,t) q|^2) ∂zeroObservedLaw b (n+3) p rank) < ⊤ := by
    let a := walkCellState (B := B) 0 (t,q)
    have hu := ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun z => sq_nonneg (w z a)))).mp (hw₂ a).integrable_sq.hasFiniteIntegral)
    refine (lintegral_mono_ae ?_).trans_lt hu
    filter_upwards [hw] with z hz
    by_cases hq : q ∈ zeroWalkPorts L M K h true (z,t)
    · have ha : zeroOutgoing (B := B) L M K h a z := (Finset.mem_filter.mp hq).2
      rcases he : observedZeroEndpoint (B := B) L M K h a z with _ | (v|v)
      · simp [g,hq,f,zeroWalkPotentialChoice,zeroWalkChosenEndpoint,a,he]
      · have hv : f (z,t) (some q) = F z v.1 - F z (walkCellSite B 0 t) := by
          have hc : zeroWalkChosenEndpoint (B := B) L M K h (z,t) (some q) = some (.inl v) := he
          unfold f zeroWalkPotentialChoice
          rw [hc]
        have heq : f (z,t) (some q) = w z a := hv.trans (hz a v ha.1 he).symm
        simp only [g,hq,ite_true,heq,sq_abs]
        exact le_rfl
      · simp [g,hq,f,zeroWalkPotentialChoice,zeroWalkChosenEndpoint,a,he]
    · simp [g,hq]
  have hbound := zeroWalkPortSquare_lt_top L M K h p rank true hMass g hG hfin
  refine (le_of_eq ?_).trans_lt hbound
  apply lintegral_congr
  intro v
  rw [lintegral_zeroWalkPortKernel,lintegral_zeroWalkPortKernel]
  apply Finset.sum_congr rfl
  intro q _
  cases q with
  | none => simp [f,zeroWalkPotentialChoice,zeroWalkChosenEndpoint]
  | some q =>
    by_cases hq : q ∈ zeroWalkPorts L M K h true v <;> simp [g,zeroWalkPortWeight,hq]

/-- The zero-slope difference potential has zero physical outgoing
increment. The block theorem is for the ordinary signed observation
and the walk uses degree-weighted sampling of the same geometry. -/
theorem ae_zeroObserved_zeroSlope_harmonicIncrement (hb : 3 ≤ b)
    (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank)
      (shiftZeroObserved (B := B)))
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hI : ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K h F q) 1
      (zeroObservedLaw b (n+3) p rank))
    (hslope : ∀ i, zeroObservedAnchorSlope (B := B) L M K h p rank F i = 0)
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1)
    (hharmonic : ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank,
      zeroWalkPortMean L M K h true (zeroWalkPotentialChoice L M K h F) v = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdisp : ∀ j : ℕ, let μ := zeroWalkFinitePathLaw L M K h p rank hr true j
      let D (z : ZeroWalkHistory b (n+3) B j) := realSite (zeroWalkHistoryPosition L M K h j z) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart j z).2)
      Integrable (fun z => ‖D z‖^2) μ ∧ (∫ z, ‖D z‖^2 ∂μ) ≤ C*j) :
    ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ t : AmbientCell (n+3) B, ∀ q : Port (n+3),
      q ∈ zeroWalkPorts L M K h true (z,t) →
        zeroWalkPotentialChoice L M K h F (z,t) (some q) = 0 := by
  have hJ := zeroWalkPalm_withinAnchor_expense_lt_top hb L M K h p hcap hsize hpos
    rank hr hMass F hf w hw₂ hw
  obtain ⟨center,hcenter,J,a,hJ₀,ha,hweighted⟩ :=
    zeroWalkPalm_anchorWeightedOscillation L M K h p rank hr hMass F hf hF hI hJ
  have hosc := zeroObservedAnchorOscillation_of_blockMeans L M K h p rank hr F hF hI hslope hblock
  let r (R : ℕ) := a*anchorCocycleOscillation (fun q => (hI q).toLp _) (3*R)
  have hr₀ (R : ℕ) : 0 ≤ r R :=
    mul_nonneg ha (anchorCocycleOscillation_nonneg _ _)
  have hrLim : Tendsto r atTop (𝓝 0) := by
    have hR : Tendsto (fun R : ℕ => 3*R) atTop atTop :=
      tendsto_atTop_mono (fun R => by change R ≤ 3*R; omega) tendsto_id
    simpa only [mul_zero,Function.comp_apply,r] using (hosc.comp hR).const_mul a
  have hdensity : 1 < b := by omega
  have hprob := zeroWalkPotentialDifference_subdiffusive L M K h p rank hr hdensity hmiss hMass
    F hf hF center hcenter C J hC hJ₀ r hr₀ hrLim hweighted hdisp
  exact ae_zeroObserved_harmonicPotentialChoice_eq_zero L M K h p rank hr hdensity hmiss
    hMass F hF (measurable_zeroWalkPotentialChoice_atSlope L M K h F hf)
    (zeroWalkPotentialChoice_atSlope_square_integrable L M K h p rank hr hMass F hf w hw₂ hw)
    hharmonic hprob

/-- Original-law ancestor tails and the signed block-mean law give
zero anchored slope its physical outgoing uniqueness. -/
theorem ae_zeroObserved_zeroSlope_harmonicIncrement_of_witness (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (witness : ∀ q : Site (n+3), ∀ j, FullBoxWitnessBound q B b j p L K M h r)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank)
      (shiftZeroObserved (B := B)))
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hslope : ∀ i, zeroObservedAnchorSlope (B := B) L M K h p rank F i = 0)
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (U : ℝ≥0∞) (hU : U < ⊤)
    (hbound : ∀ s, eLpNorm (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank) ≤ U)
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1)
    (hharmonic : ∀ᵐ v ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank,
      zeroWalkPortMean L M K h true (zeroWalkPotentialChoice L M K h F) v = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdisp : ∀ j : ℕ, let μ := zeroWalkFinitePathLaw L M K h p rank hr true j
      let D (z : ZeroWalkHistory b (n+3) B j) := realSite (zeroWalkHistoryPosition L M K h j z) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart j z).2)
      Integrable (fun z => ‖D z‖^2) μ ∧ (∫ z, ‖D z‖^2 ∂μ) ≤ C*j) :
    ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ t : AmbientCell (n+3) B, ∀ q : Port (n+3),
      q ∈ zeroWalkPorts L M K h true (z,t) →
        zeroWalkPotentialChoice L M K h F (z,t) (some q) = 0 := by
  have hI := zeroObservedAnchorIncrement_integrable_of_units L M K h p rank hr F hF
    (fun i => zeroObservedAnchorIncrement_unit_integrable hb L K M h p hcap hsize hpos
      rank hr i r hrsmall witness F hf w hw₂ U hU hbound hw)
  exact ae_zeroObserved_zeroSlope_harmonicIncrement hb L M K h p hcap hsize hpos rank hr hmiss
    hMass hblock F hf hF hI hslope w hw₂ (hw.mono fun _ h s t _ => h s t) hharmonic C hC hdisp

/-- Subtracting two physical potentials subtracts their named outgoing
increments on every chosen-port branch, including the idle branch. -/
theorem zeroWalkPotentialChoice_sub {d : ℕ} (L M K h : ℝ)
    (F G : RootedZeroSignedSample b d → Site d → ℝ)
    (v : ZeroWalkView b d B) (q : Option (Port d)) :
    zeroWalkPotentialChoice L M K h (fun z a => F z a-G z a) v q =
      zeroWalkPotentialChoice L M K h F v q-zeroWalkPotentialChoice L M K h G v q := by
  unfold zeroWalkPotentialChoice
  rcases zeroWalkChosenEndpoint L M K h v q with _ | (a|a)
  · simp
  · ring
  · simp

/-- The actual mean anchor slope is linear on integrable anchor
increments. This gives the zero slope of the difference of two
physical candidates with the same anchored slope. -/
theorem zeroObservedAnchorSlope_sub {d : ℕ} (L M K h p : ℝ)
    (rank : State d → ℕ) (F G : RootedZeroSignedSample b d → Site d → ℝ)
    (i : Fin d)
    (hF : Integrable (zeroObservedAnchorIncrement (B := B) L M K h F (anchorCellUnit i))
      (zeroObservedLaw b d p rank))
    (hG : Integrable (zeroObservedAnchorIncrement (B := B) L M K h G (anchorCellUnit i))
      (zeroObservedLaw b d p rank)) :
    zeroObservedAnchorSlope (B := B) L M K h p rank (fun z a => F z a-G z a) i =
      zeroObservedAnchorSlope (B := B) L M K h p rank F i -
        zeroObservedAnchorSlope (B := B) L M K h p rank G i := by
  have h := show zeroObservedAnchorIncrement (B := B) L M K h (fun z a => F z a-G z a)
      (anchorCellUnit i) =
      (fun z => zeroObservedAnchorIncrement (B := B) L M K h F (anchorCellUnit i) z -
        zeroObservedAnchorIncrement (B := B) L M K h G (anchorCellUnit i) z) by
    funext z
    unfold zeroObservedAnchorIncrement
    ring
  unfold zeroObservedAnchorSlope
  rw [h,integral_sub hF hG,sub_div]

/-- Extend the checked home-cell statement to every named physical
outgoing incidence by the exact recentered chart and potential. -/
theorem ae_zeroObserved_allOutgoing_of_homeHarmonicIncrement {d : ℕ}
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hhome : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : AmbientCell d B, ∀ q : Port d,
      q ∈ zeroWalkPorts L M K h true (z,t) →
        zeroWalkPotentialChoice L M K h F (z,t) (some q) = 0) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t : State d,
      zeroOrientedJoin (B := B) L M K h a t z → F z t.1 - F z a.1 = 0 := by
  let μ := zeroObservedLaw b d p rank
  have hshift (q : Site d) : ∀ᵐ z ∂μ, ∀ t : AmbientCell d B, ∀ v : Port d,
      v ∈ zeroWalkPorts L M K h true (shiftZeroObserved (B := B) q z,t) →
        zeroWalkPotentialChoice L M K h F (shiftZeroObserved (B := B) q z,t) (some v) = 0 :=
    (shiftZeroObserved_preserves (B := B) p q rank hr).quasiMeasurePreserving.ae hhome
  filter_upwards [ae_all_iff.mpr hshift,ae_zeroOrientedJoin_cellTranslate (B := B) L M K h p rank hr hb]
    with z hz hj
  intro a t ht
  let q := walkCellIndex B a.1
  let u := walkWithinCell B a.1
  let x := walkCellState (B := B) 0 (u,a.2)
  let y := shiftState (-(cellOffset B q)) t
  have hx : shiftState (cellOffset B q) x = a := by
    rw [walkCellState_shift,add_zero]
    exact walkCellState_reconstruct a
  have hy : shiftState (cellOffset B q) y = t := by simp [y,shiftState,← add_assoc]
  have he : zeroOrientedJoin (B := B) L M K h x y (shiftZeroObserved (B := B) q z) := by
    apply (hj q x y).mpr
    rwa [hx,hy]
  have hport : a.2 ∈ zeroWalkPorts (B := B) L M K h true
      (shiftZeroObserved (B := B) q z,u) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,he.1⟩
  have hw := hz q u a.2 hport
  have hc : zeroWalkChosenEndpoint (B := B) L M K h (shiftZeroObserved (B := B) q z,u) (some a.2) =
      some (.inl y) := he.2
  unfold zeroWalkPotentialChoice at hw
  rw [hc] at hw
  have hhx : cellOffset B q+x.1 = a.1 := congrArg Prod.fst hx
  have hhy : cellOffset B q+y.1 = t.1 := congrArg Prod.fst hy
  rw [← hhx,← hhy,hF q z]
  exact hw

end LorentzMirror.Homogenization
