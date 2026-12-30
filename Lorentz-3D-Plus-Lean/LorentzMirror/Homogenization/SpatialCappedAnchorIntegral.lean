import LorentzMirror.Homogenization.SpatialCappedAnchorWord
import LorentzMirror.Homogenization.SpatialUnbrokenWindowIntegral

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Read the true finite capped word on the actual positive graph.
An interrupted deterministic window is assigned zero. -/
noncomputable def stoppedCappedAnchorIntegral
    (L M K h : ℝ) (rank : State d → ℕ) (f : State d → ℂ) (ε : ℝ)
    (q : Site d) (i : Fin d) (J : ℕ) (z : RootedSignedSample b d) : ℂ :=
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let G (a : State d) := rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)
  if z ∈ anchorWindowInterruption B q (2*b^J) then 0 else
    match cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
    | none => 0
    | some w => (w.map (originalLetterScaledGradient A G (gridCellCorner B q))).sum

set_option maxHeartbeats 450000 in
/-- On a retained height slice in a cut-free capped window, the
stopped readout is the exact scaled anchor increment. The height cap
uses the true anchor choices from the same original geometry. -/
theorem ae_stoppedCappedAnchorIntegral_eq_on_good
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (ε : ℝ)
    (q : Site d) (i : Fin d) (J : ℕ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let u (x : Site d) := chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        f (.inl (x,ref))
      (∃ word, cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) = some word) →
      z ∉ anchorWindowInterruption B q (2*b^J) →
      stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z =
        (u (neighborAnchorSite (B := B) L M K h (q + Port.displacement (i,true)) z) -
          u (neighborAnchorSite (B := B) L M K h q z)) / (ε : ℂ) := by
  filter_upwards [ae_originalRoute_grounded_scaled_integral_of_no_interruption (B := B)
    L M K h rank hr hb p rate hpos f hf ref ε] with z hz
  rintro u ⟨word,hw⟩ hcut
  obtain ⟨x,y,hx,hy,he⟩ := cappedOriginalAnchorWord_some_eligible
    L M K h q i J (forgetRootedCuts z) word hw
  have hsite₁ : neighborAnchorSite (B := B) L M K h q z = x := by
    simp [neighborAnchorSite,hx]
  have hsite₂ : neighborAnchorSite (B := B) L M K h (q + Port.displacement (i,true)) z = y := by
    simp [neighborAnchorSite,hy]
  rw [stoppedCappedAnchorIntegral,if_neg hcut,hw,hsite₁,hsite₂]
  exact hz q x y (2*b^J) word he hcut


set_option maxHeartbeats 500000 in
/-- The full original neighbor difference can be replaced by the
stopped capped word cost. The two errors are the actual discarded
heights and the actual window cuts, with rate-independent height
dominance and a vanishing interruption cost at each fixed cap. -/
theorem stoppedCappedAnchorIntegral_error_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space (n+3)) (ref : Port (n+3)) (q : Site (n+3)) (i : Fin (n+3)) (J : ℕ)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    let q' := q + Port.displacement (i,true)
    let μ := rootedSignedLaw b (n+3) p rate
    let R := 2*b^J
    let f := midpointFourierPayoff k ε
    let u (z : RootedSignedSample b (n+3)) (a : Site (n+3)) :=
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (a,ref))
    let Δ (z : RootedSignedSample b (n+3)) :=
      (u z (neighborAnchorSite (B := B) L M K h q' z) -
        u z (neighborAnchorSite (B := B) L M K h q z)) / (ε : ℂ)
    (∫⁻ z, ENNReal.ofReal ‖Δ z - stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z‖ ∂μ) ≤
      (∑' j, neighborAnchorHeightBudget (B := B) (b := b) q r (J+j)) +
        2 * ((anchorWindowSites B q R).card : ℝ≥0∞) * (n+3 : ℕ) * ENNReal.ofReal ε := by
  intro q' μ R f u Δ
  have hb' : 1 < b := by omega
  have heps : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε _
  let bad := ⋃ j : ℕ, forgetRootedCuts ⁻¹' neighborAnchorHeightSlice (B := B) (b := b) L M K h q i (J+j+1)
  let cut := anchorWindowInterruption (b := b) B q R
  have hbad : MeasurableSet bad := MeasurableSet.iUnion fun j =>
    measurable_forgetRootedCuts (measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h q i (J+j+1))
  have hcut : MeasurableSet cut := measurableSet_anchorWindowInterruption (b := b) q R
  have hpart := (rootedGeometry_preserves (b := b) (d := n+3) p rate).quasiMeasurePreserving.ae
    (ae_selectOriginalAnchorRoute (B := B) hb L K M h p hcap hsize hpos r hrsmall w)
  have hread := ae_stoppedCappedAnchorIntegral_eq_on_good (B := B) L M K h rank hr hb' p rate heps f
    (fun t => (norm_midpointFourierPayoff k ε t).le) ref ε q i J
  let F (z : RootedSignedSample b (n+3)) := ENNReal.ofReal ‖Δ z‖
  have hf : Measurable F := by
    have hm (t : Site (n+3)) :
        Measurable (fun z : RootedSignedSample b (n+3) => u z t) := by
      have H := (measurable_reportedGroundedWalkMean f (.inl (t,ref))).comp
        (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
      convert H using 1
      funext z
      dsimp only [Function.comp_apply]
      rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
    have hs (q₁ : Site (n+3)) : Measurable (neighborAnchorSite (B := B) L M K h q₁ :
        RootedSignedSample b (n+3) → Site (n+3)) := by
      have H := (measurable_zeroCutAnchor (B := B) (b := b) L M K h q₁).comp measurable_forgetRootedCuts
      let _ : MeasurableSpace (Option (ℕ × Site (n+3))) := ⊤
      let _ : MeasurableSingletonClass (Option (ℕ × Site (n+3))) := ⟨fun _ => trivial⟩
      exact (measurable_of_countable (fun a : Option (ℕ × Site (n+3)) =>
        (a.map Prod.snd).getD (gridCellCorner B q₁))).comp H
    have hp : Measurable (Function.uncurry u) := measurable_from_prod_countable_left hm
    exact ((((hp.comp (measurable_id.prodMk (hs q'))).sub
      (hp.comp (measurable_id.prodMk (hs q)))).div_const _).norm).ennreal_ofReal
  have hpoint : ∀ᵐ z ∂μ,
      ENNReal.ofReal ‖Δ z - stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z‖ ≤
        bad.indicator F z + cut.indicator F z := by
    filter_upwards [hpart,hread] with z hp hs
    by_cases hc : z ∈ cut
    · have hc' : z ∈ anchorWindowInterruption B q (2*b^J) := hc
      simp only [stoppedCappedAnchorIntegral,if_pos hc',sub_zero,Set.indicator_of_mem hc]
      exact le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)
    · rw [Set.indicator_of_notMem hc,add_zero]
      obtain ⟨word,hword⟩ := hp q i
      obtain ⟨m₁,m₂,a,a',ha,hh,_⟩ := (selectOriginalAnchorRoute_some_iff L M K h
        (forgetRootedCuts z) q i word).mp hword |>.1
      let j := max m₁ m₂
      have hj : forgetRootedCuts z ∈ neighborAnchorHeightSlice (B := B) L M K h q i j :=
        ⟨m₁,m₂,a,a',ha,hh,rfl⟩
      by_cases hJ : j ≤ J
      · have he : cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) = some word := by
          rw [cappedOriginalAnchorWord,if_pos ⟨j,hJ,hj⟩]
          exact hword
        rw [hs ⟨word,he⟩ hc]
        change ENNReal.ofReal ‖Δ z - Δ z‖ ≤ _
        simp
      · have hJ' : J < j := Nat.lt_of_not_ge hJ
        have hbmem : z ∈ bad := by
          refine mem_iUnion.mpr ⟨j-(J+1),?_⟩
          change forgetRootedCuts z ∈ neighborAnchorHeightSlice (B := B) L M K h q i (J+(j-(J+1))+1)
          rwa [show J+(j-(J+1))+1 = j by omega]
        have hnot : ¬ ∃ l ≤ J, forgetRootedCuts z ∈ neighborAnchorHeightSlice (B := B) L M K h q i l := by
          rintro ⟨l,hl,s₁,s₂,v₁,v₂,h₁,h₂,hmax⟩
          have he₁ : some (m₁,a) = some (s₁,v₁) := ha.symm.trans h₁
          have he₂ : some (m₂,a') = some (s₂,v₂) := hh.symm.trans h₂
          have hm₁ : m₁ = s₁ := congrArg Prod.fst (Option.some.inj he₁)
          have hm₂ : m₂ = s₂ := congrArg Prod.fst (Option.some.inj he₂)
          exact hJ (by simpa only [j,hm₁,hm₂,hmax] using hl)
        have hc' : z ∉ anchorWindowInterruption B q (2*b^J) := hc
        simp only [stoppedCappedAnchorIntegral,if_neg hc',cappedOriginalAnchorWord,if_neg hnot,
          sub_zero,Set.indicator_of_mem hbmem]
        rfl
  have htail := actualNeighborAnchor_scaled_tail_le (B := B) hb L K M h p hcap hsize hpos
    rank hr rate ε hε hrate k ref q i J r hrsmall w
  have hint := lintegral_scaled_anchorWindowInterruption_le (B := B) (b := b) L M K h rank p rate ε hε hrate k
    ref q R univ (neighborAnchorSite (B := B) L M K h q) (neighborAnchorSite (B := B) L M K h q')
  have hnorm (z : RootedSignedSample b (n+3)) : F z =
      ENNReal.ofReal (‖u z (neighborAnchorSite (B := B) L M K h q z) -
        u z (neighborAnchorSite (B := B) L M K h q' z)‖ / ε) := by
    simp only [F,Δ,norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le,norm_sub_rev]
  refine (lintegral_mono_ae hpoint).trans ?_
  rw [lintegral_add_left (hf.indicator hbad),lintegral_indicator hbad,lintegral_indicator hcut]
  simp_rw [hnorm]
  exact add_le_add htail (by simpa only [univ_inter] using hint)

end LorentzMirror.Homogenization
