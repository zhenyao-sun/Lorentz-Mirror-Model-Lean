import LorentzMirror.Homogenization.SpatialCappedTestedLetter
import LorentzMirror.Homogenization.OrdinaryAnchorIntervalReplay
import LorentzMirror.Homogenization.ActualAnchoredCocycle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The same signed finite coefficient sum on the actual uncut law. -/
noncomputable def cappedZeroAnchorIntegral (L M K h : ℝ) (i : Fin d) (J : ℕ)
    (w : State d → ℂ) (z : RootedZeroSignedSample b d) : ℂ :=
  match cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 with
  | none => 0
  | some word => (word.map fun a =>
      let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z
      cappedAnchorFirstCoefficient a c * w (a.firstPort (gridCellCorner B 0)) +
        cappedAnchorLastCoefficient a c * w (a.lastPort (gridCellCorner B 0))).sum

set_option maxHeartbeats 450000 in
/-- The capped zero-rate coefficient integral is exactly the difference
of a potential across the two true anchors when the original capped
word exists. Only increments on the realized outgoing ports enter. -/
theorem cappedZeroAnchorIntegral_eq_increment
    (L M K h : ℝ) (i : Fin d) (J : ℕ) (z : RootedZeroSignedSample b d)
    (F : Site d → ℂ) (w : State d → ℂ)
    (hw : ∀ s t, zeroOutgoing (B := B) L M K h s z →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w s = F t.1 - F s.1)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits z.1) n)
    (hstraight : ∀ y, (z.1.2 y).1 = false → (z.1.2 y).2 = Matching.straight d)
    (hrecip : ∀ s : State d, s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
        (zeroSampleCore (B := B) L M K h z.1) s.1 →
      ∃ t : State d, t.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
        (zeroSampleCore (B := B) L M K h z.1) t.1 ∧
        observedZeroEndpoint (B := B) L M K h s z = some (.inl t) ∧
        observedZeroEndpoint (B := B) L M K h t z = some (.inl s) ∧ z.2 t = !z.2 s) :
    cappedZeroAnchorIntegral (B := B) L M K h i J w z =
      if (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome then
        F (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) z) -
          F (zeroObservedAnchorSite (B := B) L M K h 0 z)
      else 0 := by
  cases hc : cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 with
  | none => simp [cappedZeroAnchorIntegral,hc]
  | some word =>
    obtain ⟨x,y,hx,hy,he⟩ := cappedOriginalAnchorWord_some_eligible L M K h 0 i J z.1 word hc
    have hx' : zeroObservedAnchorSite (B := B) L M K h 0 z = x := by
      change (((originalAnchorHeightRead (B := B) L M K h 0 z.1).map Prod.snd).getD _) = x
      rw [hx]; rfl
    have hy' : zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) z = y := by
      simp only [zero_add] at hy
      change (((originalAnchorHeightRead (B := B) L M K h _ z.1).map Prod.snd).getD _) = y
      rw [hy]; rfl
    simp only [cappedZeroAnchorIntegral,hc,Option.isSome_some,ite_true,hx',hy']
    let home := gridCellCorner B (0 : Site d)
    let g a := let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z
      cappedAnchorFirstCoefficient a c * w (a.firstPort home) +
        cappedAnchorLastCoefficient a c * w (a.lastPort home)
    change (word.map g).sum = F y - F x
    have hg (a : OriginalRouteLetter d) (ha : a ∈ word) : g a = F (a.exit home) - F (a.entry home) := by
      have hv := he.2.2 a ha
      let s := a.firstPort home
      let t := a.lastPort home
      have hs : s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 := by
        rw [zeroSampleCore_eq_of_exhaustion (B := B) L M K h z.1 hex]
        have hs' : s.1 ∈ zeroCutMarkedGridCore (B := B) L M K h
            (fun y => (z.1.2 y).1) (fun y => (z.1.2 y).2) (anchorGeometryDigits z.1) := by
          cases hside : a.2.2.2
          · simpa [s,OriginalRouteLetter.firstPort,OriginalRouteLetter.exit,hside,home] using hv.2.2.1
          · simpa [s,OriginalRouteLetter.firstPort,OriginalRouteLetter.entry,hside,home] using hv.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs',hv.2.2.2.2.2.1⟩
      have ha' : observedZeroEndpoint (B := B) L M K h s z = some (.inl t) :=
        originalRouteLetter_observedZeroEndpoint (B := B) L M K h z 0 (2*b^J) a hex hstraight hv
      obtain ⟨u,hu,hsu,hus,hsign⟩ := hrecip s hs
      have hut : u = t := Sum.inl.inj (Option.some.inj (hsu.symm.trans ha'))
      subst u
      have hc' : ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero
          (B := B) L M K h z) = (true,zeroObservedOutgoing (B := B) L M K h s z) := by
        change (decide (_ = some word),zeroObservedOutgoing (B := B) L M K h s z) = _
        rw [decide_eq_true hc]
      by_cases hz : z.2 s = true
      · have ho : zeroOutgoing (B := B) L M K h s z := ⟨hs,hz⟩
        have hb : zeroObservedOutgoing (B := B) L M K h s z = true := decide_eq_true ho
        have hW := hw s t ho ha'
        dsimp only [g]
        rw [hc',hb]
        change (cappedAnchorFirstCoefficient a (true,true) * w s +
          cappedAnchorLastCoefficient a (true,true) * w t) = _
        rw [hW]
        cases hside : a.2.2.2 <;> simp [cappedAnchorFirstCoefficient,cappedAnchorLastCoefficient,
          cappedAnchorLetterSign,OriginalRouteLetter.entry,OriginalRouteLetter.exit,s,t,
          OriginalRouteLetter.firstPort,OriginalRouteLetter.lastPort,hside] <;> ring
      · have ht : z.2 t = true := by rw [hsign,Bool.eq_false_of_not_eq_true hz]; rfl
        have ho : zeroOutgoing (B := B) L M K h t z := ⟨hu,ht⟩
        have hb : zeroObservedOutgoing (B := B) L M K h s z = false :=
          decide_eq_false (fun h => hz h.2)
        have hW := hw t s ho hus
        dsimp only [g]
        rw [hc',hb]
        change (cappedAnchorFirstCoefficient a (true,false) * w s +
          cappedAnchorLastCoefficient a (true,false) * w t) = _
        rw [hW]
        cases hside : a.2.2.2 <;> simp [cappedAnchorFirstCoefficient,cappedAnchorLastCoefficient,
          cappedAnchorLetterSign,OriginalRouteLetter.entry,OriginalRouteLetter.exit,s,t,
          OriginalRouteLetter.firstPort,OriginalRouteLetter.lastPort,hside] <;> ring
    have hsum (l : OriginalRouteWord d) (x' : Site d)
        (hjoin : originalRouteJoins home x' l y)
        (hgl : ∀ a ∈ l, g a = F (a.exit home) - F (a.entry home)) :
        (l.map g).sum = F y - F x' := by
      induction l generalizing x' with
      | nil =>
        change x' = y at hjoin
        simp [hjoin]
      | cons a l ih =>
        obtain ⟨rfl,hj⟩ : a.entry home = x' ∧ originalRouteJoins home (a.exit home) l y := hjoin
        rw [List.map_cons,List.sum_cons,hgl _ List.mem_cons_self,
          ih _ hj (fun a ha => hgl a (List.mem_cons_of_mem _ ha))]
        abel
    exact hsum word x he.1 hg

theorem measurableSet_cappedZeroAnchorExists (L M K h : ℝ) (i : Fin d) (J : ℕ) :
    MeasurableSet {z : RootedZeroSignedSample b d |
      (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome} := by
  have he : {z : RootedZeroSignedSample b d |
      (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome} =
      ⋃ w : OriginalRouteWord d, {z | cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 = some w} := by
    ext z
    simp [Option.isSome_iff_exists]
  rw [he]
  exact MeasurableSet.iUnion fun w => measurable_fst
    (measurableSet_cappedOriginalAnchorWord_some (B := B) L M K h 0 i J w)

/-- The actual uncut route cap exhausts the true signed anchor
difference in mean under the original observed law. -/
theorem zeroObserved_cappedAnchorIntegral_tendsto {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (i : Fin (n+3)) (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℂ)
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℂ)
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t,
      zeroOutgoing (B := B) L M K h s z →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1) :
    let μ := zeroObservedLaw b (n+3) p rank
    let Δ (z : RootedZeroSignedSample b (n+3)) :=
      F z (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) z) -
        F z (zeroObservedAnchorSite (B := B) L M K h 0 z)
    Integrable Δ μ →
      Tendsto (fun J => ∫ z, cappedZeroAnchorIntegral (B := B) L M K h i J (w z) z ∂μ)
        atTop (𝓝 (∫ z, Δ z ∂μ)) := by
  intro μ Δ hΔ
  have hb' : 1 < b := by omega
  let ν := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  have hgeom : MeasurePreserving (Prod.fst : RootedZeroSignedSample b (n+3) → AnchorGeometrySample b (n+3))
      μ ν := by
    have hp : MeasurePreserving
        (Prod.fst : RootedZeroSignedSample b (n+3) → AnchorGeometrySample b (n+3))
        (rootedZeroSignedLaw b (n+3) p) ν := measurePreserving_fst
    dsimp only [μ]
    rw [← (observeZeroSigns_preserves (b := b) p rank hr).map_eq]
    constructor
    · exact measurable_fst
    · rw [Measure.map_map measurable_fst (measurable_observeZeroSigns rank hr)]
      exact hp.map_eq
  let E (J : ℕ) : Set (RootedZeroSignedSample b (n+3)) :=
    {z | (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome}
  have hcut (J : ℕ) : ∀ᵐ z ∂μ,
      cappedZeroAnchorIntegral (B := B) L M K h i J (w z) z = (E J).indicator Δ z := by
    let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
    let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
    have hx : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
        ∀ x, ∀ᶠ l in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) l :=
      measurePreserving_fst.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) hb' (NeZero.pos B))
    have hs : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂ν,
        ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight (n+3) :=
      measurePreserving_snd.quasiMeasurePreserving.ae (markedEnvironmentLaw_ae_blank_straight (n+3) p)
    filter_upwards [hw,hgeom.quasiMeasurePreserving.ae hx,hgeom.quasiMeasurePreserving.ae hs,
      ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p hb' hmiss] with z hz hx hs hr'
    have he := cappedZeroAnchorIntegral_eq_increment (B := B) L M K h i J z (F z) (w z) hz hx hs hr'
    by_cases hm : (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome = true
    · have hh : z ∈ E J := hm
      simpa [hm,Set.indicator_of_mem hh,Δ] using he
    · have hh : z ∉ E J := hm
      simpa [hm,Set.indicator_of_notMem hh] using he
  have hcap' : ∀ᵐ z ∂μ, ∀ᶠ J in atTop, z ∈ E J := by
    filter_upwards [hgeom.quasiMeasurePreserving.ae
      (ae_selectOriginalAnchorRoute (B := B) hb L K M h p hcap hsize hpos r hrsmall witness)] with z hz
    obtain ⟨word,hword⟩ := hz 0 i
    obtain ⟨m₁,m₂,x,y,hx,hy,_⟩ :=
      (selectOriginalAnchorRoute_some_iff L M K h z.1 0 i word).mp hword |>.1
    filter_upwards [eventually_ge_atTop (max m₁ m₂)] with J hJ
    change (cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1).isSome
    rw [cappedOriginalAnchorWord,if_pos ⟨max m₁ m₂,hJ,m₁,m₂,x,y,hx,hy,rfl⟩,hword]
    rfl
  have hd : Tendsto (fun J => ∫ z, (E J).indicator Δ z ∂μ) atTop (𝓝 (∫ z, Δ z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖Δ z‖)
    · exact fun J => hΔ.aestronglyMeasurable.indicator (measurableSet_cappedZeroAnchorExists (B := B) L M K h i J)
    · exact hΔ.norm
    · exact fun J => Eventually.of_forall fun z => by by_cases hz : z ∈ E J <;> simp [hz]
    · filter_upwards [hcap'] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun J hJ => (Set.indicator_of_mem hJ Δ).symm)
  exact hd.congr fun J => integral_congr_ae (Filter.EventuallyEq.symm (hcut J))

end LorentzMirror.Homogenization
