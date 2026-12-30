import LorentzMirror.Homogenization.RareRoot.RootedRouteVariationMoment

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- Bad original ancestor heights on the actual positive links of a
coarse cube. The event depends on the frozen geometry only. -/
def rootedRouteHeightBad (L M K h : ℝ) (scale j : ℕ) : Set (RootedSignedSample b (n+3)) :=
  ⋃ e ∈ exclusionCubeEdges 0 (2*scale), {s | (s.1.1,s.1.2.1) ∈
    originalAnchorHeightBad (B := B) L M K h e.1 j ∪
    originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) j}

theorem measurableSet_rootedRouteHeightBad (L M K h : ℝ) (scale j : ℕ) :
    MeasurableSet (rootedRouteHeightBad (B := B) (b := b) (n := n) L M K h scale j) := by
  have hproj : Measurable (fun z : RootedSignedSample b (n+3) => (z.1.1,z.1.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ => hproj
    ((measurableSet_originalAnchorHeightBad L M K h e.1 j).union
      (measurableSet_originalAnchorHeightBad L M K h (e.1 + Port.displacement (e.2,true)) j))

theorem rootedOldAnchor_height_le_of_notBad (L M K h : ℝ) (z : RootedSignedSample b (n+3))
    (q x : Site (n+3)) (m j : ℕ)
    (ha : rootedOldAnchor (B := B) L M K h q z = some (m,x))
    (hgood : (z.1.1,z.1.2.1) ∉ originalAnchorHeightBad (B := B) L M K h q j) : m ≤ j := by
  by_contra! hn
  have he := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
    (sampleDigits z.1) q m x).mp ha
  exact he.2.1 j hn (not_not.mp hgood)

theorem rootedDyadicRouteGood_of_height (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : RootedSignedSample b (n+3)) (scale j : ℕ) (hj : b^j ≤ scale)
    (hex : ∀ x, ∀ᶠ k in atTop, x ∈ digitRootBox B (sampleDigits z.1) k)
    (hblank : ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight (n+3))
    (hz : z ∉ rootedRouteHeightBad (B := B) L M K h scale j) :
    rootedDyadicRouteGood (B := B) L M K h scale z := by
  let geometry : AnchorGeometrySample b (n+3) := (z.1.1,z.1.2.1)
  unfold rootedDyadicRouteGood
  dsimp only
  intro a ha
  let q := a.1
  let q' := a.1 + Port.displacement (a.2,true)
  have hbad : geometry ∉ originalAnchorHeightBad (B := B) L M K h q j ∪
      originalAnchorHeightBad (B := B) L M K h q' j := by
    intro hh
    exact hz (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hh⟩⟩)
  obtain ⟨w,hw⟩ := selectOriginalAnchorRoute_exists_at_height hb L M K h hcap hsize hpos
    geometry a.1 a.2 j hex hblank hbad
  obtain ⟨s,t,x,y,hx,hy,_⟩ := ((selectOriginalAnchorRoute_some_iff L M K h geometry a.1 a.2 w).mp hw).1
  have hs := rootedOldAnchor_height_le_of_notBad L M K h z q x s j hx fun hh => hbad (Or.inl hh)
  have ht := rootedOldAnchor_height_le_of_notBad L M K h z q' y t j hy fun hh => hbad (Or.inr hh)
  exact ⟨w,s,t,x,y,hw,hx,hy,(Nat.pow_le_pow_right (by omega) (max_le hs ht)).trans hj⟩

theorem escapingSignedPalm_routeHeightBad_le
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State (n+3)) (rank : State (n+3) → ℕ)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω a} ≠ 0)
    (scale j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    escapingSignedPalm (b := b) p rate a rank (rootedRouteHeightBad (B := B) L M K h scale j) ≤
      ((exclusionCubeEdges (0 : Site (n+3)) (2*scale)).card : ℝ≥0∞) *
        ((environmentLaw (n+3) p {ω | Nonreturning ω a})⁻¹ * (8*r^(2^j))) :=
  escapingDoubleSource_anchorWindowHeightBad_le hb L K M h p rate hpos a rank hθ _ j r hr w

end LorentzMirror.Homogenization
