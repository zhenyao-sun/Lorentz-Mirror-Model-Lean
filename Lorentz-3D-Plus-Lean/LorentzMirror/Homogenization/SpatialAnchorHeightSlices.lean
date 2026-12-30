import LorentzMirror.Homogenization.SpatialAnchorScaledTail
import LorentzMirror.Homogenization.RareRoot.SelectedRouteAlmostSure
import LorentzMirror.Homogenization.SpatialAnchorObservation
import LorentzMirror.Homogenization.RootedVanishingCutWindows

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

noncomputable def originalAnchorHeightRead (L M K h : ℝ) (q : Site d)
    (z : AnchorGeometrySample b d) : Option (ℕ × Site d) :=
  zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1)
    (fun y => (z.2 y).2) (anchorGeometryDigits z) q

/-- The original neighboring anchors have maximum first-retained
height exactly (j); failed anchor constructions belong to no slice. -/
def neighborAnchorHeightSlice (L M K h : ℝ) (q : Site d) (i : Fin d) (j : ℕ) :
    Set (AnchorGeometrySample b d) :=
  {z | ∃ m₁ m₂ x y, originalAnchorHeightRead (B := B) L M K h q z = some (m₁,x) ∧
    originalAnchorHeightRead (B := B) L M K h (q + Port.displacement (i,true)) z = some (m₂,y) ∧
    max m₁ m₂ = j}

theorem measurableSet_neighborAnchorHeightSlice (L M K h : ℝ) (q : Site d) (i : Fin d) (j : ℕ) :
    MeasurableSet (neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j) := by
  have he : neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j =
      ⋃ m₁ : ℕ, ⋃ m₂ : ℕ, ⋃ x : Site d, ⋃ y : Site d, ⋃ (_ : max m₁ m₂ = j),
        {z | originalAnchorHeightRead (B := B) L M K h q z = some (m₁,x)} ∩
          {z | originalAnchorHeightRead (B := B) L M K h (q + Port.displacement (i,true)) z = some (m₂,y)} := by
    ext z
    simp only [neighborAnchorHeightSlice,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨m₁,m₂,x,y,hx,hy,hm⟩
      exact ⟨m₁,m₂,x,y,hm,hx,hy⟩
    · rintro ⟨m₁,m₂,x,y,hm,hx,hy⟩
      exact ⟨m₁,m₂,x,y,hx,hy,hm⟩
  rw [he]
  exact MeasurableSet.iUnion fun m₁ => MeasurableSet.iUnion fun m₂ => MeasurableSet.iUnion fun x =>
    MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      (measurableSet_zeroCutAnchor_some (B := B) (NeZero.pos b) L M K h q x m₁).inter
        (measurableSet_zeroCutAnchor_some (B := B) (NeZero.pos b) L M K h (q + Port.displacement (i,true)) y m₂)

theorem neighborAnchorHeightSlice_sub_bad (L M K h : ℝ) (q : Site d) (i : Fin d) (j : ℕ) :
    neighborAnchorHeightSlice (B := B) (b := b) L M K h q i (j+1) ⊆
      originalAnchorHeightBad (B := B) L M K h q j ∪
        originalAnchorHeightBad (B := B) L M K h (q + Port.displacement (i,true)) j := by
  rintro z ⟨m₁,m₂,x,y,hx,hy,hm⟩
  have hleft := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun t => (z.2 t).1)
    (fun t => (z.2 t).2) (anchorGeometryDigits z) q m₁ x).mp hx
  have hright := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun t => (z.2 t).1)
    (fun t => (z.2 t).2) (anchorGeometryDigits z) (q + Port.displacement (i,true)) m₂ y).mp hy
  rcases le_total m₂ m₁ with hh | hh
  · exact Or.inl (hleft.2.1 j (by rw [max_eq_left hh] at hm; omega))
  · exact Or.inr (hright.2.1 j (by rw [max_eq_right hh] at hm; omega))

theorem rootedGeometry_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (forgetRootedCuts (b := b) (d := d)) (rootedSignedLaw b d p rate)
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  exact ((MeasurePreserving.id (gridDigitLaw b d)).prod
    (measurePreserving_fst (μ := markedEnvironmentLaw d p) (ν := latticeCutLaw d rate))).comp
    (measurePreserving_fst (ν := commonSignLaw d))

/-- The actual neighboring-height slice probability has the original
double-exponential bound, uniformly over the positive cut rate. -/
theorem actualNeighborAnchorHeightSlice_le (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (rate : I) (q : Site d) (i : Fin d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    (rootedSignedLaw b d p rate) (forgetRootedCuts ⁻¹'
      neighborAnchorHeightSlice (B := B) L M K h q i (j+1)) ≤ 8*r^(2^j : ℕ) := by
  have he := (measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h q i (j+1))
  have hm := rootedGeometry_preserves (b := b) (d := d) p rate
  have hmap : (rootedSignedLaw b d p rate) (forgetRootedCuts ⁻¹'
      neighborAnchorHeightSlice (B := B) L M K h q i (j+1)) =
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (neighborAnchorHeightSlice (B := B) L M K h q i (j+1)) := by
    rw [← hm.map_eq,Measure.map_apply hm.measurable he]
  rw [hmap]
  refine (measure_mono (neighborAnchorHeightSlice_sub_bad (B := B) (b := b) L M K h q i j)).trans
    ((measure_union_le _ _).trans ?_)
  refine (add_le_add
    (originalAnchorHeightBad_le (B := B) (b := b) hb L K M h p q j r hr w)
    (originalAnchorHeightBad_le (B := B) (b := b) hb L K M h p (q + Port.displacement (i,true)) j r hr w)).trans_eq ?_
  rw [← add_mul,show (4 : ℝ≥0∞) + 4 = 8 by norm_num]


/-- The site used by the actual first-retained anchor read. -/
noncomputable def neighborAnchorSite (L M K h : ℝ) (q : Site d) (z : RootedSignedSample b d) :
    Site d :=
  ((originalAnchorHeightRead (B := B) L M K h q (forgetRootedCuts z)).map Prod.snd).getD (gridCellCorner B q)

/-- Each original neighboring-anchor height slice has an actual
comparison word inside its specified physical window. -/
theorem actualNeighborAnchorHeightSlice_route {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (p : ℝ) (rate : I) (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) :
    let E := forgetRootedCuts ⁻¹' neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j
    ∀ᵐ z ∂(rootedSignedLaw b (n+3) p rate).restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h (forgetRootedCuts z) q (2*b^j)
        (neighborAnchorSite (B := B) L M K h q z)
        (neighborAnchorSite (B := B) L M K h (q + Port.displacement (i,true)) z) w := by
  intro E
  have hb' : 1 < b := by omega
  have hE : MeasurableSet E := measurable_forgetRootedCuts
    (measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j)
  let μ := rootedSignedLaw b (n+3) p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  have hdrop := rootedGeometry_preserves (b := b) (d := n+3) p rate
  have hd := (measurePreserving_fst (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).comp hdrop
  have hm := (measurePreserving_snd (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).comp hdrop
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae
    (hd.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := n+3) hb' (NeZero.pos B))),
    ae_restrict_of_ae (hm.quasiMeasurePreserving.ae (markedEnvironment_blank_ae (n+3) p))]
    with z hz hbox hblank
  let g := forgetRootedCuts z
  obtain ⟨m₁,m₂,x,y,hx,hy,hj⟩ := hz
  have hx' := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun t => (g.2 t).1)
    (fun t => (g.2 t).2) (anchorGeometryDigits g) q m₁ x).mp hx
  have hy' := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun t => (g.2 t).1)
    (fun t => (g.2 t).2) (anchorGeometryDigits g) (q + Port.displacement (i,true)) m₂ y).mp hy
  have hgood : g ∉ originalAnchorHeightBad (B := B) L M K h q j ∪
      originalAnchorHeightBad (B := B) L M K h (q + Port.displacement (i,true)) j := by
    rintro (hl | hr)
    · exact hl (fun n hn => hx'.1 n (le_trans (hj ▸ le_max_left m₁ m₂) hn))
    · exact hr (fun n hn => hy'.1 n (le_trans (hj ▸ le_max_right m₁ m₂) hn))
  obtain ⟨w,hw⟩ := selectOriginalAnchorRoute_exists_at_height (B := B) hb L M K h
    hcap hsize hpos g q i j hbox hblank hgood
  obtain ⟨l₁,l₂,u,v,hu,hv,hfelt⟩ :=
    (selectOriginalAnchorRoute_some_iff L M K h g q i w).mp hw |>.1
  change originalAnchorHeightRead (B := B) L M K h q g = some (l₁,u) at hu
  change originalAnchorHeightRead (B := B) L M K h (q + Port.displacement (i,true)) g = some (l₂,v) at hv
  rw [hx] at hu
  rw [hy] at hv
  cases Option.some.inj hu
  cases Option.some.inj hv
  simp only [neighborAnchorSite,hx,hy,Option.map_some,Option.getD_some]
  exact ⟨w,hj ▸ hfelt⟩


/-- The actual neighboring anchors have an original-law normalized
comparison cost on every positive height slice, with a bound
independent of the cut rate once the rate is (ε²). -/
theorem actualNeighborAnchorHeightSlice_scaled_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : (2*K : ℝ) < B) (hsize : (K+1 : ℝ) < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space (n+3)) (ref : Port (n+3))
    (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    let q' := q + Port.displacement (i,true)
    let μ := rootedSignedLaw b (n+3) p rate
    let E := forgetRootedCuts ⁻¹' neighborAnchorHeightSlice (B := B) L M K h q i (j+1)
    let u (z : RootedSignedSample b (n+3)) (a : Site (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (a,ref))
    let R := 2 * b^(j+1)
    let A := (((2*R+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port (n+3)) : ℝ≥0∞) *
      (ENNReal.ofReal ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1)) ^ (1/2 : ℝ)
    let H := ((anchorWindowSites B q R).card : ℝ≥0∞) * (n+3 : ℕ)
    (∫⁻ z in E, ENNReal.ofReal (‖u z (neighborAnchorSite (B := B) L M K h q z) -
        u z (neighborAnchorSite (B := B) L M K h q' z)‖ / ε) ∂μ) ≤
      2 * (A + H ^ (1/2 : ℝ)) * (8 * r ^ (2^j : ℕ)) ^ (1/2 : ℝ) := by
  intro q' μ E u R A H
  have hb' : 1 < b := by omega
  have hroute := actualNeighborAnchorHeightSlice_route (B := B) hb L M K h hcap hsize hpos
    p rate q i (j+1)
  have hcmp := lintegral_originalRoute_scaled_window_le (B := B) L M K h rank hr hb' p rate ε hε hrate
    k ref q R E (neighborAnchorSite (B := B) L M K h q)
    (neighborAnchorSite (B := B) L M K h q') hroute
  exact hcmp.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (actualNeighborAnchorHeightSlice_le (B := B) hb' L K M h p rate q i j r hrsmall w) (by norm_num)))


/-- Height slices above a fixed cutoff pay a deterministic
series of double-exponential height charges. The bound is uniform
in the vanishing cut rate. -/
theorem actualNeighborAnchor_scaled_tail_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : (2*K : ℝ) < B) (hsize : (K+1 : ℝ) < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space (n+3)) (ref : Port (n+3))
    (q : Site (n+3)) (i : Fin (n+3)) (J : ℕ)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    let q' := q + Port.displacement (i,true)
    let μ := rootedSignedLaw b (n+3) p rate
    let E j := forgetRootedCuts ⁻¹' neighborAnchorHeightSlice (B := B) L M K h q i (j+1)
    let u (z : RootedSignedSample b (n+3)) (a : Site (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (a,ref))
    let cost (j : ℕ) :=
      let R := 2 * b^(j+1)
      let A := (((2*R+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port (n+3)) : ℝ≥0∞) *
        (ENNReal.ofReal ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1)) ^ (1/2 : ℝ)
      let H := ((anchorWindowSites B q R).card : ℝ≥0∞) * (n+3 : ℕ)
      2 * (A + H ^ (1/2 : ℝ)) * (8 * r ^ (2^j : ℕ)) ^ (1/2 : ℝ)
    (∫⁻ z in ⋃ j : ℕ, E (J+j),
      ENNReal.ofReal (‖u z (neighborAnchorSite (B := B) L M K h q z) -
        u z (neighborAnchorSite (B := B) L M K h q' z)‖ / ε) ∂μ) ≤
      ∑' j : ℕ, cost (J+j) := by
  intro q' μ E u cost
  exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun j =>
    actualNeighborAnchorHeightSlice_scaled_le (B := B) hb L K M h p hcap hsize hpos rank hr
      rate ε hε hrate k ref q i (J+j) r hrsmall w)


/-- The explicit deterministic coefficient for the original max-height
slice. The source probability enters through the checked witness ratio. -/
noncomputable def neighborAnchorHeightBudget (q : Site d) (r : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  let R := 2 * b^(j+1)
  let A := (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
    (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ)
  let H := ((anchorWindowSites B q R).card : ℝ≥0∞) * d
  2 * (A + H ^ (1/2 : ℝ)) * (8 * r ^ (2^j : ℕ)) ^ (1/2 : ℝ)

set_option maxHeartbeats 550000 in
theorem neighborAnchorHeightBudget_tsum_lt_top (q : Site d) (r : ℝ≥0∞) (hr : r ≤ 1/2) :
    (∑' j, neighborAnchorHeightBudget (B := B) (b := b) q r j) < ⊤ := by
  let D := (b : ℝ)^(2*d)
  let s := Real.sqrt r.toReal
  let P₀ := ((((5 : ℝ) * b)^d * (B : ℝ)^d)^2)
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  let M := 2 * P₀ * (Fintype.card (Port d) * C + (1 + d)) * Real.sqrt 8
  have hr' : r ≠ ⊤ := (hr.trans_lt (by norm_num)).ne
  have hs : s < 1 := by
    have hr'': r.toReal ≤ 1/2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (1/2 : ℝ≥0∞) ≠ ⊤) hr
    exact (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg (by linarith : r.toReal < 1)).trans_eq Real.sqrt_one
  have hsum : Summable (fun j : ℕ => M * (D^j * s^(2^j : ℕ))) :=
    (summable_geometric_doublePower D s (by dsimp [D]; positivity) (Real.sqrt_nonneg _) hs).mul_left M
  have hterm (j : ℕ) : neighborAnchorHeightBudget (B := B) (b := b) q r j < ⊤ := by
    unfold neighborAnchorHeightBudget
    finiteness
  have hbound (j : ℕ) : neighborAnchorHeightBudget (B := B) (b := b) q r j ≤
      ENNReal.ofReal (M * (D^j * s^(2^j : ℕ))) := by
    rw [← ENNReal.ofReal_toReal (hterm j).ne]
    apply ENNReal.ofReal_le_ofReal
    let R := 2 * b^(j+1)
    let P := ((2*R+1)^d * B^d : ℕ)
    let H := (anchorWindowSites B q R).card
    have hp : (1 : ℝ) ≤ P := by
      have hp' : 0 < P := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
        (Nat.pow_pos (NeZero.pos B))
      exact_mod_cast hp'
    have hR : (P : ℝ)^2 ≤ P₀ * D^j := by
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
      have hpow : (1 : ℝ) ≤ (b : ℝ)^(j+1) := one_le_pow₀ hb'
      have h : ((4 : ℝ) * (b : ℝ)^(j+1) + 1)^d ≤ (5*(b : ℝ)^(j+1))^d :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      push_cast [P,R]
      change (((2 * (2 * (b : ℝ)^(j+1)) + 1)^d * (B : ℝ)^d)^2) ≤ _
      rw [← mul_assoc (2 : ℝ),show 2*2 = (4 : ℝ) by norm_num]
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (by positivity)) 2).trans_eq ?_
      dsimp [P₀,D]
      have hbpow : ((((b : ℝ)^j)^d)^2) = ((b : ℝ)^(2*d))^j := by
        rw [← pow_mul,← pow_mul,← pow_mul]
        congr 1
        ring
      simp only [pow_succ (b : ℝ) j,mul_pow,hbpow]
      ring
    have hH : Real.sqrt ((H : ℝ) * d) ≤ (P : ℝ)^2 * (1 + d) := by
      have h0 : (0 : ℝ) ≤ (H : ℝ) * d := by positivity
      have h1 : Real.sqrt ((H : ℝ) * d) ≤ 1 + (H : ℝ)*d :=
        (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      have h2 : (H : ℝ) ≤ P := by exact_mod_cast anchorWindowSites_card_le (B := B) q R
      have h3 : (P : ℝ) ≤ (P : ℝ)^2 := by nlinarith
      exact h1.trans (by nlinarith)
    have hexp : Real.sqrt (8 * r.toReal ^ (2^j : ℕ)) = Real.sqrt 8 * s^(2^j : ℕ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      congr 1
      change Real.sqrt (r.toReal^(2^j : ℕ)) = (Real.sqrt r.toReal)^(2^j : ℕ)
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul ENNReal.toReal_nonneg,
        mul_comm (↑(2^j : ℕ) : ℝ),Real.rpow_mul ENNReal.toReal_nonneg,Real.rpow_natCast]
    have he : (neighborAnchorHeightBudget (B := B) (b := b) q r j).toReal =
        2 * ((P : ℝ)^2 * Fintype.card (Port d) * C + Real.sqrt ((H : ℝ) * d)) *
          Real.sqrt (8 * r.toReal^(2^j : ℕ)) := by
      let a : ℝ≥0∞ := (P : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
        (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ)
      let b' : ℝ≥0∞ := ((H : ℝ≥0∞) * (d : ℝ≥0∞)) ^ (1/2 : ℝ)
      have ha : a ≠ ⊤ := by dsimp [a]; finiteness
      have hb' : b' ≠ ⊤ := by dsimp [b']; finiteness
      have hn : 0 ≤ (B : ℝ)^d * (4 * (d : ℝ)) + 1 := by positivity
      change (2 * (a + b') * (8 * r^(2^j : ℕ))^(1/2 : ℝ)).toReal = _
      simp only [ENNReal.toReal_mul, ENNReal.toReal_add ha hb']
      simp only [a,b',C,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
        ← ENNReal.toReal_rpow,Real.sqrt_eq_rpow,ENNReal.toReal_ofReal hn]
      norm_num
    rw [he,hexp]
    calc
      _ ≤ 2 * ((P : ℝ)^2 * (Fintype.card (Port d) * C + (1 + d))) * (Real.sqrt 8 * s^(2^j : ℕ)) := by
        gcongr
        linarith
      _ ≤ 2 * ((P₀ * D^j) * (Fintype.card (Port d) * C + (1 + d))) * (Real.sqrt 8 * s^(2^j : ℕ)) := by
        gcongr
      _ = _ := by dsimp [M]; ring
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [M,D,P₀,s,C]; positivity) hsum]
  exact ENNReal.ofReal_lt_top

theorem neighborAnchorHeightBudget_tail_tendsto_zero (q : Site d) (r : ℝ≥0∞) (hr : r ≤ 1/2) :
    Tendsto (fun J : ℕ => ∑' j, neighborAnchorHeightBudget (B := B) (b := b) q r (J+j)) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using ENNReal.tendsto_sum_nat_add
    (neighborAnchorHeightBudget (B := B) (b := b) q r)
    (neighborAnchorHeightBudget_tsum_lt_top (B := B) (b := b) q r hr).ne


/-- The original selected routes cover the ordinary samples by
their true maximal anchor height, simultaneously for all neighbor
links. -/
theorem ae_actualNeighborAnchorHeightSlice_exists {n : ℕ} (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rate : I) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
      ∀ (q : Site (n+3)) (i : Fin (n+3)), ∃ j, forgetRootedCuts z ∈
        neighborAnchorHeightSlice (B := B) L M K h q i j := by
  have hproj := rootedGeometry_preserves (b := b) (d := n+3) p rate
  filter_upwards [hproj.quasiMeasurePreserving.ae (ae_selectOriginalAnchorRoute (B := B)
    hb L K M h p hcap hsize hpos r hr w)] with z hz
  intro q i
  obtain ⟨word,hword⟩ := hz q i
  obtain ⟨m₁,m₂,x,y,hx,hy,_⟩ := (selectOriginalAnchorRoute_some_iff L M K h _ q i word).mp hword |>.1
  exact ⟨max m₁ m₂,m₁,m₂,x,y,hx,hy,rfl⟩

end LorentzMirror.Homogenization
