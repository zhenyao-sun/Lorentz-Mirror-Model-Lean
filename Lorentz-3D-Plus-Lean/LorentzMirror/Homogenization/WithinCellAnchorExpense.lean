import LorentzMirror.Homogenization.WithinCellAnchorRoutes
import LorentzMirror.Homogenization.OrdinaryAnchorIntervalReplay
import LorentzMirror.Homogenization.ZeroWalkEndpointCube
import LorentzMirror.Homogenization.ActualAnchoredCocycle
import LorentzMirror.Escape.Retention.PhysicalLineSpacing

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {n d b B : ℕ} [NeZero b] [NeZero B]

/-- The named physical sites in the indicated coarse cube. -/
def anchorWindowSites (B : ℕ) (q : Site d) (R : ℕ) : Finset (Site d) :=
  (zeroWalkCellWindow d R).biUnion fun a => cellSites (gridCellCorner B (q+a)) B

private theorem walkCellSite_mem_cellSites (q : Site d) (t : AmbientCell d B) :
    walkCellSite B q t ∈ cellSites (gridCellCorner B q) B :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

theorem mem_anchorWindowSites_of_within (q x : Site d) (R : ℕ)
    (hx : cellWithin R (gridCellIndex B x) q) : x ∈ anchorWindowSites B q R := by
  let q' := gridCellIndex B x
  have hmem : q'-q ∈ zeroWalkCellWindow d R :=
    (mem_zeroWalkCellWindow R _).mpr (fun i => abs_le.mp (hx i))
  refine Finset.mem_biUnion.mpr ⟨q'-q,hmem,?_⟩
  rw [show q+(q'-q) = q' by abel]
  have h := walkCellSite_mem_cellSites q' (walkWithinCell B x)
  change walkCellSite B (walkCellIndex B x) (walkWithinCell B x) ∈ _ at h
  simpa only [walkCellSite_reconstruct] using h

omit [NeZero b] in
/-- A simple original comparison word uses at most one entry per site
in its physical window. -/
theorem originalRouteEligible_length_le_window (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q x y : Site d) (R : ℕ) (w : OriginalRouteWord d)
    (hw : originalRouteEligible (B := B) L M K h z q R x y w) :
    w.length ≤ (anchorWindowSites B q R).card := by
  let home := gridCellCorner B q
  let entrances := w.map (OriginalRouteLetter.entry home)
  have hsimple : entrances.Nodup := (List.nodup_append.mp hw.2.1).1
  have hinside : entrances.toFinset ⊆ anchorWindowSites B q R := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    apply mem_anchorWindowSites_of_within
    unfold OriginalRouteLetter.entry
    split
    · exact (hw.2.2 a ha).2.2.2.1 0 (Nat.zero_le _)
    · exact (hw.2.2 a ha).2.2.2.1 _ le_rfl
  simpa only [List.toFinset_card_of_nodup hsimple,List.length_map,entrances] using
    Finset.card_le_card hinside

/-- Bound the route integral by the finite window's site count times
its total absolute named-port gradient. Path simplicity controls the
length without asserting independence between a route and its field. -/
theorem originalRouteWord_potentialDifference_le (L M K h : ℝ)
    (z : RootedZeroSignedSample b d) (q : Site d) (R : ℕ)
    (hex : ∀ x, ∀ᶠ k in atTop, x ∈ digitRootBox B (anchorGeometryDigits z.1) k)
    (hstraight : ∀ x, (z.1.2 x).1 = false → (z.1.2 x).2 = Matching.straight d)
    (F : Site d → ℝ) (w : State d → ℝ)
    (hw : ∀ s t : State d,
      s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) →
      w s = F t.1 - F s.1)
    (x y : Site d) (word : OriginalRouteWord d)
    (he : originalRouteEligible (B := B) L M K h z.1 q R x y word) :
    |F y-F x| ≤ (anchorWindowSites B q R).card *
      ∑ a ∈ anchorWindowSites B q R, ∑ p : Port d, |w (a,p)| := by
  let home := gridCellCorner B q
  let S := anchorWindowSites B q R
  let C := ∑ a ∈ S, ∑ p : Port d, |w (a,p)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsites (a : OriginalRouteLetter d) (ha : a ∈ word) (k : ℕ) (hk : k ≤ a.2.2.1) :
      a.site home k ∈ S :=
    mem_anchorWindowSites_of_within q _ R ((he.2.2 a ha).2.2.2.1 k hk)
  have hN : word.length ≤ S.card :=
    originalRouteEligible_length_le_window L M K h z.1 q x y R word he
  let g (a : OriginalRouteLetter d) : ℝ :=
    if a.2.2.2 then w (a.firstPort home) else -w (a.firstPort home)
  have hg (a : OriginalRouteLetter d) (ha : a ∈ word) : |g a| ≤ C := by
    have hs : (a.firstPort home).1 ∈ S := hsites a ha 0 (Nat.zero_le _)
    have hp : |w (a.firstPort home)| ≤ ∑ p : Port d, |w ((a.firstPort home).1,p)| :=
      Finset.single_le_sum (fun p _ => abs_nonneg (w ((a.firstPort home).1,p)))
        (Finset.mem_univ (a.firstPort home).2)
    have hv : (∑ p : Port d, |w ((a.firstPort home).1,p)|) ≤ C :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun p _ => abs_nonneg (w (s,p))) hs
    cases hside : a.2.2.2 <;> simpa [g,hside] using hp.trans hv
  have sum_bound (xs : OriginalRouteWord d) (hx : ∀ a ∈ xs, |g a| ≤ C) :
      (xs.map fun a => |g a|).sum ≤ xs.length * C := by
    induction xs with
    | nil => simp
    | cons a u ih =>
      have h₁ := hx a List.mem_cons_self
      have h₂ := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul]
      linarith
  have hsum := sum_bound word hg
  rw [originalRouteWord_potentialDifference L M K h z q R hex hstraight F w hw x y word he]
  change |(word.map g).sum| ≤ (S.card : ℝ)*C
  have htri (xs : OriginalRouteWord d) : |(xs.map g).sum| ≤ (xs.map fun a => |g a|).sum := by
    induction xs with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add_right ih _)
  exact (htri word).trans (hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC))

/-- The ordinary-law mean of the actual degree-weighted slot-to-anchor
difference is finite for every potential with square-integrable
named incidence increments. Vacant slots carry exactly zero weight. -/
theorem zeroObserved_withinCellAnchor_expense_lt_top (hb : 3 ≤ b)
    (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1)
    (slot : AmbientCell (n+3) B) :
    (∫⁻ z, (zeroWalkDegree (B := B) L M K h slot z : ℝ≥0∞) *
      ENNReal.ofReal |F z (walkCellSite B 0 slot) -
        F z (zeroObservedAnchorSite (B := B) L M K h 0 z)|
      ∂zeroObservedLaw b (n+3) p rank) < ⊤ := by
  let μ := zeroObservedLaw b (n+3) p rank
  let S := anchorWindowSites B (0 : Site (n+3)) 1
  let C : ℝ≥0∞ := ((Fintype.card (Port (n+3)) * S.card : ℕ) : ℝ≥0∞)
  let U (z : RootedZeroSignedSample b (n+3)) :=
    ∑ a ∈ S, ∑ p' : Port (n+3), ENNReal.ofReal |w z (a,p')|
  let : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by
    dsimp [μ,zeroObservedLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_observeZeroSigns rank hr).aemeasurable).mpr (by unfold rootedZeroSignedLaw; infer_instance)
  have hGeom := (zeroObservedLaw_geometry_preserves (b := b) p rank hr).quasiMeasurePreserving
  have hex := hGeom.ae ((Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := n+3) (by omega : 1 < b) (NeZero.pos B)))
  have hblank := hGeom.ae ((Measure.quasiMeasurePreserving_snd (μ := gridDigitLaw b (n+3))
    (ν := markedEnvironmentLaw (n+3) p)).ae (markedEnvironment_blank_ae (n+3) p))
  have hint (s : State (n+3)) : Integrable (fun z => w z s) μ :=
    (hw₂ s).integrable (by norm_num)
  have hfinite : (∫⁻ z, U z ∂μ) < ⊤ := by
    let f (z : RootedZeroSignedSample b (n+3)) := ∑ a ∈ S, ∑ p' : Port (n+3), |w z (a,p')|
    have hf : Integrable f μ := integrable_finsetSum _ (fun a _ =>
      integrable_finsetSum _ (fun p' _ => (hint (a,p')).abs))
    have he : ∀ z, ‖f z‖ₑ = U z := by
      intro z
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      simp only [f,U,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hf' := hf.hasFiniteIntegral
    rwa [HasFiniteIntegral,show (fun z => ‖f z‖ₑ) = U from funext he] at hf'
  have hdom : (∫⁻ z, (zeroWalkDegree (B := B) L M K h slot z : ℝ≥0∞) *
      ENNReal.ofReal |F z (walkCellSite B 0 slot) -
        F z (zeroObservedAnchorSite (B := B) L M K h 0 z)| ∂μ) ≤ ∫⁻ z, C * U z ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hex,hblank,hw] with z hz hs hwz
    let x := walkCellSite B 0 slot
    let deg := zeroWalkDegree (B := B) L M K h slot z
    by_cases hd : deg = 0
    · change (deg : ℝ≥0∞) * _ ≤ _
      rw [hd,Nat.cast_zero,zero_mul]
      exact zero_le
    have hn : (Finset.univ.filter fun port : Port (n+3) =>
        zeroOutgoing (B := B) L M K h (walkCellState 0 (slot,port)) z).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨port,hport⟩ := hn
    have hout := (Finset.mem_filter.mp hport).2.1
    have hcore : x ∈ zeroSampleCore (B := B) L M K h z.1 := (Finset.mem_filter.mp hout).2.1
    rw [zeroSampleCore_eq_of_exhaustion L M K h z.1 hz] at hcore
    have hx : gridCellIndex B x = 0 := walkCellIndex_site 0 slot
    obtain ⟨a,word,ha,hw⟩ := originalWithinCellAnchorRoute_exists hb L M K h hcap hsize hpos z.1
      0 x hx (walkCellSite_mem_cellSites 0 slot) hz hs hcore
    have hA : zeroObservedAnchorSite (B := B) L M K h 0 z = a := by
      simp only [zeroObservedAnchorSite,ha,Option.map_some,Option.getD_some]
    have hd' : deg ≤ Fintype.card (Port (n+3)) :=
      Finset.card_filter_le _ _
    have hbound := originalRouteWord_potentialDifference_le L M K h z 0 1 hz hs (F z)
      (w z) hwz x a word hw
    have hreal : ENNReal.ofReal |F z x-F z a| ≤ (S.card : ℝ≥0∞)*U z := by
      rw [abs_sub_comm]
      refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      simp only [S,U,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    change (deg : ℝ≥0∞) * _ ≤ _
    rw [hA]
    have hdeg : (deg : ℝ≥0∞) ≤ (Fintype.card (Port (n+3)) : ℝ≥0∞) := by exact_mod_cast hd'
    exact (mul_le_mul' hdeg hreal).trans_eq (by simp only [C,Nat.cast_mul,mul_assoc])
  have hU : AEMeasurable U μ := by
    have hmeas (a : Site (n+3)) (p' : Port (n+3)) :
        AEMeasurable (fun z => ENNReal.ofReal |w z (a,p')|) μ := by
      simpa only [Real.norm_eq_abs] using (hw₂ (a,p')).aemeasurable.norm.ennreal_ofReal
    convert (Finset.aemeasurable_sum S (fun a _ =>
      Finset.aemeasurable_sum Finset.univ (fun p' _ => hmeas a p'))) using 1
    funext z
    simp [U,Finset.sum_apply]
  exact hdom.trans_lt (by
    rw [lintegral_const_mul'' _ hU]
    exact ENNReal.mul_lt_top (by exact ENNReal.natCast_lt_top _) hfinite)

end LorentzMirror.Homogenization
