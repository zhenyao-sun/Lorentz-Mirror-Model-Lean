import LorentzMirror.Homogenization.RareRoot.PlantedPalmSigns
import LorentzMirror.Homogenization.RareRoot.PlantedPalmGeometry
import LorentzMirror.Homogenization.RetainedRootStability

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {B b d : ℕ} [NeZero B]

/-- For the infinite positive-rate charts activity tends to the
nonreturning star. The finite-box stabilization excludes local
returning circuits even on the coupled planted geometry. -/
theorem plantedInfiniteActivity_eventually (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (boxes : ℕ → Finset (Site d))
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hlive : ∀ n, Nonreturning ω a →
      Active ω (infiniteKept (forceRootCut (physicalBond root) (cuts n))) a) :
    ∀ᶠ n in atTop, Active ω (infiniteKept (forceRootCut (physicalBond root) (cuts n))) a ↔
      Nonreturning ω a := by
  filter_upwards [eventually_rooted_boxActivity_iff_nonreturning ω root a hroot boxes cuts hex hcuts]
    with n hn
  exact ⟨fun ha => hn.mp (active_of_fewer_kept (boxKept_subset_infinite _ _) ha),hlive n⟩

/-- Stabilization of the actual infinite marked retained core along
the coupled positive rates, including all hierarchy-level tests. -/
theorem plantedInfiniteCore_eventually (L M K h : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hmono : ∀ n a, Nonreturning ω a → Active ω (infiniteKept (cuts n)) a)
    (hactive : ∀ a, ∀ᶠ n in atTop, Active ω (infiniteKept (cuts n)) a ↔ Nonreturning ω a)
    (x : Site d) :
    ∀ᶠ n in atTop,
      x ∈ infiniteMarkedGridCore (B := B) L M K h mark ω digits (cuts n) ↔
      x ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits := by
  let base n := infiniteMarkedGridBase (B := B) L M K h mark ω (cuts n)
  let base₀ := zeroCutMarkedGridBase (B := B) L M K h mark ω
  let ancestor j := alignedAncestor digits (gridCellIndex B x) j
  have hlocal (q : Site d) : ∀ᶠ n in atTop, base n q ↔ base₀ q := by
    let cell := cellSites (gridCellCorner B q) B
    have ha : ∀ᶠ n in atTop, ∀ y ∈ cell, ∀ p : Port d,
        Active ω (infiniteKept (cuts n)) (y,p) ↔ Nonreturning ω (y,p) :=
      (eventually_all_finite cell.finite_toSet).mpr (fun y _ => eventually_all.mpr (fun p => hactive (y,p)))
    filter_upwards [ha] with n hn
    exact markedCellGood_congr L M K h mark (gridCellCorner B q) rfl hn
  have hretain : ∀ᶠ n in atTop,
      (∀ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits) (base n) j (ancestor j)) ↔
      ∀ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits) base₀ j (ancestor j) := by
    by_cases hOK : ∀ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits) base₀ j (ancestor j)
    · exact Eventually.of_forall fun n => ⟨fun _ => hOK,fun _ j =>
        goodAt_mono (L := fun _ => Site d) (alignedTileChildren digits)
          (fun q => markedCellGood_mono L M K h mark (gridCellCorner B q) Subset.rfl (hmono n))
          j (ancestor j) (hOK j)⟩
    · obtain ⟨j,hj⟩ := not_forall.mp hOK
      filter_upwards [goodAt_eventually_congr (L := fun _ => Site d)
        (alignedTileChildren digits) base base₀ hlocal j (ancestor j)] with n hn
      exact ⟨fun H => (hj (hn.mp (H j))).elim,fun H => (hOK H).elim⟩
  let corner := gridCellCorner B (gridCellIndex B x)
  have hline : ∀ᶠ n in atTop, ∀ y ∈ cellSites corner B, ∀ p : Port d,
      Active ω (infiniteKept (cuts n)) (y,p) ↔ Nonreturning ω (y,p) :=
    (eventually_all_finite (cellSites corner B).finite_toSet).mpr
      (fun y _ => eventually_all.mpr (fun p => hactive (y,p)))
  filter_upwards [hretain,hline] with n hn hl
  apply and_congr Iff.rfl
  exact and_congr hn (by
    constructor
    · rintro ⟨L,k,he,hc⟩
      exact ⟨L,k,he,fun t s => (hl _ (L.site_mem_cell corner t) _).mp (hc t s)⟩
    · rintro ⟨L,k,he,hc⟩
      exact ⟨L,k,he,fun t s => (hl _ (L.site_mem_cell corner t) _).mpr (hc t s)⟩)

/-- The infinite positive-rate chart's named returns converge exactly
on every finite test to the actual one-cut chart. This applies to the
infinite rooted observations used in the weak decoration limits. -/
theorem plantedInfiniteNamedWindow_eventually {J : Type*} [Finite J]
    (L M K h : ℝ) (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (cuts : ℕ → PhysicalBond d → Bool)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hmono : ∀ n a, Nonreturning ω a →
      Active ω (infiniteKept (forceRootCut (physicalBond root) (cuts n))) a)
    (hactive : ∀ a, ∀ᶠ n in atTop,
      Active ω (infiniteKept (forceRootCut (physicalBond root) (cuts n))) a ↔ Nonreturning ω a)
    (a t : J → PhysicalDart d) (m : J → ℕ)
    (hret : ∀ i, namedReturn ω (plantedSingleCut root)
      (zeroCutMarkedGridCore (B := B) L M K h mark ω digits) (a i) = some (m i,t i)) :
    ∀ᶠ n in atTop, ∀ i : J,
      let c := forceRootCut (physicalBond root) (cuts n)
      let C := infiniteMarkedGridCore (B := B) L M K h mark ω digits c
      namedReturn ω c C (a i) = some (m i,t i) := by
  let c n := forceRootCut (physicalBond root) (cuts n)
  have hcut e : ∀ᶠ n in atTop, c n e = plantedSingleCut root e := by
    filter_upwards [hcuts e] with n hn
    simp [c,plantedSingleCut,forceRootCut,hn]
  apply eventually_all.mpr
  intro i
  exact eventually_namedReturn_of_some atTop ω c _ _ _ hcut
    (plantedInfiniteCore_eventually L M K h mark ω digits c hmono hactive)
    (a i) (t i) (m i) (hret i)

/-- At every positive rate, every escaping orbit encounters an actual cut
under the shared threshold tape. Inserting the planted cut preserves activity. -/
theorem plantedThreshold_active_ae (ω : Environment d) (root : State d)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ n a, Nonreturning ω a →
      Active ω (infiniteKept (forceRootCut (physicalBond root) (thresholdCuts (rates n) u))) a := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [(thresholdCuts_preserves d (rates n)).quasiMeasurePreserving.ae
    (every_nonreturning_orbit_cut_ae ω (rates n) (hpos n))] with u hu a ha
  obtain ⟨j,_,hj⟩ := (hu a ha).1 0
  refine Or.inl ⟨j,fun hkept => ?_⟩
  change thresholdCuts (rates n) u (physicalBond (stateAt ω a j)) = true at hj
  have hk := (physicalBond_mem_infiniteKept _ _).mp hkept
  simp [forceRootCut,hj] at hk

/-- The true forced cut on the shared threshold tape preserves
all conull original cut-field properties. -/
theorem plantedThresholdCuts_quasiMeasurePreserving (root : State d) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    QuasiMeasurePreserving (forceRootCut (physicalBond root) ∘ thresholdCuts rate)
      (latticeThresholdLaw d) (latticeCutLaw d rate) := by
  let ν := latticeCutLaw d rate
  let T : Set (PhysicalBond d → Bool) := {c | c (physicalBond root) = true}
  have hmap : ν.map (forceRootCut (physicalBond root)) = ν[|T] := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply (measurable_forceRootCut _) hA]
    exact (latticeCutLaw_cond_root (physicalBond root) rate hpos hA).symm
  have hforce : MeasurePreserving (forceRootCut (physicalBond root)) ν ν[|T] :=
    ⟨measurable_forceRootCut _,hmap⟩
  exact ⟨(hforce.comp (thresholdCuts_preserves d rate)).measurable,
    (hforce.comp (thresholdCuts_preserves d rate)).map_eq ▸ cond_absolutelyContinuous⟩

/-- On the original threshold tape at each positive rate, the full finite
witness of every active dart is available after the physical root cut. -/
theorem plantedThreshold_fullWitness_ae (ω : Environment d) (root : State d)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ n a,
      let c := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
      Active ω (infiniteKept c) a → Nonempty (FullNamedPathWitness ω c a) := by
  apply ae_all_iff.mpr
  intro n
  exact (plantedThresholdCuts_quasiMeasurePreserving root (rates n) (hpos n)).ae
    (all_active_fullNamedPathWitness_ae ω (rates n) (hpos n))

/-- Both actual root terminal readouts exist simultaneously at all
positive rates on the same threshold tape. -/
theorem plantedThreshold_rootReadouts_ae (ω : Environment d) (root : State d)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ n,
      let c := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
      ∃ k l a b', terminalReadout ω (infiniteKept c) root = some (k,a) ∧
        terminalReadout ω (infiniteKept c) (reverseState root) = some (l,b') := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [(plantedThresholdCuts_quasiMeasurePreserving root (rates n) (hpos n)).ae
    (all_cut_terminals_have_traversal_ae ω (rates n) (hpos n))] with u hu
  let c := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
  have hc : c (physicalBond root) = true := by simp [c,forceRootCut]
  have hc' : c (physicalBond (reverseState root)) = true := by simpa using hc
  obtain ⟨k,hk⟩ := hu root hc
  obtain ⟨l,hl⟩ := hu (reverseState root) hc'
  exact ⟨k,l,_,_,terminalReadout_eq_some_iff.mpr ⟨hk,rfl⟩,
    terminalReadout_eq_some_iff.mpr ⟨hl,rfl⟩⟩

/-- The true rooted marked Palm geometry and the common threshold tape
stabilize all genuine named returns in the infinite positive-rate chart. -/
theorem originalRoutePalm_threshold_infinite_incidence [NeZero b]
    (hb : 1 < b) (L M K h p : ℝ) (root : State d)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    ∀ᵐ z ∂(originalRoutePalm (b := b) p root).prod (latticeThresholdLaw d),
      let ω : Environment d := fun x => (z.1.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (z.1.2 x).1) ω
        (anchorGeometryDigits z.1)
      ∃ P : PlantedChartInput ω C root, P.rank = rank ∧ P.bits = bits ∧
        ∀ a : PlantedDart ω C root, ∀ᶠ n in atTop,
          let cut := forceRootCut (physicalBond root) (thresholdCuts (rates n) z.2)
          let core := infiniteMarkedGridCore (B := B) L M K h (fun x => (z.1.2 x).1) ω
            (anchorGeometryDigits z.1) cut
          namedReturn ω cut core a.val =
            some ((plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).val.1,
              (P.mate a).val) := by
  let μ := originalRoutePalm (b := b) p root
  let ν := latticeThresholdLaw d
  haveI : IsProbabilityMeasure ν := by unfold ν latticeThresholdLaw; infer_instance
  have hfirst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (originalRoutePalm_ae_planted_inputs (B := B) L M K h p root hmiss)
  have hcuts := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
    (ae_thresholdCuts_eventually_false d rates hrates)
  have hex₀ : ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) n :=
    (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hex := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (cond_absolutelyContinuous.ae_le hex₀)
  let obs n (z : AnchorGeometrySample b d × (PhysicalBond d → I)) : MarkedCutSample d :=
    (z.1.2,forceRootCut (physicalBond root) (thresholdCuts (rates n) z.2))
  have hm n : Measurable (obs n) :=
    measurable_fst.snd.prodMk ((measurable_forceRootCut _).comp
      ((thresholdCuts_preserves d (rates n)).measurable.comp measurable_snd))
  have hlive : ∀ᵐ z ∂μ.prod ν, ∀ n a, Nonreturning (markedMatching (obs n z)) a →
      Active (markedMatching (obs n z)) (infiniteKept (obs n z).2) a := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · apply ae_of_all
      intro g
      exact plantedThreshold_active_ae (fun x => (g.2 x).2) root rates hpos
    · have he : {z | ∀ n a, Nonreturning (markedMatching (obs n z)) a →
          Active (markedMatching (obs n z)) (infiniteKept (obs n z).2) a} =
          ⋂ n, ⋂ a : State d,
            (obs n) ⁻¹' ({s | Nonreturning (markedMatching s) a}ᶜ ∪
              {s | Active (markedMatching s) (infiniteKept s.2) a}) := by
        ext z
        simp [imp_iff_not_or]
      rw [he]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun a =>
        (((measurableSet_nonreturning a).preimage measurable_markedMatching).compl.union
          (measurableSet_markedInfiniteActive a)).preimage (hm n)
  filter_upwards [hfirst,hcuts,hex,hlive] with z hP hz hbox hl
  intro ω C
  let P : PlantedChartInput ω C root := ⟨hP.1,hP.2,rank,hr,bits⟩
  refine ⟨P,rfl,rfl,fun a => ?_⟩
  have ha s := plantedInfiniteActivity_eventually ω root s hP.1
    (fun n => digitRootBox B (anchorGeometryDigits z.1) n)
    (fun n => thresholdCuts (rates n) z.2) hbox hz (fun n => hl n s)
  have he := (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).property.1
  have ht := plantedInfiniteNamedWindow_eventually (B := B) L M K h
    (fun x => (z.1.2 x).1) ω (anchorGeometryDigits z.1) root
    (fun n => thresholdCuts (rates n) z.2) hz hl ha
    (fun _ : Unit => a.val) (fun _ => (P.mate a).val)
    (fun _ => (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).val.1)
    (fun _ => he)
  exact ht.mono fun _ hn => hn ()

/-- No cut survives any finite family of marked off-root orbit intervals,
including the extra bond required for reversed observations. -/
theorem plantedOffRoot_gaps_eventually {R J : Type*} [Finite J]
    (ω : Environment d) (root : State d) (cuts : ℕ → PhysicalBond d → Bool)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (rep : R → State d) (hoff : ∀ r, physicalBond (rep r) ∉ trajectoryBonds ω root)
    (which : J → R) (j : J → ℤ) :
    ∀ᶠ n in atTop, ∀ i k, min 0 (j i) ≤ k → k ≤ max 0 (j i) →
      forceRootCut (physicalBond root) (cuts n)
        (physicalBond (stateAtInt ω (rep (which i)) k)) = false := by
  apply eventually_all.mpr
  intro i
  let W := Finset.Icc (min 0 (j i)) (max 0 (j i))
  have he := (eventually_all_finite W.finite_toSet).mpr
    (show ∀ k ∈ (↑W : Set ℤ), ∀ᶠ n in atTop,
      cuts n (physicalBond (stateAtInt ω (rep (which i)) k)) = false from
      fun k _ => hcuts _)
  filter_upwards [he] with n hn k hk hK
  have hneq : physicalBond (stateAtInt ω (rep (which i)) k) ≠ physicalBond root := by
    intro hbad
    have heq := trajectoryBonds_of_common_bond ω (rep (which i)) root
      (show physicalBond root ∈ trajectoryBonds ω (rep (which i)) from ⟨k,hbad⟩)
      (show physicalBond root ∈ trajectoryBonds ω root from ⟨0,rfl⟩)
    apply hoff (which i)
    rw [← heq]
    exact ⟨0,rfl⟩
  simp [forceRootCut,hneq,hn k (Finset.mem_Icc.mpr ⟨hk,hK⟩)]

/-- For an arbitrary finite set of valid off-root core observations,
the exact conditional sign pattern stabilizes on the actual threshold
coupling. This includes repeated reads and both directions of a path. -/
theorem plantedThreshold_offRoot_chartPatterns_eventually [NeZero b] {J : Type} [Fintype J]
    (L M K h : ℝ) (g : AnchorGeometrySample b d) (root : State d)
    (hroot : Nonreturning (fun x => (g.2 x).2) root)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (obs : J → State d)
    (hoff : ∀ i, physicalBond (obs i) ∉ trajectoryBonds (fun x => (g.2 x).2) root)
    (hNR : ∀ i, Nonreturning (fun x => (g.2 x).2) (obs i))
    (hcore : ∀ i, (obs i).1 ∈ zeroCutMarkedGridCore (B := B) L M K h
      (fun x => (g.2 x).1) (fun x => (g.2 x).2) (anchorGeometryDigits g)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ᶠ n in atTop, ∀ pat : J → Bool,
      let s : RootedGridSample b d := (g.1,g.2,forceRootCut (physicalBond root) (thresholdCuts (rates n) u))
      (commonSignLaw d)[{bits | ∀ i,
          rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (obs i)) ↔ pat i = true} |
        {bits | rootedOutgoingCutSource rank root (s,bits) ∧
          rootedOutgoingCutSource rank (reverseState root) (s,bits)}] =
        commonSignLaw d {bits | ∀ i, plantedOrbitForward rank bits (fun x => (g.2 x).2) root (obs i) = pat i} := by
  let ω : Environment d := fun x => (g.2 x).2
  obtain ⟨R,hR,base,which,j,flip,hinj,hoff',hobs⟩ :=
    offRoot_trajectory_representatives ω root obs hoff
  letI : Fintype R := hR
  filter_upwards [ae_thresholdCuts_eventually_false d rates hrates,
    plantedThreshold_active_ae ω root rates hpos,
    plantedThreshold_fullWitness_ae ω root rates hpos,
    plantedThreshold_rootReadouts_ae ω root rates hpos] with u hcuts hactive hwitness hterms
  let cut n := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
  have hlocal a := plantedInfiniteActivity_eventually ω root a hroot boxes
    (fun n => thresholdCuts (rates n) u) hex hcuts (fun n => hactive n a)
  have hsites : ∀ᶠ n in atTop, ∀ i, (obs i).1 ∈ infiniteMarkedGridCore (B := B) L M K h
      (fun x => (g.2 x).1) ω (anchorGeometryDigits g) (cut n) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [plantedInfiniteCore_eventually (B := B) L M K h (fun x => (g.2 x).1) ω
      (anchorGeometryDigits g) cut hactive hlocal (obs i).1] with n hn
    exact hn.mpr (hcore i)
  have hgap := plantedOffRoot_gaps_eventually ω root (fun n => thresholdCuts (rates n) u)
    hcuts (obs ∘ base) hoff' which j
  filter_upwards [hsites,hgap] with n hs hg pat
  let s : RootedGridSample b d := (g.1,g.2,cut n)
  have hrc : sampleCut s (physicalBond root) = true := by simp [s,cut,sampleCut,forceRootCut]
  obtain ⟨k,l,a,c,ha,hc⟩ := hterms n
  have hreps r : Nonempty (FullNamedPathWitness ω (cut n) (obs (base r))) :=
    hwitness n _ (hactive n _ (hNR (base r)))
  let w r := Classical.choice (hreps r)
  exact plantedPalm_offRoot_chart_pattern (B := B) L M K h s root hroot hrc rank hr boxes hex
    (obs ∘ base) hinj hoff' w which j flip (fun i j hj hj' => hg i j hj hj'.le)
    (fun i _ => hg i (j i) (min_le_right _ _) (le_max_right _ _)) ha hc obs hobs hs
    (fun i => hactive n _ (hNR i)) pat

end LorentzMirror.Homogenization
