import LorentzMirror.Escape.RootLate.CompressedPhysicalContacts
import LorentzMirror.Escape.RootLate.GoodExteriorReports

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Escape.RootLate

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

private theorem fairProfileLaw_isProbability (p : ℝ) :
    IsProbabilityMeasure (fairProfileLaw region cuts p) := by
  constructor
  have h := Measure.map_apply (μ := fairProfileLaw region cuts p)
    (show Measurable (Sigma.fst : FairProfile region cuts → MarkedProfile (↥region) d) from
      Measurable.of_discrete) MeasurableSet.univ
  rwa [fairProfileLaw_map_fst,Set.preimage_univ,measure_univ,eq_comm] at h

/-- The physical active-path count in the actual inactive slice has
the finite tail bound at every requested path count. -/
theorem inactiveSlice_few_physical_paths_toReal (p : ℝ)
    (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label)
    (contact : I → B.Label) (w : I → ℝ) (obs : Finset (State d))
    (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K *
      (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hhead : ∀ i, ((B.physicalCompression flags known hW).route (depart i)).head? = some (contact i))
    (hkept : ∀ i, physicalBond (B.travel (contact i)) ∈ keptBonds region cuts)
    (hobs : ∀ i, B.travel (contact i) ∈ obs) :
    ((fairProfileLaw region cuts p)[
      {w | ¬ ObservesPaths (profileEnvironment region w.1) (keptBonds region cuts) obs (k+1)} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      (4*K*k)/(∑ i, w i)^2 := by
  let C := B.physicalCompression flags known hW
  let H := C.graph.supportGraph
  let e := B.supportedCompletionsEquiv flags known hW
  let μ := fairProfileLaw region cuts p
  let S : Set (FairProfile region cuts) := B.inactiveSlice flags known hW J
  let D := (Finset.univ : Finset H.AcyclicAssignments).filter fun Q =>
    (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0).card ≤ k
  let Y : Set (FairProfile region cuts) :=
    ((D.map e.symm.toEmbedding) ×ˢ {J}).map (B.compressedFairProfile flags known hW)
  let E := {w : FairProfile region cuts |
    ¬ ObservesPaths (profileEnvironment region w.1) (keptBonds region cuts) obs (k+1)}
  have hsub : S ∩ E ⊆ S ∩ Y := by
    intro u hu
    obtain ⟨⟨q,j⟩,hpair,rfl⟩ := Finset.mem_map.mp hu.1
    have hj : j = J := Finset.mem_singleton.mp (Finset.mem_product.mp hpair).2
    subst j
    let Q := e q
    have he : e.symm Q = q := e.symm_apply_apply q
    have hcard : (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0).card ≤ k := by
      by_contra! hn
      have hphys := (B.compressed_terminalMass_observations flags known hW J depart contact w
        obs hhead hkept hobs Q).2
      apply hu.2
      have henv : profileEnvironment region (B.compressedFairProfile flags known hW (q,J)).1 =
          B.extendField (B.complete ((B.compressedCompletionsEquiv flags known hW).symm q).val J.val) := rfl
      rw [henv]
      rw [he] at hphys
      obtain ⟨s,hs,hconn⟩ := hphys
      let T := Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0
      let sub : Fin (k+1) ↪ Fin T.card :=
        ⟨fun i => ⟨i.val,i.isLt.trans_le hn⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin T.card => z.val) h)⟩
      exact ⟨s ∘ sub,fun i => hs (sub i),fun _ _ h => hconn (sub.injective.ne h)⟩
    have hQ : Q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard⟩
    exact ⟨hu.1,Finset.mem_map.mpr ⟨(q,J),Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨Q,hQ,he⟩,Finset.mem_singleton_self _⟩,rfl⟩⟩
  have hmS : MeasurableSet S := MeasurableSet.of_discrete
  have hc : μ[E | S] ≤ μ[Y | S] := by
    rw [cond_apply hmS,cond_apply hmS]
    exact mul_le_mul' le_rfl (measure_mono hsub)
  haveI : IsProbabilityMeasure μ := fairProfileLaw_isProbability p
  haveI : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hpos
  exact (ENNReal.toReal_mono (measure_ne_top (μ[|S]) Y) hc).trans
    (B.inactiveSlice_few_terminal_paths_toReal flags known hW p J hpos site arrive depart w K k
      hw ha hd hAu hDu hdg hdual hK hWpos)


/-- The quantitative finite path count supplies a good original
exterior report on a fair inactive slice. The threshold uses
the exact number of ports and the physical row normalization. -/
theorem inactiveSlice_bad_exterior_toReal (p : ℝ)
    (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label)
    (contact : I → B.Label) (w : I → ℝ) {side : ℕ} (box : LongRootBox d side)
    (hdim : 0 < d) (hcut : cuts = ∅) (hbox : box.keep = (↑region : Set (Site d)))
    (κ : ℝ) (hp : 0 < p) (K : ℝ) (k : ℕ)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(side:ℝ)^(d-1)/(p*side) ≤ (k+1:ℕ))
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K *
      (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hhead : ∀ i, ((B.physicalCompression flags known hW).route (depart i)).head? = some (contact i))
    (hkept : ∀ i, physicalBond (B.travel (contact i)) ∈ keptBonds region cuts)
    (hobs : ∀ i, (B.travel (contact i)).1 ∈ gridRegion box.low box.sign side) :
    let outside := region \ gridRegion box.low box.sign side
    ((fairProfileLaw region cuts p)[
      {w | outside.restrict (profileEnvironment region w.1) ∉ goodRootExteriorReports box region p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      (4*K*k)/(∑ i, w i)^2 := by
  intro outside
  subst cuts
  let C := B.physicalCompression flags known hW
  let H := C.graph.supportGraph
  let e := B.supportedCompletionsEquiv flags known hW
  let μ := fairProfileLaw region ∅ p
  let S : Set (FairProfile region ∅) := B.inactiveSlice flags known hW J
  let D := (Finset.univ : Finset H.AcyclicAssignments).filter fun Q =>
    (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0).card ≤ k
  let Y : Set (FairProfile region ∅) :=
    ((D.map e.symm.toEmbedding) ×ˢ {J}).map (B.compressedFairProfile flags known hW)
  let E := {w : FairProfile region ∅ |
    outside.restrict (profileEnvironment region w.1) ∉ goodRootExteriorReports box region p κ}
  let obs := Finset.univ.image (fun i => B.travel (contact i))
  have hobs' (a : State d) (ha : a ∈ obs) : a.1 ∈ gridRegion box.low box.sign side := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hobs i
  have hsub : S ∩ E ⊆ S ∩ Y := by
    intro u hu
    obtain ⟨⟨q,j⟩,hpair,rfl⟩ := Finset.mem_map.mp hu.1
    have hj : j = J := Finset.mem_singleton.mp (Finset.mem_product.mp hpair).2
    subst j
    let Q := e q
    have he : e.symm Q = q := e.symm_apply_apply q
    have hcard : (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0).card ≤ k := by
      by_contra! hn
      have hphys := (B.compressed_terminalMass_observations flags known hW J depart contact w
        obs hhead hkept (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) Q).1
      apply hu.2
      have henv : profileEnvironment region (B.compressedFairProfile flags known hW (q,J)).1 =
          B.extendField (B.complete ((B.compressedCompletionsEquiv flags known hW).symm q).val J.val) := rfl
      rw [henv]
      rw [he] at hphys
      obtain ⟨term,hterm⟩ := hphys
      let T := Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0
      let ω := B.extendField (B.complete ((B.compressedCompletionsEquiv flags known hW).symm q).val J.val)
      have hvisit (z : ↥T) : ∃ m ≤ terminalLength ω (keptBonds_finite region ∅) (term z).val,
          (stateAt ω (term z).val.val m).1 ∈ gridRegion box.low box.sign side := by
        obtain ⟨m,hm,ho⟩ := hterm z
        exact ⟨m,hm.le,hobs' _ ho⟩
      exact exteriorReport_good_of_boxTerminals box hdim region ω hbox term hvisit p κ hp
        (hthreshold.trans (by
          rw [Fintype.card_coe]
          exact_mod_cast hn))
    have hQ : Q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard⟩
    exact ⟨hu.1,Finset.mem_map.mpr ⟨(q,J),Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨Q,hQ,he⟩,Finset.mem_singleton_self _⟩,rfl⟩⟩
  have hmS : MeasurableSet S := MeasurableSet.of_discrete
  have hc : μ[E | S] ≤ μ[Y | S] := by
    rw [cond_apply hmS,cond_apply hmS]
    exact mul_le_mul' le_rfl (measure_mono hsub)
  haveI : IsProbabilityMeasure μ := fairProfileLaw_isProbability p
  haveI : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hpos
  exact (ENNReal.toReal_mono (measure_ne_top (μ[|S]) Y) hc).trans
    (B.inactiveSlice_few_terminal_paths_toReal flags known hW p J hpos site arrive depart w K k
      hw ha hd hAu hDu hdg hdual hK hWpos)


/-- A dual budget below one half of the path-count threshold supplies
the good exterior comparison on the known inactive fair slice. -/
theorem inactiveSlice_good_exterior_half (p : ℝ)
    (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label)
    (contact : I → B.Label) (w : I → ℝ) {side : ℕ} (box : LongRootBox d side)
    (hdim : 0 < d) (hcut : cuts = ∅) (hbox : box.keep = (↑region : Set (Site d)))
    (κ : ℝ) (hp : 0 < p) (K : ℝ) (k : ℕ)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(side:ℝ)^(d-1)/(p*side) ≤ (k+1:ℕ))
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K *
      (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hhead : ∀ i, ((B.physicalCompression flags known hW).route (depart i)).head? = some (contact i))
    (hkept : ∀ i, physicalBond (B.travel (contact i)) ∈ keptBonds region cuts)
    (hobs : ∀ i, (B.travel (contact i)).1 ∈ gridRegion box.low box.sign side)
    (hratio : (4*K*k)/(∑ i, w i)^2 ≤ 1/2) :
    let outside := region \ gridRegion box.low box.sign side
    (1/2 : ℝ≥0∞) ≤ (fairProfileLaw region cuts p)[
      {u | outside.restrict (profileEnvironment region u.1) ∈ goodRootExteriorReports box region p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))] := by
  intro outside
  let μ := fairProfileLaw region cuts p
  let S : Set (FairProfile region cuts) := B.inactiveSlice flags known hW J
  let G : Set (FairProfile region cuts) :=
    {u | outside.restrict (profileEnvironment region u.1) ∈ goodRootExteriorReports box region p κ}
  haveI : IsProbabilityMeasure μ := fairProfileLaw_isProbability p
  haveI : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hpos
  have hb := (B.inactiveSlice_bad_exterior_toReal flags known hW p J hpos site arrive depart contact
    w box hdim hcut hbox κ hp K k hthreshold hw ha hd hAu hDu hdg hdual hK hWpos hhead hkept hobs).trans hratio
  change (μ[|S] Gᶜ).toReal ≤ 1/2 at hb
  have hmass : (μ[|S] G).toReal + (μ[|S] Gᶜ).toReal = 1 := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ[|S])
      (show MeasurableSet G from MeasurableSet.of_discrete))
    simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_univ,ENNReal.toReal_one] using h
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_div,ENNReal.toReal_one]
  norm_num
  linarith

end LorentzMirror.Retention.BoxOrientation
