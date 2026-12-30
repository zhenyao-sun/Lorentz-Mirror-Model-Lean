import LorentzMirror.Homogenization.TerminalLimit

open Filter MeasureTheory Set
open scoped Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

local instance terminalObservablesReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤

local instance terminalObservablesReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

/-- Comparison with the actual empty-core compressed graph, including the
orientation of the endpoint label. -/
theorem terminalReadout_cutVolume (V : CutVolume d) (ω : Environment d) (t : V.Terminal) :
    ∃ n, terminalReadout ω (keptBonds V.sites V.cuts) (reverseState t.val.state) =
      some (n, (V.terminalExit ω t).val.state) := by
  let s := V.retentionTerminalEquiv t
  let hf := keptBonds_finite V.sites V.cuts
  refine ⟨terminalLength ω hf s.val, terminalReadout_eq_some_iff.mpr ⟨?_, ?_⟩⟩
  · exact terminalLength_spec ω hf s.val
  · have h := congrArg (fun b : BoxTerminal V.sites V.cuts => reverseState b.val.val)
      (V.terminalExit_eq_boxPartner ω t)
    change reverseState (reverseState (V.terminalExit ω t).val.state) =
      reverseState (reverseState (stateAt ω s.val.val (terminalLength ω hf s.val))) at h
    simpa only [s, CutVolume.retentionTerminalEquiv, Equiv.coe_fn_mk, reverseState_reverseState] using h.symm

/-- Membership of a random physical state in either the infinite kept lattice
or an arbitrary deterministic finite box is measurable. -/
theorem measurableSet_physical_kept {Ω : Type*} [MeasurableSpace Ω]
    {state : Ω → State d} (hs : Measurable state) {cut : Ω → PhysicalBond d → Bool}
    (hc : Measurable cut) (siteSet : Set (Site d)) :
    MeasurableSet {ω | cut ω (physicalBond (state ω)) = false ∧
      (state ω).1 ∈ siteSet ∧ (reverseState (state ω)).1 ∈ siteSet} := by
  have h :
      {ω | cut ω (physicalBond (state ω)) = false ∧
        (state ω).1 ∈ siteSet ∧ (reverseState (state ω)).1 ∈ siteSet} =
        ⋃ a : State d, {ω | state ω = a} ∩
          {ω | cut ω (physicalBond a) = false ∧
            a.1 ∈ siteSet ∧ (reverseState a).1 ∈ siteSet} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun he => ⟨state ω, rfl, he⟩, fun ⟨a, ha, hh⟩ => ha ▸ hh⟩
  rw [h]
  refine MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter ?_
  by_cases ha : a.1 ∈ siteSet ∧ (reverseState a).1 ∈ siteSet
  · have hm : Measurable (fun ω => cut ω (physicalBond a)) :=
      (measurable_pi_apply (physicalBond a)).comp hc
    have hh : MeasurableSet {ω | cut ω (physicalBond a) = false} :=
      hm (measurableSet_singleton false)
    convert hh using 1
    ext ω
    exact and_iff_left ha
  · simp [ha]

/-- A stopped readout is measurable when every fixed-time kept-bond test
is measurable. This applies before conditioning on a root being cut. -/
theorem measurable_terminalReadout {Ω : Type*} [MeasurableSpace Ω]
    {env : Ω → Environment d} (henv : Measurable env) (kept : Ω → Set (PhysicalBond d))
    (a : State d)
    (hkeep : ∀ n, MeasurableSet {ω | physicalBond (stateAt (env ω) a n) ∈ kept ω}) :
    Measurable (fun ω => terminalReadout (env ω) (kept ω) a) := by
  let F (ω : Ω) := terminalReadout (env ω) (kept ω) a
  have hsome (n : ℕ) (b : State d) : MeasurableSet (F ⁻¹' {some (n, b)}) := by
    have hn : MeasurableSet {ω : Ω | TerminalTraversal (env ω) (kept ω) a n} := by
      have he : {ω : Ω | TerminalTraversal (env ω) (kept ω) a n} =
          ({ω | physicalBond a ∈ kept ω}ᶜ ∩ {ω | 0 < n}) ∩
            ({ω | physicalBond (stateAt (env ω) a n) ∈ kept ω}ᶜ ∩
              ⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < n,
                {ω | physicalBond (stateAt (env ω) a k) ∈ kept ω}) := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter]
        exact ⟨fun h => ⟨⟨h.entry, h.positive⟩, ⟨h.exit, h.interior⟩⟩,
          fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
      rw [he]
      have h0 : MeasurableSet {ω | physicalBond a ∈ kept ω} := by
        simpa only [stateAt_zero] using hkeep 0
      have hnpos : MeasurableSet {ω : Ω | 0 < n} := by
        by_cases h : 0 < n <;> simp [h]
      exact (h0.compl.inter hnpos).inter ((hkeep n).compl.inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hkeep k))
    have he : F ⁻¹' {some (n, b)} =
        {ω | TerminalTraversal (env ω) (kept ω) a n} ∩ {ω | stateAt (env ω) a n = b} := by
      ext ω
      exact terminalReadout_eq_some_iff
    rw [he]
    exact hn.inter (((measurable_stateAt a n).comp henv) (measurableSet_singleton b))
  apply measurable_to_countable'
  rintro (_ | ⟨n, b⟩)
  · have he : F ⁻¹' {none} = (⋃ v : ℕ × State d, F ⁻¹' {some v})ᶜ := by
      ext ω
      cases h : F ω with
      | none => simp [h]
      | some v => simp [h, show ∃ w : ℕ × State d, v = w from ⟨v, rfl⟩]
    rw [he]
    exact (MeasurableSet.iUnion fun ⟨n, b⟩ => hsome n b).compl
  · exact hsome n b


abbrev CutSampleSpace (d : ℕ) := Environment d × (PhysicalBond d → Bool)

/-- The common probability space for all boxes and their infinite limit. -/
noncomputable def cutSampleLaw (d : ℕ) (p : ℝ) (rate : unitInterval) :
    Measure (CutSampleSpace d) :=
  (environmentLaw d p).prod (latticeCutLaw d rate)

instance (d : ℕ) (p : ℝ) (rate : unitInterval) :
    IsProbabilityMeasure (cutSampleLaw d p rate) := by
  unfold cutSampleLaw
  infer_instance

theorem measurable_infiniteTerminalReadout (a : State d) :
    Measurable (fun z : CutSampleSpace d => terminalReadout z.1 (infiniteKept z.2) a) := by
  apply measurable_terminalReadout measurable_fst _ a
  intro n
  have he (z : CutSampleSpace d) :
      physicalBond (stateAt z.1 a n) ∈ infiniteKept z.2 ↔
        z.2 (physicalBond (stateAt z.1 a n)) = false := physicalBond_mem_infiniteKept _ _
  simpa only [he, mem_univ, and_true, Function.comp_apply] using
    (measurableSet_physical_kept ((measurable_stateAt a n).comp measurable_fst)
      measurable_snd (Set.univ : Set (Site d)))

theorem measurable_boxTerminalReadout (a : State d) (V : Finset (Site d)) :
    Measurable (fun z : CutSampleSpace d => terminalReadout z.1 (keptBonds V (cutSet z.2)) a) := by
  apply measurable_terminalReadout measurable_fst _ a
  intro n
  have he (z : CutSampleSpace d) :
      physicalBond (stateAt z.1 a n) ∈ keptBonds V (cutSet z.2) ↔
        z.2 (physicalBond (stateAt z.1 a n)) = false ∧
          (stateAt z.1 a n).1 ∈ V ∧ (reverseState (stateAt z.1 a n)).1 ∈ V := by
    simp [cutSet]
  simpa only [he, Finset.mem_coe, Function.comp_apply] using
    (measurableSet_physical_kept ((measurable_stateAt a n).comp measurable_fst)
      measurable_snd (V : Set (Site d)))

/-- Almost-sure stabilization under the full product measure, at any
specified root on the physical-cut event. -/
theorem eventually_boxTerminalReadout_eq_prod_ae (p : ℝ) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) (a : State d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    ∀ᵐ z ∂cutSampleLaw d p rate, z.2 (physicalBond a) = true →
      ∀ᶠ j in atTop, terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a =
        terminalReadout z.1 (infiniteKept z.2) a := by
  unfold cutSampleLaw
  have hm (j : ℕ) : MeasurableSet {z : CutSampleSpace d |
      terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a =
        terminalReadout z.1 (infiniteKept z.2) a} :=
    measurableSet_eq_fun (measurable_boxTerminalReadout a _) (measurable_infiniteTerminalReadout a)
  have hcutM : Measurable (fun z : CutSampleSpace d => z.2 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp measurable_snd
  have hcut : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true} :=
    hcutM (measurableSet_singleton true)
  have he : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true →
      ∀ᶠ j in atTop, terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a =
        terminalReadout z.1 (infiniteKept z.2) a} := by
    have he : {z : CutSampleSpace d | z.2 (physicalBond a) = true →
        ∀ᶠ j in atTop, terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a =
          terminalReadout z.1 (infiniteKept z.2) a} =
        {z | z.2 (physicalBond a) = true}ᶜ ∪
          ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j,
          {z | terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a =
            terminalReadout z.1 (infiniteKept z.2) a} := by
      ext z
      simp only [mem_ofPred_eq, eventually_atTop, mem_union, mem_compl_iff, mem_iUnion, mem_iInter,
        imp_iff_not_or]
    rw [he]
    exact hcut.compl.union (MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j)
  exact (Measure.ae_prod_iff_ae_ae he).mpr (ae_of_all _ fun ω =>
    (eventually_box_terminalReadout_eq ω rate hpos boxes hex).mono fun _ hr => hr a)

/-- The mean of every bounded observable of the physical-cut readout
converges to its infinite-volume mean. This integrates the actual
box-versus-infinite coupling on the same frozen and cut fields. -/
theorem cutTerminal_observable_tendsto (p : ℝ) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) (a : State d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j)
    (F : Option (ℕ × State d) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    Tendsto (fun j => ∫ z : CutSampleSpace d,
      if z.2 (physicalBond a) = true then
        F (terminalReadout z.1 (keptBonds (boxes j) (cutSet z.2)) a) else 0
        ∂cutSampleLaw d p rate) atTop
      (𝓝 (∫ z : CutSampleSpace d, if z.2 (physicalBond a) = true then
        F (terminalReadout z.1 (infiniteKept z.2) a) else 0 ∂cutSampleLaw d p rate)) := by
  have hcutM : Measurable (fun z : CutSampleSpace d => z.2 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp measurable_snd
  have hcut : MeasurableSet {z : CutSampleSpace d | z.2 (physicalBond a) = true} :=
    hcutM (measurableSet_singleton true)
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · exact fun j => ((measurable_of_countable F).comp
      (measurable_boxTerminalReadout a (boxes j)) |>.ite hcut measurable_const).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun z => by split <;> simp_all
  · filter_upwards [eventually_boxTerminalReadout_eq_prod_ae p rate hpos a boxes hex] with z hz
    by_cases hc : z.2 (physicalBond a) = true
    · simp only [hc, ite_true]
      exact tendsto_nhds_of_eventually_eq ((hz hc).mono fun _ hj => congrArg F hj)
    · simp [hc, tendsto_const_nhds]

end LorentzMirror.Homogenization
