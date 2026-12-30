import LorentzMirror.Homogenization.ActivityLimit
import LorentzMirror.Homogenization.MarkedRootLaw
import LorentzMirror.Homogenization.TerminalObservables

open Filter MeasureTheory Set
open scoped unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments
variable {d : ℕ}

/-- The physical matching component of a marked cut sample. -/
def markedMatching (z : MarkedCutSample d) : Environment d :=
  fun x => (z.1 x).2

theorem measurable_markedMatching :
    Measurable (markedMatching : MarkedCutSample d → Environment d) :=
  measurable_pi_iff.mpr fun x =>
    measurable_snd.comp ((measurable_pi_apply x).comp measurable_fst)

private theorem measurableSet_markedNonreturning (a : State d) :
    MeasurableSet {z : MarkedCutSample d | Nonreturning (markedMatching z) a} := by
  have hd : {z : MarkedCutSample d | Nonreturning (markedMatching z) a} =
      ⋂ n : ℕ, ⋂ _ : 0 < n, {z : MarkedCutSample d | stateAt (markedMatching z) a n = a}ᶜ := by
    ext z
    simp [Nonreturning]
  rw [hd]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    (((measurable_stateAt a n).comp measurable_markedMatching) (measurableSet_singleton a)).compl

theorem measurableSet_markedInfiniteActive (a : State d) :
    MeasurableSet {z : MarkedCutSample d | Active (markedMatching z) (infiniteKept z.2) a} := by
  have hm (s : State d) (n : ℕ) : MeasurableSet
      {z : MarkedCutSample d | physicalBond (stateAt (markedMatching z) s n) ∉ infiniteKept z.2} := by
    have h := (measurableSet_physical_kept
      ((measurable_stateAt s n).comp measurable_markedMatching) measurable_snd univ).compl
    convert h using 1
    ext z
    simp only [mem_setOf_eq, mem_compl_iff, Function.comp_apply,
      physicalBond_mem_infiniteKept, mem_univ, and_true]
  have he : {z : MarkedCutSample d | Active (markedMatching z) (infiniteKept z.2) a} =
      (⋃ n : ℕ, {z : MarkedCutSample d |
        physicalBond (stateAt (markedMatching z) a n) ∉ infiniteKept z.2}) ∪
      (⋃ n : ℕ, {z : MarkedCutSample d |
        physicalBond (stateAt (markedMatching z) (reverseState a) n) ∉ infiniteKept z.2}) := by
    ext z
    simp [Active]
  rw [he]
  exact (MeasurableSet.iUnion (hm a)).union (MeasurableSet.iUnion (hm (reverseState a)))

/-- A single jointly conull event on the marked field and physical cuts
gives local activity stabilization for every exhausting sequence of finite boxes. -/
theorem markedActivity_universal_stabilization_ae (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂markedCutSampleLaw d p rate, ∀ (a : State d) (boxes : ℕ → Finset (Site d)),
      (∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) →
      ∀ᶠ j in atTop, Active (markedMatching z) (keptBonds (boxes j) (cutSet z.2)) a ↔
        Active (markedMatching z) (infiniteKept z.2) a := by
  have hM : MeasurableSet {z : MarkedCutSample d |
      ∀ a : State d, Nonreturning (markedMatching z) a →
        Active (markedMatching z) (infiniteKept z.2) a} := by
    have he : {z : MarkedCutSample d | ∀ a : State d, Nonreturning (markedMatching z) a →
          Active (markedMatching z) (infiniteKept z.2) a} =
        ⋂ a : State d, {z : MarkedCutSample d | Nonreturning (markedMatching z) a}ᶜ ∪
          {z : MarkedCutSample d | Active (markedMatching z) (infiniteKept z.2) a} := by
      ext z
      simp [imp_iff_not_or]
    rw [he]
    exact MeasurableSet.iInter fun a =>
      (measurableSet_markedNonreturning a).compl.union (measurableSet_markedInfiniteActive a)
  have ha : ∀ᵐ z ∂markedCutSampleLaw d p rate, ∀ a : State d,
      Nonreturning (markedMatching z) a → Active (markedMatching z) (infiniteKept z.2) a := by
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    apply ae_of_all
    intro η
    filter_upwards [every_nonreturning_orbit_cut_ae (fun x => (η x).2) rate hpos] with c hc a hn
    obtain ⟨n, _, hcn⟩ := (hc a hn).1 0
    change c (physicalBond (stateAt (fun x => (η x).2) a n)) = true at hcn
    exact Or.inl ⟨n, fun hn => Bool.noConfusion (hcn.symm.trans
      ((physicalBond_mem_infiniteKept _ _).mp hn))⟩
  filter_upwards [ha] with z hz a boxes hex
  filter_upwards [eventually_boxActivity_iff (markedMatching z) z.2 a boxes hex] with j hj
  exact hj.trans ⟨fun h => h.elim id (hz a), Or.inl⟩

/-- A single jointly conull event on the marked field and cuts also
stabilizes every physical cut exit along every exhausting box schedule. -/
theorem markedTerminalReadout_universal_stabilization_ae (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂markedCutSampleLaw d p rate, ∀ (a : State d) (boxes : ℕ → Finset (Site d)),
      z.2 (physicalBond a) = true → (∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) →
      ∀ᶠ j in atTop, terminalReadout (markedMatching z) (keptBonds (boxes j) (cutSet z.2)) a =
        terminalReadout (markedMatching z) (infiniteKept z.2) a := by
  let F (z : MarkedCutSample d) (a : State d) :=
    terminalReadout (markedMatching z) (infiniteKept z.2) a
  have hM : MeasurableSet {z : MarkedCutSample d | ∀ a : State d,
      z.2 (physicalBond a) = true → F z a ≠ none} := by
    have he : {z : MarkedCutSample d | ∀ a : State d,
        z.2 (physicalBond a) = true → F z a ≠ none} =
        ⋂ a : State d, {z : MarkedCutSample d | z.2 (physicalBond a) = true}ᶜ ∪
          {z : MarkedCutSample d | F z a = none}ᶜ := by
      ext z
      simp [imp_iff_not_or]
    rw [he]
    refine MeasurableSet.iInter fun a => MeasurableSet.union ?_ ?_
    · have hm : Measurable (fun z : MarkedCutSample d => z.2 (physicalBond a)) :=
        (measurable_pi_apply (physicalBond a)).comp measurable_snd
      exact (hm (measurableSet_singleton true)).compl
    · let _ : MeasurableSpace (Option (ℕ × State d)) := ⊤
      have hF : Measurable (fun z => F z a) :=
        (measurable_infiniteTerminalReadout a).comp
          (measurable_markedMatching.prodMk measurable_snd)
      exact (hF (show MeasurableSet ({none} : Set (Option (ℕ × State d))) from trivial)).compl
  have ha : ∀ᵐ z ∂markedCutSampleLaw d p rate, ∀ a : State d,
      z.2 (physicalBond a) = true → F z a ≠ none := by
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    apply ae_of_all
    intro η
    filter_upwards [all_cut_terminals_have_traversal_ae (fun x => (η x).2) rate hpos] with c hc a hcut
    obtain ⟨n, hn⟩ := hc a hcut
    rw [show F (η,c) a = some (n, stateAt (markedMatching (η,c)) a n) from
      terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩]
    exact Option.some_ne_none _
  filter_upwards [ha] with z hz a boxes hcut hex
  have hne := hz a hcut
  cases h : F z a with
  | none => exact (hne h).elim
  | some b =>
    obtain ⟨htrav, hstate⟩ := terminalReadout_eq_some_iff.mp h
    filter_upwards [eventually_box_traversal (markedMatching z) z.2 htrav boxes hex] with j hj
    rw [show terminalReadout (markedMatching z) (infiniteKept z.2) a = some b from h]
    exact terminalReadout_eq_some_iff.mpr ⟨hj, hstate⟩

end LorentzMirror.Homogenization
