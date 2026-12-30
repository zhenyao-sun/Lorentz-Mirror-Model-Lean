import LorentzMirror.Escape.Retention.ProbeAdaptiveMarkAbort

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal

variable {d : ℕ} {S : Type*}

/-- A deterministic probe policy reads one site per query. A stopped
policy can keep its state fixed and read an arbitrary padding site. -/
structure ProbeOracle (d : ℕ) (S : Type*) where
  read : S → Site d
  update : S → MarkedSite d → S

def ProbeOracle.step (o : ProbeOracle d S) (η : MarkedEnvironment d) (state : S) : S :=
  o.update state (η (o.read state))

def ProbeOracle.readState (o : ProbeOracle d S) (init : S) (answers : List (MarkedSite d)) : S :=
  answers.foldr (fun a s => o.update s a) init

def ProbeOracle.selector (o : ProbeOracle d S) (init : S) (answers : List (MarkedSite d)) : Site d :=
  o.read (o.readState init answers)

theorem ProbeOracle.readState_record (o : ProbeOracle d S) (init : S) (η : MarkedEnvironment d) (n : ℕ) :
    o.readState init (adaptiveMarkRecord (o.selector init) η n) = (o.step η)^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change o.update (o.readState init (adaptiveMarkRecord (o.selector init) η n))
        (η (o.selector init (adaptiveMarkRecord (o.selector init) η n))) = _
      rw [ProbeOracle.selector,ih]
      rfl

/-- A policy that records only fresh actual discoveries has recorded
marks included in the full adaptive mark set, even after padding. -/
theorem ProbeOracle.marks_subset_disclosed (o : ProbeOracle d S) (init : S)
    (marks : S → Finset (Site d)) (hinit : marks init = ∅)
    (hstep : ∀ s a, marks (o.update s a) ⊆
      (if a.1 then insert (o.read s) (marks s) else marks s))
    (η : MarkedEnvironment d) (n : ℕ) :
    marks ((o.step η)^[n] init) ⊆ adaptiveDisclosedMarks (o.selector init) η n := by
  induction n with
  | zero => simpa [hinit]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      let s := (o.step η)^[n] init
      let past := adaptiveMarkRecord (o.selector init) η n
      have hr : o.selector init past = o.read s := congrArg o.read (o.readState_record init η n)
      intro z hz
      have hm : z ∈ (if (η (o.read s)).1 then insert (o.read s) (marks s) else marks s) :=
        hstep s (η (o.read s)) hz
      have hprev (hz' : z ∈ marks s) :
          z ∈ adaptiveDisclosedMarks (o.selector init) η (n+1) := by
        have hi := Finset.mem_filter.mp (ih hz')
        change z ∈ (insert (o.selector init past) (adaptiveMarkSites (o.selector init) past)).filter
          (fun x => (η x).1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hi.1,hi.2⟩
      cases hmark : (η (o.read s)).1 with
      | false => exact hprev (by simpa [hmark] using hm)
      | true =>
          have ht : z ∈ insert (o.read s) (marks s) := by simpa [hmark] using hm
          rcases Finset.mem_insert.mp ht with he | he
          · subst z
            change o.read s ∈ (insert (o.selector init past) (adaptiveMarkSites (o.selector init) past)).filter
              (fun x => (η x).1)
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inl hr.symm),hmark⟩
          · exact hprev he

/-- The standalone abort bound for any deterministic probe policy
whose stored marks come from its actual oracle answers. -/
theorem ProbeOracle.markAbort_le (o : ProbeOracle d S) (init : S)
    (marks : S → Finset (Site d)) (hinit : marks init = ∅)
    (hstep : ∀ s a, marks (o.update s a) ⊆
      (if a.1 then insert (o.read s) (marks s) else marks s))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (M K : ℕ) (hK : 6*p*M ≤ K) :
    markedEnvironmentLaw d p {η | K ≤ (marks ((o.step η)^[M] init)).card} ≤
      ENNReal.ofReal (Real.exp (-p*M)) := by
  refine (measure_mono (t := {η | K ≤ (adaptiveDisclosedMarks (o.selector init) η M).card}) ?_).trans
    (adaptiveDisclosedMarks_abort_le (o.selector init) M K hp hK)
  intro η hη
  exact hη.trans (Finset.card_le_card (o.marks_subset_disclosed init marks hinit hstep η M))

end LorentzMirror.Retention
