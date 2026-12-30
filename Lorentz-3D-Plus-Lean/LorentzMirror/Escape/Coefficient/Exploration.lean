import LorentzMirror.Escape.Coefficient.Marks

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Escape.Coefficient

/-- Given a full site answer at time zero and after every step, reconstruct
the directed trace using the matching part of each arrival answer. -/
def replay (start : State d) (answer : ℕ → MarkedSite d) : ℕ → State d
  | 0 => start
  | j + 1 =>
    let s := replay start answer j
    (s.1 + s.2.displacement, (answer (j + 1)).2 s.2.opposite)

def recordSites (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ) :
    Finset (Site d) := (Finset.range (N + 1)).image fun j => (replay start answer j).1

def recordSiteConstraints (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ)
    (x : Site d) : Set (MarkedSite d) :=
  {v | ∀ j ≤ N, (replay start answer j).1 = x → v = answer j}

def recordEvent (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ) :
    Set (MarkedEnvironment d) :=
  {η | ∀ j ≤ N, η (stateAt (matchingField η) start j).1 = answer j}

/-- Recording complete latent site answers along an adaptive walk gives a
cylinder. In particular, contradictory answers at a repeat visit give the
empty cylinder. -/
theorem recordEvent_eq_pi (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ) :
    recordEvent start answer N =
      Set.pi (recordSites start answer N : Set (Site d)) (recordSiteConstraints start answer N) := by
  ext η
  constructor
  · intro he
    have hp (j : ℕ) (hj : j ≤ N) : replay start answer j = stateAt (matchingField η) start j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [replay, ih (by omega), stateAt_succ]
        have ht := he (j + 1) hj
        rw [stateAt_succ] at ht
        simp only [step, matchingField] at ht ⊢
        rw [ht]
    intro x _ j hj hx
    rw [← hx, hp j hj]
    exact he j hj
  · intro he
    have ha (j : ℕ) (hj : j ≤ N) : η (replay start answer j).1 = answer j :=
      he _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
        j hj rfl
    have hp (j : ℕ) (hj : j ≤ N) : replay start answer j = stateAt (matchingField η) start j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h := ha (j + 1) hj
        rw [replay] at h
        rw [replay, stateAt_succ, ← ih (by omega)]
        simp only [step, matchingField]
        rw [h]
    intro j hj
    rw [← hp j hj]
    exact ha j hj

theorem measurableSet_recordSiteConstraints (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ)
    (x : Site d) : MeasurableSet (recordSiteConstraints start answer N x) := by
  have he : recordSiteConstraints start answer N x =
      ⋂ j : ℕ, ⋂ _ : j ≤ N, ⋂ _ : (replay start answer j).1 = x, {answer j} := by
    ext m
    simp [recordSiteConstraints]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_singleton _

def nextQuery (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ) : Site d :=
  let s := replay start answer N
  s.1 + s.2.displacement

/-- The next query has mark probability (p) on every concrete history
whose next site is fresh. -/
theorem record_fresh_mark (start : State d) (answer : ℕ → MarkedSite d) (N : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hx : nextQuery start answer N ∉ recordSites start answer N) :
    markedEnvironmentLaw d p (recordEvent start answer N ∩
      {η | (η (nextQuery start answer N)).1 = true}) =
      markedEnvironmentLaw d p (recordEvent start answer N) * ENNReal.ofReal p := by
  rw [recordEvent_eq_pi]
  exact fresh_mark_for_record d hp _ _ hx _ (measurableSet_recordSiteConstraints start answer N)

end LorentzMirror.Escape.Coefficient
