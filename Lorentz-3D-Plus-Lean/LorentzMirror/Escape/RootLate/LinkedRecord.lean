import LorentzMirror.Escape.RootLate.SeedLaw
import LorentzMirror.Escape.Retention.ExteriorKernel

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- The deterministic interior clock. Each decision reads its current
site and follows the prescribed original exterior connection, or stops.
Absorbed states read no further site. -/
def linkedState (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (η : MarkedEnvironment d) : ℕ → Option (↥region × Port d)
  | 0 => some start
  | n+1 => (linkedState links start η n).bind fun a =>
      links.move (a.1,(η a.1.val).2 a.2)

def linkedReplay (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) : ℕ → Option (↥region × Port d)
  | 0 => some start
  | n+1 => (linkedReplay links start answer n).bind fun a =>
      links.move (a.1,(answer n).2 a.2)

noncomputable def linkedSites (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) : Finset (Site d) :=
  (Finset.range N).biUnion fun n => ((linkedReplay links start answer n).map
    (fun a => a.1.val)).toFinset

def linkedConstraints (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) (z : Site d) : Set (MarkedSite d) :=
  {m | ∀ n < N, ∀ a, linkedReplay links start answer n = some a → a.1.val = z → m = answer n}

def linkedRecord (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) : Set (MarkedEnvironment d) :=
  {η | ∀ n < N, ∀ a, linkedState links start η n = some a → η a.1.val = answer n}

private theorem replay_eq_on_answers (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (η : MarkedEnvironment d) (N : ℕ)
    (h : ∀ n < N, ∀ a, linkedReplay links start answer n = some a → η a.1.val = answer n) :
    ∀ n ≤ N, linkedReplay links start answer n = linkedState links start η n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [linkedReplay,linkedState,← ih (by omega)]
    cases he : linkedReplay links start answer n with
    | none => rfl
    | some a =>
      have hv := h n (by omega) a he
      simp [hv]

theorem linkedRecord_eq_cylinder (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) :
    linkedRecord links start answer N = Set.pi
      (linkedSites links start answer N : Set (Site d)) (linkedConstraints links start answer N) := by
  ext η
  constructor
  · intro h
    have hr (n : ℕ) (hn : n ≤ N) : linkedReplay links start answer n = linkedState links start η n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [linkedReplay,linkedState,ih (by omega)]
        cases he : linkedState links start η n with
        | none => rfl
        | some a =>
          have hv := h n (by omega) a he
          simp [hv]
    intro z _ n hn a ha he
    rw [← he]
    exact h n hn a ((hr n hn.le).symm.trans ha)
  · intro h
    have hr (n : ℕ) (hn : n < N) (a : ↥region × Port d)
        (ha : linkedReplay links start answer n = some a) : η a.1.val = answer n := by
      apply h _ _ n hn a ha rfl
      exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,by simp [ha]⟩
    intro n hn a ha
    exact hr n hn a ((replay_eq_on_answers links start answer η N hr n hn.le).trans ha)

theorem measurable_linkedConstraints (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) (z : Site d) :
    MeasurableSet (linkedConstraints links start answer N z) := by
  have he : linkedConstraints links start answer N z =
      ⋂ n : ℕ, ⋂ _ : n < N, ⋂ a : ↥region × Port d,
        ⋂ _ : linkedReplay links start answer n = some a, ⋂ _ : a.1.val = z, {answer n} := by
    ext m
    simp [linkedConstraints]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_singleton _

/-- A fresh live decision after any specified linked record still has
mark probability p. The result is a joint-cylinder identity and does
not condition on a future continuation or survival event. -/
theorem linkedRecord_fresh_mark (links : ExteriorLinks ↥region d) (start : ↥region × Port d)
    (answer : ℕ → MarkedSite d) (N : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : ↥region × Port d) (hx : x.1.val ∉ linkedSites links start answer N) :
    markedEnvironmentLaw d p (linkedRecord links start answer N ∩ {η | (η x.1.val).1 = true}) =
      markedEnvironmentLaw d p (linkedRecord links start answer N) * ENNReal.ofReal p := by
  rw [linkedRecord_eq_cylinder]
  exact fresh_mark_for_record d hp _ _ hx _ (measurable_linkedConstraints links start answer N)

end LorentzMirror.Escape.RootLate
