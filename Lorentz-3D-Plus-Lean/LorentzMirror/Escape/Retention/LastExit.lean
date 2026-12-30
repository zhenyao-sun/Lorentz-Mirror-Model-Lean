import LorentzMirror.Escape.Retention.Splice
import Mathlib.Data.Finset.Max

namespace LorentzMirror.Retention

/-- A finite successor system whose interior successors strictly increase a
clock cannot contain a circuit. -/
theorem reachesSink_of_increasing_clock {V : Type*} [Fintype V]
    (next : V → Option V) (clock : V → ℕ)
    (hclock : ∀ x y, next x = some y → clock x < clock y) (x : V) : ReachesSink next x := by
  classical
  let cap := Finset.univ.sup clock
  have hcap (y : V) : clock y ≤ cap := Finset.le_sup (Finset.mem_univ y)
  suffices h : ∀ k y, cap - clock y = k → ReachesSink next y from h _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy
    cases hnext : next y with
    | none => exact reachesSink_of_exit hnext
    | some z =>
      have hlt := hclock y z hnext
      have hc := hcap z
      exact (reachesSink_iff_next hnext).mpr (ih _ (by omega) z rfl)

/-- In any chronological traversal of paths, visiting an interior head has a
later departure. Picking the last departure at each vertex therefore gives
a forest to the sinks. -/
theorem lastExit_reachesSink {V : Type*} [Fintype V] {A : V → Type*}
    (target : ∀ x, A x → Option V) (clock : ∀ x, A x → ℕ) (last : ∀ x, A x)
    (hlast : ∀ x a, clock x a ≤ clock x (last x))
    (hcontinue : ∀ x a y, target x a = some y → ∃ b, clock x a < clock y b) :
    ∀ x, ReachesSink (fun y => target y (last y)) x := by
  apply reachesSink_of_increasing_clock _ (fun x => clock x (last x))
  intro x y hxy
  obtain ⟨b, hb⟩ := hcontinue x (last x) y hxy
  exact hb.trans_le (hlast y b)

/-- The last-exit forest rules out a nonempty set of remaining vertices closed
under their selected last arrows. This is the unused-arrow contradiction in
the reconstruction from departure lists. -/
theorem no_leftover_of_lastExit {V : Type*} {next : V → Option V}
    (hforest : ∀ x, ReachesSink next x) {remaining : Set V}
    (hclosed : ∀ x ∈ remaining, ∃ y ∈ remaining, next x = some y) : remaining = ∅ := by
  have hnone (x y : V) (h : EndsAt next x y) : x ∉ remaining := by
    induction h with
    | terminal hn =>
      intro hx
      obtain ⟨z, _, hz⟩ := hclosed _ hx
      rw [hn] at hz
      contradiction
    | step hn _ ih =>
      intro hx
      obtain ⟨z, hz, he⟩ := hclosed _ hx
      rw [hn] at he
      exact ih ((Option.some.inj he).symm ▸ hz)
  refine Set.eq_empty_iff_forall_notMem.mpr fun x => ?_
  obtain ⟨y, hy⟩ := EndsAt.exists_of_reachesSink (hforest x)
  exact hnone x y hy

end LorentzMirror.Retention
