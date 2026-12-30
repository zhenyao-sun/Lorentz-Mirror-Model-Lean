import LorentzMirror.Moments.CutGraph
import LorentzMirror.Homogenization.InfiniteCuts

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- Both presentations of a cut unordered bond have their own terminal
label. Translating the physical bond does not identify these labels. -/
abbrev CutTerminal (cut : PhysicalBond d → Bool) :=
  {a : State d // cut (physicalBond a) = true}

abbrev CutDart (cut : PhysicalBond d → Bool) := State d ⊕ CutTerminal cut

namespace InfiniteNetwork

variable (cut : PhysicalBond d → Bool)

/-- Cross an uncut bond to its reversed outward port, or cross one cut
half-bond to its terminal. -/
def cross : CutDart cut → CutDart cut
  | .inl a => if h : cut (physicalBond a) = true then .inr ⟨a, h⟩ else .inl (reverseState a)
  | .inr t => .inl t.val

theorem cross_involutive : Function.Involutive (cross cut) := by
  intro a
  rcases a with a | t
  · by_cases h : cut (physicalBond a) = true
    · simp [cross, h]
    · simp [cross, h]
  · simp [cross, t.property]

theorem cross_ne (a : CutDart cut) : cross cut a ≠ a := by
  rcases a with a | t
  · by_cases h : cut (physicalBond a) = true
    · simp [cross, h]
    · intro he
      have hsame : (Sum.inl (reverseState a) : CutDart cut) = .inl a := by
        simpa [cross, h] using he
      exact reverseState_ne a (Sum.inl.inj hsame)
  · simp [cross]

/-- Expose the actual pairing except at core ports whose continuation is
hidden. Each of the two cut terminals is a stop. -/
noncomputable def exposed (ω : Environment d) (core : Set (Site d)) : CutDart cut → CutDart cut := by
  classical
  exact fun a => match a with
  | .inl (x, p) => if x ∈ core then a else .inl (x, ω x p)
  | .inr _ => a

theorem exposed_involutive (ω : Environment d) (core : Set (Site d)) :
    Function.Involutive (exposed cut ω core) := by
  classical
  intro a
  rcases a with ⟨x, p⟩ | t
  · by_cases hx : x ∈ core <;> simp [exposed, hx]
  · rfl

/-- Infinite-lattice elementary dart graph. Compression will use finite
stop witnesses in this graph, despite the infinite ambient vertex set. -/
noncomputable def alternating (ω : Environment d) (core : Set (Site d)) :
    Alternating (CutDart cut) where
  cross := cross cut
  turn := exposed cut ω core
  cross_involutive := cross_involutive cut
  turn_involutive := exposed_involutive cut ω core

/-- Exposing all pairings continues with exactly the frozen physical step
at every bond that has not been cut. -/
theorem full_step_eq_physical (ω : Environment d) (a : State d)
    (h : cut (physicalBond a) = false) :
    (alternating cut ω ∅).step (.inl a) = .inl (step ω a) := by
  classical
  simp [alternating, Alternating.step, cross, h, exposed, step, reverseState]

theorem full_step_to_terminal (ω : Environment d) (a : State d)
    (h : cut (physicalBond a) = true) :
    (alternating cut ω ∅).step (.inl a) = .inr ⟨a, h⟩ := by
  classical
  simp [alternating, Alternating.step, cross, h, exposed]

/-- Up to the first cut, the full dart trajectory equals the original
frozen trajectory, step for step. -/
theorem iterate_eq_physical_of_uncut_prefix (ω : Environment d) (a : State d) (n : ℕ)
    (h : ∀ j < n, cut (physicalBond (stateAt ω a j)) = false) :
    (alternating cut ω ∅).step^[n] (Sum.inl a) = Sum.inl (stateAt ω a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      ih (fun j hj => h j (lt_trans hj (Nat.lt_succ_self n))),
      full_step_eq_physical cut ω _ (h n (Nat.lt_succ_self n)), stateAt_succ]

/-- A ray that sees a cut has a terminal witness in finite physical time. -/
theorem terminal_witness_of_cut (ω : Environment d) (a : State d)
    (hc : ∃ n, cut (physicalBond (stateAt ω a n)) = true) :
    ∃ n : ℕ, ∃ t : CutTerminal cut, (alternating cut ω ∅).step^[n + 1] (.inl a) = .inr t := by
  classical
  let n := Nat.find hc
  have hn : cut (physicalBond (stateAt ω a n)) = true := Nat.find_spec hc
  have hprefix (j : ℕ) (hj : j < n) : cut (physicalBond (stateAt ω a j)) = false := by
    cases he : cut (physicalBond (stateAt ω a j))
    · rfl
    · exact (Nat.find_min hc hj he).elim
  refine ⟨n, ⟨stateAt ω a n, hn⟩, ?_⟩
  rw [Function.iterate_succ_apply', iterate_eq_physical_of_uncut_prefix cut ω a n hprefix,
    full_step_to_terminal cut ω _ hn]


/-- At a fixed positive rate every nonreturning forward half-ray of a fixed
frozen environment reaches a terminal in the infinite cut graph, almost surely
simultaneously over all starting states. -/
theorem all_escaping_rays_reach_terminal_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂Moments.latticeCutLaw d rate, ∀ a : State d, Nonreturning ω a →
      ∃ n : ℕ, ∃ t : CutTerminal c, (alternating c ω ∅).step^[n + 1] (.inl a) = .inr t := by
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hpos] with c hc a ha
  obtain ⟨n, _, hn⟩ := (hc a ha).1 0
  exact terminal_witness_of_cut c ω a ⟨n, hn⟩

end InfiniteNetwork
end LorentzMirror.Homogenization
