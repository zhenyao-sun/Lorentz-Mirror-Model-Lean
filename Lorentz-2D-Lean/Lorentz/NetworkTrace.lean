module

public import Lorentz.NetworkStopped
public import Lorentz.NetworkFresh

@[expose] public section

namespace Lorentz.Network

open Lorentz.Adaptive

/-- The exploration follows named directed wires. Its current head is
either an active vertex or a stop, and its three forward incidences are
indexed by the pairing choice at the active head. -/
structure TraceNetwork (V D : Type*) where
  head : D → Option V
  forward : D → Fin 3 → D

namespace TraceNetwork

structure State (V D : Type*) where
  dart : D
  seen : Finset V

variable {V D : Type*} [DecidableEq V] (G : TraceNetwork V D)

def freshHead (s : State V D) : Option V :=
  (G.head s.dart).filter fun v => decide (v ∉ s.seen)

def advance (s : State V D) (choice : Fin 3) : State V D :=
  match G.freshHead s with
  | none => s
  | some v => ⟨G.forward s.dart choice, insert v s.seen⟩

def step (s : State V D) (ω : V → Fin 3) : State V D :=
  G.advance s (chosenColor (fun _ => G.freshHead s) ω)

def run (G : TraceNetwork V D) (start : State V D) (ω : V → Fin 3) : ℕ → State V D
  | 0 => start
  | k + 1 => G.step (run G start ω k) ω

theorem advance_seen_mono (s : State V D) (c : Fin 3) :
    s.seen ⊆ (G.advance s c).seen := by
  cases h : G.freshHead s with
  | none => simp [advance, h]
  | some v => simp [advance, h, Finset.subset_insert]

theorem freshHead_not_mem {s : State V D} {v : V} (h : G.freshHead s = some v) :
    v ∉ s.seen := by
  unfold freshHead at h
  cases hh : G.head s.dart with
  | none => simp [hh] at h
  | some x =>
    simp only [hh, Option.filter_some] at h
    split at h
    · rename_i hp
      obtain rfl : x = v := Option.some.inj h
      simpa using hp
    · contradiction

theorem run_agree (start : State V D) (k : ℕ) {ω ω' : V → Fin 3}
    (h : AgreeOn (G.run start ω k).seen ω ω') :
    G.run start ω k = G.run start ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := G.run start ω k
    have hp : s.seen ⊆ (G.run start ω (k + 1)).seen := G.advance_seen_mono _ _
    have hs := ih (h.mono hp)
    simp only [run, ← hs]
    change G.step s ω = G.step s ω'
    cases he : G.freshHead s with
    | none => simp [step, advance, he]
    | some v =>
      have hv : v ∈ (G.run start ω (k + 1)).seen := by
        change v ∈ (G.step s ω).seen
        simp [step, advance, he]
      simp [step, advance, chosenColor, he, h v hv]

def observation (start : State V D) (k : ℕ) : StoppedSet (fun _ : V => Fin 3) where
  sites ω := (G.run start ω k).seen
  stable h := congrArg State.seen (G.run_agree start k h).symm

theorem run_determined (start : State V D) (k : ℕ) :
    (G.observation start k).Determines (fun ω => G.run start ω k) := by
  intro ω ω' h
  exact G.run_agree start k h

theorem nextChoice_mean [Fintype V] (start : State V D) (k : ℕ)
    (mass : (V → Fin 3) → ℝ) (hmass : (G.observation start k).Determines mass)
    (f : State V D → ℝ) :
    weightedMean mass (fun ω => f (G.run start ω (k + 1))) =
      weightedMean mass (fun ω => (∑ c, f (G.advance (G.run start ω k) c)) / 3) := by
  let site := fun ω => G.freshHead (G.run start ω k)
  have hsite : (G.observation start k).Determines site := by
    intro ω ω' h
    exact congrArg G.freshHead (G.run_determined start k h)
  have hfresh (ω : V → Fin 3) (v : V) (hv : site ω = some v) :
      v ∉ (G.observation start k).sites ω := G.freshHead_not_mem hv
  let score := fun ω c => f (G.advance (G.run start ω k) c)
  have hs : (G.observation start k).Determines score := by
    intro ω ω' h
    exact congrArg (fun s c => f (G.advance s c)) (G.run_determined start k h)
  have hstop (ω : V → Fin 3) (h : site ω = none) (c : Fin 3) : score ω c = score ω 0 := by
    change G.freshHead (G.run start ω k) = none at h
    simp [score, advance, h]
  simpa only [score, site, run, step, chosenColor] using
    weighted_fresh_average (G.observation start k) site hsite hfresh mass hmass score hs hstop

/-- Conditional freshness is discharged by the stopped observation of
the actual traversal. The remaining hypothesis is the local harmonic
mean of the three directed steps. -/
theorem harmonic_trace_mean [Fintype V] (start : State V D) (n : ℕ)
    (mass : (V → Fin 3) → ℝ)
    (hmass : ∀ k < n, (G.observation start k).Determines mass)
    (label : D → ℝ)
    (hlocal : ∀ s v, G.freshHead s = some v →
      (∑ c, label (G.forward s.dart c)) / 3 = label s.dart) :
    weightedMean mass (fun ω => label (G.run start ω n).dart) =
      weightedMean mass (fun _ => label start.dart) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [G.nextChoice_mean start n mass (hmass n (Nat.lt_succ_self n)) (fun s => label s.dart)]
    have he (ω : V → Fin 3) :
        (∑ c, label (G.advance (G.run start ω n) c).dart) / 3 = label (G.run start ω n).dart := by
      cases h : G.freshHead (G.run start ω n) with
      | none => simp [advance, h, nsmul_eq_mul]
      | some v => simpa [advance, h] using hlocal _ v h
    simp_rw [he]
    exact ih (fun k hk => hmass k (Nat.lt_succ_of_lt hk))

end TraceNetwork
end Lorentz.Network
