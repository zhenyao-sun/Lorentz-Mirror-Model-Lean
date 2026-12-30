import LorentzMirror.Escape.Coefficient.MatchingWeights
import LorentzMirror.Escape.Coefficient.Trace

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def turnWeight (d : ℕ) (p : ℝ) : ℝ := p / (2 * (d : ℝ) - 1)

def straightWeight (d : ℕ) (p : ℝ) : ℝ := 1 - p + turnWeight d p

def crossingWeight (d : ℕ) (p : ℝ) : ℝ :=
  1 - p + p / ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3))

/-- The three possible local connection events of a regular trace. Each port
in a constructor is the outward-facing physical port. -/
inductive RegularConnections (d : ℕ) where
  | turn (a b : Port d) (hne : b ≠ a) (hstraight : a.opposite ≠ b)
  | straight (a : Port d)
  | crossing (a b : Port d) (hdistinct : a.1 ≠ b.1)

def RegularConnections.event : RegularConnections d → Set (Matching d)
  | .turn a b .. => {m | m a = b}
  | .straight a => {m | m a = a.opposite}
  | .crossing a b _ => {m | m a = a.opposite ∧ m b = b.opposite}

def RegularConnections.weight (p : ℝ) : RegularConnections d → ℝ
  | .turn .. => turnWeight d p
  | .straight _ => straightWeight d p
  | .crossing .. => crossingWeight d p

theorem RegularConnections.event_weight (c : RegularConnections d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 2 ≤ d) :
    (siteLaw d p c.event).toReal = c.weight p := by
  cases c with
  | turn a b hn hs =>
    rw [RegularConnections.event, siteLaw_real_pair hp hn, RegularConnections.weight, turnWeight]
    simp [hs]
  | straight a =>
    rw [RegularConnections.event, siteLaw_real_pair hp (a.opposite_ne),
      RegularConnections.weight, straightWeight, turnWeight]
    simp
  | crossing a b h =>
    exact siteLaw_real_cross hp hd a b h

/-- Product of the local weights of a geometrically verified regular trace,
under the actual frozen site law. -/
theorem regularTrace_weight {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 2 ≤ d)
    (s : ℕ → State d) (N : ℕ)
    (hpos : ∀ j < N, (s (j + 1)).1 = (s j).1 + (s j).2.displacement)
    (c : Site d → RegularConnections d)
    (hc : ∀ x ∈ arrivalSites s N, localConnections s N x = (c x).event) :
    (environmentLaw d p (traceEvent s N)).toReal =
      ∏ x ∈ arrivalSites s N, (c x).weight p := by
  rw [traceEvent_measure p s N hpos, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro x hx
  rw [hc x hx, (c x).event_weight hp hd]

/-- Correct a product that initially counts each crossing as two separate
straight passages. -/
theorem crossing_correction (a h g : ℝ) (hh : h ≠ 0) (turns straights crossings : ℕ) :
    a ^ turns * h ^ straights * g ^ crossings =
      a ^ turns * h ^ (straights + 2 * crossings) * (g / h ^ 2) ^ crossings := by
  rw [pow_add, pow_mul, div_pow]
  have hn : (h ^ 2) ^ crossings ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hh)
  field_simp

end

end LorentzMirror.Escape.Coefficient
