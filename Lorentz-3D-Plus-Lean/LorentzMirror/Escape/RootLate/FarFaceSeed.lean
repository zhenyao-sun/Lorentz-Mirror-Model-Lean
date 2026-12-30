import LorentzMirror.Escape.RootLate.EligibleSeed
import LorentzMirror.Escape.RootLate.BlankPassage

namespace LorentzMirror.Escape.RootLate

/-- The deterministic sign points toward the farther face. A tie chooses
the positive direction. -/
def fartherSign (low high a : ℤ) : Bool := decide (2*a ≤ low+high)

theorem fartherSign_room {low high a : ℤ} (ha : low ≤ a ∧ a ≤ high)
    {L n : ℕ} (hwidth : 6*((2*L+1:ℕ):ℤ) ≤ high-low) (hn : n ≤ 2*L+1) :
    let z := a + signedOffset (fartherSign low high a) n
    low ≤ z ∧ z ≤ high ∧
      (if fartherSign low high a then high-z else z-low) * 3 ≥ high-low := by
  have hn' : (n:ℤ) ≤ ((2*L+1:ℕ):ℤ) := by exact_mod_cast hn
  dsimp only
  unfold fartherSign
  by_cases hh : 2*a ≤ low+high
  · simp only [decide_eq_true hh,signedOffset,if_true]
    omega
  · simp [decide_eq_false hh,signedOffset]
    omega

def fartherAxisSigns {d : ℕ} (axis : Fin d ≃ Fin d) (low high : ℤ)
    (x : Site d) (j : Fin d) : Bool := fartherSign low high (x (axis j))

/-- Every positive-offset trial query lies in the source cell with the
frozen farther-face sign choice. Thus a successful length-vector
cylinder is an interior trial even before applying an exterior law. -/
theorem trialQueries_inBox {d : ℕ} (axis : Fin d ≃ Fin d) (low high : ℤ)
    (x : Site d) (hx : inCoordinateBox low high x) (L : ℕ)
    (hwidth : 6*((2*L+1:ℕ):ℤ) ≤ high-low)
    (len : Fin d → ℕ) (hpos : ∀ j, 0 < len j) (hlen : ∀ j, len j ≤ 2*L)
    (j : Fin d) (n : ℕ) (hn : n ≤ len j) :
    inCoordinateBox low high
      (alongTrial axis x (fartherAxisSigns axis low high x) len hpos j n) := by
  intro i
  obtain ⟨i,rfl⟩ := axis.surjective i
  let t := seedOfLengths axis x (fartherAxisSigns axis low high x) len hpos
  change low ≤ t.onSegment j (signedOffset (fartherAxisSigns axis low high x j) n) (t.axis i) ∧
    t.onSegment j (signedOffset (fartherAxisSigns axis low high x j) n) (t.axis i) ≤ high
  rw [SeedTrial.onSegment_axis]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl]
    have hr := fartherSign_room (hx (axis j)) hwidth (show n ≤ 2*L+1 by have := hlen j; omega)
    exact ⟨hr.1,hr.2.1⟩
  · rw [ite_eq_right hij]
    by_cases hi : i < j
    · rw [ite_eq_left hi]
      have hr := fartherSign_room (hx (axis i)) hwidth (show len i ≤ 2*L+1 by have := hlen i; omega)
      exact ⟨hr.1,hr.2.1⟩
    · rw [ite_eq_right hi]
      change low ≤ x (axis i)+0 ∧ x (axis i)+0 ≤ high
      simpa only [add_zero] using hx (axis i)

/-- The continuation arrival after the final turn has room on its
continuation line before another exterior link is possible. -/
theorem trialContinuation_room {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d) (low high : ℤ)
    (x : Site d) (hx : inCoordinateBox low high x) (L : ℕ)
    (hwidth : 6*((2*L+1:ℕ):ℤ) ≤ high-low)
    (len : Fin d → ℕ) (hpos : ∀ j, 0 < len j) (hlen : ∀ j, len j ≤ 2*L) :
    let first : Fin d := ⟨0,hd⟩
    let forward := fartherAxisSigns axis low high x
    let arrival := (seedOfLengths axis x forward len hpos).corner d +
      (trialPort axis forward first).displacement
    inCoordinateBox low high arrival ∧
      (if forward first then high-arrival (axis first)
       else arrival (axis first)-low)*3 ≥ high-low := by
  dsimp only
  let first : Fin d := ⟨0,hd⟩
  let forward := fartherAxisSigns axis low high x
  let t := seedOfLengths axis x forward len hpos
  let arrival := t.corner d + (trialPort axis forward first).displacement
  have ha (i : Fin d) : arrival (axis i) =
      x (axis i) + signedOffset (forward i) (len i + if i = first then 1 else 0) := by
    change t.corner d (t.axis i) + (trialPort axis forward first).displacement (t.axis i) = _
    rw [SeedTrial.corner_axis,ite_eq_left i.isLt]
    change x (axis i) + signedOffset (forward i) (len i) +
      (trialPort axis forward first).displacement (axis i) = _
    by_cases hi : i = first
    · subst i
      simp only [ite_eq_left rfl,trialPort,Port.displacement]
      by_cases hb : forward first = true
      · simp [signedOffset,hb] <;> ring
      · have hb' := Bool.eq_false_of_not_eq_true hb
        simp [signedOffset,hb'] <;> ring
    · have hi' : axis i ≠ axis first := fun he => hi (axis.injective he)
      simp [hi,hi',trialPort,Port.displacement]
  have hr (i : Fin d) := fartherSign_room (hx (axis i)) hwidth
    (show len i + (if i = first then 1 else 0) ≤ 2*L+1 by
      split <;> have := hlen i <;> omega)
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := axis.surjective i
    change low ≤ arrival (axis i) ∧ arrival (axis i) ≤ high
    rw [ha]
    exact ⟨(hr i).1,(hr i).2.1⟩
  · change (if forward first then high-arrival (axis first)
      else arrival (axis first)-low)*3 ≥ high-low
    rw [ha]
    exact (hr first).2.2

end LorentzMirror.Escape.RootLate
