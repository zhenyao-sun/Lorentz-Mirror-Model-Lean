import LorentzMirror.Escape.RootLate.TimedBlockedFlight
import LorentzMirror.Escape.Retention.PlaneFreshWords

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- The departures of an actual live straight run through the fixed
exterior, in their chronological order. -/
def actualStraightWord (L : ExteriorLinks ι d) (s : ι × Port d) : ℕ → List (Port d)
  | 0 => []
  | n+1 => actualStraightWord L s n ++
    ((straightArrival L s n).map (fun a => a.2.opposite)).toList

theorem liveActualStraightWord_length (L : ExteriorLinks ι d) (s : ι × Port d)
    (n : ℕ) (a : ι × Port d) (ha : straightArrival L s n = some a) :
    (actualStraightWord L s n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [straightArrival] at ha
    cases he : straightArrival L s n with
    | none => simp [he] at ha
    | some b => simp [actualStraightWord,he,ih b he]

variable [Fintype ι]

private theorem wordPayoff_append_live (L : ExteriorLinks ι d) (p : ℝ) (tail preword : List (Port d))
    (s a : ι × Port d) (reward : ι × Port d → ℝ)
    (h : L.wordArrival preword s = some a) :
    L.wordPayoff p reward (preword++tail) s =
      L.wordPayoff p (fun _ => 1) preword s * L.wordPayoff p reward tail a := by
  induction preword generalizing s with
  | nil =>
    change some s = some a at h
    cases h
    simp [ExteriorLinks.wordPayoff]
  | cons b pre ih =>
    simp only [ExteriorLinks.wordArrival] at h
    cases he : L.move (s.1,b) with
    | none => simp [he] at h
    | some y =>
      simp only [he,Option.bind_some] at h
      simp only [List.cons_append,ExteriorLinks.wordPayoff,he,Option.elim_some,ih _ h,mul_assoc]

private theorem wordArrival_append (L : ExteriorLinks ι d) (preword tail : List (Port d)) (s : ι × Port d) :
    L.wordArrival (preword++tail) s = (L.wordArrival preword s).bind (L.wordArrival tail) := by
  induction preword generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append,ExteriorLinks.wordArrival]
    cases L.move (s.1,b) with
    | none => rfl
    | some y => exact ih _

/-- Compatibility of the shared whole-word law with the root
incoming-port convention. The word is live at the exact clock and
has the same unnormalized probability as the straight-flight law. -/
theorem actualStraightWord_law (L : ExteriorLinks ι d) (s : ι × Port d) (p : ℝ)
    (n : ℕ) (a : ι × Port d) (ha : straightArrival L s n = some a) :
    L.wordArrival (actualStraightWord L s n) (s.1,s.2.opposite) =
      some (a.1,a.2.opposite) ∧
    L.wordPayoff p (fun _ => 1) (actualStraightWord L s n) (s.1,s.2.opposite) =
      straightFlightMass L s p n := by
  induction n generalizing a with
  | zero =>
    change some s = some a at ha
    cases ha
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ha' := ha
    rw [straightArrival] at ha'
    cases he : straightArrival L s n with
    | none => simp [he] at ha'
    | some b =>
      have hb : L.move (b.1,b.2.opposite) = some a := by simpa [he] using ha'
      obtain ⟨hbarr,hbw⟩ := ih b he
      have hword : actualStraightWord L s (n+1) =
          actualStraightWord L s n ++ [b.2.opposite] := by simp [actualStraightWord,he]
      rw [hword,wordArrival_append,wordPayoff_append_live L p _ _ _ _ _ hbarr,hbw]
      simp [ExteriorLinks.wordArrival,ExteriorLinks.wordPayoff,hbarr,hb,Port.opposite_opposite,
        straightFlightMass,he,ha]

/-- The actual first turn followed by any live continuation has the
factor prescribed by the first-turn filtration, with no survival
normalization. -/
theorem actualFirstTurn_wordPayoff (L : ExteriorLinks ι d) (s : ι × Port d) (p : ℝ)
    (k : ℕ) (a : ι × Port d) (b : Port d)
    (ha : straightArrival L s k = some a) (hb : b ≠ a.2.opposite)
    (tail : List (Port d)) (reward : ι × Port d → ℝ) :
    L.wordPayoff p reward (actualStraightWord L s k ++ b :: tail) (s.1,s.2.opposite) =
      turnWordMass L s p k b *
        (L.move (a.1,b)).elim 0 (fun y => L.wordPayoff p reward tail (y.1,y.2.opposite)) := by
  obtain ⟨harr,hw⟩ := actualStraightWord_law L s p k a ha
  rw [wordPayoff_append_live L p _ _ _ _ _ harr,hw]
  simp [ExteriorLinks.wordPayoff,turnWordMass,ha,hb,Port.opposite_opposite,mul_assoc]

end LorentzMirror.Escape.RootLate
