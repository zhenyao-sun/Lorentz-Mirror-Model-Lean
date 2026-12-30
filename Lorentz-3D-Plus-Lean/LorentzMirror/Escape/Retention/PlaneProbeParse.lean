import LorentzMirror.Escape.Retention.PlaneProbeFlightWeights
import LorentzMirror.Escape.Retention.PlaneProbeSelection

namespace LorentzMirror.Retention

open scoped Classical
open ExteriorLinks

variable {d : ℕ}

/-- Decode a finite decision word by changes of velocity. The head
counter describes the initial incoming flight; each later block
starts at its observed different departure. -/
def parseProbeFlights (a : Port d) : List (Port d) → ℕ × List (ProbeFlight d)
  | [] => (0,[])
  | b :: w =>
    let result := parseProbeFlights b w
    if a = b then (result.1+1,result.2)
    else (0,(b,result.1)::result.2)

theorem parseProbeFlights_reconstruct (a : Port d) (w : List (Port d)) :
    let result := parseProbeFlights a w
    List.replicate result.1 a ++ result.2.flatMap ProbeFlight.word = w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    simp only [parseProbeFlights]
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl,List.replicate_succ,List.cons_append,ih]
    · rw [ite_eq_right h]
      simp only [List.replicate_zero,List.nil_append,List.flatMap_cons,ProbeFlight.word,List.cons_append]
      rw [ih]

private theorem freeWordWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (w : List (Port d)) (a : Port d) :
    0 ≤ freeWordWeight p w a := by
  induction w generalizing a with
  | nil => norm_num [freeWordWeight]
  | cons b w ih => exact mul_nonneg (freshScatter_nonneg hp _ _) (ih b)

/-- A nonzero fresh decision word has transverse axes at every
decoded turn. Same-axis reversals carry zero original fresh mass. -/
theorem parseProbeFlights_transverse {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a : Port d)
    (w : List (Port d)) (h : 0 < freeWordWeight p w a) :
    ProbeFlight.transverseFrom a (parseProbeFlights a w).2 := by
  induction w generalizing a with
  | nil => trivial
  | cons b w ih =>
    have htail : 0 < freeWordWeight p w b := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (freshScatter_nonneg hp _ _) hh)) h
    by_cases he : a = b
    · subst b
      simpa [parseProbeFlights] using ih a htail
    · have ht : b.1 ≠ a.1 := by
        intro hax
        have hz : freshScatter p a.opposite b = 0 := by
          simp [freshScatter_forward_eq_flight,Ne.symm he,hax]
        simp [freeWordWeight,hz] at h
      simp [parseProbeFlights,he,ProbeFlight.transverseFrom,ht,ih b htail]

/-- Read the first `N` complete transverse flights at horizon
`w.length`. Requiring one more decoded change certifies completion
of the last selected candidate by the deterministic clock. -/
noncomputable def decodeCompleteTurnPrefix (a : Port d) (w : List (Port d)) (N : ℕ) :
    Option (ProbeTurnPrefix d N) :=
  let result := parseProbeFlights a w
  if h : N < result.2.length then
    some { firstStraight := result.1
           departure := fun i => (result.2.get ⟨i.val,i.isLt.trans h⟩).1
           extraStraight := fun i => (result.2.get ⟨i.val,i.isLt.trans h⟩).2 }
  else none

private theorem flight_words_length (fs : List (ProbeFlight d)) :
    (fs.flatMap ProbeFlight.word).length = (fs.map fun f => f.2+1).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp [ProbeFlight.word,ih]; omega

private theorem partial_flight_words_length (fs : List (ProbeFlight d)) (N : ℕ) (hN : N ≤ fs.length) :
    ((fs.take N).flatMap ProbeFlight.word).length =
      ∑ i : Fin N, ((fs.get ⟨i.val,i.isLt.trans_le hN⟩).2+1) := by
  rw [flight_words_length,← List.ofFn_get (l := fs.take N)]
  simp only [List.map_ofFn,List.sum_ofFn]
  have he : (fs.take N).length = N := by simp [List.length_take,min_eq_left hN]
  rw [← Equiv.sum_comp (finCongr he).symm]
  simp

/-- The completed-flight report is an actual clock-bounded statistic
of the observed word. -/
theorem decodeCompleteTurnPrefix_clock {a : Port d} {w : List (Port d)} {N : ℕ}
    {history : ProbeTurnPrefix d N} (h : decodeCompleteTurnPrefix a w N = some history) :
    history.timeThroughFollowingTurn ≤ w.length := by
  let result := parseProbeFlights a w
  have hre : List.replicate result.1 a ++ result.2.flatMap ProbeFlight.word = w :=
    parseProbeFlights_reconstruct a w
  unfold decodeCompleteTurnPrefix at h
  change (if ht : N < result.2.length then some _ else none) = some history at h
  split at h
  · rename_i hN
    have hh := Option.some.inj h
    subst history
    have hlen := congrArg List.length hre
    have hdrop : 0 < (result.2.drop N).length := by rw [List.length_drop]; omega
    have hrest : 0 < ((result.2.drop N).flatMap ProbeFlight.word).length := by
      cases he : result.2.drop N with
      | nil => simp [he] at hdrop
      | cons f fs => simp [ProbeFlight.word]
    have hdiff := congrArg (fun l : List (ProbeFlight d) => (l.flatMap ProbeFlight.word).length)
      (List.take_append_drop N result.2)
    rw [List.flatMap_append,List.length_append] at hdiff
    rw [partial_flight_words_length result.2 N hN.le] at hdiff
    simp only [List.length_append,List.length_replicate] at hlen
    change result.1 + (∑ i : Fin N, ((result.2.get ⟨i.val,i.isLt.trans hN⟩).2+1)) + 1 ≤ w.length
    omega
  · contradiction

/-- The deterministic-time word decomposes at the following turn.
The serialized prefix has exactly the certified completion time.
All subsequent directions are an unrestricted suffix of the
original observed word. -/
theorem decodeCompleteTurnPrefix_decompose {a : Port d} {w : List (Port d)} {N : ℕ}
    {history : ProbeTurnPrefix d N} (h : decodeCompleteTurnPrefix a w N = some history) :
    ∃ next suffix,
      w = List.replicate history.firstStraight a ++
        ((List.ofFn fun i : Fin N => (history.departure i, history.extraStraight i)).flatMap ProbeFlight.word) ++
        next :: suffix ∧
      suffix.length = w.length-history.timeThroughFollowingTurn := by
  let result := parseProbeFlights a w
  have hre : List.replicate result.1 a ++ result.2.flatMap ProbeFlight.word = w :=
    parseProbeFlights_reconstruct a w
  unfold decodeCompleteTurnPrefix at h
  change (if ht : N < result.2.length then some _ else none) = some history at h
  split at h
  · rename_i hN
    have hh := Option.some.inj h
    subst history
    obtain ⟨f,fs,hs⟩ : ∃ f fs, result.2.drop N = f::fs := by
      cases he : result.2.drop N with
      | nil =>
        have hz := congrArg List.length he
        rw [List.length_drop,List.length_nil] at hz
        omega
      | cons f fs => exact ⟨f,fs,rfl⟩
    let suffix := List.replicate f.2 f.1 ++ fs.flatMap ProbeFlight.word
    have htake : (List.ofFn fun i : Fin N =>
        ((result.2.get ⟨i.val,i.isLt.trans hN⟩).1,(result.2.get ⟨i.val,i.isLt.trans hN⟩).2)) =
        result.2.take N := by
      apply List.ext_getElem
      · simp [List.length_take,min_eq_left hN.le]
      · intro l hl hr
        simp
    have he : List.replicate result.1 a ++ (result.2.take N).flatMap ProbeFlight.word ++
          f.1 :: suffix = w := by
      calc
        _ = List.replicate result.1 a ++
            ((result.2.take N ++ result.2.drop N).flatMap ProbeFlight.word) := by
          rw [List.flatMap_append,hs]
          simp [suffix,ProbeFlight.word,List.append_assoc]
        _ = w := by rwa [List.take_append_drop]
    refine ⟨f.1,suffix,?_,?_⟩
    · change w = List.replicate result.1 a ++
        (List.ofFn fun i : Fin N => ((result.2.get ⟨i.val,i.isLt.trans hN⟩).1,
          (result.2.get ⟨i.val,i.isLt.trans hN⟩).2)).flatMap ProbeFlight.word ++ f.1::suffix
      rw [htake,he]
    · have hlen := congrArg List.length he
      simp only [List.length_append,List.length_replicate,List.length_cons] at hlen
      rw [partial_flight_words_length result.2 N hN.le] at hlen
      change suffix.length = w.length - (result.1 +
        (∑ i : Fin N, ((result.2.get ⟨i.val,i.isLt.trans hN⟩).2+1)) + 1)
      omega
  · contradiction

/-- The set of positive-mass words tested at a finite clock is
determined by the observed direction sequence and completed clock
report. The chosen axes are independent of the selected lengths. -/
noncomputable def selectedProbeWord (a : Port d) (w : List (Port d)) (N : ℕ)
    {k : ℕ} (desired : Fin (k+1) ↪ Fin d) : Prop :=
  ∃ history, decodeCompleteTurnPrefix a w N = some history ∧ history.hasAllAxes desired

end LorentzMirror.Retention
