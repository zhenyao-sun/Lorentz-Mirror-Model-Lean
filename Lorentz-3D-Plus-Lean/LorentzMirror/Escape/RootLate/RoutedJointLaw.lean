import LorentzMirror.Escape.RootLate.RoutedComparison
import LorentzMirror.Escape.RootLate.PrefixJointLaw

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention
open scoped Classical BigOperators

variable {ι : Type*} {d : ℕ}

/-- Complete a live-history row by a cemetery outcome. A prefix already
containing a cemetery symbol can only remain absorbed. -/
noncomputable def completeHistory (P : List (Port d) → Port d → ℝ)
    (h : List (Option (Port d))) : Option (Port d) → ℝ :=
  if none ∈ h then fun a => if a = none then 1 else 0
  else completeRow (P (h.filterMap id))

theorem completeHistory_sum (P : List (Port d) → Port d → ℝ)
    (h : List (Option (Port d))) : ∑ a, completeHistory P h a = 1 := by
  by_cases hh : none ∈ h
  · simp [completeHistory,hh]
  · simpa [completeHistory,hh] using completeRow_sum (P (h.filterMap id))

theorem completeHistory_nonneg (P : List (Port d) → Port d → ℝ)
    (hP : ∀ h a, 0 ≤ P h a) (hrow : ∀ h, ∑ a, P h a ≤ 1)
    (h : List (Option (Port d))) (a : Option (Port d)) :
    0 ≤ completeHistory P h a := by
  unfold completeHistory
  split
  · change 0 ≤ (if a = none then (1 : ℝ) else 0)
    split <;> norm_num
  · exact completeRow_nonneg _ (hP _) (hrow _) a

theorem completeHistory_word_live (P : List (Port d) → Port d → ℝ)
    (h w : List (Port d)) :
    wordWeight (completeHistory P) (h.map some) (w.map some) = wordWeight P h w := by
  induction w generalizing h with
  | nil => rfl
  | cons a w ih =>
    have hfilter : (h.map some).filterMap id = h := by
      induction h with
      | nil => rfl
      | cons b h hh => simp
    have hnone : none ∉ h.map some := by simp
    simp only [List.map_cons,wordWeight,completeHistory,ite_eq_right hnone,hfilter,completeRow]
    rw [show [some a] = ([a] : List (Port d)).map some from rfl,← List.map_append,ih]

/-- Each live frozen marginal of the joint law equals the actual mass
of the full seed record and physical port word. This uses the completed
laws so that killing is also accounted for. -/
theorem routedJoint_frozen_live (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (h w : List (Port d)) :
    routedMass site L start C p (h ++ w) =
      routedMass site L start C p h *
        leftWordMarginal (completeHistory (frozenDeparture site L start C p))
          (completeHistory (iidDeparture site L start C p)) (h.map some) [] (w.map some) := by
  rw [leftWordMarginal_eq _ _ (completeHistory_sum _) (completeHistory_sum _),completeHistory_word_live]
  induction w generalizing h with
  | nil => simp [wordWeight]
  | cons a w ih =>
    rw [show h ++ a :: w = (h ++ [a]) ++ w by simp [List.append_assoc],ih,routedMass_append,
      wordWeight,mul_assoc]

/-- The other marginal draws from the fresh kernel on every arrival,
using the same exterior links. -/
theorem routedJoint_fresh_live (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (h w : List (Port d)) :
    rightWordMarginal (completeHistory (frozenDeparture site L start C p))
      (completeHistory (iidDeparture site L start C p)) [] (h.map some) (w.map some) =
        wordWeight (iidDeparture site L start C p) h w := by
  rw [rightWordMarginal_eq _ _ (completeHistory_sum _) (completeHistory_sum _),completeHistory_word_live]

theorem routedJoint_nonneg (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (h k : List (Option (Port d))) (word : List (Option (Port d) × Option (Port d))) :
    0 ≤ jointWord (completeHistory (frozenDeparture site L start C p))
      (completeHistory (iidDeparture site L start C p)) h k word := by
  have hr := routed_rows site L start C hp
  exact jointWord_nonneg _ _
    (completeHistory_nonneg _ (fun h => (hr h).1) (fun h => (hr h).2.1))
    (completeHistory_nonneg _ (fun h => (hr h).2.2.1) (fun h => (hr h).2.2.2))
    (completeHistory_sum _) h k word

end LorentzMirror.Escape.RootLate
