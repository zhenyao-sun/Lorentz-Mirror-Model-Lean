import LorentzMirror.Escape.Retention.PlaneFreshWords

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical

variable {d : ℕ}

/-- An observed transverse departure and its additional straight
departures before the next turn. -/
abbrev ProbeFlight (d : ℕ) := Port d × ℕ

def ProbeFlight.word (f : ProbeFlight d) : List (Port d) :=
  f.1 :: List.replicate f.2 f.1

def ProbeFlight.transverseFrom : Port d → List (ProbeFlight d) → Prop
  | _, [] => True
  | prev, f :: fs => f.1.1 ≠ prev.1 ∧ ProbeFlight.transverseFrom f.1 fs

theorem freeWordWeight_replicate_append (p : ℝ) (v : Port d) (n : ℕ)
    (tail : List (Port d)) :
    freeWordWeight p (List.replicate n v ++ tail) v =
      (1-freshTransverseProb d p)^n * freeWordWeight p tail v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,freeWordWeight,ih,freshScatter_forward_eq_flight,
      ite_eq_left rfl,pow_succ]
    ring

/-- Exact fresh probability of observing the complete prescribed
transverse blocks followed by a fixed tail. All dependence on the
block lengths is through their total extra length. -/
theorem freeWordWeight_transverse_blocks (hd : 2 ≤ d) (p : ℝ) (prev : Port d)
    (fs : List (ProbeFlight d)) (h : ProbeFlight.transverseFrom prev fs)
    (tail : List (Port d)) :
    freeWordWeight p (fs.flatMap ProbeFlight.word ++ tail) prev =
      (freshTransverseProb d p * (1/((d : ℝ)-1)) * (1/2))^fs.length *
        (1-freshTransverseProb d p)^(fs.map Prod.snd).sum *
        freeWordWeight p tail (fs.getLast?.elim prev Prod.fst) := by
  induction fs generalizing prev with
  | nil => simp [freeWordWeight]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := h
    have hstep := freshScatter_transverse_factor hd p prev f.1 hf
    have hlast : ((f :: fs).getLast?).elim prev Prod.fst = fs.getLast?.elim f.1 Prod.fst := by
      cases fs <;> rfl
    rw [List.flatMap_cons,ProbeFlight.word,List.cons_append,List.cons_append,
      freeWordWeight, List.append_assoc,freeWordWeight_replicate_append,ih _ hs,hstep,hlast]
    simp only [List.length_cons,pow_succ,List.map_cons,List.sum_cons,pow_add]
    ring

/-- The leading flight starts at the prescribed initial velocity,
so it contributes only powers of the straight-departure probability. -/
theorem freeWordWeight_initial_and_transverse_blocks (hd : 2 ≤ d) (p : ℝ)
    (prev : Port d) (first : ℕ) (fs : List (ProbeFlight d))
    (h : ProbeFlight.transverseFrom prev fs) (tail : List (Port d)) :
    freeWordWeight p (List.replicate first prev ++ fs.flatMap ProbeFlight.word ++ tail) prev =
      (1-freshTransverseProb d p)^first *
        ((freshTransverseProb d p * (1/((d : ℝ)-1)) * (1/2))^fs.length *
          (1-freshTransverseProb d p)^(fs.map Prod.snd).sum *
          freeWordWeight p tail (fs.getLast?.elim prev Prod.fst)) := by
  rw [List.append_assoc,freeWordWeight_replicate_append,freeWordWeight_transverse_blocks hd p prev fs h]

end LorentzMirror.Retention
