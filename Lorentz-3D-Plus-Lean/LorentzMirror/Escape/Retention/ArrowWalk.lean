import LorentzMirror.Escape.Retention.GreedyRun
import Mathlib.Data.List.Nodup

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} (G : ArrowGraph V E)

/-- A directed chronological list along the labelled arrows. -/
inductive Walk : Option V → Option V → List E → Prop
  | nil (v) : Walk v v []
  | cons {x y : Option V} {a : E} {xs : List E} :
      G.tail a = x → Walk (G.head a) y xs → Walk x y (a :: xs)

theorem Walk.snoc {x y : Option V} {xs : List E} {a : E}
    (h : G.Walk x y xs) (ha : G.tail a = y) :
    G.Walk x (G.head a) (xs ++ [a]) := by
  induction h with
  | nil => exact .cons ha (.nil _)
  | cons ht _ ih => exact .cons ht (ih ha)

theorem Walk.start_eq {x y : Option V} {xs : List E} (h : G.Walk x y xs)
    (hi : 0 < xs.length) : G.tail (xs[0]'hi) = x := by
  cases h with
  | nil => contradiction
  | cons ha _ => exact ha

theorem Walk.end_eq {x y : Option V} {xs : List E} (h : G.Walk x y xs)
    (i : ℕ) (hi : i < xs.length) (hlast : i + 1 = xs.length) :
    G.head (xs[i]'hi) = y := by
  induction h generalizing i with
  | nil => contradiction
  | @cons x y a xs ha hrest ih =>
    cases i with
    | zero =>
      have hl : xs.length = 0 := by simp only [List.length_cons] at hlast; omega
      have hxs := List.length_eq_zero_iff.mp hl
      subst xs
      cases hrest
      rfl
    | succ i =>
      have hj : i < xs.length := by simpa using hi
      have hj' : i + 1 = xs.length := by simpa using hlast
      exact ih i hj hj'

theorem Walk.adjacent {x y : Option V} {xs : List E} (h : G.Walk x y xs) (i : ℕ)
    (hi : i + 1 < xs.length) : G.head (xs[i]'(by omega)) = G.tail (xs[i + 1]'hi) := by
  induction h generalizing i with
  | nil => contradiction
  | @cons x y a xs ha hrest ih =>
    cases i with
    | zero =>
      have hl : 0 < xs.length := by simpa using hi
      exact (hrest.start_eq G hl).symm
    | succ i =>
      have hj : i + 1 < xs.length := by simpa using hi
      exact ih i hj

/-- The endpoints and consecutive incidences suffice to certify a list as
a directed walk. -/
theorem Walk.of_positions {x y : Option V} {xs : List E}
    (hempty : xs = [] → x = y)
    (hfirst : ∀ hi : 0 < xs.length, G.tail (xs[0]'hi) = x)
    (hlast : ∀ i (hi : i < xs.length), i + 1 = xs.length → G.head (xs[i]'hi) = y)
    (hadj : ∀ i (hi : i + 1 < xs.length), G.head (xs[i]'(by omega)) = G.tail (xs[i + 1]'hi)) :
    G.Walk x y xs := by
  induction xs generalizing x with
  | nil =>
    rw [hempty rfl]
    exact .nil _
  | cons a xs ih =>
    refine .cons (hfirst (by simp)) (ih ?_ ?_ ?_ ?_)
    · intro hx
      subst xs
      exact hlast 0 (by simp) rfl
    · intro hi
      exact (hadj 0 (by simpa using hi)).symm
    · intro i hi hl
      exact hlast (i + 1) (by simpa using hi) (by simp only [List.length_cons]; omega)
    · intro i hi
      exact hadj (i + 1) (by simpa using hi)

/-- With ranks fixed at each tail, two directed walks from the same vertex
using the same arrows and respecting the departure queues have the same
chronological list. -/
theorem Walk.eq_of_ordered {x y z : Option V} {xs ys : List E} {rank : E → ℕ}
    (hx : G.Walk x y xs) (hy : G.Walk x z ys) (hnx : xs.Nodup) (hny : ys.Nodup)
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys)
    (hox : xs.Pairwise (fun a b => G.tail a = G.tail b → rank a < rank b))
    (hoy : ys.Pairwise (fun a b => G.tail a = G.tail b → rank a < rank b)) :
    xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => exact (List.not_mem_nil ((hm b).mpr (List.mem_cons_self ..))).elim
  | @cons x y a xs ha hwalk ih =>
    cases hy with
    | nil => exact (List.not_mem_nil ((hm a).mp (List.mem_cons_self ..))).elim
    | @cons _ _ b ys hb hy =>
      have heq : a = b := by
        by_contra hne
        have hab : a ∈ ys := (List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..))).resolve_left hne
        have hba : b ∈ xs := (List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..))).resolve_left (Ne.symm hne)
        have hlt := (List.pairwise_cons.mp hox).1 b hba (ha.trans hb.symm)
        have hgt := (List.pairwise_cons.mp hoy).1 a hab (hb.trans ha.symm)
        exact lt_asymm hlt hgt
      subst b
      congr 1
      apply ih hy hnx.of_cons hny.of_cons _ hox.of_cons hoy.of_cons
      intro b
      constructor
      · intro hb
        exact (List.mem_cons.mp ((hm b).mp (List.mem_cons_of_mem _ hb))).resolve_left
          (fun he => (List.nodup_cons.mp hnx).1 (he ▸ hb))
      · intro hb
        exact (List.mem_cons.mp ((hm b).mpr (List.mem_cons_of_mem _ hb))).resolve_left
          (fun he => (List.nodup_cons.mp hny).1 (he ▸ hb))

variable [DecidableEq V] [DecidableEq E]

theorem GreedyRun.walk {rank : E → ℕ} {R : Finset E} {x : Option V} {trace : List E}
    (h : G.GreedyRun rank R x trace) : G.Walk none x trace.reverse := by
  induction h with
  | start => exact .nil _
  | step _ ha _ ih =>
    simpa only [List.reverse_cons] using ih.snoc G (Finset.mem_filter.mp ha).2

/-- Complete greedy runs give ordinary directed closed traversals, including
every labelled arrow exactly once. -/
theorem exists_ordered_eulerWalk [Fintype E] {rank : E → ℕ} {last : V → E}
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b)
    (hlastTail : ∀ v, G.tail (last v) = some v)
    (hlastRank : ∀ v a, G.tail a = some v → rank a ≤ rank (last v))
    (hforest : ∀ v, ReachesSink (fun x => G.head (last x)) v) :
    ∃ xs : List E, G.Walk none none xs ∧ xs.Nodup ∧ (∀ a, a ∈ xs) := by
  obtain ⟨trace, h⟩ := G.exists_complete_greedyRun hb hrank hlastTail hlastRank hforest
  exact ⟨trace.reverse, h.walk G, List.nodup_reverse.mpr (h.nodup G),
    fun a => List.mem_reverse.mpr ((h.mem_iff_not_remaining G a).mpr (by simp))⟩

end LorentzMirror.Retention.ArrowGraph
