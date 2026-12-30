module

public import Lorentz.PackingExits.Geometry
import Mathlib.Data.List.Chain
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.PackingExits

open Function LocalCounts

private theorem iterate_reverse_sub (ω : Config) (e : Dart) (n k : ℕ) (hk : k ≤ n) :
    (successor ω)^[k] (((successor ω)^[n] e).reverse) =
      ((successor ω)^[n - k] e).reverse := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega)]
    have h : n - k = n - (k + 1) + 1 := by omega
    rw [h, iterate_succ_apply', reverse_successor, Equiv.apply_symm_apply]

private theorem tail_mem_before_exit {ω : Config} {l : List Dart} (hf : TraceSegment.follows ω l)
    {s : Finset Vertex} (hl₀ : 0 < l.length) (hfirst : l[0].tail ∈ s)
    (j : ℕ) (hbefore : ∀ i < j, ∀ hi : i < l.length, (l[i]'hi).head ∈ s)
    (k : ℕ) (hk : k < l.length) (hkj : k ≤ j) : l[k].tail ∈ s := by
  cases k with
  | zero => exact hfirst
  | succ k =>
    have he := (List.isChain_iff_getElem.mp hf) k hk
    rw [← he, successor_tail]
    exact hbefore k (by omega) (by omega)

private theorem trim_parameter_bounds {l : List Dart} {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin l.length) {t : ℝ}
    (ht : t ∈ Set.Icc (TraceSegment.lower a i) (TraceSegment.upper b l.length i)) :
    t ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo : 0 ≤ TraceSegment.lower a i := by
    unfold TraceSegment.lower
    split <;> simp [ha.1]
  have hhi : TraceSegment.upper b l.length i ≤ 1 := by
    unfold TraceSegment.upper
    split <;> simp [hb.2]
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

private theorem core_tail_point_mem {c v : Vertex} {r : ℕ} (hv : v ∈ square c r) :
    Vertex.toPoint v ∈ cutSquare c (2 * r) := by
  apply point_mem_cutSquare
  exact square_mono c (by omega : r ≤ 2 * r) hv

/-- An admissible interval of span greater than the cut-square diameter, starting at a
core tail, has an actual midpoint exit on the clipped interval. It is charged to the
reverse inward stub of a long terminal path, using the same physical bond. -/
theorem exists_long_exit_of_admissible {ω : Config} {l : List Dart} {region : Set Point}
    {c : Vertex} {r : ℕ} {span : ℝ} (hr : 1 ≤ r) (hspan : 8 * (r : ℝ) + 2 < span)
    (hL : 0 < l.length) (hfirst : l[0].tail ∈ square c r)
    (hadm : TraceSegment.admissible ω region span l) :
    ∃ a : CutStub (square c (2 * r)),
      a.dart.bond ∈ TraceSegment.support l ∧
      spanTest (cutSquare c (2 * r)) r (a.trace ω) ∧
      ∃ (j : ℕ) (hj : j < l.length),
        a.dart = (l[j]'hj).reverse ∧
        (∀ k < j, ∀ hk : k < l.length, (l[k]'hk).head ∈ square c (2 * r)) ∧
        ∃ lo hi, TraceSegment.trimmedPoints l lo hi ⊆ region ∧
          (l[j]'hj).point (1 / 2) ∈ TraceSegment.trimmedPoints l lo hi := by
  obtain ⟨_, _, hf, lo, hi, hlo, hhi, _, htrim, p, hp, q, hq, hpq⟩ := hadm
  let s := square c (2 * r)
  let B := cutSquare c (2 * r)
  have hfirstS : l[0].tail ∈ s := square_mono c (by omega : r ≤ 2 * r) hfirst
  have hlarge : ¬TraceSegment.trimmedPoints l lo hi ⊆ B := by
    intro h
    have hh := distance_le_of_mem_cutSquare (c := c) (r := 2 * r) (h hp) (h hq)
    push_cast at hh
    linarith
  have hex : ∃ j : ℕ, ∃ hj : j < l.length, (l[j]'hj).head ∉ s := by
    by_contra! h
    apply hlarge
    rintro x ⟨k, t, ht, rfl⟩
    refine dartPoint_mem_cutSquare ?_ (h k k.isLt) (trim_parameter_bounds hlo hhi k ht)
    exact tail_mem_before_exit hf hL hfirstS l.length (fun i _ hi => h i hi)
      k k.isLt k.isLt.le
  let j := Nat.find hex
  obtain ⟨hj, hjout⟩ := Nat.find_spec hex
  have hprev (k : ℕ) (hk : k < j) (hkL : k < l.length) : (l[k]'hkL).head ∈ s := by
    by_contra h
    exact Nat.find_min hex hk ⟨hkL, h⟩
  let e := l[j]'hj
  have hein : e.tail ∈ s := tail_mem_before_exit hf hL hfirstS j hprev j hj le_rfl
  have hj₀ : j ≠ 0 := by
    intro hz
    have heq : e = l[0] := congrArg l.get (Fin.ext hz)
    have h : e.head ∉ s := hjout
    rw [heq] at h
    exact h (head_mem_double_square_of_tail_mem_core hr hfirst)
  have hmid : e.point (1 / 2) ∈ TraceSegment.trimmedPoints l lo hi := by
    refine ⟨⟨j, hj⟩, 1 / 2, ⟨by simp [TraceSegment.lower, hj₀], ?_⟩, rfl⟩
    change 1 / 2 ≤ TraceSegment.upper hi l.length j
    unfold TraceSegment.upper
    split
    · rename_i hlast
      by_contra! hshort
      apply hlarge
      rintro x ⟨k, t, ht, rfl⟩
      rcases lt_or_eq_of_le (show k.val ≤ j by have := k.isLt; omega) with hk | hk
      · refine dartPoint_mem_cutSquare ?_ (hprev _ hk k.isLt)
          (trim_parameter_bounds hlo hhi k ht)
        exact tail_mem_before_exit hf hL hfirstS j hprev k k.isLt hk.le
      · have ht₀ := (trim_parameter_bounds hlo hhi k ht).1
        have ht₁ : t ≤ hi := by simpa [TraceSegment.upper, hk, hlast] using ht.2
        have heq : l.get k = e := congrArg l.get (Fin.ext hk)
        rw [heq]
        exact dartPoint_before_midpoint_mem hein ⟨ht₀, ht₁.trans hshort.le⟩
    · norm_num
  let a : CutStub s := ⟨e.reverse, by simpa using hein, hjout⟩
  refine ⟨a, ?_, ?_, j, hj, rfl, hprev, lo, hi, htrim, hmid⟩
  · simp only [a, Dart.bond_reverse, TraceSegment.support, List.mem_toFinset, List.mem_map]
    exact ⟨e, List.getElem_mem hj, rfl⟩
  · have hback (k : ℕ) (hk : k ≤ j) :
        (successor ω)^[k] a.dart = (l[j - k]'(by omega)).reverse := by
      change (successor ω)^[k] e.reverse = _
      have hej := hf.iterate_eq_of_apply_eq j hj
      change (successor ω)^[j] l[0] = e at hej
      rw [← hej, iterate_reverse_sub ω _ j k hk, hf.iterate_eq_of_apply_eq]
    have hlen : j < a.exitIndex ω := by
      by_contra! hj'
      have h := a.head_exitIndex ω
      rw [hback _ hj', Dart.head_reverse] at h
      exact h (tail_mem_before_exit hf hL hfirstS j hprev _ (by omega) (by omega))
    have hmem (k : ℕ) (hk : k ≤ j) : (l[j - k]'(by omega)).reverse ∈ a.trace ω := by
      have hk' : k < (a.trace ω).length := by rw [CutStub.trace_length]; omega
      have hm := List.getElem_mem hk'
      rwa [CutStub.trace_getElem, hback k hk] at hm
    have hcore : l[0].reverse ∈ a.trace ω := by simpa using hmem j le_rfl
    have hout : e.reverse ∈ a.trace ω := by simpa [e] using hmem 0 (Nat.zero_le _)
    refine ⟨Vertex.toPoint l[0].tail, ?_, e.point (1 / 2), ?_, ?_⟩
    · exact ⟨core_tail_point_mem hfirst, _, hcore, 1, by norm_num, by simp [Dart.point]⟩
    · refine ⟨midpoint_mem_cutSquare hein, _, hout, 1 / 2, by norm_num, ?_⟩
      rw [← e.point_reverse (1 / 2)]
      norm_num
    · exact distance_to_exit_midpoint hfirst hjout

end Lorentz.PackingExits
