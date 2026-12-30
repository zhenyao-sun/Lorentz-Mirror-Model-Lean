module

public import Lorentz.ScalePieces

@[expose] public section

namespace Lorentz.Geometry

open Function
open Lorentz.Surgery

/-- Interior vertices for a rectangle cut halfway between the relevant
lattice columns and rows. -/
def axialRectangle (left right bottom top : ℤ) : Finset Vertex :=
  Finset.Icc left right ×ˢ Finset.Icc bottom top

/-- Capture a left-to-right terminal crossing from a followed lattice
trace confined between the two horizontal sides. Take the last visit
before the left cut preceding the first hit beyond the right cut.
The resulting interval is the entire terminal trace of its inward stub. -/
theorem terminal_crossing_of_horizontal_span (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (left right bottom top : ℤ) (hlr : left ≤ right)
    (hleft : e.tail.1 < left)
    (hreach : right < ((successor ω)^[l.length] e).tail.1)
    (hheight : ∀ i ≤ l.length,
      bottom ≤ ((successor ω)^[i] e).tail.2 ∧ ((successor ω)^[i] e).tail.2 ≤ top) :
    ∃ a : CutStub (axialRectangle left right bottom top), ∃ i j : ℕ,
      i < j ∧ j ≤ l.length ∧ a.trace ω = dartInterval l i j ∧
      a.dart.tail.1 = left - 1 ∧ a.dart.head.1 = left ∧
      ((successor ω)^[a.exitIndex ω] a.dart).head.1 = right + 1 := by
  let f := depthProfile .horizontal ω e
  have hzero : f 0 < left := hleft
  have hhit : ∃ n, right + 1 ≤ f n := ⟨l.length, by
    change right + 1 ≤ ((successor ω)^[l.length] e).tail.1
    omega⟩
  let j := firstAtLeast f (right + 1) hhit
  have hj : j ≤ l.length := firstAtLeast_le_of_hit f _ hhit (by
    change right + 1 ≤ ((successor ω)^[l.length] e).tail.1; omega)
  have hjhit : f j = right + 1 :=
    firstAtLeast_exact f (right + 1) hhit (by omega) (depthProfile_step_le .horizontal ω e)
  have hjpos : 0 < j := by
    by_contra! hjzero
    rw [Nat.eq_zero_of_le_zero hjzero] at hjhit
    omega
  let prior := (Finset.range j).filter (fun i ↦ f i < left)
  have hp : prior.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjpos, hzero⟩⟩
  let i := prior.max' hp
  obtain ⟨hi, hbelow⟩ := Finset.mem_filter.mp (Finset.max'_mem prior hp)
  have hij := Finset.mem_range.mp hi
  have hbetween : ∀ n, i < n → n < j → left ≤ f n ∧ f n ≤ right := by
    intro n hin hnj
    have hup := lt_before_firstAtLeast f (right + 1) hhit hnj
    refine ⟨?_, by omega⟩
    by_contra! hbelow
    have hle := Finset.le_max' prior n
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnj, hbelow⟩)
    exact (not_lt_of_ge hle) hin
  have histep := depthProfile_step_le .horizontal ω e i
  change f (i + 1) ≤ f i + 1 at histep
  change f i < left at hbelow
  change i < j at hij
  have hi1j : i + 1 < j := by
    by_contra! h
    have heq : i + 1 = j := by omega
    rw [heq, hjhit] at histep
    omega
  have hi1 := hbetween (i + 1) (by omega) hi1j
  have hxi : f i = left - 1 := by omega
  have hxi1 : f (i + 1) = left := by omega
  have hcontains : ∀ n, i < n → n < j →
      ((successor ω)^[n] e).tail ∈ axialRectangle left right bottom top := by
    intro n hin hnj
    have hh := hheight n (by omega)
    have hc := hbetween n hin hnj
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc, Finset.mem_Icc.mpr hh⟩
  let dart := (successor ω)^[i] e
  have hhead : dart.head = ((successor ω)^[i + 1] e).tail := by
    rw [iterate_succ_apply', successor_tail]
  let a : CutStub (axialRectangle left right bottom top) :=
    ⟨dart, hhead ▸ hcontains (i + 1) (by omega) hi1j, by
      intro hm
      have hc := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
      change left ≤ f i at hc
      omega⟩
  have htail_eq : (a.trace ω) = dartInterval l i j := by
    symm
    refine eq_cutTrace_of_follows_exit a ω _ (dartInterval_head?_eq ω e l hfirst hf hij hj)
      (follows_dartInterval ω hf i j) ?_ ?_
    · intro n hn
      have hn' : n < (dartInterval l i j).length := by omega
      have hnj : i + n + 1 < j := by rw [dartInterval_length l hj] at hn; omega
      rw [dartInterval_getElem _ hj hn', follows_getElem_iterate ω e l hfirst hf,
        ← successor_tail, ← iterate_succ_apply' (successor ω) (i + n) e]
      exact hcontains _ (by omega) hnj
    · let n := j - i - 1
      have hn : n < (dartInterval l i j).length := by rw [dartInterval_length l hj]; omega
      let out := (dartInterval l i j)[n]
      have he : out.head = ((successor ω)^[j] e).tail := by
        dsimp [out]
        rw [dartInterval_getElem _ hj hn, follows_getElem_iterate ω e l hfirst hf,
          ← successor_tail, ← iterate_succ_apply' (successor ω) (i + n) e]
        have he : (i + n).succ = j := by dsimp [n]; omega
        rw [he]
      refine ⟨out, ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, dartInterval_length l hj, List.getElem?_eq_getElem (by
          rw [dartInterval_length l hj]; omega)]
        rfl
      · rw [he]
        intro hm
        have hh := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).2
        change f j ≤ right at hh
        omega
  refine ⟨a, i, j, hij, hj, htail_eq, hxi, ?_, ?_⟩
  · change dart.head.1 = left
    rw [hhead]
    exact hxi1
  · obtain ⟨out, hlast, _⟩ := terminal_last_head_outside a ω
    have hout : ((successor ω)^[a.exitIndex ω] a.dart) = out := by
      rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by simp), a.trace_getElem, Option.mem_def, Option.some.injEq] at hlast
      exact hlast
    rw [htail_eq, List.getLast?_eq_getElem?, dartInterval_length l hj,
      List.getElem?_eq_getElem (by rw [dartInterval_length l hj]; omega), Option.mem_def,
      Option.some.injEq] at hlast
    rw [hout, ← hlast, dartInterval_getElem, follows_getElem_iterate ω e l hfirst hf,
      ← successor_tail, ← iterate_succ_apply' (successor ω) (i + (j - i - 1)) e]
    · rw [show (i + (j - i - 1)).succ = j by omega]
      exact hjhit
    · exact hj

end Lorentz.Geometry
