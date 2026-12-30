module

public import Lorentz.AxialSeed.Tubes
public import Lorentz.TerminalPacking
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function Lorentz.Geometry Lorentz.Surgery

inductive Approach where
  | left
  | right

def approachDepth (side : Approach) (w : ℤ) (v : Vertex) : ℤ :=
  match side with
  | .left => v.1
  | .right => w - v.1

theorem approachDepth_step_le (side : Approach) (w : ℤ) (d : Dart) :
    approachDepth side w d.head ≤ approachDepth side w d.tail + 1 := by
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases side <;> cases dir <;> simp [approachDepth, Dart.head, Direction.step] <;> omega

theorem mem_rectangle_iff_depth (side : Approach) (w bottom top : ℤ) (v : Vertex) :
    v ∈ axialRectangle 0 w bottom top ↔
      (0 ≤ approachDepth side w v ∧ approachDepth side w v ≤ w) ∧
        (bottom ≤ v.2 ∧ v.2 ≤ top) := by
  simp only [axialRectangle, Finset.mem_product, Finset.mem_Icc]
  cases side <;> simp [approachDepth]
  omega

/-- A followed trace gives a full inward terminal from the chosen side to
the upper gate. Capture begins after the last excursion outside the side
preceding the first hit of the top row beyond the cut. -/
theorem terminal_side_to_top (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (side : Approach) (w bottom top : ℤ)
    (hstart : approachDepth side w e.tail < 0) (hstartY : e.tail.2 ≤ top)
    (hreach : top < ((successor ω)^[l.length] e).tail.2)
    (hbottom : ∀ n ≤ l.length, bottom ≤ ((successor ω)^[n] e).tail.2)
    (hfar : ∀ n ≤ l.length, ((successor ω)^[n] e).tail.2 ≤ top + 1 →
      approachDepth side w ((successor ω)^[n] e).tail ≤ w)
    (htop : ∀ n ≤ l.length, ((successor ω)^[n] e).tail.2 = top + 1 →
      0 < approachDepth side w ((successor ω)^[n] e).tail) :
    ∃ a : CutStub (axialRectangle 0 w bottom top), ∃ i j : ℕ,
      i < j ∧ j ≤ l.length ∧ a.trace ω = dartInterval l i j ∧
      approachDepth side w a.dart.tail = -1 ∧
      ((successor ω)^[a.exitIndex ω] a.dart).head.2 = top + 1 ∧
      ((successor ω)^[a.exitIndex ω] a.dart).head = ((successor ω)^[j] e).tail := by
  let f := depthProfile .vertical ω e
  let g (n : ℕ) := approachDepth side w ((successor ω)^[n] e).tail
  have hg (n : ℕ) : g (n + 1) ≤ g n + 1 := by
    change approachDepth side w ((successor ω)^[n + 1] e).tail ≤
      approachDepth side w ((successor ω)^[n] e).tail + 1
    rw [iterate_succ_apply' (successor ω) n e, successor_tail]
    exact approachDepth_step_le _ _ _
  have hzeroY : f 0 < top + 1 := by change e.tail.2 < top + 1; omega
  have hhit : ∃ n, top + 1 ≤ f n := ⟨l.length, by
    change top + 1 ≤ ((successor ω)^[l.length] e).tail.2
    omega⟩
  let j := firstAtLeast f (top + 1) hhit
  have hj : j ≤ l.length := firstAtLeast_le_of_hit f _ hhit (by
    change top + 1 ≤ ((successor ω)^[l.length] e).tail.2
    omega)
  have hjhit : f j = top + 1 :=
    firstAtLeast_exact f _ hhit hzeroY.le (depthProfile_step_le .vertical ω e)
  have hjpos : 0 < j := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hjhit
    omega
  let prior := (Finset.range j).filter (fun n => g n < 0)
  have hp : prior.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjpos, hstart⟩⟩
  let i := prior.max' hp
  have hi' := Finset.mem_filter.mp (Finset.max'_mem prior hp)
  have hij : i < j := Finset.mem_range.mp hi'.1
  have hglo : g i < 0 := hi'.2
  have hgj : 0 < g j := htop j hj hjhit
  have hi1j : i + 1 < j := by
    have hh := hg i
    by_contra! hn
    have he : i + 1 = j := by omega
    rw [he] at hh
    omega
  have hbetween (n : ℕ) (hin : i < n) (hnj : n < j) :
      ((successor ω)^[n] e).tail ∈ axialRectangle 0 w bottom top := by
    have hprev : f n < top + 1 := lt_before_firstAtLeast f _ hhit hnj
    have hprev' : ((successor ω)^[n] e).tail.2 ≤ top := by
      change ((successor ω)^[n] e).tail.2 < top + 1 at hprev
      omega
    have hnle := hnj.le.trans hj
    have hnonneg : 0 ≤ g n := by
      by_contra! hneg
      exact (not_lt_of_ge (Finset.le_max' prior n
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnj, hneg⟩))) hin
    exact (mem_rectangle_iff_depth _ _ _ _ _).mpr
      ⟨⟨hnonneg, hfar n hnle (hprev'.trans (by omega))⟩, ⟨hbottom n hnle, hprev'⟩⟩
  let dart := (successor ω)^[i] e
  have hhead : dart.head = ((successor ω)^[i + 1] e).tail := by
    rw [iterate_succ_apply', successor_tail]
  have hgi1 : 0 ≤ g (i + 1) :=
    ((mem_rectangle_iff_depth _ _ _ _ _).mp (hbetween (i + 1) (by omega) hi1j)).1.1
  have hgi : g i = -1 := by have hh := hg i; omega
  let a : CutStub (axialRectangle 0 w bottom top) :=
    ⟨dart, hhead ▸ hbetween (i + 1) (by omega) hi1j, by
      intro hm
      exact (not_le_of_gt hglo) ((mem_rectangle_iff_depth _ _ _ _ _).mp hm).1.1⟩
  let k := j - i - 1
  have hk : k < (dartInterval l i j).length := by rw [dartInterval_length _ hj]; omega
  let out := (dartInterval l i j)[k]
  have heOut : out.head = ((successor ω)^[j] e).tail := by
    dsimp [out]
    rw [dartInterval_getElem _ hj hk, follows_getElem_iterate ω e l hfirst hf,
      ← successor_tail, ← iterate_succ_apply' (successor ω) (i + k) e]
    have he : (i + k).succ = j := by dsimp [k]; omega
    rw [he]
  have hout : out ∈ (dartInterval l i j).getLast? := by
    rw [List.getLast?_eq_getElem?, dartInterval_length _ hj, List.getElem?_eq_getElem (by omega)]
    rfl
  have hOutY : out.head.2 = top + 1 := by rw [heOut]; exact hjhit
  have htrace : a.trace ω = dartInterval l i j := by
    symm
    refine eq_cutTrace_of_follows_exit a ω _ (dartInterval_head?_eq ω e l hfirst hf hij hj)
      (follows_dartInterval ω hf i j) ?_ ⟨out, hout, ?_⟩
    · intro n hn
      have hn' : n < (dartInterval l i j).length := by omega
      have hnj : i + n + 1 < j := by rw [dartInterval_length l hj] at hn; omega
      rw [dartInterval_getElem _ hj hn', follows_getElem_iterate ω e l hfirst hf,
        ← successor_tail, ← iterate_succ_apply' (successor ω) (i + n) e]
      exact hbetween _ (by omega) hnj
    · intro hm
      have hy := ((mem_rectangle_iff_depth side _ _ _ _).mp hm).2.2
      omega

  have hh : out ∈ (a.trace ω).getLast? := htrace.symm ▸ hout
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem, Option.mem_def, Option.some.injEq] at hh
  exact ⟨a, i, j, hij, hj, htrace, hgi, by rwa [hh], by rwa [hh]⟩

end Lorentz.AxialSeed
