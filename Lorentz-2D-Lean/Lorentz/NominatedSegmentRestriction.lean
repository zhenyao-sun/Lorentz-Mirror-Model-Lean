module

public import Lorentz.NominatedCollisionScale

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Function
open scoped Classical

/-- A marked segment whose vertices fit inside a smaller cut remains
one terminal passage in that cut, with both original directed marks.
The start of the smaller passage is the last earlier outside tail. -/
theorem restrict_directed_terminal_segment {outer cut : Finset Vertex} {ω : Config}
    (a : CutStub outer) (hOutside : a.dart.tail ∉ cut) {i j : ℕ}
    (hij : i < j)
    (hspan : ∀ n, i ≤ n → n ≤ j → ((successor ω)^[n] a.dart).tail ∈ cut) :
    ∃ (b : CutStub cut) (p q : ℕ), p < q ∧ q - p = j - i ∧ q ≤ b.exitIndex ω ∧
      (successor ω)^[p] b.dart = (successor ω)^[i] a.dart ∧
      (successor ω)^[q] b.dart = (successor ω)^[j] a.dart := by
  let d (n : ℕ) := (successor ω)^[n] a.dart
  let bad := (Finset.range (i + 1)).filter fun n ↦ (d n).tail ∉ cut
  have h0 : 0 ∈ bad := by
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    simpa [d] using hOutside
  obtain ⟨r, hr, hmax⟩ := bad.exists_max_image id ⟨0,h0⟩
  obtain ⟨hrange, hout⟩ := Finset.mem_filter.mp hr
  have hri : r < i := by
    have h := Finset.mem_range.mp hrange
    exact lt_of_le_of_ne (by omega) (fun he ↦ hout (he ▸ hspan i le_rfl hij.le))
  have hstay (t : ℕ) (ht : r < t) (hj' : t ≤ j) : (d t).tail ∈ cut := by
    by_cases hi : i ≤ t
    · exact hspan t hi hj'
    · by_contra h
      have ht' : t ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      exact (not_le_of_gt ht) (hmax t ht')
  have hstep (k : ℕ) : (d (k + 1)).tail = (d k).head := by
    change ((successor ω)^[k + 1] a.dart).tail = ((successor ω)^[k] a.dart).head
    rw [iterate_succ_apply', successor_tail]
  let b : CutStub cut := ⟨d r, by rw [← hstep]; exact hstay _ (by omega) (by omega), hout⟩
  have hIter (k : ℕ) : (successor ω)^[k] b.dart = d (k + r) := by
    change (successor ω)^[k] ((successor ω)^[r] a.dart) = (successor ω)^[k + r] a.dart
    exact (iterate_add_apply _ _ _ _).symm
  have hq : j - r ≤ b.exitIndex ω := by
    by_contra! h
    have he := b.head_exitIndex ω
    rw [hIter, ← hstep] at he
    exact he (hstay _ (by omega) (by omega))
  refine ⟨b, i - r, j - r, by omega, by omega, hq, ?_, ?_⟩
  · rw [hIter, Nat.sub_add_cancel hri.le]
  · rw [hIter, Nat.sub_add_cancel (hri.le.trans hij.le)]

/-- Restrict a nominated collision segment to a support-line cut.
Both directed marks and the entire intervening list are unchanged. -/
theorem NominatedArcSegment.restrict {outer cut : Finset Vertex} {ω : Config}
    {a : CutStub outer} {x y : Vertex} (S : NominatedArcSegment ω a x y)
    (hcut : cut ⊆ outer) (hspan : S.vertices ⊆ cut) :
    ∃ (b : CutStub cut) (T : NominatedArcSegment ω b x y),
      T.first = S.first ∧ T.second = S.second ∧ T.middle = S.middle := by
  let l : List Dart := (S.first :: S.middle) ++ [S.second]
  let i := S.lead.length
  let j := i + l.length - 1
  have hl : 2 ≤ l.length := by simp [l]
  have hsplit : a.trace ω = S.lead ++ l ++ S.rest := by simpa [l, List.append_assoc] using S.split
  have hj : j ≤ a.exitIndex ω := by
    have h := congrArg List.length hsplit
    simp only [a.trace_length, List.length_append] at h
    omega
  have hget (k : ℕ) (hk : k < l.length) :
      l[k] = (successor ω)^[i + k] a.dart := by
    have hi : i + k < (a.trace ω).length := by simp; omega
    have h : (a.trace ω)[i + k]? = some ((successor ω)^[i + k] a.dart) := by
      rw [List.getElem?_eq_getElem hi, a.trace_getElem]
    rw [hsplit, List.append_assoc, List.getElem?_append_right (show S.lead.length ≤ i + k by omega),
      show i + k - S.lead.length = k by simp [i], List.getElem?_append_left hk,
      List.getElem?_eq_getElem hk] at h
    exact Option.some.inj h
  have hs (n : ℕ) (hin : i ≤ n) (hnj : n ≤ j) : ((successor ω)^[n] a.dart).tail ∈ cut := by
    have hk : n - i < l.length := by omega
    have he := hget (n - i) hk
    rw [Nat.add_sub_of_le hin] at he
    apply hspan
    exact Finset.mem_image.mpr ⟨l[n - i], List.mem_toFinset.mpr (List.getElem_mem hk),
      congrArg Dart.tail he⟩
  obtain ⟨b,p,q,hpq,hdel,hq,hfirst,_⟩ := restrict_directed_terminal_segment a (fun h ↦ a.tail_outside (hcut h))
    (show i < j by omega) hs
  let tr := b.trace ω
  have hlen : p + l.length ≤ tr.length := by simp [tr]; omega
  have hsub : (tr.drop p).take l.length = l := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, min_eq_left (by omega)]
    · intro k hk hk'
      rw [List.getElem_take, List.getElem_drop]
      change (b.trace ω)[p + k] = l[k]
      rw [b.trace_getElem, hget k hk', Nat.add_comm p k, Nat.add_comm i k,
        iterate_add_apply, iterate_add_apply, hfirst]
  have hb : tr = tr.take p ++ l ++ (tr.drop p).drop l.length := by
    calc
      tr = tr.take p ++ tr.drop p := (List.take_append_drop _ _).symm
      _ = tr.take p ++ ((tr.drop p).take l.length ++ (tr.drop p).drop l.length) :=
        congrArg (tr.take p ++ ·) (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.append_assoc]
        exact congrArg (fun s ↦ tr.take p ++ (s ++ (tr.drop p).drop l.length)) hsub
  refine ⟨b, ⟨S.first, S.second, tr.take p, S.middle, (tr.drop p).drop l.length,
    ?_, S.endpoints⟩, rfl, rfl, rfl⟩
  simpa [tr, l, List.append_assoc] using hb

end Lorentz.ArmCollisionSums
