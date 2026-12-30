module

public import Lorentz.CircuitTrace

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

private theorem reverse_iterate_from_cut (ω : Config) (e : Dart) (n i : ℕ) (hi : i ≤ n) :
    (successor ω)^[i] (((successor ω)^[n] e).reverse) =
      ((successor ω)^[n-i] e).reverse := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega)]
    let j := n - (i+1)
    have he : n-i = j+1 := by dsimp [j]; omega
    rw [he, iterate_succ_apply', reverse_successor, Equiv.apply_symm_apply]

/-- An interior tag whose opposite trajectory exits a finite cut is read
by the corresponding incoming terminal stub. -/
theorem terminal_contains_tag_of_reverse_exit {inside : Finset Vertex}
    (ω : Config) (tag : Dart) (htail : tag.tail ∈ inside)
    (hex : ∃ i : ℕ, ((successor ω)^[i] tag.reverse).head ∉ inside) :
    ∃ stub : CutStub inside, tag ∈ stub.trace ω := by
  classical
  let n := Nat.find hex
  have hpos : 0 < n := by
    by_contra! hh
    have hn : ((successor ω)^[n] tag.reverse).head ∉ inside := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero hh, iterate_zero_apply, Dart.head_reverse] at hn
    exact hn htail
  have htailIn (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
      ((successor ω)^[j] tag.reverse).tail ∈ inside := by
    have h := not_not.mp (Nat.find_min hex (show j-1 < n by omega))
    rw [show j = (j-1)+1 by omega, iterate_succ_apply', successor_tail]
    exact h
  let a : CutStub inside := ⟨((successor ω)^[n] tag.reverse).reverse,
    by rw [Dart.head_reverse]; exact htailIn n hpos le_rfl, Nat.find_spec hex⟩
  have he : n ≤ a.exitIndex ω := by
    by_contra! h
    let j := a.exitIndex ω
    have hj : j < n := h
    have hnot := a.head_exitIndex ω
    change ((successor ω)^[j] (((successor ω)^[n] tag.reverse).reverse)).head ∉ inside at hnot
    rw [reverse_iterate_from_cut ω tag.reverse n j hj.le, Dart.head_reverse] at hnot
    exact hnot (htailIn _ (by omega) (by omega))
  have hi : n < (a.trace ω).length := by simp only [CutStub.trace_length]; omega
  have hd : (a.trace ω)[n]'hi = tag := by
    rw [a.trace_getElem]
    change (successor ω)^[n] (((successor ω)^[n] tag.reverse).reverse) = tag
    rw [reverse_iterate_from_cut ω tag.reverse n n le_rfl, Nat.sub_self, iterate_zero_apply,
      Dart.reverse_reverse]
  exact ⟨a, hd ▸ List.getElem_mem hi⟩

/-- An interior tag absent from all terminal paths belongs to a circuit
entirely confined to the finite cut. -/
theorem circuit_of_missing_terminal_tag {inside : Finset Vertex}
    (ω : Config) (tag : Dart) (ht : tag.tail ∈ inside) (hh : tag.head ∈ inside)
    (hlost : ¬ ∃ stub : CutStub inside, ∃ d ∈ stub.trace ω, d.bond = tag.bond) :
    Periodic ω tag ∧ ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside := by
  classical
  have hHead (i : ℕ) : ((successor ω)^[i] tag).head ∈ inside := by
    by_contra hn
    have ⟨a, ha⟩ := terminal_contains_tag_of_reverse_exit ω tag.reverse
      (show tag.reverse.tail ∈ inside from hh) ⟨i, by simpa using hn⟩
    exact hlost ⟨a, tag.reverse, ha, Dart.bond_reverse tag⟩
  have hTail (i : ℕ) : ((successor ω)^[i] tag).tail ∈ inside := by
    cases i with
    | zero => exact ht
    | succ i =>
      rw [iterate_succ_apply', successor_tail]
      exact hHead i
  have hp : Periodic ω tag := (periodic_iff_finite_forwardOrbit ω tag).mpr
    ((finite_darts_of_tails inside).subset (by rintro _ ⟨i, rfl⟩; exact hTail i))
  refine ⟨hp, ?_⟩
  intro d hd
  obtain ⟨i, rfl⟩ := (mem_circuitTrace_iff hp).mp hd
  exact ⟨hHead i, hTail i⟩


/-- Restrict a terminal path to a smaller cut. If a marked interval stays
entirely inside the smaller cut, both marked darts lie in order on its
actual terminal arc. -/
theorem terminal_marked_interval_in_restricted_cut {inside outer : Finset Vertex}
    (hsub : inside ⊆ outer) (a : CutStub outer) (ω : Config) (i j : ℕ)
    (hij : i < j)
    (hinside : ∀ k, i ≤ k → k ≤ j →
      ((successor ω)^[k] a.dart).tail ∈ inside ∧ ((successor ω)^[k] a.dart).head ∈ inside) :
    ∃ b : CutStub inside, ∃ lead middle tail : List Dart,
      b.trace ω = lead ++ (((successor ω)^[i] a.dart) :: middle) ++ ((successor ω)^[j] a.dart) :: tail := by
  let F := successor ω
  let tag := F^[i] a.dart
  have hExit : ∃ n : ℕ, (F^[n] tag.reverse).head ∉ inside := by
    refine ⟨i, ?_⟩
    change (F^[i] ((F^[i] a.dart).reverse)).head ∉ inside
    rw [reverse_iterate_from_cut ω a.dart i i (Nat.le_refl i), Nat.sub_self, iterate_zero_apply, Dart.head_reverse]
    exact fun h ↦ a.tail_outside (hsub h)
  obtain ⟨b, hb⟩ := terminal_contains_tag_of_reverse_exit ω tag (hinside i (Nat.le_refl i) hij.le).1 hExit
  obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hb
  rw [b.trace_getElem] at hEq
  have hk' : k ≤ b.exitIndex ω := by simpa using hk
  let finish := (j-i) + k
  have hshift (n : ℕ) : F^[n+k] b.dart = F^[n+i] a.dart := by
    rw [iterate_add_apply, iterate_add_apply, hEq]
  have hfinish : finish ≤ b.exitIndex ω := by
    by_contra! he
    let m := b.exitIndex ω-k
    have hm : m + k = b.exitIndex ω := Nat.sub_add_cancel hk'
    have hj : m + i ≤ j := by dsimp [finish, m] at he ⊢; omega
    have h := (hinside (m+i) (by omega) hj).2
    change (F^[m+i] a.dart).head ∈ inside at h
    rw [← hshift m, hm] at h
    exact b.head_exitIndex ω h
  let l := b.trace ω
  have hkl : k < l.length := hk
  have hfl : finish < l.length := by
    change finish < (b.trace ω).length
    rw [CutStub.trace_length]
    omega
  have hstep : k + 1 ≤ finish := by dsimp [finish]; omega
  have hp₁ : l[k] = F^[i] a.dart := by rw [b.trace_getElem]; exact hEq
  have hp₂ : l[finish] = F^[j] a.dart := by
    rw [b.trace_getElem]
    change F^[(j-i)+k] b.dart = F^[j] a.dart
    rw [hshift, Nat.sub_add_cancel hij.le]
  refine ⟨b, l.take k, (l.drop (k+1)).take (finish-(k+1)), l.drop (finish+1), ?_⟩
  change l = l.take k ++ (F^[i] a.dart :: (l.drop (k+1)).take (finish-(k+1))) ++
    F^[j] a.dart :: l.drop (finish+1)
  calc
    l = l.take k ++ l.drop k := (List.take_append_drop _ _).symm
    _ = l.take k ++ F^[i] a.dart :: l.drop (k+1) := by rw [List.drop_eq_getElem_cons hkl, hp₁]
    _ = _ := by
      have he := (List.take_append_drop (finish-(k+1)) (l.drop (k+1))).symm
      rw [List.drop_drop, Nat.add_sub_of_le hstep, List.drop_eq_getElem_cons hfl, hp₂] at he
      conv_lhs => rw [he]
      simp [List.append_assoc]

end Lorentz.Geometry
