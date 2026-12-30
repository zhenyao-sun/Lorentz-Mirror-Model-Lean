module

public import Lorentz.Transport.DepthCharge

@[expose] public section

namespace Lorentz.Transport

open Exposure Function

variable {inside active : Finset Vertex}

theorem spliceInterior_erase_mem_iff {x y : Vertex} (hx : x ∈ inside) :
    y ∈ spliceInterior inside (active.erase x) ↔ y ∈ spliceInterior inside active ∨ y = x := by
  classical
  simp only [spliceInterior, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨hin,hnot⟩
    by_cases he : y = x
    · exact Or.inr he
    · exact Or.inl ⟨hin, fun h ↦ hnot ⟨he,h⟩⟩
  · rintro (⟨hin,hnot⟩ | rfl)
    · exact ⟨hin, fun h ↦ hnot h.2⟩
    · exact ⟨hx, fun h ↦ h.1 rfl⟩

/-- An old incidence with a surviving tail keeps its directed physical
bond after one active vertex is removed. -/
noncomputable def survivingWireEnd (x : Vertex) (a : WireEnd inside active)
    (htail : a.dart.tail ≠ x) : WireEnd inside (active.erase x) := by
  classical
  exact ⟨a.dart, fun h ↦ a.atStop ((spliceInterior_erase_mem_iff_of_ne htail).mp h), a.crossesOrInside⟩
where
  spliceInterior_erase_mem_iff_of_ne {x y : Vertex} (hn : y ≠ x) :
      y ∈ spliceInterior inside (active.erase x) ↔ y ∈ spliceInterior inside active := by
    simp [spliceInterior, Finset.mem_sdiff, Finset.mem_erase, hn]

private theorem exists_wireStopIndex (η : Config) (a : WireEnd inside active) :
    ∃ k : ℕ, (∀ j < k, ((successor η)^[j] a.dart).head ∈ spliceInterior inside active) ∧
      a.lastDart η = (successor η)^[k] a.dart := by
  classical
  by_cases hi : a.dart.head ∈ spliceInterior inside active
  · let s : CutStub (spliceInterior inside active) := ⟨a.dart, hi, a.atStop⟩
    exact ⟨s.exitIndex η, fun _ hj ↦ s.head_before_exitIndex η hj, by simp [WireEnd.lastDart, hi, s]⟩
  · exact ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim, by simp [WireEnd.lastDart, hi]⟩

private theorem lastDart_of_firstStoppedHead (η : Config) (a : WireEnd inside active) (k : ℕ)
    (hbefore : ∀ j < k, ((successor η)^[j] a.dart).head ∈ spliceInterior inside active)
    (hstop : ((successor η)^[k] a.dart).head ∉ spliceInterior inside active) :
    a.lastDart η = (successor η)^[k] a.dart := by
  obtain ⟨l, hl, he⟩ := exists_wireStopIndex η a
  have h₁ : l ≤ k := le_of_not_gt (fun h ↦ hstop (hl k h))
  have h₂ : k ≤ l := le_of_not_gt (fun h ↦ a.lastDart_head_stop η (he.symm ▸ hbefore l h))
  rwa [le_antisymm h₁ h₂] at he

/-- Untouched physical ordinary wires are preserved under local removal.
Only an old wire ending at the removed site needs a splice. -/
theorem survivingWireEnd_last_eq (η : Config) (x : Vertex) (hx : x ∈ inside)
    (a : WireEnd inside active) (htail : a.dart.tail ≠ x) (hhead : (a.lastDart η).head ≠ x) :
    (survivingWireEnd x a htail).lastDart η = a.lastDart η := by
  classical
  obtain ⟨k, hk, he⟩ := exists_wireStopIndex η a
  rw [he]
  refine lastDart_of_firstStoppedHead η _ k
    (fun j hj ↦ (spliceInterior_erase_mem_iff hx).2 (Or.inl (hk j hj))) ?_
  change ((successor η)^[k] a.dart).head ∉ spliceInterior inside (active.erase x)
  rw [spliceInterior_erase_mem_iff hx, ← he]
  exact fun h ↦ h.elim (a.lastDart_head_stop η) hhead

/-- At one actual removal, two old wires with surviving outer ends
concatenate through the pairing at the removed vertex. The proof stops at
the first surviving active or terminal endpoint. -/
theorem survivingWireEnd_last_splice (η : Config) (x : Vertex) (hx : x ∈ inside)
    (a b : WireEnd inside active) (htail : a.dart.tail ≠ x)
    (hmid : (a.lastDart η).head = x) (hnext : b.dart = successor η (a.lastDart η))
    (hhead : (b.lastDart η).head ≠ x) :
    (survivingWireEnd x a htail).lastDart η = b.lastDart η := by
  classical
  obtain ⟨k, hk, he⟩ := exists_wireStopIndex η a
  obtain ⟨l, hl, hf⟩ := exists_wireStopIndex η b
  have hthread (j : ℕ) : (successor η)^[j] b.dart = (successor η)^[j + (k+1)] a.dart := by
    rw [hnext, he, iterate_add_apply, iterate_succ_apply' (successor η) k a.dart]
  rw [hf, hthread]
  refine lastDart_of_firstStoppedHead η _ (l + (k+1)) ?_ ?_
  · intro j hj
    apply (spliceInterior_erase_mem_iff hx).2
    by_cases hjk : j < k
    · exact Or.inl (hk j hjk)
    · by_cases heq : j = k
      · right
        change ((successor η)^[j] a.dart).head = x
        rwa [heq, ← he]
      · left
        change ((successor η)^[j] a.dart).head ∈ spliceInterior inside active
        rw [← Nat.sub_add_cancel (show k+1 ≤ j by omega), ← hthread]
        exact hl _ (by omega)
  · change ((successor η)^[l + (k+1)] a.dart).head ∉ spliceInterior inside (active.erase x)
    rw [spliceInterior_erase_mem_iff hx, ← hthread, ← hf]
    exact fun h ↦ h.elim (b.lastDart_head_stop η) hhead

/-- An old loop from the deleted vertex back to itself is traversed
between the two surviving spokes. All three pieces are followed before
the first surviving endpoint. -/
theorem survivingWireEnd_last_splice_loop (η : Config) (x : Vertex) (hx : x ∈ inside)
    (a b c : WireEnd inside active) (htail : a.dart.tail ≠ x)
    (hab : (a.lastDart η).head = x) (hb : b.dart = successor η (a.lastDart η))
    (hbc : (b.lastDart η).head = x) (hc : c.dart = successor η (b.lastDart η))
    (hend : (c.lastDart η).head ≠ x) :
    (survivingWireEnd x a htail).lastDart η = c.lastDart η := by
  obtain ⟨ka, hka, ha⟩ := exists_wireStopIndex η a
  obtain ⟨kb, hkb, hbLast⟩ := exists_wireStopIndex η b
  obtain ⟨kc, hkc, hcLast⟩ := exists_wireStopIndex η c
  have habOrbit (j : ℕ) : (successor η)^[j] b.dart = (successor η)^[j + (ka+1)] a.dart := by
    rw [hb, ha, iterate_add_apply, iterate_succ_apply' (successor η) ka a.dart]
  have hbcOrbit (j : ℕ) : (successor η)^[j] c.dart = (successor η)^[j + (kb+1)] b.dart := by
    rw [hc, hbLast, iterate_add_apply, iterate_succ_apply' (successor η) kb b.dart]
  have hcOrbit (j : ℕ) :
      (successor η)^[j] c.dart = (successor η)^[j + (kb+1) + (ka+1)] a.dart :=
    (hbcOrbit j).trans (habOrbit _)
  rw [hcLast, hcOrbit]
  refine lastDart_of_firstStoppedHead η _ (kc + (kb+1) + (ka+1)) ?_ ?_
  · intro j hj
    apply (spliceInterior_erase_mem_iff hx).mpr
    by_cases hja : j < ka
    · exact Or.inl (hka j hja)
    by_cases heq : j = ka
    · right
      change ((successor η)^[j] a.dart).head = x
      rwa [heq, ← ha]
    have hja' : ka+1 ≤ j := by omega
    let l := j - (ka+1)
    have hl : j = l + (ka+1) := (Nat.sub_add_cancel hja').symm
    change ((successor η)^[j] a.dart).head ∈ spliceInterior inside active ∨
      ((successor η)^[j] a.dart).head = x
    rw [hl, ← habOrbit]
    by_cases hjb : l < kb
    · exact Or.inl (hkb l hjb)
    by_cases heq : l = kb
    · exact Or.inr (by rwa [heq, ← hbLast])
    have hjb' : kb+1 ≤ l := by omega
    rw [← Nat.sub_add_cancel hjb', ← hbcOrbit]
    exact Or.inl (hkc _ (by omega))
  · change ((successor η)^[kc + (kb+1) + (ka+1)] a.dart).head ∉
      spliceInterior inside (active.erase x)
    rw [spliceInterior_erase_mem_iff hx, ← hcOrbit, ← hcLast]
    exact fun h ↦ h.elim (c.lastDart_head_stop η) hend

/-- The unchanged physical endpoint map holds on the entire surviving
common part of the next energy graph. -/
theorem survivingWireEnd_other_eq (η : Config) (x : Vertex) (hx : x ∈ inside)
    (a : WireEnd inside active) (htail : a.dart.tail ≠ x) (hhead : (a.lastDart η).head ≠ x) :
    (survivingWireEnd x a htail).other η = survivingWireEnd x (a.other η) hhead := by
  apply WireEnd.dart_injective
  exact congrArg Dart.reverse (survivingWireEnd_last_eq η x hx a htail hhead)

theorem survivingWireEnd_other_splice (η : Config) (x : Vertex) (hx : x ∈ inside)
    (a b : WireEnd inside active) (htail : a.dart.tail ≠ x)
    (hmid : (a.lastDart η).head = x) (hnext : b.dart = successor η (a.lastDart η))
    (hhead : (b.lastDart η).head ≠ x) :
    (survivingWireEnd x a htail).other η = survivingWireEnd x (b.other η) hhead := by
  apply WireEnd.dart_injective
  exact congrArg Dart.reverse (survivingWireEnd_last_splice η x hx a b htail hmid hnext hhead)

end Lorentz.Transport
