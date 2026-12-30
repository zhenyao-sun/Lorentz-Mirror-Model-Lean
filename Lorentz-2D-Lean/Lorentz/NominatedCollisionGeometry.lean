module

public import Lorentz.ArmCollisionSums
public import Lorentz.SupportingCollision

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Surgery Geometry Function

theorem touches_readSites {inside : Finset Vertex} (ω : Config) (a : CutStub inside)
    {x : Vertex} (hx : x ∈ inside) (h : touches x (a.trace ω)) : x ∈ a.readSites ω := by
  obtain ⟨d, hd, hhead | htail⟩ := h
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
    have hi' : i ≤ a.exitIndex ω := by simpa using hi
    have hne : i ≠ a.exitIndex ω := by
      intro hEq
      subst i
      rw [a.trace_getElem] at he
      exact a.head_exitIndex ω (by rwa [he, hhead])
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (lt_of_le_of_ne hi' hne), ?_⟩
    rw [a.trace_getElem] at he
    exact (congrArg Dart.head he).trans hhead
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
    rw [a.trace_getElem] at he
    cases i with
    | zero => exact (a.tail_outside (by simpa [← htail, ← he] using hx)).elim
    | succ i =>
      have hi' : i < a.exitIndex ω := by
        have : i + 1 ≤ a.exitIndex ω := by simpa using hi
        omega
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', ?_⟩
      rw [iterate_succ_apply'] at he
      rw [← successor_tail ω, he, htail]

/-- The marked middle trace uses actual outgoing darts at both nominated
vertices. Its order is the order in the terminal trace, with no
assumption that either vertex has only one visit. -/
structure NominatedArcSegment {inside : Finset Vertex} (ω : Config)
    (arc : CutStub inside) (x y : Vertex) where
  first : Dart
  second : Dart
  lead : List Dart
  middle : List Dart
  rest : List Dart
  split : arc.trace ω = lead ++ (first :: middle) ++ second :: rest
  endpoints : first.tail = x ∧ second.tail = y ∨ first.tail = y ∧ second.tail = x

private theorem sorted_segment_of_reads {inside : Finset Vertex} (ω : Config)
    (arc : CutStub inside) {x y : Vertex} {i j : ℕ}
    (hi : i < arc.exitIndex ω) (hj : j < arc.exitIndex ω) (hij : i < j)
    (hx : ((successor ω)^[i] arc.dart).head = x)
    (hy : ((successor ω)^[j] arc.dart).head = y) :
    ∃ S : NominatedArcSegment ω arc x y, S.first.tail = x ∧ S.second.tail = y := by
  let l := arc.trace ω
  have hfirst : i + 1 < l.length := by change i + 1 < (arc.trace ω).length; simp; omega
  have hlast : j + 1 < l.length := by change j + 1 < (arc.trace ω).length; simp; omega
  let a := l[i + 1]
  let b := l[j + 1]
  have ha : a.tail = x := by
    dsimp [a, l]
    rw [arc.trace_getElem, iterate_succ_apply', successor_tail, hx]
  have hb : b.tail = y := by
    dsimp [b, l]
    rw [arc.trace_getElem, iterate_succ_apply', successor_tail, hy]
  let tail := l.drop (i + 2)
  have ht : j - (i + 1) < tail.length := by simp [tail, List.length_drop]; omega
  have he : tail[j - (i + 1)] = b := by
    rw [show tail[j - (i + 1)] = l[i + 2 + (j - (i + 1))] from List.getElem_drop]
    have hidx : i + 2 + (j - (i + 1)) = j + 1 := by omega
    simp [b, hidx]
  have hsplit : tail = tail.take (j - (i + 1)) ++ b :: tail.drop (j - (i + 1) + 1) := by
    conv_lhs => rw [← List.take_append_drop (j - (i + 1)) tail]
    rw [List.drop_eq_getElem_cons ht, he]
  have hfull : arc.trace ω = l.take (i + 1) ++ (a :: tail.take (j - (i + 1))) ++
      b :: tail.drop (j - (i + 1) + 1) := by
    change l = _
    conv_lhs => rw [← List.take_append_drop (i + 1) l]
    rw [List.drop_eq_getElem_cons hfirst]
    change _ ++ a :: tail = _
    conv_lhs => rw [hsplit]
    simp [List.append_assoc]
  exact ⟨⟨a, b, l.take (i + 1), tail.take (j - (i + 1)), tail.drop (j - (i + 1) + 1),
    hfull, Or.inl ⟨ha, hb⟩⟩, ha, hb⟩

theorem exists_nominatedArcSegment {inside : Finset Vertex} (ω : Config)
    (arc : CutStub inside) {x y : Vertex} (hx : x ∈ inside) (hy : y ∈ inside) (hne : x ≠ y)
    (ha : touches x (arc.trace ω)) (hb : touches y (arc.trace ω)) :
    Nonempty (NominatedArcSegment ω arc x y) := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (touches_readSites ω arc hx ha)
  obtain ⟨j, hj, hf⟩ := Finset.mem_image.mp (touches_readSites ω arc hy hb)
  have hij : i ≠ j := fun h ↦ hne (he.symm.trans (h ▸ hf))
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨S, _, _⟩ := sorted_segment_of_reads ω arc (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) h he hf
    exact ⟨S⟩
  · obtain ⟨S, h₁, h₂⟩ := sorted_segment_of_reads ω arc (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hi) h hf he
    exact ⟨⟨S.first, S.second, S.lead, S.middle, S.rest, S.split, Or.inr ⟨h₁, h₂⟩⟩⟩

/-- The candidate list reads the two recorded vertices and the line.
All physical port orientations are accounted for in one constant. -/
noncomputable def twoNomineeCandidates (cut : Finset Vertex) (output : Config)
    (x y : Vertex) : Finset Config := by
  classical
  exact (Finset.univ : Finset (Direction × Direction)).biUnion fun p ↦
    unorderedArcCandidatesAtLine cut output ⟨x, p.1⟩ ⟨y, p.2⟩

theorem twoNomineeCandidates_card_le (cut : Finset Vertex) (output : Config) (x y : Vertex) :
    (twoNomineeCandidates cut output x y).card ≤ 256 := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ p : Direction × Direction, (unorderedArcCandidatesAtLine cut output
      ⟨x, p.1⟩ ⟨y, p.2⟩).card ≤ ∑ _ : Direction × Direction, (16 : ℕ) :=
        Finset.sum_le_sum fun _ _ ↦ unorderedArcCandidatesAtLine_card_le _ _ _ _
    _ = 256 := by decide

/-- Actual supporting returns lying off both protected tiles produce
distinct physical switches with the required nomination-only inverse. -/
theorem nominated_collision_switches {ω : Config} {cut protect sites : Finset Vertex}
    {a b : Dart} {x y : Vertex} (hcut : cut ⊆ sites)
    (hends : a.tail = x ∧ b.tail = y ∨ a.tail = y ∧ b.tail = x)
    (supply : TaggedArcLineSupply cut protect ω a b) :
    ∃ contacts : Finset sites, contacts.card = supply.returns.card ∧
      ∀ z ∈ contacts, z.val ∉ protect ∧ ∃ p : Pairing, p ≠ ω z.val ∧
        ω ∈ twoNomineeCandidates cut (switch ω z.val p) x y := by
  classical
  obtain ⟨C, hcard, hs⟩ := supply.switches hcut
  refine ⟨C, hcard, fun z hz ↦ ?_⟩
  obtain ⟨hmiss, p, hp, hback⟩ := hs z hz
  refine ⟨hmiss, p, hp, ?_⟩
  rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine Finset.mem_biUnion.mpr ⟨(a.direction, b.direction), Finset.mem_univ _, ?_⟩
    exact Finset.mem_union.mpr (Or.inl (by simpa [← ha, ← hb] using hback))
  · refine Finset.mem_biUnion.mpr ⟨(b.direction, a.direction), Finset.mem_univ _, ?_⟩
    exact Finset.mem_union.mpr (Or.inr (by simpa [← ha, ← hb] using hback))

end Lorentz.ArmCollisionSums
