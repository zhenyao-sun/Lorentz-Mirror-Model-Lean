module

public import Lorentz.UniqueRay.TagLoss
public import Lorentz.UniqueRay.RetentionLimit

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

theorem PastStep.tail_eq_previous_head {ω : Config} {e : Dart} {i j : ℤ}
    (h : PastStep ω e i j) : (orbit ω e i).tail = (orbit ω e j).head := by
  rw [← successor_tail ω, ← orbit_add_one]
  rcases h with rfl | ⟨k, _, hk, rfl⟩
  · rw [sub_add_cancel]
  · rw [sub_add_cancel]
    exact hk.symm

/-- A surviving mark with a sufficiently early unflagged tail supplies
a long finite past retention. Its contact cap adds at most the marked
vertex and the last vertex of the finite retained walk. -/
theorem finite_retention_of_survivingPast (sites : Finset Vertex) (e : Dart)
    (ω : FlaggedConfig) {lo hi : ℤ} {n k : ℕ}
    (hlo : lo + (n : ℤ) < 1) (hhi : 1 ≤ hi)
    (hEarly : ∀ j ≤ lo + (n : ℤ), (orbit (flaggedPhysical ω) e j).tail ∉ sites)
    (hcap : (retainedPastContacts sites e lo 1 ω).card ≤ k)
    (hmark : orbitVisit (flaggedPhysical ω) e 1 ∈
      sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi)) :
    ∃ (rest : List ℤ) (U : Finset Vertex), n ≤ rest.length ∧ U.card ≤ k + 2 ∧
      ((0 : ℤ) :: rest).IsChain (PastStep (flaggedPhysical ω) e) ∧
      ∀ j ∈ (0 : ℤ) :: rest, meetsFuture (flaggedPhysical ω) e 2 (orbit (flaggedPhysical ω) e j).tail →
        (orbit (flaggedPhysical ω) e j).tail ∈ sites →
        (orbit (flaggedPhysical ω) e j).tail ∈ U := by
  let φ := flaggedPhysical ω
  let flags := flagsIn sites ω
  let visits := sparseErase flags (windowVisits φ e lo 1)
  let times := visits.reverse.map (fun a ↦ a.1 - 1)
  let shared := retainedPastContacts sites e lo 1 ω
  have hlen1 : lo ≤ 1 := by omega
  obtain ⟨older, ho⟩ := mark_survives_past_stack_head hlen1 hhi hmark
  have htimes : times = 0 :: older.map (fun a ↦ a.1 - 1) := by
    simp only [times, visits, sparseErase, Surgery.erase, List.reverse_reverse]
    rw [show Surgery.eraseFrom (flagKey flags) [] (windowVisits φ e lo 1) =
      orbitVisit φ e 1 :: older from ho]
    simp [orbitVisit]
  let rest := older.map fun a : Visit ↦ a.1 - 1
  have hTimes : times = 0 :: rest := htimes
  have hchain : times.IsChain (PastStep φ e) := erased_window_isChain_pastStep φ e lo 1 flags
  have htimeNonempty : times ≠ [] := by rw [hTimes]; simp
  have hlocalEarly : ∀ j ≤ lo + (n : ℤ), (orbit φ e j).tail ∉ flags :=
    fun j hj hf ↦ hEarly j hj (Finset.filter_subset _ _ hf)
  let before := windowVisits φ e lo (lo + (n : ℤ))
  let later := windowVisits φ e (lo + (n : ℤ) + 1) 1
  have hsplit : windowVisits φ e lo 1 = before ++ later :=
    windowVisits_split φ e lo (lo + (n : ℤ)) 1 (by omega) hlo.le
  have hBefore (a : Visit) (ha : a ∈ before) : a.2 ∉ flags := by
    obtain ⟨_, ht, he⟩ := mem_windowVisits.mp ha
    have he' : a.2 = (orbit φ e a.1).tail := congrArg Prod.snd he
    rw [he']
    exact hlocalEarly a.1 ht
  have huniq : (before.map (flagKey flags)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (windowVisits_ordered φ e lo (lo + (n : ℤ))).imp_of_mem
      (fun {a b} ha _ h hEq ↦ hBefore a ha ((flagKey_eq_iff_of_index_ne h.ne).mp hEq).1)
  have hdis : List.Disjoint (later.map (flagKey flags)) (before.map (flagKey flags)) := by
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := List.mem_map.mp hy
    obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hx
    have h₁ : a.1 ≤ lo + (n : ℤ) := (mem_windowVisits.mp ha).2.1
    have h₂ : lo + (n : ℤ) + 1 ≤ b.1 := (mem_windowVisits.mp hb).1
    exact hBefore a ha ((flagKey_eq_iff_of_index_ne (by omega)).mp (hax.trans hbx.symm)).1
  have hv : visits = before ++ sparseErase flags later := by
    change sparseErase flags (windowVisits φ e lo 1) = _
    rw [hsplit]
    have hh := sparseErase_extend_fresh flags before later [] huniq (by simp)
      hdis (by simp [List.Disjoint])
    simpa only [List.append_nil] using hh
  have hBeforeLen : before.length = n + 1 := by
    change (windowVisits φ e lo (lo + (n : ℤ))).length = _
    rw [windowVisits, List.length_map, Finset.length_sort, Int.card_Icc]
    omega
  have hLength : n ≤ rest.length := by
    have h₁ : times.length = visits.length := by simp [times]
    have h₂ : times.length = rest.length + 1 := by simp [hTimes]
    rw [hv, List.length_append, hBeforeLen] at h₁
    omega
  let endIndex := times.getLast htimeNonempty
  let markVertex := (orbit φ e 1).tail
  let U := insert (orbit φ e endIndex).tail (insert markVertex shared)
  have hU : U.card ≤ k + 2 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcap)))
  refine ⟨rest, U, hLength, hU, hTimes ▸ hchain, ?_⟩
  intro j hj hf hs
  have hjTime : j ∈ times := by rwa [hTimes]
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hjTime
  by_cases hnext : i + 1 < times.length
  · have hstep := List.isChain_iff_getElem.mp hchain i hnext
    have hjtail := hstep.tail_eq_previous_head
    have hVisitLen : i + 1 < visits.reverse.length := by simpa [times] using hnext
    let a := visits.reverse[i + 1]'hVisitLen
    have haRev : a ∈ visits.reverse := List.getElem_mem hVisitLen
    have ha : a ∈ visits := List.mem_reverse.mp haRev
    have haInput := mem_windowVisits.mp ((sparseErase_sublist flags _).subset ha)
    have hAt : times[i + 1] = a.1 - 1 := by simp [times, a]
    have hHead : (orbit φ e (a.1 - 1)).head = a.2 := by
      rw [← successor_tail φ, ← orbit_add_one, sub_add_cancel]
      exact (congrArg Prod.snd haInput.2.2).symm
    rw [hAt, hHead] at hjtail
    by_cases hEq : (orbit φ e times[i]).tail = markVertex
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hEq))
    · apply Finset.mem_insert_of_mem (Finset.mem_insert_of_mem _)
      exact Finset.mem_filter.mpr
        ⟨hs, hjtail ▸ List.mem_map_of_mem ha, hEq, hf⟩
  · have hpos : i = times.length - 1 := by omega
    have hLast : times[i] = endIndex := by
      change times[i] = times.getLast htimeNonempty
      rw [List.getLast_eq_getElem]
      congr 1
    exact Finset.mem_insert.mpr (Or.inl (congrArg (fun i ↦ (orbit φ e i).tail) hLast))

end Lorentz.UniqueRay
