module

public import Lorentz.UniqueRay.Retention
public import Lorentz.SpanPiece

@[expose] public section

namespace Lorentz.UniqueRay

private def pastReach (ω : Config) (e : Dart) (cut : ℤ) : ℕ → Set ℤ
  | 0 => {cut}
  | n + 1 => ⋃ i ∈ pastReach ω e cut n, {j | PastStep ω e i j}

private theorem finite_pastReach {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (cut : ℤ) (n : ℕ) : (pastReach ω e cut n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact ih.biUnion (fun i _ ↦ finite_pastStep he i)

private theorem getElem_mem_pastReach {ω : Config} {e : Dart} {cut : ℤ} {rest : List ℤ}
    (h : (cut :: rest).IsChain (PastStep ω e)) {i : ℕ} (hi : i < (cut :: rest).length) :
    (cut :: rest)[i] ∈ pastReach ω e cut i := by
  induction i with
  | zero => simp [pastReach]
  | succ i ih =>
    exact Set.mem_iUnion.mpr ⟨(cut :: rest)[i], Set.mem_iUnion.mpr
      ⟨ih (by omega), List.isChain_iff_getElem.mp h i hi⟩⟩

/-- Local contact caps in growing squares give a global retention. Finite
branching makes all possible initial segments of a fixed length fit
inside one square, regardless of how far later omissions reach. -/
theorem countedPastStep_of_expanding_caps {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (shared : Set Vertex) (cap : ℕ) (cut : ℤ)
    (hlocal : ∀ n : ℕ, ∃ (rest : List ℤ) (U : Finset Vertex),
      n ≤ rest.length ∧ U.card ≤ cap ∧ (cut :: rest).IsChain (PastStep ω e) ∧
      ∀ j ∈ cut :: rest, (orbit ω e j).tail ∈ shared →
        (orbit ω e j).tail ∈ square 0 n → (orbit ω e j).tail ∈ U) :
    (addRetentionContact ω e shared ∅ cut).card ≤ cap ∧
      ∀ n, CanWalk (CountedPastStep ω e shared cap) n
        (cut, addRetentionContact ω e shared ∅ cut) := by
  classical
  have hprefix (m : ℕ) : ∃ (rest : List ℤ) (U : Finset Vertex),
      m ≤ rest.length ∧ U.card ≤ cap ∧ (cut :: rest).IsChain (PastStep ω e) ∧
      ∀ j ∈ cut :: rest, (orbit ω e j).tail ∈ shared → (orbit ω e j).tail ∈ U := by
    let times := ⋃ i ∈ (↑(Finset.range (m + 1)) : Set ℕ), pastReach ω e cut i
    have ht : times.Finite := (Finset.range (m + 1)).finite_toSet.biUnion
      (fun i _ ↦ finite_pastReach he cut i)
    let radius := ht.toFinset.sup (fun t ↦ (Geometry.supRadius 0 (orbit ω e t).tail).toNat)
    set n := max m radius
    obtain ⟨rest, U, hlen, hU, hchain, hcap⟩ := hlocal n
    have hm : m ≤ rest.length := (le_max_left _ _).trans hlen
    let short := rest.take m
    have hshort : cut :: short = (cut :: rest).take (m + 1) := by simp [short]
    refine ⟨short, U, by simp [short, hm], hU, ?_, ?_⟩
    · rw [hshort]
      exact hchain.prefix (List.take_prefix _ _)
    · intro j hj hs
      have hj' : j ∈ cut :: rest := (List.take_sublist (m + 1) (cut :: rest)).subset (hshort ▸ hj)
      refine hcap j hj' hs ?_
      rw [← Geometry.supRadius_le_iff_mem_square]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hshort ▸ hj)
      have hi' : i < (cut :: rest).length := by
        simp only [List.length_take] at hi
        omega
      have hget' : (cut :: rest)[i] = j := by
        simpa only [List.getElem_take] using hget
      have hjTime : j ∈ times := by
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.mem_coe, Finset.mem_range]
          simp only [List.length_take] at hi
          omega
        · rw [← hget']
          exact getElem_mem_pastReach hchain hi'
      have hbound : (Geometry.supRadius 0 (orbit ω e j).tail).toNat ≤ radius :=
        Finset.le_sup (f := fun t ↦ (Geometry.supRadius 0 (orbit ω e t).tail).toNat)
          (ht.mem_toFinset.mpr hjTime)
      have hnr := le_max_right m radius
      omega
  have hExt (n : ℕ) : CanWalk (CountedPastStep ω e shared cap) n
      (cut, addRetentionContact ω e shared ∅ cut) := by
    obtain ⟨rest, U, hlen, hU, hchain, hcap⟩ := hprefix n
    exact CanWalk.of_le hlen (canWalk_countedPastStep_of_isChain hU hchain hcap)
  obtain ⟨_, U, _, hU, _, hcap⟩ := hprefix 0
  have hinit : (addRetentionContact ω e shared ∅ cut).card ≤ cap := by
    apply le_trans _ hU
    apply Finset.card_le_card
    by_cases h : (orbit ω e cut).tail ∈ shared
    · simpa [addRetentionContact, h] using hcap cut (by simp) h
    · simp [addRetentionContact, h]
  exact ⟨hinit, hExt⟩

theorem exists_past_retention_of_expanding_caps {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (shared : Set Vertex) (cap : ℕ) (cut : ℤ)
    (hlocal : ∀ n : ℕ, ∃ (rest : List ℤ) (U : Finset Vertex),
      n ≤ rest.length ∧ U.card ≤ cap ∧ (cut :: rest).IsChain (PastStep ω e) ∧
      ∀ j ∈ cut :: rest, (orbit ω e j).tail ∈ shared →
        (orbit ω e j).tail ∈ square 0 n → (orbit ω e j).tail ∈ U) :
    ∃ (path : ℕ → ℤ) (U : Finset Vertex), path 0 = cut ∧ U.card ≤ cap ∧
      (∀ n, PastStep ω e (path n) (path (n + 1))) ∧
      (∀ n, (orbit ω e (path n)).tail ∈ shared → (orbit ω e (path n)).tail ∈ U) := by
  obtain ⟨hinit, hExt⟩ := countedPastStep_of_expanding_caps he shared cap cut hlocal
  exact exists_past_retention_with_contact_cap he shared cap cut hinit hExt

end Lorentz.UniqueRay
