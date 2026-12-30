import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic

open Finset

namespace LorentzMirror.Escape.Coefficient

private def consEmbedding (a : ℕ) : List ℕ ↪ List ℕ :=
  ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩

@[simp] private theorem consEmbedding_apply (a : ℕ) (w : List ℕ) :
    consEmbedding a w = a :: w := rfl

/-- Ordered positive lengths with the specified number of runs and total length. -/
def positiveWords : ℕ → ℕ → Finset (List ℕ)
  | 0, s => if s = 0 then {[]} else ∅
  | k + 1, s => (range s).biUnion fun i => (positiveWords k i).map (consEmbedding (s - i))

theorem mem_positiveWords {k s : ℕ} {w : List ℕ} :
    w ∈ positiveWords k s ↔ w.length = k ∧ w.sum = s ∧ ∀ x ∈ w, 0 < x := by
  induction k generalizing s w with
  | zero =>
    by_cases hs : s = 0 <;> simp [positiveWords, hs] <;> aesop
  | succ k ih =>
    simp only [positiveWords, mem_biUnion, mem_range, mem_map, ih, consEmbedding_apply]
    constructor
    · rintro ⟨i, hi, u, ⟨hlen, hsum, hall⟩, rfl⟩
      rw [List.length_cons, List.sum_cons, hlen, hsum, Nat.sub_add_cancel hi.le]
      refine ⟨rfl, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · exact hall _ h
    · cases w with
      | nil => simp
      | cons a u =>
        rintro ⟨hlen, hsum, hall⟩
        have ha := hall a List.mem_cons_self
        have hsu : a + u.sum = s := hsum
        refine ⟨u.sum, by omega, u, ⟨by simpa using hlen, rfl, ?_⟩, ?_⟩
        · exact fun x hx => hall _ (List.mem_cons_of_mem _ hx)
        · rw [show s - u.sum = a by omega]

theorem positiveWords_succ_card (k s : ℕ) :
    (positiveWords (k + 1) s).card = ∑ i ∈ range s, (positiveWords k i).card := by
  change ((range s).biUnion fun i => (positiveWords k i).map (consEmbedding (s - i))).card = _
  rw [card_biUnion]
  · simp
  · intro a ha b hb hab
    change Disjoint ((positiveWords k a).map (consEmbedding (s - a)))
      ((positiveWords k b).map (consEmbedding (s - b)))
    rw [Finset.disjoint_left]
    rintro l h₁ h₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨v, _, heq⟩ := Finset.mem_map.mp h₂
    have he : s - b = s - a := (List.cons.inj (by simpa only [consEmbedding_apply] using heq)).1
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    exact hab (by omega)

private theorem sum_range_choose_previous (s k : ℕ) :
    ∑ i ∈ range s, i.choose k = s.choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Stars and bars for positive compositions, including the case where the
total is too small and the count is zero. -/
theorem positiveWords_card (k m : ℕ) :
    (positiveWords (k + 1) (m + 1)).card = m.choose k := by
  induction k generalizing m with
  | zero =>
    rw [positiveWords_succ_card, sum_range_succ']
    simp [positiveWords]
  | succ k ih =>
    rw [positiveWords_succ_card, sum_range_succ']
    have hzero : positiveWords (k + 1) 0 = ∅ := by simp [positiveWords]
    rw [hzero, card_empty, add_zero]
    simp_rw [ih]
    exact sum_range_choose_previous m k

/-- A signed closing word described by the positions of its positive runs
and the two ordered positive-length lists. The lists have the same total. -/
def closingDescriptions (k l m : ℕ) :
    Finset (Finset (Fin (k + l)) × (List ℕ × List ℕ)) :=
  ((Finset.univ : Finset (Fin (k + l))).powersetCard k).product
    ((positiveWords k m).product (positiveWords l m))

theorem closingDescriptions_card (k l m : ℕ) :
    (closingDescriptions (k + 1) (l + 1) (m + 1)).card =
      (k + 1 + (l + 1)).choose (k + 1) * (m.choose k * m.choose l) := by
  simp [closingDescriptions, positiveWords_card]

/-- The unnormalized product weight of any list of positive run lengths
depends only on its number of runs and total length. -/
theorem positiveWord_product (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) (a h : ℝ) :
    (w.map (fun len => a * h ^ (len - 1))).prod =
      a ^ w.length * h ^ (w.sum - w.length) := by
  have hle (u : List ℕ) : (∀ x ∈ u, 0 < x) → u.length ≤ u.sum := by
    intro hu
    induction u with
    | nil => simp
    | cons x u ih =>
      have hx := hu x List.mem_cons_self
      have ht := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons]
      omega
  induction w with
  | nil => simp
  | cons x u ih =>
    have hx := hw x List.mem_cons_self
    have ht : ∀ y ∈ u, 0 < y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih ht, pow_succ a]
    rw [show x + u.sum - (u.length + 1) = (x - 1) + (u.sum - u.length) by
      have := hle u ht; omega, pow_add]
    ring

/-- Total unweighted closing mass for a fixed sign count and a fixed common
total, prior to the distinct-line and short-window tests. -/
theorem closingDescriptions_weight (k l m : ℕ) (a h : ℝ) :
    ∑ w ∈ closingDescriptions (k + 1) (l + 1) (m + 1),
      ((w.2.1.map (fun len => a * h ^ (len - 1))).prod *
        (w.2.2.map (fun len => a * h ^ (len - 1))).prod) =
      ((k + 1 + (l + 1)).choose (k + 1) * (m.choose k * m.choose l) : ℕ) *
        (a ^ (k + 1) * h ^ (m - k) * (a ^ (l + 1) * h ^ (m - l))) := by
  calc
    _ = ∑ _w ∈ closingDescriptions (k + 1) (l + 1) (m + 1),
        a ^ (k + 1) * h ^ (m - k) * (a ^ (l + 1) * h ^ (m - l)) := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨_, hw⟩ := Finset.mem_product.mp hw
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hw
      obtain ⟨hl₁, hs₁, hp₁⟩ := mem_positiveWords.mp h₁
      obtain ⟨hl₂, hs₂, hp₂⟩ := mem_positiveWords.mp h₂
      simp only [positiveWord_product w.2.1 hp₁, positiveWord_product w.2.2 hp₂,
        hl₁, hl₂, hs₁, hs₂, Nat.add_sub_add_right]
    _ = _ := by rw [Finset.sum_const, closingDescriptions_card, nsmul_eq_mul]

end LorentzMirror.Escape.Coefficient
