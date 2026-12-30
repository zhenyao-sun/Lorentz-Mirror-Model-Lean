module

public import Lorentz.ElongatedPath

@[expose] public section

namespace Lorentz.Geometry

/-- Actual low and high indices of a finite prefix. -/
structure IndexExtrema (y : ℕ → ℝ) (t : ℕ) where
  low : ℕ
  high : ℕ
  low_le : low ≤ t
  high_le : high ≤ t
  isLow : ∀ i ≤ t, y low ≤ y i
  isHigh : ∀ i ≤ t, y i ≤ y high

noncomputable def indexExtrema (y : ℕ → ℝ) (t : ℕ) : IndexExtrema y t := by
  classical
  let S := Finset.range (t + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  apply Classical.choice
  obtain ⟨lo, hlo, hlo'⟩ := S.exists_min_image y hS
  obtain ⟨hi, hhi, hhi'⟩ := S.exists_max_image y hS
  exact ⟨⟨lo, hi, Nat.le_of_lt_succ (Finset.mem_range.mp hlo),
    Nat.le_of_lt_succ (Finset.mem_range.mp hhi),
    fun i h ↦ hlo' i (Finset.mem_range.mpr (by omega)),
    fun i h ↦ hhi' i (Finset.mem_range.mpr (by omega))⟩⟩

/-- A first threshold hit in a real-valued discrete profile overshoots by
at most one step. -/
theorem first_real_hit_overshoot (x : ℕ → ℝ) {level mesh : ℝ}
    (hx : ∀ i, x (i + 1) ≤ x i + mesh) (hmesh : 0 ≤ mesh)
    (hstart : x 0 ≤ level) (hex : ∃ i, level ≤ x i) :
    level ≤ x (Nat.find hex) ∧ x (Nat.find hex) ≤ level + mesh := by
  refine ⟨Nat.find_spec hex, ?_⟩
  rcases ht : Nat.find hex with _ | i
  · exact hstart.trans (le_add_of_nonneg_right hmesh)
  · have hp : x i < level := lt_of_not_ge (Nat.find_min hex (by rw [ht]; omega))
    exact (hx i).trans (add_le_add_left hp.le mesh)

/-- Discrete elongation dichotomy. Consecutive depth levels are spaced by
4δ, leaving one δ for mesh overshoot. The bad pieces have disjoint whole-dart
time intervals and vertical endpoint displacement greater than 1/16. -/
theorem lattice_elongated_or_disjoint_vertical_pieces (x y : ℕ → ℝ) (N : ℕ)
    (h₀ : x 0 = 0) (hN : x N = 1)
    (hlens : ∀ i ≤ N, InUnitLens (x i) (y i))
    (δ mesh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000) (hm : 0 ≤ mesh) (hm' : mesh ≤ δ)
    (hstep : ∀ i, x (i + 1) ≤ x i + mesh)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    (∃ t ≤ N, ∃ E : IndexExtrema y t,
      (999 / 1000 : ℝ) ≤ x t ∧ (∀ i ≤ t, x i ≤ x t) ∧
      elongated δ (x t) (y E.high - y E.low)) ∨
    ∃ (hit : Fin (m + 1) → ℕ) (last : Fin m → ℕ), StrictMono hit ∧
      (∀ i, hit i ≤ N) ∧
      ∀ i : Fin m, hit i.castSucc < last i ∧ last i ≤ hit i.succ ∧
        (1 / 16 : ℝ) < |y (last i) - y (hit i.castSucc)| := by
  classical
  let level (i : Fin (m + 1)) : ℝ := 999 / 1000 + 4 * (i.val : ℝ) * δ
  have hlevel (i : Fin (m + 1)) : (999 / 1000 : ℝ) ≤ level i ∧ level i ≤ 1 := by
    have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · dsimp [level]
      nlinarith only [mul_le_mul_of_nonneg_right hi hδ.le, hcount]
  have hex (i : Fin (m + 1)) : ∃ j, level i ≤ x j := ⟨N, hN ▸ (hlevel i).2⟩
  let hit (i : Fin (m + 1)) := Nat.find (hex i)
  have hhit (i : Fin (m + 1)) : level i ≤ x (hit i) ∧ x (hit i) ≤ level i + mesh :=
    first_real_hit_overshoot x hstep hm (by rw [h₀]; linarith [(hlevel i).1]) (hex i)
  have hbefore (i : Fin (m + 1)) (j : ℕ) (hj : j < hit i) : x j < level i :=
    lt_of_not_ge (Nat.find_min (hex i) hj)
  have hbound (i : Fin (m + 1)) : hit i ≤ N := Nat.find_min' (hex i) (hN ▸ (hlevel i).2)
  have hgap {i j : Fin (m + 1)} (hij : i < j) : x (hit i) + 3 * δ ≤ x (hit j) := by
    have hn : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hd : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_right hd hδ.le
    have h₁ := (hhit i).2
    have h₂ := (hhit j).1
    dsimp [level] at h₁ h₂
    linarith
  have hmono : StrictMono hit := by
    intro i j hij
    have hj : level i ≤ x (hit j) := by linarith [(hhit i).1, hgap hij]
    have hle : hit i ≤ hit j := Nat.find_min' (hex i) hj
    refine lt_of_le_of_ne hle ?_
    intro he
    have h := hgap hij
    rw [he] at h
    linarith
  let E (i : Fin (m + 1)) := indexExtrema y (hit i)
  by_cases hgood : ∃ i, elongated δ (x (hit i)) (y (E i).high - y (E i).low)
  · obtain ⟨i, hi⟩ := hgood
    refine Or.inl ⟨hit i, hbound i, E i, (hlevel i).1.trans (hhit i).1, ?_, hi⟩
    intro j hj
    rcases hj.eq_or_lt with he | hlt
    · rw [he]
    · exact (hbefore i j hlt).le.trans (hhit i).1
  · push Not at hgood
    have hbands (i : Fin (m + 1)) :
        x (hit i) / (1 + δ) ≤ y (E i).high - y (E i).low ∧
        y (E i).high - y (E i).low ≤ (1 + δ) * x (hit i) := by
      have hi := hgood i
      unfold elongated at hi
      push Not at hi
      exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith [hi.1]), hi.2⟩
    have hpiece (i : Fin m) : ∃ j, hit i.castSucc < j ∧ j ≤ hit i.succ ∧
        (1 / 16 : ℝ) < |y j - y (hit i.castSucc)| := by
      let a := i.castSucc
      let b := i.succ
      have hab : a < b := by simp [a, b]
      have ha := hlens _ (hbound a)
      have hspan := (hbands a).2.trans_lt
        ((nonelongated_span_bands_disjoint (unitLens_x_bounds ha).2 hδ
          (by linarith) (hgap hab)).trans_le (hbands b).1)
      have hlo := (abs_le.mp (unitLens_y_bound
        (hlens _ ((E a).low_le.trans (hbound a))))).1
      have hhi := (abs_le.mp (unitLens_y_bound
        (hlens _ ((E a).high_le.trans (hbound a))))).2
      have hdepth := (hlevel a).1.trans (hhit a).1
      have hfar := nonelongated_extrema_far hdepth hδ.le hδ'
        (by simpa only [neg_div] using hlo) hhi (hbands a).1
      have hnear := unitLens_y_small_at_hit ha hdepth
      by_cases hhigh : y (E a).high < y (E b).high
      · have htime : hit a < (E b).high := by
          by_contra! hh
          exact hhigh.not_ge ((E a).isHigh _ hh)
        exact ⟨(E b).high, htime, (E b).high_le,
          (show (1 / 16 : ℝ) < y (E b).high - y (hit a) by
            linarith only [hhigh, hfar.2, (abs_le.mp hnear).2]).trans_le (le_abs_self _)⟩
      · have hlow : y (E b).low < y (E a).low := by linarith only [hspan, le_of_not_gt hhigh]
        have htime : hit a < (E b).low := by
          by_contra! hh
          exact hlow.not_ge ((E a).isLow _ hh)
        exact ⟨(E b).low, htime, (E b).low_le,
          (show (1 / 16 : ℝ) < -(y (E b).low - y (hit a)) by
            linarith only [hlow, hfar.1, (abs_le.mp hnear).1]).trans_le (neg_le_abs _)⟩
    choose last hlast using hpiece
    exact Or.inr ⟨hit, last, hmono, hbound, hlast⟩

end Lorentz.Geometry
