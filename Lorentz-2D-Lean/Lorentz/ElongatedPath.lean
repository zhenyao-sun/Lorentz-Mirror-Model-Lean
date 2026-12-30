module

public import Lorentz.SeedCrossing

@[expose] public section

namespace Lorentz.Geometry

open Set

structure FirstLevel (x : ℝ → ℝ) (level : ℝ) where
  time : ℝ
  in_interval : time ∈ Icc (0 : ℝ) 1
  at_level : x time = level
  first : ∀ t ∈ Icc (0 : ℝ) 1, x t = level → time ≤ t

noncomputable def firstLevel {x : ℝ → ℝ} (hx : Continuous x) {level : ℝ}
    (hlevel : level ∈ Icc (x 0) (x 1)) : FirstLevel x level := by
  classical
  let E := Icc (0 : ℝ) 1 ∩ x ⁻¹' {level}
  have hE : IsCompact E := isCompact_Icc.inter_right (isClosed_singleton.preimage hx)
  have hne : E.Nonempty := by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one hx.continuousOn hlevel
    exact ⟨t, ht, h⟩
  exact
    let ex := hE.exists_isMinOn hne continuous_id.continuousOn
    ⟨ex.choose, ex.choose_spec.1.1, ex.choose_spec.1.2, fun t ht h ↦ ex.choose_spec.2 ⟨ht, h⟩⟩

theorem FirstLevel.time_lt {x : ℝ → ℝ} (hx : Continuous x) {a b : ℝ}
    (h₀ : x 0 ≤ a) (hab : a < b) (A : FirstLevel x a) (B : FirstLevel x b) :
    A.time < B.time := by
  obtain ⟨t, ht, hv⟩ := intermediate_value_Icc B.in_interval.1 hx.continuousOn
    (show a ∈ Icc (x 0) (x B.time) from ⟨h₀, by rw [B.at_level]; exact hab.le⟩)
  have hne : t ≠ B.time := fun he ↦ hab.ne (hv.symm.trans (he ▸ B.at_level))
  exact (A.first t ⟨ht.1, ht.2.trans B.in_interval.2⟩ hv).trans_lt (lt_of_le_of_ne ht.2 hne)

structure VerticalExtrema (y : ℝ → ℝ) (stop : ℝ) where
  lowTime : ℝ
  highTime : ℝ
  low_mem : lowTime ∈ Icc (0 : ℝ) stop
  high_mem : highTime ∈ Icc (0 : ℝ) stop
  low_le : ∀ t ∈ Icc (0 : ℝ) stop, y lowTime ≤ y t
  le_high : ∀ t ∈ Icc (0 : ℝ) stop, y t ≤ y highTime

noncomputable def verticalExtrema {y : ℝ → ℝ} (hy : Continuous y) {stop : ℝ}
    (hs : 0 ≤ stop) : VerticalExtrema y stop := by
  classical
  let low := (isCompact_Icc : IsCompact (Icc (0 : ℝ) stop)).exists_isMinOn
    ⟨0, left_mem_Icc.mpr hs⟩ hy.continuousOn
  let high := (isCompact_Icc : IsCompact (Icc (0 : ℝ) stop)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hs⟩ hy.continuousOn
  exact ⟨low.choose, high.choose, low.choose_spec.1, high.choose_spec.1,
    fun _ ht ↦ low.choose_spec.2 ht, fun _ ht ↦ high.choose_spec.2 ht⟩

def elongated (δ width height : ℝ) : Prop :=
  (1 + δ) * height < width ∨ (1 + δ) * width < height

/-- A normalized diameter interval either has an elongated first-hit prefix
or has one large-vertical-spread subinterval between each consecutive pair
of near-final depth hits. The resulting time intervals are disjoint except
possibly at endpoints. -/
theorem elongated_or_disjoint_vertical_pieces (γ : ℝ → Point) (hγ : Continuous γ)
    (h₀ : (γ 0).1 = 0) (h₁ : (γ 1).1 = 1)
    (hlens : ∀ t ∈ Icc (0 : ℝ) 1, InUnitLens (γ t).1 (γ t).2)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000) (m : ℕ)
    (hm : 999 / 1000 + 3 * (m : ℝ) * δ ≤ 1) :
    (∃ t ∈ Icc (0 : ℝ) 1, ∃ E : VerticalExtrema (fun s ↦ (γ s).2) t,
      elongated δ (γ t).1 ((γ E.highTime).2 - (γ E.lowTime).2)) ∨
    ∃ hits : Fin (m + 1) → ℝ, StrictMono hits ∧
      (∀ i, hits i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i : Fin m, ∃ s ∈ Ioc (hits i.castSucc) (hits i.succ),
        (1 / 16 : ℝ) < |(γ s).2 - (γ (hits i.castSucc)).2| := by
  classical
  let x (t : ℝ) := (γ t).1
  let y (t : ℝ) := (γ t).2
  have hx : Continuous x := hγ.fst
  have hy : Continuous y := hγ.snd
  let level (i : Fin (m + 1)) : ℝ := 999 / 1000 + 3 * (i.val : ℝ) * δ
  have level_bounds (i : Fin (m + 1)) : level i ∈ Icc (999 / 1000 : ℝ) 1 := by
    have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · dsimp [level]
      have hmul : 0 ≤ 3 * (i.val : ℝ) * δ := by positivity
      linarith
    · dsimp [level]; nlinarith only [mul_le_mul_of_nonneg_right hi hδ.le, hm]
  let H (i : Fin (m + 1)) : FirstLevel x (level i) :=
    firstLevel hx ⟨by change (γ 0).1 ≤ _; rw [h₀]; linarith [(level_bounds i).1],
      by change _ ≤ (γ 1).1; rw [h₁]; exact (level_bounds i).2⟩
  let E (i : Fin (m + 1)) := verticalExtrema hy (H i).in_interval.1
  by_cases he : ∃ i, elongated δ (level i) (y (E i).highTime - y (E i).lowTime)
  · obtain ⟨i, hi⟩ := he
    refine Or.inl ⟨(H i).time, (H i).in_interval, E i, ?_⟩
    change elongated δ (x (H i).time) _
    rw [(H i).at_level]
    exact hi
  · push Not at he
    refine Or.inr ⟨fun i ↦ (H i).time, ?_, fun i ↦ (H i).in_interval, ?_⟩
    · intro i j hij
      refine FirstLevel.time_lt hx (?_) (?_) (H i) (H j)
      · change (γ 0).1 ≤ level i; rw [h₀]; linarith [(level_bounds i).1]
      · have hcast : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
        dsimp [level]
        nlinarith only [mul_lt_mul_of_pos_right hcast hδ]
    · intro i
      let a := i.castSucc
      let b := i.succ
      have hgap : level a + 3 * δ ≤ level b := by
        dsimp [level, a, b]
        push_cast
        linarith
      have hlt : level a < level b := by linarith
      have hab := FirstLevel.time_lt hx
        (show x 0 ≤ level a by change (γ 0).1 ≤ _; rw [h₀]; linarith [(level_bounds a).1])
        hlt (H a) (H b)
      have hbds (j : Fin (m + 1)) :
          level j / (1 + δ) ≤ y (E j).highTime - y (E j).lowTime ∧
          y (E j).highTime - y (E j).lowTime ≤ (1 + δ) * level j := by
        have hj := he j
        unfold elongated at hj
        push Not at hj
        exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith [hj.1]), hj.2⟩
      have hspan := (hbds a).2.trans_lt
        ((nonelongated_span_bands_disjoint (level_bounds a).2 hδ (by linarith) hgap).trans_le (hbds b).1)
      have hlow (j : Fin (m + 1)) :=
        (abs_le.mp (unitLens_y_bound (hlens (E j).lowTime
          ⟨(E j).low_mem.1, (E j).low_mem.2.trans (H j).in_interval.2⟩))).1
      have hhigh (j : Fin (m + 1)) :=
        (abs_le.mp (unitLens_y_bound (hlens (E j).highTime
          ⟨(E j).high_mem.1, (E j).high_mem.2.trans (H j).in_interval.2⟩))).2
      have hfar := nonelongated_extrema_far (level_bounds a).1 hδ.le hδ' (by simpa only [neg_div] using hlow a) (hhigh a) (hbds a).1
      have hnear := unitLens_y_small_at_hit (hlens (H a).time (H a).in_interval)
        (show 999 / 1000 ≤ x (H a).time by rw [(H a).at_level]; exact (level_bounds a).1)
      by_cases hhigh' : y (E a).highTime < y (E b).highTime
      · have htime : (H a).time < (E b).highTime := by
          by_contra! hn
          exact hhigh'.not_ge ((E a).le_high _ ⟨(E b).high_mem.1, hn⟩)
        exact ⟨(E b).highTime, ⟨htime, (E b).high_mem.2⟩,
          (show (1 / 16 : ℝ) < y (E b).highTime - y (H a).time by
            linarith only [hhigh', hfar.2, (abs_le.mp hnear).2]).trans_le (le_abs_self _)⟩
      · have hlo' : y (E b).lowTime < y (E a).lowTime := by
          linarith only [hspan, le_of_not_gt hhigh']
        have htime : (H a).time < (E b).lowTime := by
          by_contra! hn
          exact hlo'.not_ge ((E a).low_le _ ⟨(E b).low_mem.1, hn⟩)
        exact ⟨(E b).lowTime, ⟨htime, (E b).low_mem.2⟩,
          (show (1 / 16 : ℝ) < -(y (E b).lowTime - y (H a).time) by
            linarith only [hlo', hfar.1, (abs_le.mp hnear).1]).trans_le (neg_le_abs _)⟩

end Lorentz.Geometry
