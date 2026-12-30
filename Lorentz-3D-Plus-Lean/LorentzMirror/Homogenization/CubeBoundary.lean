import LorentzMirror.Homogenization.SpatialStationarity

open Filter MeasureTheory Set
open scoped Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Number of centered cube sites which do not contain a given translated
observation window. -/
def badCubeSites (W : Finset (Site d)) (s : ℕ) : Finset (Site d) := by
  classical
  exact (cube d s).filter fun x => ¬ W ⊆ rebaseBox (cube d s) x

theorem mem_cube_iff (x : Site d) (s : ℕ) :
    x ∈ cube d s ↔ ∀ j, -(s / 2 : ℕ) ≤ x j ∧ x j < (s : ℤ) - (s / 2 : ℕ) := by
  rw [cube, Finset.mem_map]
  change (∃ y : Fin d → Fin s, y ∈ Finset.univ ∧
    (fun j => ((y j).val : ℤ) - (s / 2 : ℕ)) = x) ↔ _
  constructor
  · rintro ⟨y, _, rfl⟩ j
    have hj := (y j).isLt
    dsimp only
    omega
  · intro hx
    let y (j : Fin d) : Fin s := ⟨(x j + (s / 2 : ℕ)).toNat, by
      have h := hx j
      omega⟩
    refine ⟨y, Finset.mem_univ _, funext fun j => ?_⟩
    have h := hx j
    dsimp [y]
    omega

theorem observationWindow_coordinateBound (W : Finset (Site d)) :
    ∃ R : ℕ, ∀ y ∈ W, ∀ j, -(R : ℤ) ≤ y j ∧ y j ≤ (R : ℤ) := by
  classical
  refine ⟨W.sup (fun y => Finset.univ.sup fun j : Fin d => (y j).natAbs), ?_⟩
  intro y hy j
  have h : (y j).natAbs ≤ W.sup (fun y => Finset.univ.sup fun j : Fin d => (y j).natAbs) :=
    (Finset.le_sup (f := fun k : Fin d => (y k).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun j : Fin d => (y j).natAbs) hy)
  omega

/-- Embedding a cube of side `s - 2R` gives an explicit bound on the
number of sites whose translated window touches the boundary. -/
theorem badCubeSites_card_le (W : Finset (Site d)) {R s : ℕ} (hs : 2 * R ≤ s)
    (hW : ∀ y ∈ W, ∀ j, -(R : ℤ) ≤ y j ∧ y j ≤ (R : ℤ)) :
    (badCubeSites W s).card ≤ s ^ d - (s - 2 * R) ^ d := by
  classical
  let inner : (Fin d → Fin (s - 2 * R)) ↪ Site d :=
    ⟨fun x j => ((x j).val : ℤ) + R - (s / 2 : ℕ),
      fun x y h => funext fun j => Fin.ext (by
        have hj := congrFun h j
        change ((x j).val : ℤ) + R - (s / 2 : ℕ) =
          ((y j).val : ℤ) + R - (s / 2 : ℕ) at hj
        omega)⟩
  let good := (Finset.univ : Finset (Fin d → Fin (s - 2 * R))).map inner
  have goodCard : good.card = (s - 2 * R) ^ d := by simp [good]
  have goodSub : good ⊆ (cube d s).filter (fun x => W ⊆ rebaseBox (cube d s) x) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply (mem_cube_iff _ _).mpr
      intro j
      have hu := (u j).isLt
      change -((s / 2 : ℕ) : ℤ) ≤ ((u j).val : ℤ) + R - (s / 2 : ℕ) ∧
        ((u j).val : ℤ) + R - (s / 2 : ℕ) < (s : ℤ) - (s / 2 : ℕ)
      omega
    · intro y hy
      rw [mem_rebaseBox]
      apply (mem_cube_iff _ _).mpr
      intro j
      have hu := (u j).isLt
      have hj := hW y hy j
      change -((s / 2 : ℕ) : ℤ) ≤ (((u j).val : ℤ) + R - (s / 2 : ℕ)) + y j ∧
        (((u j).val : ℤ) + R - (s / 2 : ℕ)) + y j < (s : ℤ) - (s / 2 : ℕ)
      omega
  have hc := Finset.card_le_card goodSub
  have ht := Finset.card_filter_add_card_filter_not
    (s := cube d s) (p := fun x => W ⊆ rebaseBox (cube d s) x)
  rw [goodCard] at hc
  rw [card_cube] at ht
  change ((cube d s).filter fun x => W ⊆ rebaseBox (cube d s) x).card +
      (badCubeSites W s).card = s ^ d at ht
  omega

theorem badCubeSites_fraction_tendsto_zero (W : Finset (Site d)) :
    Tendsto (fun s : ℕ => ((badCubeSites W s).card : ℝ) / ((cube d s).card : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := observationWindow_coordinateBound W
  have hdiv : Tendsto (fun s : ℕ => (1 : ℝ) - (2 * R : ℝ) / s) atTop (𝓝 1) := by
    have hinv : Tendsto (fun s : ℕ => ((s : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (2 * R : ℝ))
  have hupper : Tendsto (fun s : ℕ => (1 : ℝ) - (1 - (2 * R : ℝ) / s) ^ d) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv.pow d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun s => by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * R))] with s hs
  have hp : 0 < s := by omega
  have hs' : 2 * R ≤ s := (le_max_right _ _).trans hs
  have hsR : (0 : ℝ) < s := by exact_mod_cast hp
  have hc := badCubeSites_card_le W hs' hR
  rw [card_cube, Nat.cast_pow]
  have hcast : ((badCubeSites W s).card : ℝ) ≤ (s : ℝ) ^ d - (s - 2 * R : ℝ) ^ d := by
    have ht : (s - 2 * R) ^ d ≤ s ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    rw [le_sub_iff_add_le]
    rw [show (s - 2 * R : ℝ) = ((s - 2 * R : ℕ) : ℝ) by rw [Nat.cast_sub hs']; push_cast; rfl,
      ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add]
    exact_mod_cast (show (badCubeSites W s).card + (s - 2 * R) ^ d ≤ s ^ d by omega)
  calc
    _ ≤ ((s : ℝ) ^ d - (s - 2 * R : ℝ) ^ d) / (s : ℝ) ^ d :=
      div_le_div_of_nonneg_right hcast (by positivity)
    _ = _ := by
      rw [sub_div, div_self (pow_ne_zero _ hsR.ne'), ← div_pow]
      congr 2
      field_simp [hsR.ne']

end LorentzMirror.Homogenization
