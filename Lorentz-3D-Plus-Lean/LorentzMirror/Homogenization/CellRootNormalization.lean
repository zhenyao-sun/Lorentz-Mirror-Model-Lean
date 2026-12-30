import LorentzMirror.Homogenization.CubeBoundary
import LorentzMirror.Homogenization.WalkTruncation
import LorentzMirror.Moments.RetainedCell

open Filter
open scoped BigOperators Topology Classical
open MeasureTheory

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Ambient base-cell indices in the centered box of side `B * n`.
All base cells contribute, including cells discarded by retention. -/
abbrev AmbientCell (d n : ℕ) := Fin d → Fin n

/-- Least corner of an ambient base cell in the actual centered box. -/
def ambientCellCorner (B : ℕ) {n : ℕ} (c : AmbientCell d n) : Site d :=
  fun j => (B : ℤ) * (c j : ℤ) - ((B * n / 2 : ℕ) : ℤ)

theorem ambientCellCorner_injective {B n : ℕ} (hB : 0 < B) :
    Function.Injective (ambientCellCorner (d := d) B (n := n)) := by
  intro c k h
  funext j
  apply Fin.ext
  have hj := congrFun h j
  simp only [ambientCellCorner, sub_left_inj] at hj
  have hc := mul_left_cancel₀ (show (B : ℤ) ≠ 0 by exact_mod_cast hB.ne') hj
  exact_mod_cast hc

/-- The fixed-offset observation point at a uniform cell root is
injective in that root, even when the offset lies outside its cell. -/
theorem ambientCellOffset_injective {B n : ℕ} (hB : 0 < B) (off : Site d) :
    Function.Injective (fun c : AmbientCell d n => ambientCellCorner B c + off) :=
  fun _ _ h => ambientCellCorner_injective hB (add_right_cancel h)

/-- Every base cell is inside the centered finite volume. -/
theorem ambientCell_subset_cube (B n : ℕ) (c : AmbientCell d n) :
    CutVolume.cellSites (ambientCellCorner B c) B ⊆ cube d (B * n) := by
  intro x hx
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
  apply (mem_cube_iff _ _).mpr
  intro j
  have h := (c j).isLt
  have hq := (q j).isLt
  have hn : B * (c j).val + (q j).val < B * n := by
    calc
      _ < B * (c j).val + B := Nat.add_lt_add_left hq _
      _ = B * ((c j).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left B h
  have hi : ((B : ℤ) * (c j : ℤ) + (q j : ℤ)) < ((B * n : ℕ) : ℤ) := by exact_mod_cast hn
  dsimp [ambientCellCorner]
  constructor <;> omega

/-- Physical volume divided by the number of ambient roots is exactly
the volume of one base cell. -/
theorem ambientCell_volume_ratio (B n : ℕ) (hn : 0 < n) :
    ((cube d (B * n)).card : ℝ) / Fintype.card (AmbientCell d n) = (B : ℝ) ^ d := by
  have hcard : Fintype.card (AmbientCell d n) = n ^ d := by simp [AmbientCell]
  rw [card_cube, hcard, mul_pow]
  push_cast
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by positivity))

/-- Ambient roots whose translated chart misses at least one point of the
requested finite observation window. -/
noncomputable def badAmbientCells (B n : ℕ) (W : Finset (Site d)) : Finset (AmbientCell d n) :=
  Finset.univ.filter fun c => ¬ W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B c)

/-- Removing an `R`-cell strip leaves room for every lattice offset of
size at most `R`. This uses the finite-volume root, without any retention
hypothesis or conditioning. -/
theorem badAmbientCells_card_le {B n R : ℕ} (hB : 0 < B) (hn : 2 * R ≤ n)
    (W : Finset (Site d)) (hw : ∀ x ∈ W, ∀ j, -(R : ℤ) ≤ x j ∧ x j ≤ (R : ℤ)) :
    (badAmbientCells B n W).card ≤ n ^ d - (n - 2 * R) ^ d := by
  let emb : AmbientCell d (n - 2 * R) ↪ AmbientCell d n :=
    ⟨fun c j => ⟨c j + R, by have := (c j).isLt; omega⟩,
      fun c b h => funext fun j => Fin.ext (Nat.add_right_cancel
        (congrArg Fin.val (congrFun h j)))⟩
  let good := (Finset.univ : Finset (AmbientCell d (n - 2 * R))).map emb
  have hsub : good ⊆ (Finset.univ : Finset (AmbientCell d n)).filter
      (fun c => W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B c)) := by
    intro c hc
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rw [mem_rebaseBox, mem_cube_iff]
    intro j
    have hq := (q j).isLt
    have hLo : R ≤ B * ((q j).val + R) := calc
      R ≤ (q j).val + R := Nat.le_add_left _ _
      _ ≤ B * ((q j).val + R) := by
        simpa using Nat.mul_le_mul_right ((q j).val + R) (show 1 ≤ B by omega)
    have hHi : B * ((q j).val + R) + R < B * n := by
      calc
        _ ≤ B * ((q j).val + R) + B * R := Nat.add_le_add_left
            (by simpa using Nat.mul_le_mul_right R (show 1 ≤ B by omega)) _
        _ = B * ((q j).val + 2 * R) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hB
    have hl : (R : ℤ) ≤ (B : ℤ) * ((q j : ℤ) + R) := by exact_mod_cast hLo
    have hh : (B : ℤ) * ((q j : ℤ) + R) + R < ((B * n : ℕ) : ℤ) := by exact_mod_cast hHi
    have hcoord := hw x hx j
    change -((B * n / 2 : ℕ) : ℤ) ≤
        (B : ℤ) * (((q j).val + R : ℕ) : ℤ) - ((B * n / 2 : ℕ) : ℤ) + x j ∧
      (B : ℤ) * (((q j).val + R : ℕ) : ℤ) - ((B * n / 2 : ℕ) : ℤ) + x j <
        ((B * n : ℕ) : ℤ) - ((B * n / 2 : ℕ) : ℤ)
    push_cast
    omega
  have hgood := Finset.card_le_card hsub
  have hcard : good.card = (n - 2 * R) ^ d := by simp [good, AmbientCell]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (AmbientCell d n)))
    (p := fun c => W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B c))
  rw [hcard] at hgood
  change _ + (badAmbientCells B n W).card = _ at hpart
  have hAll : (Finset.univ : Finset (AmbientCell d n)).card = n ^ d := by simp [AmbientCell]
  rw [hAll] at hpart
  exact Nat.le_sub_of_add_le (by omega : (badAmbientCells B n W).card + (n - 2 * R) ^ d ≤ n ^ d)

/-- The fraction of ambient roots too close to the box boundary tends to
zero for every fixed physical observation window. -/
theorem badAmbientCells_fraction_tendsto_zero {B : ℕ} (hB : 0 < B)
    (W : Finset (Site d)) :
    Tendsto (fun n => ((badAmbientCells B n W).card : ℝ) /
      Fintype.card (AmbientCell d n)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := observationWindow_coordinateBound W
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) - (2 * R : ℝ) / n) atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hi.const_mul (2 * R : ℝ))
  have ht' : Tendsto (fun n : ℕ => (1 : ℝ) - (1 - (2 * R : ℝ) / n) ^ d) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * R))] with n hn
  have hn₁ : 2 * R ≤ n := (le_max_right _ _).trans hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcount := badAmbientCells_card_le hB hn₁ W hR
  have hpow : (n - 2 * R) ^ d ≤ n ^ d := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hcount' : ((badAmbientCells B n W).card : ℝ) ≤ (n : ℝ) ^ d - (n - 2 * R : ℝ) ^ d := by
    have hc : ((badAmbientCells B n W).card : ℝ) ≤
        ((n ^ d - (n - 2 * R) ^ d : ℕ) : ℝ) := by exact_mod_cast hcount
    rwa [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn₁, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hCard : Fintype.card (AmbientCell d n) = n ^ d := by simp [AmbientCell]
  rw [hCard, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right hcount' (by positivity)).trans_eq ?_
  rw [sub_div, div_self (pow_ne_zero _ hn₀.ne'), ← div_pow, sub_div, div_self hn₀.ne']

/-- Bounded rooted scalars can be averaged over the actual ambient cells
once the whole interior chart gives the same limit. In particular this
keeps the original spatial normalization for cylinder tests. -/
theorem ambientCell_average_tendsto {B : ℕ} (hB : 0 < B)
    (f : ∀ n, AmbientCell d n → ℝ) (v M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n x, |f n x - v| ≤ M)
    (hi : ∀ ε > 0, ∃ W : Finset (Site d), ∀ n c,
      W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B c) → |f n c - v| ≤ ε) :
    Tendsto (fun n => (∑ x, f n x) / Fintype.card (AmbientCell d n)) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW⟩ := hi (ε / 2) (by positivity)
  have hf := (badAmbientCells_fraction_tendsto_zero hB W).const_mul M
  have hf' : ∀ᶠ n : ℕ in atTop,
      M * ((badAmbientCells B n W).card : ℝ) / Fintype.card (AmbientCell d n) < ε / 2 := by
    simpa only [mul_zero, mul_div_assoc] using hf.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hf', eventually_ge_atTop 1] with n hbad hn
  let S := (Finset.univ : Finset (AmbientCell d n))
  have hCard : S.card = n ^ d := by simp [S, AmbientCell]
  have hp : (0 : ℝ) < S.card := by rw [hCard]; exact_mod_cast pow_pos (by omega : 0 < n) d
  change M * ((badAmbientCells B n W).card : ℝ) / S.card < ε / 2 at hbad
  rw [Real.dist_eq]
  change |(∑ x ∈ S, f n x) / S.card - v| < ε
  rw [show (∑ x ∈ S, f n x) / (S.card : ℝ) - v =
      (∑ x ∈ S, (f n x - v)) / (S.card : ℝ) by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hp.ne'], abs_div, abs_of_pos hp]
  have hsum : (∑ x ∈ S, |f n x - v|) ≤ (S.card : ℝ) * (ε / 2) +
      M * (badAmbientCells B n W).card := by
    calc
      _ ≤ ∑ x ∈ S, (ε / 2 + if ¬ W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B x)
          then M else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : W ⊆ rebaseBox (cube d (B * n)) (ambientCellCorner B x)
        · simpa [hx] using hW n x hx
        · simp only [if_pos hx]
          exact (hb n x).trans (by linarith)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp only [S, badAmbientCells]
        ring
  calc
    _ ≤ ((S.card : ℝ) * (ε / 2) + M * (badAmbientCells B n W).card) / S.card :=
      div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) hp.le
    _ < _ := by
      rw [add_div, mul_comm (S.card : ℝ), mul_div_cancel_right₀ _ hp.ne']
      linarith

/-- The aggregate walk-tail bound, normalized by all ambient base cells,
has the same constant for every finite volume. The represented candidates
must be actual labelled sources at distinct roots. -/
theorem ambientCell_root_walk_tail_le {B n : ℕ} (hn : 0 < n)
    (V : CutVolume d) (hV : V.sites = cube d (B * n)) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) (M tape : ℕ)
    (good : Finset (AmbientCell d n))
    (source : AmbientCell d n → V.Arrow ω core (V.orientationFromSigns ω core s))
    (hinj : Set.InjOn source good)
    (hsource : ∀ r ∈ good, source r ∈
      (V.directed ω core (V.orientationFromSigns ω core s)).sourceArrows) :
    (∑ r ∈ good, sourceTail (V.directed ω core (V.orientationFromSigns ω core s))
      (source r) M tape) / Fintype.card (AmbientCell d n) ≤
      (4 * (d : ℝ) * (B : ℝ) ^ d) / (M + 1) := by
  have h := physical_root_walk_tail_le V ω core s M tape Finset.univ good source hinj hsource
  rw [Finset.card_univ, hV] at h
  refine h.trans_eq ?_
  rw [div_right_comm, mul_div_assoc, ambientCell_volume_ratio B n hn]

end LorentzMirror.Homogenization
