module

public import Lorentz.SeedReflection
public import Lorentz.UnscaledSeed
public import Lorentz.ArmCollisionSums.Scales

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory Lorentz.AxialSeed

private theorem reflectedSeedWindow_centred (r : ℕ) :
    reflectedSeedWindow (square 0 r) = square 0 r := by
  ext v
  unfold reflectedSeedWindow
  rw [Finset.mem_map_equiv]
  change (-v.1,v.2) ∈ square 0 r ↔ v ∈ square 0 r
  simp only [mem_square,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
  omega

private theorem rotatedWindow_centred (r : ℕ) :
    rotatedWindow (square 0 r) = square 0 r := by
  ext v
  unfold rotatedWindow
  rw [Finset.mem_map_equiv]
  change (v.2,-v.1) ∈ square 0 r ↔ v ∈ square 0 r
  simp only [mem_square,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
  omega

private theorem seed_mean_reflect_centred (a : SeedData) (r : ℕ) (mesh ε : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((seedCrossings (square 0 r) 0 mesh ε (reflectSeed a) ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((seedCrossings (square 0 r) 0 mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  have h : reflectPoint (0 : Point) = 0 := by simp [reflectPoint]
  have hr := mean_seedCrossings_reflect (square 0 r) (0 : Point) mesh ε a q hq
  rw [reflectedSeedWindow_centred,h] at hr
  exact hr

private theorem seed_mean_rotate_centred (a : SeedData) (r n : ℕ) (mesh ε : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((seedCrossings (square 0 r) 0 mesh ε ((rotateSeed^[n]) a) ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((seedCrossings (square 0 r) 0 mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have h : rotatePoint (0 : Point) = 0 := by simp [rotatePoint]
    have hr := mean_seedCrossings_rotate (square 0 r) (0 : Point) mesh ε ((rotateSeed^[n]) a) q hq
    rw [rotatedWindow_centred,h] at hr
    exact hr.trans ih

private def octantTransform (a : SeedData) (n : ℕ) (mirror : Bool) : SeedData :=
  (rotateSeed^[n]) (if mirror then reflectSeed a else a)

private theorem rotate_width_height_unit (a : SeedData) (n : ℕ) :
    seedWidth ((rotateSeed^[n]) a) = seedWidth a ∧
    seedHeight ((rotateSeed^[n]) a) = seedHeight a ∧
    ((rotateSeed^[n]) a).1.1^2 + ((rotateSeed^[n]) a).1.2^2 = a.1.1^2 + a.1.2^2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ⟨ih.1,ih.2.1,by simpa [rotateSeed,add_comm] using ih.2.2⟩

/-- Reflections and rotations give a tilted seed in the first octant
with exactly the same physical crossing mean and the same dimensions.
The normalized seed can be used as the input of projected elongation. -/
theorem exists_first_octant_seed (a : SeedData) (hUnit : a.1.1^2 + a.1.2^2 = 1) :
    ∃ b : SeedData, (0 < b.1.1 ∧ 0 ≤ b.1.2 ∧ b.1.2 ≤ b.1.1) ∧
      b.1.1^2+b.1.2^2 = 1 ∧ seedWidth b = seedWidth a ∧ seedHeight b = seedHeight a ∧
      ∀ (r : ℕ) (mesh ε : ℝ) (q : ℝ) (hq : 0 < q ∧ q < 1),
        (∫ ω, ((seedCrossings (square 0 r) 0 mesh ε b ω).card : ℝ) ∂iidLaw q hq) =
          ∫ ω, ((seedCrossings (square 0 r) 0 mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  have hSelect : ∃ n : ℕ, ∃ f : Bool, let c := octantTransform a n f
      0 < c.1.1 ∧ 0 ≤ c.1.2 ∧ c.1.2 ≤ c.1.1 := by
    by_cases hxy : |a.1.2| ≤ |a.1.1|
    · have hpos : 0 < |a.1.1| := by
        by_contra! hn
        have hx : a.1.1 = 0 := abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))
        have hy : a.1.2 = 0 := abs_eq_zero.mp (le_antisymm (hxy.trans hn) (abs_nonneg _))
        rw [hx,hy] at hUnit
        norm_num at hUnit
      by_cases hx : 0 ≤ a.1.1 <;> by_cases hy : 0 ≤ a.1.2
      · refine ⟨0,false,?_⟩
        simp only [abs_of_nonneg hx,abs_of_nonneg hy] at hpos hxy
        simp [octantTransform]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨2,true,?_⟩
        simp only [abs_of_nonneg hx,abs_of_nonpos (le_of_not_ge hy)] at hpos hxy
        simp [octantTransform,iterate_succ_apply',rotateSeed,reflectSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨0,true,?_⟩
        simp only [abs_of_nonpos (le_of_not_ge hx),abs_of_nonneg hy] at hpos hxy
        simp [octantTransform,reflectSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨2,false,?_⟩
        simp only [abs_of_nonpos (le_of_not_ge hx),abs_of_nonpos (le_of_not_ge hy)] at hpos hxy
        simp [octantTransform,iterate_succ_apply',rotateSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
    · have hlt := lt_of_not_ge hxy
      have hpos : 0 < |a.1.2| := (abs_nonneg _).trans_lt hlt
      by_cases hx : 0 ≤ a.1.1 <;> by_cases hy : 0 ≤ a.1.2
      · refine ⟨3,true,?_⟩
        simp only [abs_of_nonneg hx,abs_of_nonneg hy] at hpos hlt
        simp [octantTransform,iterate_succ_apply',rotateSeed,reflectSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨1,false,?_⟩
        simp only [abs_of_nonneg hx,abs_of_nonpos (le_of_not_ge hy)] at hpos hlt
        simp [octantTransform,rotateSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨3,false,?_⟩
        simp only [abs_of_nonpos (le_of_not_ge hx),abs_of_nonneg hy] at hpos hlt
        simp [octantTransform,iterate_succ_apply',rotateSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
      · refine ⟨1,true,?_⟩
        simp only [abs_of_nonpos (le_of_not_ge hx),abs_of_nonpos (le_of_not_ge hy)] at hpos hlt
        simp [octantTransform,rotateSeed,reflectSeed]
        refine ⟨?_,?_,?_⟩ <;> linarith
  obtain ⟨n,f,h⟩ := hSelect
  refine ⟨octantTransform a n f,h,?_⟩
  cases f
  · have hs := rotate_width_height_unit a n
    exact ⟨hs.2.2.trans hUnit,hs.1,hs.2.1,fun r mesh ε q hq ↦ seed_mean_rotate_centred a r n mesh ε q hq⟩
  · have hs := rotate_width_height_unit (reflectSeed a) n
    have hU : (reflectSeed a).1.1^2+(reflectSeed a).1.2^2 = 1 := by simpa [reflectSeed] using hUnit
    have hH : seedHeight (reflectSeed a) = seedHeight a := by unfold seedHeight reflectSeed; dsimp; ring
    exact ⟨hs.2.2.trans hU,hs.1,hs.2.1.trans hH,fun r mesh ε q hq ↦
      (seed_mean_rotate_centred (reflectSeed a) r n mesh ε q hq).trans
        (seed_mean_reflect_centred a r mesh ε q hq)⟩

theorem first_octant_seed_axis_bounds {a : SeedData}
    (hUnit : a.1.1^2+a.1.2^2 = 1)
    (ha : 0 < a.1.1) (hb : 0 ≤ a.1.2) (hba : a.1.2 ≤ a.1.1) :
    (1/2 : ℝ) ≤ a.1.1 ∧ a.1.1 ≤ 1 := by
  constructor
  · by_contra! h
    have hsq := pow_le_pow_left₀ hb hba 2
    have hh := mul_pos (sub_pos.mpr h) (show (0 : ℝ) < 1/2+a.1.1 by linarith)
    nlinarith only [hsq,hh,hUnit]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show (0 : ℝ) < a.1.1+1 by linarith)
    nlinarith only [hh,hUnit,sq_nonneg a.1.2]

/-- The initial seed in physical coordinates for the fixed-deficit
prolongation. Its positive longitudinal and transverse sizes are
uniform fractions of the finer dyadic scale. The tilted direction is
in the first octant, and the exact count is translate invariant. -/
theorem exists_scaled_first_octant_seed_of_comparison (deficit C : ℕ) (hC₀ : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), deficit+5 ≤ u →
      let w := u-deficit
      let δ := comparisonSeedDelta deficit C
      1/(2 : ℝ)^w ≤ δ → κ q hq (w-5) ≤ (C : ℝ) * κ q hq u →
      (4 * seedDeficitCost deficit : ℕ) ≤ κ q hq u →
      ∃ (a : SeedData) (m : ℝ),
        (1/2 : ℝ) ≤ a.1.1 ∧ a.1.1 ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
        a.1.2 = m*a.1.1 ∧ a.1.1^2+a.1.2^2 = 1 ∧
        δ/24 * (2 : ℝ)^w ≤ seedHeight a ∧ seedHeight a ≤ 44*(2 : ℝ)^w ∧
        (5/8 : ℝ)*(2 : ℝ)^w ≤ seedWidth a ∧ seedWidth a ≤ 44*(2 : ℝ)^w ∧
        (1+δ/2) * seedHeight a ≤ seedWidth a ∧
        ∀ center : Vertex, c * κ q hq u ≤
          ∫ ω, ((seedCrossings (square center (64*2^w)) center.toPoint 1 0 a ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨T,hT⟩ := exists_scaled_seed_crossing_mean_of_comparison deficit C hC₀
  let H := seedDeficitCost deficit
  let c : ℝ := 1 / (2*(H : ℝ)*((T.card : ℝ)+1))
  have hH : (0 : ℝ) < H := by dsimp [H,seedDeficitCost]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro q hq u hu w δ hFine hCompare hK
  obtain ⟨a,ha,hAsp,hMean⟩ := hT q hq u hu hFine hCompare hK
  let A := unscaledSeed a.val (regularSeedMesh w) (δ/128)
  have hMesh : 0 < regularSeedMesh w := by unfold regularSeedMesh; positivity
  have hδ : 0 < δ := by dsimp [δ,comparisonSeedDelta]; positivity
  have hδ₀ : δ ≤ 1 := by
    dsimp [δ,comparisonSeedDelta]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [show (0 : ℝ) ≤ comparisonSeedPieces deficit C by positivity]
  have hUnit : A.1.1^2+A.1.2^2 = 1 := a.property.2.1
  have hDims := unscaledSeed_width_height_regular_mesh w a.val a.property hδ hδ₀
  have hAspect := (unscaledSeed_geometry a.val a.property hMesh (by positivity : 0 < δ/128) hAsp).2
  obtain ⟨B,hOct,hU,hW,hHeight,hSame⟩ := exists_first_octant_seed A hUnit
  obtain ⟨m,hm₀,hm₁,hm,_⟩ := first_octant_slope hOct.1 hOct.2.1 hOct.2.2
  have hT₀ : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  have hC : c * κ q hq u ≤ (κ q hq u / (2*(H : ℝ))) / T.card := by
    have hNonneg : 0 ≤ κ q hq u / (2*(H : ℝ)) :=
      div_nonneg (zero_le_one.trans (one_le_κ q hq u)) (by positivity)
    have hInv : κ q hq u / (2*(H : ℝ)) / ((T.card : ℝ)+1) ≤
        κ q hq u / (2*(H : ℝ)) / T.card :=
      div_le_div_of_nonneg_left hNonneg hT₀ (by linarith)
    have hEq : c * κ q hq u = κ q hq u / (2*(H : ℝ)) / ((T.card : ℝ)+1) := by
      dsimp [c]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    exact hEq.symm ▸ hInv
  have hAxis := first_octant_seed_axis_bounds hU hOct.1 hOct.2.1 hOct.2.2
  refine ⟨B,m,hAxis.1,hAxis.2,hm₀,hm₁,hm,hU,?_⟩
  rw [hW,hHeight]
  refine ⟨hDims.1,hDims.2.1,hDims.2.2.1,hDims.2.2.2,hAspect,?_⟩
  intro center
  rw [mean_seedCrossings_translate center _ _ _ _ q hq]
  have hOrigin : Vertex.toPoint 0 = (0 : Point) := by simp [Vertex.toPoint]
  rw [hOrigin]
  rw [hSame]
  have hPhysical (ω : Config) :
      (seedCrossings (square 0 (64*2^w)) 0 1 0 A ω).card =
        (seedCrossings (square 0 (64*2^w)) (Vertex.toPoint 0)
          (regularSeedMesh w) (δ/128) a.val ω).card := by
    rw [hOrigin]
    exact (seedCrossings_card_unscaled _ _ _ hMesh ω).symm
  simp only [hPhysical]
  exact hC.trans (hMean 0)

/-- The coefficient for an exponent-one regular target is the dyadic
ratio between the target and the smaller piece scale. -/
theorem exists_scaled_first_octant_seed (deficit : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), deficit+5 ≤ u →
      let w := u-deficit
      let δ := scaledSeedDelta deficit
      1/(2 : ℝ)^w ≤ δ → RegularOne (κ q hq) u →
      (4 * seedDeficitCost deficit : ℕ) ≤ κ q hq u →
      ∃ (a : SeedData) (m : ℝ),
        (1/2 : ℝ) ≤ a.1.1 ∧ a.1.1 ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
        a.1.2 = m*a.1.1 ∧ a.1.1^2+a.1.2^2 = 1 ∧
        δ/24 * (2 : ℝ)^w ≤ seedHeight a ∧ seedHeight a ≤ 44*(2 : ℝ)^w ∧
        (5/8 : ℝ)*(2 : ℝ)^w ≤ seedWidth a ∧ seedWidth a ≤ 44*(2 : ℝ)^w ∧
        (1+δ/2) * seedHeight a ≤ seedWidth a ∧
        ∀ center : Vertex, c * κ q hq u ≤
          ∫ ω, ((seedCrossings (square center (64*2^w)) center.toPoint 1 0 a ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨c,hc,hS⟩ := exists_scaled_first_octant_seed_of_comparison deficit (2^(deficit+5)) (by positivity)
  refine ⟨c,hc,?_⟩
  intro q hq u hu w δ hFine hreg hK
  have hDiff : u-(w-5) = deficit+5 := by dsimp [w]; omega
  have hle : w-5 ≤ u := by dsimp [w]; omega
  have h := hreg (w-5) hle
  have he : (2 : ℝ)^(w-5) * 2^(deficit+5) = 2^u := by
    rw [← pow_add,← hDiff,Nat.add_sub_of_le hle]
  rw [← he,mul_assoc] at h
  have hComp := (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^(w-5) by positivity)).mp h
  exact hS q hq u hu hFine (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hComp) hK

/-- The backward comparison makes the same initial supply available at
every sufficiently fine target, for each fixed seed deficit. -/
theorem exists_scaled_first_octant_seed_of_backwardPackingBound
    (q : ℝ) (hq : 0 < q ∧ q < 1) (D : ℝ)
    (hback : Lorentz.ArmCollisionSums.BackwardPackingBound q hq D) (deficit : ℕ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ u : ℕ, deficit+5 ≤ u →
      let w := u-deficit
      1/(2 : ℝ)^w ≤ δ → (4 * seedDeficitCost deficit : ℕ) ≤ κ q hq u →
      ∃ (a : SeedData) (m : ℝ),
        (1/2 : ℝ) ≤ a.1.1 ∧ a.1.1 ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
        a.1.2 = m*a.1.1 ∧ a.1.1^2+a.1.2^2 = 1 ∧
        δ/24 * (2 : ℝ)^w ≤ seedHeight a ∧ seedHeight a ≤ 44*(2 : ℝ)^w ∧
        (5/8 : ℝ)*(2 : ℝ)^w ≤ seedWidth a ∧ seedWidth a ≤ 44*(2 : ℝ)^w ∧
        (1+δ/2) * seedHeight a ≤ seedWidth a ∧
        ∀ center : Vertex, c * κ q hq u ≤
          ∫ ω, ((seedCrossings (square center (64*2^w)) center.toPoint 1 0 a ω).card : ℝ) ∂iidLaw q hq := by
  let C : ℕ := ⌈D * (2 : ℝ)^(deficit+5)⌉₊ + 1
  obtain ⟨c,hc,hS⟩ := exists_scaled_first_octant_seed_of_comparison deficit C (by dsimp [C]; omega)
  refine ⟨c,comparisonSeedDelta deficit C,hc,by unfold comparisonSeedDelta; positivity,?_⟩
  intro u hu w hFine hK
  have hle : w-5 ≤ u := by dsimp [w]; omega
  have hDiff : u-(w-5) = deficit+5 := by dsimp [w]; omega
  have h := hback (w-5) u hle
  rw [hDiff] at h
  have hC : D * (2 : ℝ)^(deficit+5) ≤ C :=
    (Nat.le_ceil _).trans (by dsimp [C]; push_cast; linarith)
  have hComp := h.trans
    (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (one_le_κ q hq u)))
  exact hS q hq u hu hFine hComp hK

end Lorentz.Geometry
