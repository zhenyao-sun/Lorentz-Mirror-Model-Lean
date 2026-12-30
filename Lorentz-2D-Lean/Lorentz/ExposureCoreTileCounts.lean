module

public import Lorentz.ExposureGoodCellAssembly

@[expose] public section

namespace Lorentz.Exposure

open Classical Geometry ArmCollisionSums MeasureTheory

private theorem card_vertex_square (center : Vertex) (r : ℕ) : (square center r).card = (2*r+1)^2 := by
  rw [square, Finset.card_product, Int.card_Icc, Int.card_Icc, pow_two]
  congr 1 <;> omega

/-- The actual centers in the anchor-core neighborhood occupy at most
the radius-`2^(a-b)` index square. -/
theorem card_near_core_tiles_le (grid : Finset Vertex) (anchor center : Vertex) {b a : ℕ} (hba : b ≤ a) :
    let Q (i : grid) := centredNominationSquare (tileCenter anchor b i.val) (2^(b-1)) (by positivity)
    let candidates := Finset.univ.filter fun i : grid ↦ dist center.toPoint (Q i).center ≤
      (((2^a / 2 : ℕ)) : ℝ) + (2 : ℝ)^b
    (candidates.card : ℝ) ≤ 9 * ((2 : ℝ)^a / 2^b)^2 := by
  intro Q candidates
  let localGrid := cellCollisionGrid grid anchor center b a
  have hinj : Function.Injective (fun i : grid ↦ i.val - cellGridOrigin anchor center b) :=
    fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)
  have hc : candidates.card ≤ localGrid.card := by
    apply Finset.card_le_card_of_injOn (fun i : grid ↦ i.val - cellGridOrigin anchor center b)
    · intro i hi
      have hNear := (Finset.mem_filter.mp hi).2
      have hHalf : dist (Q i).center (tileCenter anchor b i.val).toPoint = 1/2 := by
        dsimp [Q]
        rw [centredNominationSquare_center, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp
      have hDist := (dist_triangle center.toPoint (Q i).center (tileCenter anchor b i.val).toPoint).trans
        (add_le_add hNear hHalf.le)
      have hFloor : ((((2^a / 2 : ℕ)) : ℝ)) + 1/2 ≤ (2 : ℝ)^a := by
        have h : 2 * (2^a / 2) ≤ (2 : ℕ)^a := by simpa only [mul_comm] using Nat.div_mul_le_self ((2 : ℕ)^a) 2
        have h' : (2 : ℝ) * ((2^a / 2 : ℕ) : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast h
        have hOne : (1 : ℝ) ≤ (2 : ℝ)^a := one_le_pow₀ (by norm_num)
        linarith only [h', hOne]
      have hWithin : tileCenter anchor b i.val ∈ square center (2^a + 2^b) := by
        apply anchor_ball_mem_square
        push_cast
        linarith only [hDist, hFloor]
      exact mem_cellCollisionGrid_of_center_mem grid anchor center hba i hWithin
    · exact hinj.injOn
  let N := (2 : ℕ)^(a-b)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (one_le_pow₀ (by decide) : 1 ≤ (2 : ℕ)^(a-b))
  have hGrid : localGrid.card ≤ (2*N+1)^2 := by
    rw [← card_vertex_square 0 N]
    exact Finset.card_le_card Finset.inter_subset_right
  have hratio : (N : ℝ) = (2 : ℝ)^a / 2^b := by
    dsimp [N]
    push_cast
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hba]
  calc
    _ ≤ ((2 * (N : ℝ) + 1)^2) := by exact_mod_cast hc.trans hGrid
    _ ≤ (3 * (N : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hN]) _
    _ = _ := by rw [hratio]; ring

/-- All indices in a fixed interior fraction of the reindexed square
correspond to full tiles in the core if that part of the grid is present. -/
theorem card_core_tiles_ge (grid : Finset Vertex) (anchor center : Vertex)
    {b a : ℕ} (hba : b ≤ a) (hSep : 200 ≤ (2 : ℕ)^(a-b))
    (hGrid : square (cellGridOrigin anchor center b) ((2 : ℕ)^(a-b) / 100) ⊆ grid) :
    let Q (i : grid) := centredNominationSquare (tileCenter anchor b i.val) (2^(b-1)) (by positivity)
    let coreTiles := Finset.univ.filter fun i : grid ↦ (Q i).rectangle.vertices ⊆ entranceAnchorCore center (2^a)
    ((2 : ℝ)^a / 2^b)^2 / 10000 ≤ (coreTiles.card : ℝ) := by
  intro Q coreTiles
  let o := cellGridOrigin anchor center b
  let N := (2 : ℕ)^(a-b)
  let r := N / 100
  let S := square o r
  let d : ℤ := (2 : ℤ)^b
  let m := 20 * d
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : 0 < m := by dsimp [m]; omega
  have hScale : ((2^a : ℕ) : ℤ) = d * (N : ℤ) := by
    simp only [d, N, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' hba]
  have hStep : 2 * (((2^a / 2 : ℕ)) : ℤ) = d * (N : ℤ) := by
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := Nat.eq_zero_of_le_zero h
      simp [this] at hSep
    have hEven : 2^a = 2 * (2^(a-1) : ℕ) := by
      rw [← pow_succ', Nat.sub_add_cancel ha]
    rw [← hScale]
    exact_mod_cast (show 2 * ((2^a : ℕ) / 2) = 2^a by rw [hEven]; omega)
  have hBound : m * (r : ℤ) + m + d ≤ (((2^a / 2 : ℕ)) : ℤ) := by
    have hr : 100 * (r : ℤ) ≤ N := by
      exact_mod_cast (show 100*r ≤ N by simpa [r, mul_comm] using Nat.div_mul_le_self N 100)
    have hN : (200 : ℤ) ≤ N := by exact_mod_cast hSep
    have hi := mul_le_mul_of_nonneg_left hr hd.le
    have hj := mul_le_mul_of_nonneg_left hN hd.le
    have htwice : 2 * (m * (r : ℤ) + m + d) ≤ 2 * (((2^a / 2 : ℕ)) : ℤ) := by
      rw [hStep]
      dsimp [m]
      nlinarith only [hi, hj, hd]
    omega
  have hTile (i : Vertex) (hi : i ∈ S) : square (tileCenter anchor b i) (2^b) ⊆ entranceAnchorCore center (2^a) := by
    intro x hx
    have ho₁ : anchor.1 + m*o.1 ≤ center.1 ∧ center.1 < anchor.1 + m*o.1 + m := by
      have he := Int.mul_ediv_add_emod (center.1 - anchor.1) m
      have he0 := Int.emod_nonneg (center.1-anchor.1) hm.ne'
      have he1 := Int.emod_lt_of_pos (center.1-anchor.1) hm
      have hdv : o.1 = (center.1-anchor.1)/m := rfl
      rw [hdv]
      constructor <;> linarith only [he,he0,he1]
    have ho₂ : anchor.2 + m*o.2 ≤ center.2 ∧ center.2 < anchor.2 + m*o.2 + m := by
      have he := Int.mul_ediv_add_emod (center.2 - anchor.2) m
      have he0 := Int.emod_nonneg (center.2-anchor.2) hm.ne'
      have he1 := Int.emod_lt_of_pos (center.2-anchor.2) hm
      have hdv : o.2 = (center.2-anchor.2)/m := rfl
      rw [hdv]
      constructor <;> linarith only [he,he0,he1]
    obtain ⟨h1,h2,h3,h4⟩ := (mem_square _ _ _).mp hi
    obtain ⟨g1,g2,g3,g4⟩ := (mem_square _ _ _).mp hx
    change anchor.1 + m*i.1 - d ≤ x.1 at g1
    change x.1 ≤ anchor.1 + m*i.1 + d at g2
    change anchor.2 + m*i.2 - d ≤ x.2 at g3
    change x.2 ≤ anchor.2 + m*i.2 + d at g4
    rw [entranceAnchorCore, mem_square]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm1 := mul_le_mul_of_nonneg_left h1 hm.le
      nlinarith only [hm1, ho₁.2, g1, hBound]
    · have hm2 := mul_le_mul_of_nonneg_left h2 hm.le
      nlinarith only [hm2, ho₁.1, g2, hBound, hm]
    · have hm3 := mul_le_mul_of_nonneg_left h3 hm.le
      nlinarith only [hm3, ho₂.2, g3, hBound]
    · have hm4 := mul_le_mul_of_nonneg_left h4 hm.le
      nlinarith only [hm4, ho₂.1, g4, hBound, hm]
  have hCard : S.card ≤ coreTiles.card := by
    let f (i : S) : grid := ⟨i.val, hGrid i.property⟩
    rw [← Fintype.card_coe S, ← Finset.card_univ (α := S)]
    exact Finset.card_le_card_of_injOn f
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦
        hTile i.val i.property (square_mono _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
          (centredNominationSquare_vertices_subset _ _ _ hx))⟩)
      (fun i _ j _ h ↦ Subtype.ext (congrArg (fun z : grid ↦ z.val) h))
  have hratio : (N : ℝ) = (2 : ℝ)^a / 2^b := by
    dsimp [N]
    push_cast
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hba]
  have he : (N : ℝ) / 100 ≤ 2 * (r : ℝ) + 1 := by
    have h : N ≤ 100 * (2*r + 1) := by
      have hMod := Nat.mod_add_div N 100
      have hModLt := Nat.mod_lt N (by decide : 0 < 100)
      dsimp [r]
      omega
    have h' : (N : ℝ) ≤ 100 * (2 * (r : ℝ) + 1) := by exact_mod_cast h
    linarith only [h']
  rw [← hratio, show (10000 : ℝ) = 100^2 by norm_num, ← div_pow]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  exact_mod_cast (show (2*r+1)^2 ≤ coreTiles.card from (card_vertex_square o r).symm.trans_le hCard)

end Lorentz.Exposure
