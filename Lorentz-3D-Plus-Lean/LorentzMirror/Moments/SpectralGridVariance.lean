import LorentzMirror.Moments.GridCoordinateVariance
import Mathlib.Data.Nat.Log

namespace LorentzMirror.Moments

open scoped Classical BigOperators

abbrev SpectralGrid (d L : ℕ) := Fin d → Fin L

variable {d L : ℕ} [NeZero L]

private def rowBase (i : Fin d) (x : SpectralGrid d L) : {y : SpectralGrid d L // y i = 0} :=
  ⟨Function.update x i 0, Function.update_self i 0 x⟩

private def rowChart (i : Fin d) :
    SpectralGrid d L ≃ ({y : SpectralGrid d L // y i = 0} × Fin L) where
  toFun x := (rowBase i x, x i)
  invFun y := Function.update y.1.val i y.2
  left_inv x := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [rowBase, Function.update_of_ne hj]
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simp [rowBase,y.1.property]
      · simp [rowBase,Function.update_of_ne hj]
    · simp

noncomputable def rowValue (g : SpectralGrid d L → ℝ) (i : Fin d)
    (y : {x : SpectralGrid d L // x i = 0}) (j : ℕ) : ℝ :=
  if hj : j < L then g (Function.update y.val i ⟨j,hj⟩) else 0

/-- Positive internal grid edges, with an index per coordinate row
and position. Every edge is counted once. -/
noncomputable def spectralGridEnergy (g : SpectralGrid d L → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ y : {x : SpectralGrid d L // x i = 0},
    ∑ j ∈ Finset.range (L - 1), (rowValue g i y (j+1) - rowValue g i y j)^2

/-- The cube Poincaré estimate for one exact box of grid cells. The
constant multiplies the actual positive internal edge sum. -/
theorem spectralGrid_variance (g : SpectralGrid d L → ℝ) :
    (∑ x, (g x - (∑ y, g y) / Fintype.card (SpectralGrid d L))^2) ≤
      2 * (d : ℝ) * (L : ℝ)^2 * spectralGridEnergy g := by
  let z (i : Fin d) (x : SpectralGrid d L) :=
    (∑ k ∈ Finset.range L, rowValue g i (rowBase i x) k) / (L : ℝ)
  have hconst (i : Fin d) (x : SpectralGrid d L) (j : Fin L) :
      z i (Function.update x i j) = z i x := by
    have hb : rowBase i (Function.update x i j) = rowBase i x := by
      apply Subtype.ext
      funext k
      by_cases hk : k = i <;> simp [rowBase,hk,Function.update_of_ne]
    simp only [z, hb]
  have hrow (i : Fin d) :
      (∑ x, (g x - z i x)^2) ≤ (L : ℝ)^2 * ∑ y : {x : SpectralGrid d L // x i = 0},
        ∑ j ∈ Finset.range (L - 1), (rowValue g i y (j+1) - rowValue g i y j)^2 := by
    let energy (y : {x : SpectralGrid d L // x i = 0}) :=
      ∑ j ∈ Finset.range (L - 1), (rowValue g i y (j+1) - rowValue g i y j)^2
    have hbound (x : SpectralGrid d L) :
        (g x - z i x)^2 ≤ (L : ℝ) * energy (rowBase i x) := by
      have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
      have hs : L - 1 + 1 = L := by omega
      have he := line_sq_mean_deviation_le (L - 1) (rowValue g i (rowBase i x))
        (i := x i) (show (x i).val ≤ L - 1 from by have := (x i).isLt; omega)
      have hval : rowValue g i (rowBase i x) (x i) = g x := by
        rw [rowValue, dite_eq_left (x i).isLt]
        exact congrArg g ((rowChart i).left_inv x)
      have hsR : ((L - 1 : ℕ) : ℝ) + 1 = L := by exact_mod_cast hs
      rw [hval, hsR, hs] at he
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsum : (∑ x, energy (rowBase i x)) = (L : ℝ) * ∑ y, energy y := by
      have h := Equiv.sum_comp (rowChart i)
        (fun y : {x : SpectralGrid d L // x i = 0} × Fin L => energy y.1)
      change (∑ x, energy (rowBase i x)) = _ at h
      rw [h, Fintype.sum_prod_type]
      simp [Finset.mul_sum]
    calc
      _ ≤ ∑ x, (L : ℝ) * energy (rowBase i x) := Finset.sum_le_sum fun x _ => hbound x
      _ = _ := by rw [← Finset.mul_sum, hsum]; ring
  have hv := grid_coordinate_variance g z hconst
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hrow i)
  rw [← Finset.mul_sum] at hsum
  apply hv.trans
  unfold spectralGridEnergy
  convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (d : ℝ) by positivity) using 1 <;> ring

/-- For a box shorter than the requested spectral scale, one can
impose the actual exterior zero condition along a single axis and
use no block-mean constraints. -/
theorem spectralGrid_grounded (g : SpectralGrid d L → ℝ) (i : Fin d) :
    (∑ x, (g x)^2) ≤ (L : ℝ)^2 *
      ∑ y : {x : SpectralGrid d L // x i = 0},
        ∑ j ∈ Finset.range L, (rowValue g i y (j+1) - rowValue g i y j)^2 := by
  let energy (y : {x : SpectralGrid d L // x i = 0}) :=
    ∑ j ∈ Finset.range L, (rowValue g i y (j+1) - rowValue g i y j)^2
  have hpoint (x : SpectralGrid d L) : (g x)^2 ≤ (L : ℝ) * energy (rowBase i x) := by
    have hval : rowValue g i (rowBase i x) (x i) = g x := by
      rw [rowValue, dite_eq_left (x i).isLt]
      exact congrArg g ((rowChart i).left_inv x)
    have hz : rowValue g i (rowBase i x) L = 0 := by simp [rowValue]
    have h := line_sq_difference_le L (rowValue g i (rowBase i x))
      (Nat.le_of_lt (x i).isLt) (le_refl L)
    rwa [hval, hz, sub_zero] at h
  have hsum : (∑ x, energy (rowBase i x)) = (L : ℝ) * ∑ y, energy y := by
    have h := Equiv.sum_comp (rowChart i)
      (fun y : {x : SpectralGrid d L // x i = 0} × Fin L => energy y.1)
    change (∑ x, energy (rowBase i x)) = _ at h
    rw [h, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  calc
    _ ≤ ∑ x, (L : ℝ) * energy (rowBase i x) := Finset.sum_le_sum fun x _ => hpoint x
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

/-- A positive internal grid edge, identified by its axis and tail. -/
abbrev SpectralEdge (d L : ℕ) :=
  Σ i : Fin d, {x : SpectralGrid d L // (x i).val + 1 < L}

def SpectralEdge.head {d L : ℕ} (e : SpectralEdge d L) : SpectralGrid d L :=
  Function.update e.2.val e.1 ⟨(e.2.val e.1).val+1,e.2.property⟩

noncomputable def spectralEdgeEnergy {d L : ℕ} (g : SpectralGrid d L → ℝ) :=
  ∑ e : SpectralEdge d L, (g e.head - g e.2.val)^2

private def rowEdgeChart (i : Fin d) :
    ({x : SpectralGrid d L // x i = 0} × Fin (L-1)) ≃
      {x : SpectralGrid d L // (x i).val+1 < L} where
  toFun p := ⟨Function.update p.1.val i ⟨p.2.val, by have := p.2.isLt; omega⟩, by
    simp only [Function.update_self]
    have := p.2.isLt
    omega⟩
  invFun x := (rowBase i x.val, ⟨(x.val i).val, by have := x.property; omega⟩)
  left_inv p := by
    apply Prod.ext
    · change rowBase i (Function.update p.1.val i ⟨p.2.val, by have := p.2.isLt; omega⟩) = p.1
      exact congrArg (fun z : {x : SpectralGrid d L // x i = 0} × Fin L => z.1)
        ((rowChart i).right_inv (p.1,⟨p.2.val, by have := p.2.isLt; omega⟩))
    · exact Fin.ext (by simp)
  right_inv x := Subtype.ext ((rowChart i).left_inv x.val)

/-- The row-based Poincaré estimate charges the usual positive
internal cube edges exactly once. -/
theorem spectralGridEnergy_eq_edgeEnergy (g : SpectralGrid d L → ℝ) :
    spectralGridEnergy g = spectralEdgeEnergy g := by
  unfold spectralGridEnergy spectralEdgeEnergy
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (rowEdgeChart i), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Fin.sum_univ_eq_sum_range (fun j => (rowValue g i y (j+1) - rowValue g i y j)^2)]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val + 1 < L := by have := j.isLt; omega
  have hj₀ : j.val < L := by omega
  simp [rowValue, hj, hj₀, SpectralEdge.head, rowEdgeChart, Function.update_idem]

/-- Partition a grid of side `m*L` into all `m^d` disjoint cubes of
side `L`, with an exact coordinate chart. -/
def spectralBlockChart (d m L : ℕ) : SpectralGrid d m × SpectralGrid d L ≃ SpectralGrid d (m*L) where
  toFun xy i := finProdFinEquiv (xy.1 i, xy.2 i)
  invFun x := (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
  left_inv xy := by apply Prod.ext <;> funext i <;> simp
  right_inv x := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (x i)

private def spectralBlockEdge (m : ℕ) (t : SpectralGrid d m × SpectralEdge d L) :
    SpectralEdge d (m*L) :=
  ⟨t.2.1, ⟨spectralBlockChart d m L (t.1,t.2.2.val), by
    change ((t.2.2.val t.2.1).val + L * (t.1 t.2.1).val) + 1 < m * L
    have he := t.2.2.property
    have h := Nat.mul_le_mul_left L (t.1 t.2.1).isLt
    rw [Nat.mul_succ, mul_comm L m] at h
    omega⟩⟩

private theorem spectralBlockEdge_injective (m : ℕ) :
    Function.Injective (spectralBlockEdge (d := d) (L := L) m) := by
  rintro ⟨a,i,x⟩ ⟨b,j,y⟩ h
  have haxis : i = j := congrArg Sigma.fst h
  have htail : (a,x.val) = (b,y.val) := (spectralBlockChart d m L).injective
    (congrArg (fun e : SpectralEdge d (m*L) => e.2.val) h)
  have hleft : a = b := congrArg Prod.fst htail
  have hright : x.val = y.val := congrArg Prod.snd htail
  subst j
  exact Prod.ext hleft (congrArg (Sigma.mk i) (Subtype.ext hright))

private theorem spectralBlockEdge_head (m : ℕ) (t : SpectralGrid d m × SpectralEdge d L) :
    (spectralBlockEdge m t).head = spectralBlockChart d m L (t.1,t.2.head) := by
  funext i
  apply Fin.ext
  by_cases h : i = t.2.1
  · subst i
    simp only [spectralBlockEdge, SpectralEdge.head, Function.update_self]
    change ((t.2.2.val t.2.1).val + L * (t.1 t.2.1).val) + 1 =
      ((Function.update t.2.2.val t.2.1 ⟨_,t.2.2.property⟩ t.2.1).val + L * (t.1 t.2.1).val)
    simp only [Function.update_self]
    omega
  · simp [spectralBlockEdge, SpectralEdge.head,spectralBlockChart, Function.update_of_ne h]

/-- The actual block-mean constraints use `m^d` cubes. Internal
edges of the cubes embed injectively into the ambient grid, so there
is no loss from summing the local Poincaré estimates. -/
theorem spectralGrid_blocks (m : ℕ) (g : SpectralGrid d (m*L) → ℝ)
    (zeroMean : ∀ x : SpectralGrid d m, ∑ y : SpectralGrid d L, g (spectralBlockChart d m L (x,y)) = 0) :
    (∑ x, (g x)^2) ≤ 2 * (d : ℝ) * (L : ℝ)^2 * spectralEdgeEnergy g := by
  let f (x : SpectralGrid d m) (y : SpectralGrid d L) := g (spectralBlockChart d m L (x,y))
  let C := 2 * (d : ℝ) * (L : ℝ)^2
  let emb : SpectralGrid d m × SpectralEdge d L ↪ SpectralEdge d (m*L) :=
    ⟨spectralBlockEdge m,spectralBlockEdge_injective m⟩
  have hlocal (x : SpectralGrid d m) : (∑ y, (f x y)^2) ≤ C * spectralEdgeEnergy (f x) := by
    have h := spectralGrid_variance (f x)
    rw [show (∑ y, f x y) = 0 from zeroMean x, zero_div, spectralGridEnergy_eq_edgeEnergy] at h
    simpa only [sub_zero] using h
  calc
    _ = ∑ x : SpectralGrid d m, ∑ y : SpectralGrid d L, (f x y)^2 := by
      rw [← Equiv.sum_comp (spectralBlockChart d m L), Fintype.sum_prod_type]
    _ ≤ ∑ x : SpectralGrid d m, C * spectralEdgeEnergy (f x) :=
      Finset.sum_le_sum fun x _ => hlocal x
    _ = C * ∑ t : SpectralGrid d m × SpectralEdge d L,
        (g (emb t).head - g (emb t).2.val)^2 := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro e _
      change (g (spectralBlockChart d m L (x,e.head)) - g (spectralBlockChart d m L (x,e.2.val)))^2 = _
      rw [show emb (x,e) = spectralBlockEdge m (x,e) from rfl, spectralBlockEdge_head]
      rfl
    _ = C * ∑ e ∈ Finset.univ.map emb, (g e.head - g e.2.val)^2 := by rw [Finset.sum_map]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by dsimp [C]; positivity)

/-- Use a branching-power scale inside the box. This gives exact
divisibility, no partial blocks, and at most `b^d * V/R^3` block means
in dimension at least three. -/
theorem spectralBlockScale (d b top R : ℕ) (hd : 3 ≤ d) (hb : 1 < b)
    (hR : 0 < R) (hfit : R ≤ b^top) :
    let L := b ^ Nat.log b R
    let m := b ^ (top - Nat.log b R)
    m * L = b^top ∧ L ≤ R ∧ (m : ℝ)^d ≤ ((b^top : ℕ) : ℝ)^d * (b : ℝ)^d / (R : ℝ)^3 := by
  intro L m
  have hlog : Nat.log b R ≤ top := by
    by_contra! hn
    exact (Nat.not_lt_of_ge (Nat.pow_log_le_self b hR.ne'))
      (hfit.trans_lt (Nat.pow_lt_pow_right hb hn))
  have hprod : m * L = b^top := by
    dsimp [L,m]
    rw [← pow_add, Nat.sub_add_cancel hlog]
  refine ⟨hprod, Nat.pow_log_le_self b hR.ne', ?_⟩
  have hupper : R ≤ L * b := (Nat.lt_pow_succ_log_self hb R).le.trans_eq (pow_succ _ _)
  have hsize : m * R ≤ b^top * b := by
    simpa only [← mul_assoc,hprod] using Nat.mul_le_mul_left m hupper
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hpower : (m : ℝ)^d * (R : ℝ)^d ≤ ((b^top : ℕ) : ℝ)^d * (b : ℝ)^d := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsize) _
  apply (le_div_iff₀ (pow_pos hR' _)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ hd) (by positivity)).trans hpower

end LorentzMirror.Moments
