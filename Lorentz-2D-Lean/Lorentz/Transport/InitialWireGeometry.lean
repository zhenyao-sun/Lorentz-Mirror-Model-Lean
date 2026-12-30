module

public import Lorentz.Transport.InitialWireCount
public import Lorentz.ExposureWireFinal

@[expose] public section

namespace Lorentz.Exposure

open ArmCollisionSums

private theorem square_triangle {x y z : Vertex} {r s : ℕ}
    (hy : y ∈ square x r) (hz : z ∈ square y s) : z ∈ square x (r+s) := by
  simp only [mem_square, Nat.cast_add] at hy hz ⊢
  omega

private theorem mem_square_entranceCellCenter (origin : Vertex) {cell : Vertex}
    {r p : ℕ} (hc : cell ∈ square 0 r) :
    entranceCellCenter origin p cell ∈ square origin (p*r) := by
  simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hc
  simp only [mem_square, entranceCellCenter, Nat.cast_mul]
  have hp : 0 ≤ (p : ℤ) := Int.natCast_nonneg _
  obtain ⟨hx, hx', hy, hy'⟩ := hc
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx hp],
    by linarith only [mul_le_mul_of_nonneg_left hx' hp],
    by linarith only [mul_le_mul_of_nonneg_left hy hp],
    by linarith only [mul_le_mul_of_nonneg_left hy' hp]⟩

/-- All cover centers lie in a deterministic enlargement of the cut. -/
theorem wireCoverCenters_subset_square (origin : Vertex) (R r : ℕ) :
    wireCoverCenters origin R r ⊆ square origin (R + r + 2) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  let p := r/8+1
  have hp : p ≤ r+1 := by dsimp [p]; omega
  have hm : ((R+1)/p+1)*p ≤ R+r+2 := by
    rw [Nat.add_mul, one_mul]
    have h := Nat.div_mul_le_self (R+1) p
    omega
  exact square_mono origin (by simpa only [mul_comm p] using hm)
    (mem_square_entranceCellCenter origin (p := p) hi)

/-- The band-cell centers used by a depth test stay within one extra step
of its auxiliary square. -/
theorem entranceBandCellCenter_mem_square (origin : Vertex) {cell : Vertex} {r t : ℕ}
    (hc : cell ∈ entranceBandCellDomain r t) :
    entranceCellCenter origin t cell ∈ square origin (r+t) := by
  have hm : (r/t+1)*t ≤ r+t := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self r t) t
  exact square_mono origin (by simpa only [mul_comm t] using hm)
    (mem_square_entranceCellCenter origin (p := t) hc)

/-- The fixed padded index square used by the physical energy contains
the complete local grid needed for any core whose center is within six
nominal dyadic radii. -/
theorem coreGrid_subset_energyGrid (anchor center : Vertex) {b a n : ℕ}
    (hba : b ≤ a) (han : a ≤ n) (hc : center ∈ square anchor (6 * 2^n)) :
    square (cellGridOrigin anchor center b) (2^(a-b)/100) ⊆ square 0 (2^(n-b)) := by
  intro v hv
  let L := (2 : ℕ)^(a-b)/100
  let J := (2 : ℕ)^(n-b)
  let d := (2 : ℤ)^b
  let H := (2 : ℤ)^n
  let m := 20*d
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : 0 < m := by dsimp [m]; omega
  have he : d * (J : ℤ) = H := by
    simp only [d, J, H, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' (hba.trans han)]
  have hL : 2*(L : ℤ) ≤ J := by
    have hpow : (2 : ℕ)^(a-b) ≤ (2 : ℕ)^(n-b) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv := Nat.div_mul_le_self (2^(a-b)) 100
    exact_mod_cast (show 2*L ≤ J by dsimp [L, J]; omega)
  have hmargin : 6 * H ≤ m * ((J : ℤ) - L) := by
    have h := mul_le_mul_of_nonneg_left hL hd.le
    have hH : 0 ≤ H := by dsimp [H]; positivity
    dsimp only [m]
    nlinarith only [h, he, hH]
  have hcoord (c x : ℤ) (hcl : -(6*H) ≤ c) (hcr : c ≤ 6*H)
      (hx : c/m - L ≤ x ∧ x ≤ c/m + L) : -(J : ℤ) ≤ x ∧ x ≤ J := by
    have hq := Int.mul_ediv_add_emod c m
    have hr := Int.emod_nonneg c hm.ne'
    have hs := Int.emod_lt_of_pos c hm
    constructor
    · by_contra! hf
      have hb : c/m + 1 ≤ -((J : ℤ)-L) := by omega
      have ht := mul_le_mul_of_nonneg_left hb hm.le
      nlinarith only [hcl, hmargin, hq, hs, ht]
    · by_contra! hf
      have hb : (J : ℤ)-L+1 ≤ c/m := by omega
      have ht := mul_le_mul_of_nonneg_left hb hm.le
      nlinarith only [hcr, hmargin, hq, hr, ht, hm]
  obtain ⟨hx0,hx1,hy0,hy1⟩ := (mem_square _ _ _).mp hc
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hx0 hx1 hy0 hy1
  change v ∈ square (cellGridOrigin anchor center b) L at hv
  obtain ⟨hx,hx',hy,hy'⟩ := (mem_square _ _ _).mp hv
  have hxv := hcoord (center.1-anchor.1) v.1 (by dsimp only [H]; omega)
    (by dsimp only [H]; omega) ⟨hx, hx'⟩
  have hyv := hcoord (center.2-anchor.2) v.2 (by dsimp only [H]; omega)
    (by dsimp only [H]; omega) ⟨hy, hy'⟩
  simpa only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] using
    And.intro hxv.1 (And.intro hxv.2 (And.intro hyv.1 hyv.2))

/-- One fixed physical domain and the exact padded energy grid suffice
for any nontrivial wire test, even when its auxiliary squares cross the
energy cut. -/
theorem wireExposureWindows_of_paddedEnergyDomain (anchor : Vertex)
    {sites : Finset Vertex} {n R N u b : ℕ}
    (hsites : square anchor (1024 * 2^n) ⊆ sites) (hR : R ≤ 2^n)
    (hba : b ≤ u+6) (han : u+6 ≤ n) (hN : 0 < N) (hdepth : N*2^(u+6) ≤ 2^n) :
    WireExposureWindows sites (square 0 (2^(n-b))) anchor anchor R N u b (u+11) := by
  let H := (2 : ℕ)^n
  let t := (2 : ℕ)^(u+6)
  let r := N*t
  have hH : 0 < H := by dsimp [H]; positivity
  have ht : t ≤ H := Nat.pow_le_pow_right (by decide) han
  have hr : r ≤ H := hdepth
  have hv (v : Vertex) (hv : v ∈ wireCoverCenters anchor R r) : v ∈ square anchor (4*H) :=
    square_mono anchor (by omega) (wireCoverCenters_subset_square _ _ _ hv)
  have hc (v : Vertex) (hv' : v ∈ wireCoverCenters anchor R r) (cell : Vertex)
      (hc' : cell ∈ entranceBandCellDomain r t) :
      entranceCellCenter v t cell ∈ square anchor (6*H) :=
    square_mono anchor (by omega) (square_triangle (hv v hv')
      (entranceBandCellCenter_mem_square v hc'))
  have ht256 : (2 : ℕ)^(u+6+8) ≤ 256*H := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ ht
  have htile (i : ↥(square 0 (2^(n-b)))) :
      square (tileCenter anchor b i.val) (2^(u+6+8)) ⊆ sites := by
    have hpow : (2 : ℕ)^b * (2 : ℕ)^(n-b) = H := by
      rw [← pow_add, Nat.add_sub_cancel' (hba.trans han)]
    have hpos : tileCenter anchor b i.val ∈ square anchor (20*H) := by
      have h := mem_square_entranceCellCenter anchor (p := 20*2^b) i.property
      simp only [entranceCellCenter, tileCenter, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_assoc, hpow] at h ⊢
      exact h
    intro x hx
    exact hsites (square_mono anchor (by omega) (square_triangle hpos hx))
  refine ⟨htile, fun i ↦ by convert htile i using 1, ?_, ?_, ?_, ?_⟩
  · intro v hv' x hx
    exact hsites (square_mono anchor (by omega) (square_triangle (hv v hv') hx))
  · intro v hv' j hj x hx
    have hj' : j ∈ square v (10*H) :=
      square_mono v (by omega) (wireCoverCenters_subset_square _ _ _ hj)
    exact hsites (square_mono anchor (by omega)
      (square_triangle (square_triangle (hv v hv') hj') hx))
  · intro v hv' cell hc' x hx
    exact hsites (square_mono anchor (by omega) (square_triangle (hc v hv' cell hc') hx))
  · intro v hv' cell hc'
    exact coreGrid_subset_energyGrid anchor _ hba han (hc v hv' cell hc')

/-- The smaller packing windows for bounded depths fit in the very
same physical domain. -/
theorem packingWindows_of_paddedEnergyDomain (anchor : Vertex)
    {sites : Finset Vertex} {H R r u : ℕ}
    (hsites : square anchor (1024 * H) ⊆ sites) (hH : 0 < H)
    (hR : R ≤ H) (hr : r ≤ H) (hu : 2^u ≤ H)
    {v : Vertex} (hv : v ∈ wireCoverCenters anchor R r)
    {j : Vertex} (hj : j ∈ wireCoverCenters v r (8*(2^u-1))) :
    square j (8*2^u+1) ⊆ sites := by
  have hv' : v ∈ square anchor (4*H) :=
    square_mono anchor (by omega) (wireCoverCenters_subset_square _ _ _ hv)
  have hj' : j ∈ square v (11*H) :=
    square_mono v (by omega) (wireCoverCenters_subset_square _ _ _ hj)
  intro x hx
  exact hsites (square_mono anchor (by omega)
    (square_triangle (square_triangle hv' hj') hx))

end Lorentz.Exposure
