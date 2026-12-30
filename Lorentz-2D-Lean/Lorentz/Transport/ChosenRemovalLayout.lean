module

public import Lorentz.Transport.InitialEnergy
public import Lorentz.Transport.RemovalRecordMask

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget ArmCollisionSums
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- Sup distance between the actual grid centers is the stored
chosen center separation. -/
theorem chosenCenterDistance_eq_dist (anchor : Vertex) :
    centerDistance q hq n anchor j = fun i k ↦
      dist (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint
        (tileCenter anchor (selectedMeshIndex q hq n j) k.val).toPoint := by
  funext i k
  unfold centerDistance
  rw [tileSeparation_eq, tileCenter_dist_eq]

theorem chosenCenter_spacing (anchor : Vertex) {i k : Center q hq n j} (hik : i ≠ k) :
    20 * mesh q hq n j ≤
      dist (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint
        (tileCenter anchor (selectedMeshIndex q hq n j) k.val).toPoint := by
  have hL : 1 ≤ latticeSeparation i.val k.val := by
    by_contra! h
    have hx := (max_lt_iff.mp h).1
    have hy := (max_lt_iff.mp h).2
    apply hik
    apply Subtype.ext
    apply Prod.ext <;> omega
  rw [tileCenter_dist_eq,tileSeparation,mesh]
  push_cast
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hL)

private theorem mem_square_of_near_point {x y : Vertex} {r : ℕ}
    (h : dist x.toPoint y.toPoint ≤ (r : ℝ)) : y ∈ square x r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at h
  simp only [Vertex.toPoint] at h
  rw [mem_square]
  have h₁ : (x.1 : ℝ) - (r : ℝ) ≤ y.1 := by linarith only [h.1.2]
  have h₂ : (y.1 : ℝ) ≤ x.1 + (r : ℝ) := by linarith only [h.1.1]
  have h₃ : (x.2 : ℝ) - (r : ℝ) ≤ y.2 := by linarith only [h.2.2]
  have h₄ : (y.2 : ℝ) ≤ x.2 + (r : ℝ) := by linarith only [h.2.1]
  exact ⟨Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₁),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₂),
    Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₃),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₄)⟩

/-- Every actual nomination tile is wholly inside the padded physical
domain of the common energy and insertion law. -/
theorem chosenEnergy_tile_subset_sites (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hmesh : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024*2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤
        mesh q hq n j) :
    ∀ i, (input.tile i).sites ⊆ input.sites := by
  intro i y hy
  apply hpad
  apply mem_square_of_near_point
  let b := selectedMeshIndex q hq n j
  let d := mesh q hq n j
  let H : ℝ := (2:ℝ)^(n j)
  let p := tileCenter input.anchor b i.val
  have hp : dist (0 : Vertex).toPoint p.toPoint ≤ 20*H := by
    have hGrid := dist_toPoint_le_of_mem_square i.property
    have hGrid' : (latticeSeparation 0 i.val : ℝ) ≤ (2 : ℝ)^(n j-b) := by
      have he : dist (0 : Vertex).toPoint i.val.toPoint = (latticeSeparation 0 i.val : ℝ) := by
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,latticeSeparation,Nat.cast_max]
        have habs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
          calc
            _ = ((a.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
            _ = (|a| : ℤ) := congrArg (fun x : ℤ ↦ (x : ℝ)) (Int.natCast_natAbs a)
            _ = _ := Int.cast_abs
        simp only [Vertex.toPoint,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,zero_sub,abs_neg,habs]
      rw [← he]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hGrid
    have h0 : tileCenter input.anchor b 0 = 0 := by simp [hanchor,tileCenter]
    rw [← h0,tileCenter_dist_eq,tileSeparation]
    push_cast
    calc
      _ ≤ (20 * (2:ℝ)^b) * (2:ℝ)^(n j-b) :=
        mul_le_mul_of_nonneg_left hGrid' (by positivity)
      _ = 20*H := by unfold H; rw [mul_assoc,← pow_add,Nat.add_sub_of_le hmesh]
  have hd : d ≤ H := pow_le_pow_right₀ (by norm_num) hmesh
  have hh : 0 ≤ H := by unfold H; positivity
  have ht := htile i y hy
  have hb := dist_triangle (0 : Vertex).toPoint p.toPoint y.toPoint
  push_cast
  change dist (0 : Vertex).toPoint y.toPoint ≤ 1024*H
  linarith only [hp,hd,hh,ht,hb]

/-- The actual chosen domain partitions into the sampled nomination
tiles and their complement. This layout is ready for the finite
fresh-record partition of the physical law. -/
noncomputable def chosenRemovalLayout (input : EnergyInput q hq n j)
    (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤
        mesh q hq n j) : NominationRecord (Center q hq n j) where
  tile := input.tile
  exterior := input.sites \ Finset.univ.biUnion (fun i ↦ (input.tile i).sites)
  pairwise_disjoint := by
    intro i k hik
    apply Finset.disjoint_left.mpr
    intro y hi hk
    have hs := chosenCenter_spacing (q := q) (hq := hq) (n := n) (j := j) input.anchor hik
    have h₁ := htile i y hi
    have h₂ := htile k y hk
    let center (i : Center q hq n j) := tileCenter input.anchor (selectedMeshIndex q hq n j) i.val
    have ht := dist_triangle (center i).toPoint y.toPoint (center k).toPoint
    rw [dist_comm y.toPoint] at ht
    have hd : 0 < mesh q hq n j := by unfold mesh; positivity
    linarith only [hs,h₁,h₂,ht,hd]
  exterior_disjoint := by
    intro i
    apply Finset.disjoint_left.mpr
    intro y he hy
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩)
  nominated := fun _ ↦ none
  hidden := ∅

theorem chosenRemovalLayout_sites (input : EnergyInput q hq n j)
    (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤
        mesh q hq n j)
    (hsub : ∀ i, (input.tile i).sites ⊆ input.sites) :
    (chosenRemovalLayout input htile).sites = input.sites := by
  unfold NominationRecord.sites
  change (input.sites \ Finset.univ.biUnion (fun i ↦ (input.tile i).sites)) ∪
    Finset.univ.biUnion (fun i ↦ (input.tile i).sites) = _
  apply Finset.sdiff_union_of_subset
  intro y hy
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
  exact hsub i hi

end Lorentz.Transport
