import LorentzMirror.Escape.Retention.ClippedTripleSelection
import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport
import LorentzMirror.Escape.Retention.ProbeBoundaryCount

namespace LorentzMirror.Retention

open LorentzMirror.Moments.CutVolume
open scoped Classical

variable {d : ℕ}

theorem mem_cellSites_iff_coordinates {lower x : Site d} {W : ℕ} :
    x ∈ cellSites lower W ↔ ∀ i, lower i ≤ x i ∧ x i < lower i+(W:ℤ) := by
  classical
  constructor
  · rintro hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    intro i
    change lower i ≤ lower i+(t i).val ∧ lower i+(t i).val < lower i+(W:ℤ)
    have he := (t i).isLt
    omega
  · intro hx
    let t (i : Fin d) : Fin W := ⟨(x i-lower i).toNat,by have hi := hx i; omega⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
    funext i
    change lower i+((x i-lower i).toNat:ℤ) = x i
    have hi := hx i
    omega

def clippedTripleLower (ambientLo origin : Site d) (B : ℕ) (cell : Site d) : Site d :=
  fun i => max (ambientLo i) (origin i+(B:ℤ)*(cell i-1))

def clippedTripleUpper (ambientLo origin : Site d) (ambientWidth B : ℕ) (cell : Site d) : Site d :=
  fun i => min (ambientLo i+(ambientWidth:ℤ)) (origin i+(B:ℤ)*(cell i+2))

def clippedTripleWidth (ambientLo origin : Site d) (ambientWidth B : ℕ) (cell : Site d)
    (i : Fin d) : ℕ :=
  (clippedTripleUpper ambientLo origin ambientWidth B cell i -
    clippedTripleLower ambientLo origin B cell i).toNat

/-- Because the full elementary cell is present, the clipped triple
has between B and 3B sites on every axis. -/
theorem clippedTripleWidth_bounds (ambientLo origin cell : Site d) (ambientWidth B : ℕ)
    (hcell : cellSites (fun i => origin i+(B:ℤ)*cell i) B ⊆ cellSites ambientLo ambientWidth)
    (hB : 0 < B) (i : Fin d) :
    B ≤ clippedTripleWidth ambientLo origin ambientWidth B cell i ∧
      clippedTripleWidth ambientLo origin ambientWidth B cell i ≤ 3*B := by
  let corner : Site d := fun j => origin j+(B:ℤ)*cell j
  have hc (k : ℕ) (hk : k < B) :
      ambientLo i ≤ corner i+(k:ℤ) ∧ corner i+(k:ℤ) < ambientLo i+(ambientWidth:ℤ) := by
    let q : Site d := fun j => corner j+(k:ℤ)
    have hq : q ∈ cellSites corner B := mem_cellSites_iff_coordinates.mpr (by
      intro j
      change corner j ≤ corner j+(k:ℤ) ∧ corner j+(k:ℤ) < corner j+(B:ℤ)
      omega)
    exact mem_cellSites_iff_coordinates.mp (hcell hq) i
  have hlo : ambientLo i ≤ corner i := by simpa using (hc 0 hB).1
  have hhi : corner i+(B:ℤ) ≤ ambientLo i+(ambientWidth:ℤ) := by
    have hi := (hc (B-1) (by omega)).2
    omega
  have hc₁ : clippedTripleLower ambientLo origin B cell i ≤ corner i := by
    unfold clippedTripleLower
    exact max_le hlo (by dsimp [corner]; nlinarith [Nat.cast_nonneg (α := ℤ) B])
  have hc₂ : corner i+(B:ℤ) ≤ clippedTripleUpper ambientLo origin ambientWidth B cell i := by
    unfold clippedTripleUpper
    exact le_min hhi (by dsimp [corner]; nlinarith [Nat.cast_nonneg (α := ℤ) B])
  have hupper := min_le_right (ambientLo i+(ambientWidth:ℤ)) (origin i+(B:ℤ)*(cell i+2))
  have hlower := le_max_right (ambientLo i) (origin i+(B:ℤ)*(cell i-1))
  change _ ≤ clippedTripleUpper ambientLo origin ambientWidth B cell i at hc₂
  change clippedTripleUpper ambientLo origin ambientWidth B cell i ≤ _ at hupper
  change _ ≤ clippedTripleLower ambientLo origin B cell i at hlower
  have hspan : clippedTripleUpper ambientLo origin ambientWidth B cell i -
      clippedTripleLower ambientLo origin B cell i ≤ 3*(B:ℤ) := by
    nlinarith only [hupper,hlower]
  unfold clippedTripleWidth
  omega

/-- The positive spatial chart parametrizes precisely the actual triple
clipped by the rectangular ambient cell. -/
theorem clippedTriple_chart_range (ambientLo origin cell : Site d) (ambientWidth B : ℕ) :
    Set.range (clippedSite (width := clippedTripleWidth ambientLo origin ambientWidth B cell)
      (clippedTripleLower ambientLo origin B cell) (fun _ => true)) =
      (clippedTripleCell (cellSites ambientLo ambientWidth) origin B cell : Set (Site d)) := by
  ext x
  let lo := clippedTripleLower ambientLo origin B cell
  let hi := clippedTripleUpper ambientLo origin ambientWidth B cell
  have hx : x ∈ (clippedTripleCell (cellSites ambientLo ambientWidth) origin B cell :
      Set (Site d)) ↔ ∀ i, lo i ≤ x i ∧ x i < hi i := by
    change x ∈ (cellSites (fun i => origin i+(B:ℤ)*(cell i-1)) (3*B)) ∩
      (cellSites ambientLo ambientWidth) ↔ _
    rw [Finset.mem_inter,mem_cellSites_iff_coordinates,mem_cellSites_iff_coordinates]
    constructor
    · rintro ⟨h,z⟩ i
      have h₁ := h i
      have h₂ := z i
      simp only [lo,hi,clippedTripleLower,clippedTripleUpper,Nat.cast_mul,Nat.cast_ofNat] at *
      have he : origin i+(B:ℤ)*(cell i-1)+3*B = origin i+(B:ℤ)*(cell i+2) := by ring
      exact ⟨max_le h₂.1 h₁.1,lt_min h₂.2 (by linarith only [h₁.2,he])⟩
    · intro h
      constructor
      · intro i
        obtain ⟨hl,hu⟩ := h i
        simp [lo,hi,clippedTripleLower,clippedTripleUpper] at hl hu
        refine ⟨hl.2,?_⟩
        push_cast
        have he : origin i+(B:ℤ)*(cell i-1)+3*B = origin i+(B:ℤ)*(cell i+2) := by ring
        linarith only [hu.2,he]
      · intro i
        obtain ⟨hl,hu⟩ := h i
        simp [lo,hi,clippedTripleLower,clippedTripleUpper] at hl hu
        exact ⟨hl.1,hu.1⟩
  rw [hx]
  constructor
  · rintro ⟨t,rfl⟩ i
    have he := (t i).isLt
    change (t i).val < (hi i-lo i).toNat at he
    change lo i ≤ lo i+(t i).val ∧ lo i+(t i).val < hi i
    omega
  · intro h
    let t (i : Fin d) : Fin (clippedTripleWidth ambientLo origin ambientWidth B cell i) :=
      ⟨(x i-lo i).toNat,by
        change (x i-lo i).toNat < (hi i-lo i).toNat
        have he := h i
        omega⟩
    refine ⟨t,?_⟩
    funext i
    change lo i+((x i-lo i).toNat:ℤ) = x i
    have he := h i
    omega

end LorentzMirror.Retention
