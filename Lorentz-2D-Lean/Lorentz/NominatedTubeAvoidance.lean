module

public import Lorentz.GridSupportGeometry
public import Lorentz.NominationSquare

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Geometry

/-- The extra half bond on each side accounts for the distinction
between the position of a switch and the midpoint of its incoming bond. -/
private def midpointHalo (Q : NominationSquare) : Set Point :=
  Set.Icc (Q.rectangle.left.level - 1/2) (Q.rectangle.right.level + 1/2) ×ˢ
    Set.Icc (Q.rectangle.bottom.level - 1/2) (Q.rectangle.top.level + 1/2)

private theorem pointRadius_le_halo {Q : NominationSquare} {p q : Point}
    (hp : p ∈ midpointHalo Q) (hq : q ∈ midpointHalo Q) :
    pointRadius p q ≤ Q.size + 1 := by
  obtain ⟨⟨hp₁,hp₂⟩,hp₃,hp₄⟩ := hp
  obtain ⟨⟨hq₁,hq₂⟩,hq₃,hq₄⟩ := hq
  apply max_le
  · exact abs_le.mpr ⟨by linarith [Q.width], by linarith [Q.width]⟩
  · exact abs_le.mpr ⟨by linarith [Q.height], by linarith [Q.height]⟩

private theorem midpoint_mem_halo {Q : NominationSquare} (d : Dart) (x : Vertex)
    (hx : x ∈ Q.rectangle.vertices) (he : x = d.tail ∨ x = d.head) :
    d.point (1/2) ∈ midpointHalo Q := by
  obtain ⟨⟨hx₁,hx₂⟩,hx₃,hx₄⟩ := (Q.rectangle.mem_vertices x).mp hx
  have h := dart_midpoint_distance d x he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  change ((_ ≤ (d.point (1/2)).1 ∧ (d.point (1/2)).1 ≤ _) ∧
    (_ ≤ (d.point (1/2)).2 ∧ (d.point (1/2)).2 ≤ _))
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- One of the three collision templates misses both actual lattice
tiles at every endpoint of every bond in its tube. -/
theorem exists_supportTube_avoids_two_nominationSquares (A B : NominationSquare)
    (origin : Point) (b ell k : ℕ) (hsep : b + 30 ≤ ell) (hk : ell - 1 ≤ k)
    (hA : A.size ≤ (2 : ℝ)^b) (hB : B.size ≤ (2 : ℝ)^b) :
    ∃ i : Fin 3, ∀ d : Dart, supportTube (supportScale (2 ^ (k - 24)) i)
      (d.point (1/2) - origin) →
      (d.head ∉ A.rectangle.vertices ∧ d.tail ∉ A.rectangle.vertices) ∧
        (d.head ∉ B.rectangle.vertices ∧ d.tail ∉ B.rectangle.vertices) := by
  have hp : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  obtain ⟨i, hiA, hiB⟩ := exists_support_misses_tiles_dyadic (midpointHalo A)
    (midpointHalo B) origin b ell k hsep hk
    (fun p hp q hq ↦ (pointRadius_le_halo hp hq).trans (by linarith))
    (fun p hp q hq ↦ (pointRadius_le_halo hp hq).trans (by linarith))
  refine ⟨i, fun d hd ↦ ?_⟩
  have hpos : 0 < supportScale (2 ^ (k - 24)) i := by unfold supportScale; split_ifs <;> positivity
  have hband : d.point (1/2) ∈ supportBand origin (2 ^ (k - 24)) i := by
    simpa [supportBand, pointRadius, Set.mem_ofPred_eq] using supportTube_radial _ hpos hd
  have avoid (Q : NominationSquare) (hQ : Disjoint (midpointHalo Q)
      (supportBand origin (2 ^ (k - 24)) i)) (x : Vertex)
      (he : x = d.tail ∨ x = d.head) : x ∉ Q.rectangle.vertices :=
    fun hx ↦ Set.disjoint_left.mp hQ (midpoint_mem_halo d x hx he) hband
  exact ⟨⟨avoid A hiA _ (Or.inr rfl), avoid A hiA _ (Or.inl rfl)⟩,
    avoid B hiB _ (Or.inr rfl), avoid B hiB _ (Or.inl rfl)⟩

/-- A first-loss support at the frozen mesh misses every physical
site of a tile fitting inside the half-radius square about the nominee. -/
theorem firstLoss_supportTube_avoids_tile (x near : Vertex) (tile : Finset Vertex) (v : ℕ)
    (hv : 11 ≤ v) (htile : tile ⊆ square x (2 ^ (v - 1)))
    (hfar : (2 : ℝ)^v ≤ pointRadius x.toPoint near.toPoint) (d : Dart)
    (hd : supportTube ((2 : ℕ) ^ (v - 11))
      (d.point (1/2) - lowerSupportOrigin near (2 ^ (v - 11)))) :
    d.head ∉ tile ∧ d.tail ∉ tile := by
  have he : v = (v - 11) + 11 := by omega
  have he' : v - 1 = (v - 11) + 10 := by omega
  have hp : (1 : ℝ) ≤ 2 ^ (v - 11) := one_le_pow₀ (by norm_num)
  have hr : ((2 ^ (v - 1) : ℕ) : ℝ) = 1024 * (2 : ℝ) ^ (v - 11) := by
    push_cast
    rw [he', pow_add]
    ring
  have hFar : 2 * ((2 ^ (v - 1) : ℕ) : ℝ) ≤ pointRadius x.toPoint near.toPoint := by
    rw [hr]
    calc
      _ = (2 : ℝ)^v := by
        conv_rhs => rw [he, pow_add]
        ring
      _ ≤ _ := hfar
  have hmesh : 12 * ((2 ^ (v - 11) : ℕ) : ℝ) + 1/2 < ((2 ^ (v - 1) : ℕ) : ℝ) := by
    rw [hr]
    push_cast
    linarith
  obtain ⟨h₁,h₂⟩ := supportTube_midpoint_avoids_square_center x near (2 ^ (v - 11))
    (2 ^ (v - 1)) (by positivity) hFar hmesh d (by push_cast; exact hd)
  exact ⟨fun h ↦ h₂ (htile h), fun h ↦ h₁ (htile h)⟩

/-- In coordinates fixed relative to the tile, the dyadic scale ratio
gives a constant support catalog independent of the observed nominee. -/
theorem supportingTemplate_mem_dyadic (normal : Direction) (z t : ℤ) (k mesh : ℕ)
    (hm : mesh ≤ k) (hz : |z| ≤ (2 : ℤ) ^ (k + 2)) (ht : |t| ≤ (2 : ℤ) ^ (k + 2)) :
    ((normal, externalLineIndex z (2 ^ (k - mesh))), supportingTangentIndex t (2 ^ (k - mesh))) ∈
      supportingTemplates (2 ^ (mesh + 2)) := by
  have he : (k - mesh) + (mesh + 2) = k + 2 := by omega
  have hp : ((2 ^ (k - mesh) : ℕ) : ℤ) * ((2 ^ (mesh + 2) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 2) := by
    push_cast
    rw [← pow_add, he]
  exact supportingTemplate_mem normal z t _ _ (by positivity) (by rwa [hp]) (by rwa [hp])

/-- Extrema within dyadic distance of a nomination are assigned to a
catalog based at the fixed tile anchor. This index set is the same for
all nominations in the tile. -/
theorem nominated_supportingTemplate_mem (normal : Direction)
    (anchor x near : Vertex) (b k mesh : ℕ) (hm : mesh ≤ k) (hb : b ≤ k + 1)
    (hx : x ∈ square anchor (2 ^ b)) (hn : near ∈ square x (2 ^ (k + 1))) :
    ((normal, externalLineIndex (anchor.2 - near.2) (2 ^ (k - mesh))),
      supportingTangentIndex (near.1 - anchor.1) (2 ^ (k - mesh))) ∈
      supportingTemplates (2 ^ (mesh + 2)) := by
  have hx' := (square_mono anchor (Nat.pow_le_pow_right (by decide) hb)) hx
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := (mem_square _ _ _).mp hx'
  obtain ⟨hn₁,hn₂,hn₃,hn₄⟩ := (mem_square _ _ _).mp hn
  have he : (2 : ℤ) ^ (k + 2) = ((2 ^ (k + 1) : ℕ) : ℤ) * 2 := by
    push_cast
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  apply supportingTemplate_mem_dyadic normal _ _ k mesh hm
  · rw [he, abs_le]
    omega
  · rw [he, abs_le]
    omega

end Lorentz.ArmCollisionSums
