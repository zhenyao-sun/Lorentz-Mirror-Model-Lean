module

public import Lorentz.NominatedCollisionInstantiation
public import Lorentz.NominatedSeedInstantiation
public import Lorentz.NominatedCatalogExposure

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery
open scoped Classical

def nominatedCollisionMeshIndex (k : ℕ) (t : Fin 3) : ℕ := k - 30 + 2 * t.val

theorem nominated_collision_unit_eq (k : ℕ) (hk : 30 ≤ k) (t : Fin 3) :
    nominatedUUnit (nominatedCollisionMeshIndex k t) =
      (![1,4,16] : Fin 3 → ℕ) t * 2 ^ (k - 24) := by
  have h (t : Fin 3) : (![1,4,16] : Fin 3 → ℕ) t = 2 ^ (2 * t.val) := by
    fin_cases t <;> decide
  rw [← (nominated_collision_mesh_parameters k hk t).1]
  unfold nominatedUUnit nominatedCollisionMeshIndex
  rw [pow_add, h]
  ring

abbrev NominatedCollisionLine (k : ℕ) := Bool × Fin 4 × NominatedUKey k (nominatedCollisionMeshIndex k)

noncomputable def nominatedCollisionDecode (k : ℕ) (a : Vertex) (line : NominatedCollisionLine k)
    (out : Config) (x y : Vertex) : Finset Config :=
  nominatedFrameCandidates a line.2.1.val (nomineeAtLineCandidates (nominatedUCut line.2.2))
    out (if line.1 then y else x) (if line.1 then x else y)

theorem nominatedCollisionDecode_card_le (k : ℕ) (a : Vertex) (line : NominatedCollisionLine k)
    (out : Config) (x y : Vertex) :
    (nominatedCollisionDecode k a line out x y).card ≤ 768 :=
  nominatedFrameCandidates_card_le _ _ _ _ _ _ _ (nomineeAtLineCandidates_card_le _)

private theorem tile_frame_diameter (a centre : Vertex) (n b k : ℕ) (hGap : b + 24 ≤ k)
    (tile : Finset Vertex) (hTile : tile ⊆ square centre (2 ^ b)) :
    ∀ v ∈ tile.map (nominatedFrameSite a n).toEmbedding,
      ∀ w ∈ tile.map (nominatedFrameSite a n).toEmbedding,
      pointRadius v.toPoint w.toPoint ≤ 2 * (2 : ℝ) ^ (k - 24) := by
  intro v hv w hw
  obtain ⟨p,hp,hpv⟩ := Finset.mem_map.mp hv
  obtain ⟨z,hz,hzw⟩ := Finset.mem_map.mp hw
  have hv' : v ∈ square (nominatedFrameSite a n centre) (2 ^ b) :=
    hpv ▸ (nominatedFrame_mem_square_iff a centre p n _).mpr (hTile hp)
  have hw' : w ∈ square (nominatedFrameSite a n centre) (2 ^ b) :=
    hzw ▸ (nominatedFrame_mem_square_iff a centre z n _).mpr (hTile hz)
  have hsep := separation_le_of_mem_square hv' hw'
  have hr : pointRadius v.toPoint w.toPoint = (latticeSeparation v w : ℝ) := by
    simp only [latticeSeparation, pointRadius, Vertex.toPoint, Nat.cast_max]
    congr 1 <;> rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hr]
  have hpow : (2 : ℝ) ^ b ≤ 2 ^ (k - 24) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h' : (latticeSeparation v w : ℝ) ≤ (2 : ℝ) ^ b + 2 ^ b := by exact_mod_cast hsep
  linarith

/-- The actual scale slice gives physical switches decoded from two
unchanged nominations and a fixed catalog key. The circuit fallback is
included in the same 768-candidate decoder. -/
theorem nominated_collision_switches_of_segment {sites inside : Finset Vertex}
    {ω : Config} {A : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω A x y)
    (Q R : NominationSquare) (capQ capR : ℕ) (a c : Vertex) (b k m₀ : ℕ)
    (hGap : b + 24 ≤ k) (hk : 30 ≤ k)
    (hTileQ : Q.rectangle.vertices ⊆ square a (2 ^ b))
    (hTileR : R.rectangle.vertices ⊆ square c (2 ^ b))
    (hQ : 4 ≤ Q.size) (hR : 4 ≤ R.size)
    (hx : Q.isChoice capQ ω x) (hy : R.isChoice capR ω y)
    (hSites : square a (2 ^ (k + 3)) ⊆ sites)
    (hlo : 2 ^ k ≤ S.diameter) (hhi : S.diameter < 2 ^ (k + 1))
    (hRet : ∀ (n : Fin 4) (l : NominatedUKey k (nominatedCollisionMeshIndex k)),
      m₀ ≤ (lowerReturnStarts (nominatedUCut l) (nominatedUNear l)
        (nominatedUUnit (nominatedCollisionMeshIndex k l.1)) (nominatedFrameField a n.val ω)).card) :
    ∃ l : NominatedCollisionLine k, ∃ D : Finset sites, m₀ ≤ D.card ∧
      ∀ z ∈ D, z.val ∉ Q.rectangle.vertices ∪ R.rectangle.vertices ∧
        ∃ p, p ≠ ω z.val ∧ ω ∈ nominatedCollisionDecode k a l (switch ω z.val p) x y := by
  obtain ⟨n,near,first,last,middle,walk,hF,hL,hPorts,hFollow,hNear,hBounds,hWalk,hOn,hSpan⟩ :=
    nominated_collision_normalized_geometry S a b k hGap hk (hTileQ hx.1) hlo hhi
  let T := (nominatedFrameSite a n.val).toEmbedding
  let Ω := nominatedFrameField a n.val ω
  have hA := tile_frame_diameter a a n.val b k hGap Q.rectangle.vertices hTileQ
  have hB := tile_frame_diameter a c n.val b k hGap R.rectangle.vertices hTileR
  have hFirstQ : S.first.tail = x → S.first.head ∈ Q.rectangle.vertices :=
    fun h ↦ nominatedChoice_dart_head_mem Q capQ ω hQ S.first (h.symm ▸ hx)
  have hFirstR : S.first.tail = y → S.first.head ∈ R.rectangle.vertices :=
    fun h ↦ nominatedChoice_dart_head_mem R capR ω hR S.first (h.symm ▸ hy)
  have hFirst : first.tail ∈ (Q.rectangle.vertices ∪ R.rectangle.vertices).map T ∧
      first.head ∈ (Q.rectangle.vertices ∪ R.rectangle.vertices).map T := by
    rw [hF, nominatedFrameDart_tail, nominatedFrameDart_head]
    rcases S.endpoints with h | h
    · exact ⟨Finset.mem_map.mpr ⟨_, Finset.mem_union_left _ (h.1.symm ▸ hx.1), rfl⟩,
        Finset.mem_map.mpr ⟨_, Finset.mem_union_left _ (hFirstQ h.1), rfl⟩⟩
    · exact ⟨Finset.mem_map.mpr ⟨_, Finset.mem_union_right _ (h.1.symm ▸ hy.1), rfl⟩,
        Finset.mem_map.mpr ⟨_, Finset.mem_union_right _ (hFirstR h.1), rfl⟩⟩
  have hLast : last.tail ∈ (Q.rectangle.vertices ∪ R.rectangle.vertices).map T := by
    rw [hL, nominatedFrameDart_tail]
    rcases S.endpoints with h | h
    · exact Finset.mem_map.mpr ⟨_, Finset.mem_union_right _ (h.2.symm ▸ hy.1), rfl⟩
    · exact Finset.mem_map.mpr ⟨_, Finset.mem_union_left _ (h.2.symm ▸ hx.1), rfl⟩
  let w := nominatedCollisionMeshIndex k
  have hReturns (t : Fin 3) :
      let s := (![1,4,16] : Fin 3 → ℕ) t * 2 ^ (k - 24)
      m₀ ≤ (lowerReturnStarts (nominatedSupportCut k s (externalLineIndex (-near.2) s))
        near s Ω).card := by
    obtain ⟨l,h₁,_,hCard⟩ := nominatedUKey_returns_at_extreme w t near hNear Ω
    have h : m₀ ≤ (lowerReturnStarts (nominatedSupportCut k (nominatedUUnit (w t))
        (externalLineIndex (-near.2) (nominatedUUnit (w t)))) near (nominatedUUnit (w t)) Ω).card :=
      (hRet n l).trans hCard.le
    rw [show nominatedUUnit (w t) = _ from nominated_collision_unit_eq k hk t] at h
    exact h
  obtain ⟨flip,hP⟩ : ∃ flip : Bool,
      first.tail = nominatedFrameSite a n.val (if flip then y else x) ∧
      last.tail = nominatedFrameSite a n.val (if flip then x else y) := by
    rcases hPorts with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨t,D,hD,hS⟩ := nominated_two_tile_support_switches a n.val ω Q.rectangle.vertices
    R.rectangle.vertices (if flip then y else x) (if flip then x else y) k hk near first last middle walk m₀
    (nominated_catalog_padding a k n.val hSites) hA hB hSpan hFirst hLast (Or.inl hP.1)
    (Or.inl hP.2) hFollow hBounds hWalk hOn (fun d hd ↦
      let h := hBounds d (List.mem_append_left _ (hOn d hd))
      ⟨h.1.2,h.2.2⟩) hReturns
  obtain ⟨l,_,hEq,_⟩ := nominatedUKey_returns_at_extreme w t near hNear Ω
  refine ⟨(flip,n,l),D,hD, fun z hz ↦ ?_⟩
  obtain ⟨hm,p,hp,hi⟩ := hS z hz
  refine ⟨hm,p,hp,?_⟩
  simpa [nominatedCollisionDecode, hEq, w, nominated_collision_unit_eq k hk] using hi

end Lorentz.ArmCollisionSums
