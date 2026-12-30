import LorentzMirror.Moments.ActualCellMarkFloor
import LorentzMirror.Moments.FullBoxCoreReport
import LorentzMirror.Moments.PhysicalFaceDensity

namespace LorentzMirror.Moments

open CutVolume CutVolume.RouteSection LorentzMirror.Retention LorentzMirror.Homogenization
open scoped Classical

variable {d B b top : ℕ} [NeZero B]

theorem scaledCellCorner_eq_tileLower (anchor : Site d) (x : Site d) :
    scaledCellCorner anchor B x = tileLower anchor B x := by
  funext i
  exact congrArg (anchor i + ·) (mul_comm _ _)

/-- Cover the whole physical box by its bottom cells without deletion.
This is the volume witness used in the projected graph comparisons. -/
theorem fullBox_cell_cover (anchor : Site d) (x : Site d)
    (hx : x ∈ cellSites anchor (B*b^top)) :
    ∃ y : Site d, (tileParent b)^[top] y ∈ ({0} : Finset (Site d)) ∧
      x ∈ cellSites (scaledCellCorner anchor B y) B := by
  let y := latticeCellIndex anchor (B : ℤ) x
  refine ⟨y,?_,?_⟩
  · rw [Finset.mem_singleton]
    change (tileParent b)^[top] (latticeCellIndex anchor (B : ℤ) x) = _
    rw [latticeCellIndex_iterate_parent]
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
    funext i
    have hq : ((q i).val : ℤ) < (B : ℤ) * (b : ℤ)^top := by exact_mod_cast (q i).isLt
    simpa [latticeCellIndex] using Int.ediv_eq_zero_of_lt
      (Int.ofNat_nonneg (q i).val) hq
  · let v (i : Fin d) := (x i - anchor i) % (B : ℤ)
    have hB : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
    have h₀ (i) : 0 ≤ v i := Int.emod_nonneg _ hB.ne'
    have h₁ (i) : v i < B := Int.emod_lt_of_pos _ hB
    let k (i : Fin d) : Fin B := ⟨(v i).toNat, by
      have hi := h₁ i
      rw [← Int.toNat_of_nonneg (h₀ i)] at hi
      exact_mod_cast hi⟩
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,funext fun i => ?_⟩
    change anchor i + (B : ℤ)*((x i-anchor i)/(B : ℤ)) + ((v i).toNat : ℤ) = x i
    rw [Int.toNat_of_nonneg (h₀ i)]
    have hi := Int.emod_add_mul_ediv (x i - anchor i) (B : ℤ)
    dsimp [v]
    omega

namespace CutVolume

variable {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
  (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)

include hb in
private theorem fullBox_bottom_local (hroot :
    physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0)
    (i : physicalTileFrontier b top (momentCellBase V ω mark anchor B L K M h) {0} top) :
    ∃ within : cellSites (scaledCellCorner anchor B i.val) B ⊆ V.sites,
      MomentCellGood V ω mark (scaledCellCorner anchor B i.val) within L K M h := by
  let base := momentCellBase V ω mark anchor B L K M h
  have he := physicalTileFrontier_good hb base {0}
    (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hroot) top le_rfl i.val i.property
  rw [Nat.sub_self] at he
  rw [scaledCellCorner_eq_tileLower]
  exact he

/-- The actual per-cell means on the given good-top physical hierarchy.
The mark count is read directly from the source mark test. -/
noncomputable def momentCellMeans
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (hh : 2 * (d : ℝ) < h) (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    PhysicalCellMeans V ω mark B
      (physicalTileFrontier b top (momentCellBase V ω mark anchor B L K M h) {0} top) :=
  let test := fullBox_bottom_local anchor hb L K M h hroot
  PhysicalCellMeans.fromLineTests anchor L (fun i => (test i).choose)
    (fun i l hl => ⟨by
      have hm := (test i).choose_spec.twoMarks_of_slope hK transverse hne hh l hl
      omega, ((test i).choose_spec.lineCap l).trans (Nat.le_succ _)⟩) blank

theorem momentCellMeans_localTest
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (hh : 2 * (d : ℝ) < h) (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    let X := momentCellMeans anchor hb L K M h hK transverse hne hh blank hroot
    ∀ i, MomentCellGood V ω mark (X.corner i) (X.inside i) L K M h := by
  intro X i
  exact (fullBox_bottom_local anchor hb L K M h hroot i).choose_spec

theorem momentCellMeans_expands
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (hh : 2 * (d : ℝ) < h) (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    (momentCellMeans anchor hb L K M h hK transverse hne hh blank hroot).Expands h := by
  apply PhysicalCellMeans.expands_of_localTests _ L K M h
  intro i
  exact (fullBox_bottom_local anchor hb L K M h hroot i).choose_spec

theorem momentCellMeans_corners
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (hh : 2 * (d : ℝ) < h) (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    (momentCellMeans anchor hb L K M h hK transverse hne hh blank hroot).corners =
      frontierCorners anchor B b top (momentCellBase V ω mark anchor B L K M h) := by
  rw [frontierCorners_of_good hroot]
  change (physicalTileFrontier b top _ {0} top).image (scaledCellCorner anchor B) = _
  exact congrArg (fun f : Site d → Site d => (physicalTileFrontier b top
    (momentCellBase V ω mark anchor B L K M h) {0} top).image f)
    (funext (scaledCellCorner_eq_tileLower (B := B) anchor))

end CutVolume
end LorentzMirror.Moments
