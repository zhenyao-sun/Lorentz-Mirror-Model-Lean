import LorentzMirror.Escape.RootLate.ActualRootTile
import LorentzMirror.Escape.RootLate.ActualFaceObservation
import LorentzMirror.Escape.Retention.Multiplicity
import Mathlib.Analysis.SpecificLimits.Basic

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments CutVolume
open Filter MeasureTheory
open scoped Classical ENNReal

variable {d : ℕ}

private theorem cellSites_mem_iff_div (origin x z : Site d) {width : ℕ} (hw : 0 < width) :
    z ∈ cellSites (scaledCellCorner origin width x) width ↔
      ∀ i, (z i - origin i) / (width : ℤ) = x i := by
  rw [cellSites_eq_gridRegion _ (fun _ => true), mem_gridRegion_iff]
  refine forall_congr' fun i => ?_
  rw [Int.ediv_eq_iff_of_pos (Nat.cast_pos.mpr hw)]
  simp only [scaledCellCorner, mul_comm (x i)]
  omega

/-- The union of elementary cells in a full tile is exactly a
physical cube of side width times the ancestor scale. -/
theorem rootTileSites_eq_cellSites {b width : ℕ} (hb : 0 < b) (hw : 0 < width)
    (j : ℕ) (origin root : Site d) :
    rootTileSites b j width origin root =
      cellSites (scaledCellCorner origin (width*b^j) root) (width*b^j) := by
  ext z
  rw [mem_rootTileSites_iff hb, cellSites_mem_iff_div origin root z (Nat.mul_pos hw (pow_pos hb j))]
  constructor
  · rintro ⟨x,hx,hz⟩ i
    have he := congrFun (Finset.mem_singleton.mp hx) i
    rw [iterate_tileParent_apply] at he
    rw [Nat.cast_mul, Nat.cast_pow, ← Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ width),
      (cellSites_mem_iff_div origin x z hw).mp hz i, he]
  · intro hz
    let x (i : Fin d) := (z i - origin i) / (width : ℤ)
    refine ⟨x, Finset.mem_singleton.mpr (funext fun i => ?_),
      (cellSites_mem_iff_div origin x z hw).mpr (fun _ => rfl)⟩
    rw [iterate_tileParent_apply]
    simpa only [x, Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ width),
      Nat.cast_mul, Nat.cast_pow] using hz i

/-- Translate the chart so that the central level-j tile has the
specified physical corner at every enclosing height. -/
def fixedObservationOrigin (b j width above : ℕ) (corner : Site d) : Site d :=
  fun i => corner i - ((width*b^j : ℕ) : ℤ) * ((b : ℤ)^above/2)

theorem fixedObservation_eq {b width : ℕ} (hb : 0 < b) (hw : 0 < width)
    (j above : ℕ) (corner : Site d) :
    rootTileSites b j width (fixedObservationOrigin b j width above corner)
      (fun _ => (b : ℤ)^above/2) = cellSites corner (width*b^j) := by
  rw [rootTileSites_eq_cellSites hb hw]
  congr 1
  funext i
  simp [scaledCellCorner, fixedObservationOrigin]

/-- At fixed physical observation corner and depth, the containing
uncut tile exhausts every site as its additional height grows. -/
theorem eventually_mem_fixedObservationOuter {b width : ℕ} (hb : 1 < b) (hw : 0 < width)
    (j : ℕ) (corner z : Site d) :
    ∀ᶠ above : ℕ in atTop, z ∈ rootTileSites b (j+above) width
      (fixedObservationOrigin b j width above corner) 0 := by
  have hpow : Tendsto (fun above : ℕ => (b : ℤ)^above) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
  have each (i : Fin d) : ∀ᶠ above : ℕ in atTop,
      2 * ((z i-corner i).natAbs : ℤ) + 2 ≤ (b : ℤ)^above := hpow.eventually_ge_atTop _
  filter_upwards [eventually_all.mpr each] with a ha
  rw [rootTileSites_eq_cellSites (by omega) hw, cellSites_eq_gridRegion _ (fun _ => true), mem_gridRegion_iff]
  intro i
  let W : ℤ := (width*b^j : ℕ)
  let q : ℤ := (b : ℤ)^a
  have hW : 1 ≤ W := by
    have hp : 0 < W := Nat.cast_pos.mpr (Nat.mul_pos hw (pow_pos (by omega : 0 < b) j))
    omega
  have hlow : 0 ≤ q/2 := by have := ha i; dsimp [q]; omega
  have hhigh : 0 ≤ q-q/2 := by have := ha i; dsimp [q]; omega
  have hli := le_mul_of_one_le_left hlow hW
  have hhi := le_mul_of_one_le_left hhigh hW
  have hq : 2 * ((z i-corner i).natAbs : ℤ) + 2 ≤ q := ha i
  have hgeom : ((width*b^(j+a) : ℕ) : ℤ) = W*q := by
    simp only [W,q,Nat.cast_mul,Nat.cast_pow,pow_add,mul_assoc]
  simp only [scaledCellCorner, fixedObservationOrigin, Pi.zero_apply, mul_zero, add_zero]
  change corner i-W*(q/2) ≤ z i ∧ z i < corner i-W*(q/2) + ((width*b^(j+a) : ℕ) : ℤ)
  rw [hgeom]
  rw [mul_sub] at hhi
  have hpos := Int.le_natAbs (a := z i-corner i)
  have hneg : -(z i-corner i) ≤ ((z i-corner i).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(z i-corner i)))
  omega

/-- Both endpoints of every physical bond eventually belong to the
enclosing tile around the same fixed observation. -/
theorem eventually_kept_fixedObservationOuter {b width : ℕ} (hb : 1 < b) (hw : 0 < width)
    (j : ℕ) (corner : Site d) (s : State d) :
    ∀ᶠ above : ℕ in atTop, physicalBond s ∈ keptBonds
      (rootTileSites b (j+above) width (fixedObservationOrigin b j width above corner) 0) ∅ := by
  filter_upwards [eventually_mem_fixedObservationOuter hb hw j corner s.1,
    eventually_mem_fixedObservationOuter hb hw j corner (reverseState s).1] with above h₁ h₂
  exact physicalBond_mem_keptBonds.mpr ⟨by simp,h₁,h₂⟩

/-- At each fixed physical observation, the finite path count
eventually equals the two-sided nonreturning orbit count pointwise
for every frozen environment. -/
theorem eventually_fixedObservation_paths_iff {b width : ℕ} (hb : 1 < b) (hw : 0 < width)
    (j : ℕ) (corner : Site d) (ω : Environment d) (k : ℕ) :
    let observed := touchingObservation (cellSites corner (width*b^j))
    ∀ᶠ above : ℕ in atTop, ObservesPaths ω
      (keptBonds (rootTileSites b (j+above) width (fixedObservationOrigin b j width above corner) 0) ∅)
      observed k ↔ ObservesInfinite ω observed k :=
  eventually_observesPaths_iff ω _ (fun _ => keptBonds_finite _ _)
    (eventually_kept_fixedObservationOuter hb hw j corner) _ k

/-- These translated enclosing tiles grow monotonically around the
fixed physical observation, despite the changing chart origin. -/
theorem monotone_fixedObservationOuter {b width : ℕ} (hb : 0 < b) (hw : 0 < width)
    (j : ℕ) (corner : Site d) :
    Monotone (fun above : ℕ => (↑(rootTileSites b (j+above) width
      (fixedObservationOrigin b j width above corner) 0) : Set (Site d))) := by
  intro a a' haa z hz
  change z ∈ rootTileSites b (j+a) width (fixedObservationOrigin b j width a corner) 0 at hz
  change z ∈ rootTileSites b (j+a') width (fixedObservationOrigin b j width a' corner) 0
  rw [rootTileSites_eq_cellSites hb hw, cellSites_eq_gridRegion _ (fun _ => true), mem_gridRegion_iff] at hz ⊢
  intro i
  let W : ℤ := (width*b^j : ℕ)
  let q : ℤ := (b : ℤ)^a
  let q' : ℤ := (b : ℤ)^a'
  have hW : 0 ≤ W := by positivity
  have hq : q ≤ q' := pow_le_pow_right₀ (Nat.one_le_cast.mpr hb) haa
  have hleft : W*(q/2) ≤ W*(q'/2) := mul_le_mul_of_nonneg_left (by omega) hW
  have hright : W*(q-q/2) ≤ W*(q'-q'/2) := mul_le_mul_of_nonneg_left (by omega) hW
  have hgeom (k : ℕ) : ((width*b^(j+k) : ℕ) : ℤ) = W*(b : ℤ)^k := by
    simp only [W,Nat.cast_mul,Nat.cast_pow,pow_add,mul_assoc]
  have h := hz i
  simp only [scaledCellCorner, fixedObservationOrigin, Pi.zero_apply, mul_zero, add_zero, hgeom] at h ⊢
  change corner i-W*(q/2) ≤ z i ∧ z i < corner i-W*(q/2)+W*q at h
  change corner i-W*(q'/2) ≤ z i ∧ z i < corner i-W*(q'/2)+W*q'
  rw [mul_sub,mul_sub] at hright
  omega

end LorentzMirror.Escape.RootLate
