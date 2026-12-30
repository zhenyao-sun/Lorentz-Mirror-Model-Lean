import LorentzMirror.Homogenization.RareRoot.ActualAnchors
import LorentzMirror.Homogenization.RareRoot.SplitCore

open Filter Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B]

private theorem zeroCutAlignedGood_of_activity_eventually
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (ha : ∀ s, ∀ᶠ n in atTop, Active ω (keptBonds (digitRootBox B digits n)
      (cutSet (cuts n))) s ↔ Nonreturning ω s)
    (j : ℕ) (x : Site d) :
    ∀ᶠ n in atTop, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (fun q => finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits
          (cuts n) n (q + tileOrigin digits 0 n)) j x ↔
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω) j x := by
  apply goodAt_eventually_congr
  intro q
  let corner := gridCellCorner B q
  let sites := CutVolume.cellSites corner B
  let boxes := digitRootBox B digits
  let a n := Active ω (keptBonds (boxes n) (cutSet (cuts n)))
  have htests : ∀ᶠ n in atTop, ∀ y ∈ sites, ∀ p, a n (y,p) ↔ Nonreturning ω (y,p) :=
    (eventually_all_finite sites.finite_toSet).mpr fun y _ =>
      eventually_all.mpr fun p => ha (y,p)
  have hTriple : ∀ᶠ n in atTop, markedCellTriple B corner ⊆ boxes n :=
    (eventually_all_finite (markedCellTriple B corner).finite_toSet).mpr fun y _ => hex y
  filter_upwards [htests,hTriple] with n ht hh
  have he := markedCellGood_congr lineCap trailCap incompleteCap expansion mark corner
    (box₂ := markedCellTriple B corner) (by rw [Finset.inter_eq_right.mpr hh,Finset.inter_self]) ht
  simpa [finiteMarkedGridBase,zeroCutMarkedGridBase,rootedCorner,boxes,corner,a] using he

/-- Each fixed uncut ancestor decision stabilizes on exhausting
finite boxes whose cuts vanish on finite windows. -/
theorem zeroCutAlignedGood_eventually
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcut : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (j : ℕ) (x : Site d) :
    ∀ᶠ n in atTop, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (fun q => finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits
          (cuts n) n (q + tileOrigin digits 0 n)) j x ↔
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω) j x :=
  zeroCutAlignedGood_of_activity_eventually lineCap trailCap incompleteCap expansion
    mark ω digits cuts hex
    (fun s => eventually_boxActivity_iff_nonreturning ω s (digitRootBox B digits) cuts hex hcut) j x

/-- Every fixed retained-hierarchy decision agrees eventually with
the corresponding finite zero-cut-aware marked-box test when only
the escaping-root cut persists. -/
theorem zeroCutAlignedGood_forceRoot_eventually
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (hroot : Nonreturning ω root) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcut : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (j : ℕ) (x : Site d) :
    ∀ᶠ n in atTop, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (fun q => finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits
          (forceRootCut (physicalBond root) (cuts n)) n (q + tileOrigin digits 0 n)) j x ↔
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω) j x :=
  zeroCutAlignedGood_of_activity_eventually lineCap trailCap incompleteCap expansion
    mark ω digits (fun n => forceRootCut (physicalBond root) (cuts n)) hex
    (fun s => eventually_rooted_boxActivity_iff_nonreturning ω root s hroot
      (digitRootBox B digits) cuts hex hcut) j x

end LorentzMirror.Homogenization
