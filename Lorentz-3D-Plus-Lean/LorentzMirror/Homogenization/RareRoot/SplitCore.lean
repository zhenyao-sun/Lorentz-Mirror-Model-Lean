import LorentzMirror.Homogenization.RareRoot.GeometryCoupling
import LorentzMirror.Homogenization.ZeroCutGridCore

open Filter MeasureTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B]

/-- In any finite volume, putting one extra cut on a nonreturning
bond does not change a single physical activity flag. -/
theorem boxActivity_forceEscapingRoot_iff (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (W : Finset (Site d)) (cut : PhysicalBond d → Bool) :
    Active ω (keptBonds W (cutSet (forceRootCut (physicalBond root) cut))) a ↔
      Active ω (keptBonds W (cutSet cut)) a := by
  by_cases ha : Nonreturning ω a
  · exact iff_of_true (active_of_nonreturning ω (keptBonds_finite _ _) ha)
      (active_of_nonreturning ω (keptBonds_finite _ _) ha)
  · rw [active_iff_forward_exit ω (keptBonds_finite _ _),
      active_iff_forward_exit ω (keptBonds_finite _ _)]
    have he (k : ℕ) : physicalBond (stateAt ω a k) ∈
        keptBonds W (cutSet (forceRootCut (physicalBond root) cut)) ↔
          physicalBond (stateAt ω a k) ∈ keptBonds W (cutSet cut) := by
      have hne := escaping_bond_ne_returning_ray ω root a hroot ha k
      simp only [physicalBond_mem_keptBonds,cutSet,mem_ofPred_eq,forceRootCut,hne,ite_false]
    simp_rw [he]

/-- The marked retained core itself is unchanged by a planted cut on
an escaping bond, exactly at each finite volume. -/
theorem finiteMarkedGridCore_forceEscapingRoot_eq
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (hroot : Nonreturning ω root)
    (cut : PhysicalBond d → Bool) (n : ℕ) :
    finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (forceRootCut (physicalBond root) cut) n =
      finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n := by
  let W := digitRootBox B digits n
  let forced := forceRootCut (physicalBond root) cut
  let V := CutVolume.mk W cut
  let U := CutVolume.mk W forced
  let F := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits forced n
  let G := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
  have ha : Active ω (keptBonds W (cutSet forced)) = Active ω (keptBonds W (cutSet cut)) :=
    funext fun a => propext (boxActivity_forceEscapingRoot_iff ω root a hroot W cut)
  have hbase : F = G := by
    ext q
    unfold F G finiteMarkedGridBase
    change MarkedCellGood B lineCap trailCap incompleteCap expansion mark W _ _ ↔
      MarkedCellGood B lineCap trailCap incompleteCap expansion mark W _ _
    rw [ha]
  ext x
  let corner := gridCellCorner B (gridCellIndex B x)
  change x ∈ U.retainedCore ω mark _ (rootedRetainedGridCorners_subset digits n F) ↔
    x ∈ V.retainedCore ω mark _ (rootedRetainedGridCorners_subset digits n G)
  rw [mem_retainedCore_of_uniqueCell U ω mark _ (rootedRetainedGridCorners_subset digits n F)
      corner x (rootedRetainedGridCorners_unique digits n F x),
    mem_retainedCore_of_uniqueCell V ω mark _ (rootedRetainedGridCorners_subset digits n G)
      corner x (rootedRetainedGridCorners_unique digits n G x)]
  change (mark x = true ∧ corner ∈ rootedRetainedGridCorners (B := B) digits n F ∧
    completeLineAtSite (B := B) corner x (Active ω (keptBonds W (cutSet forced)))) ↔
    (mark x = true ∧ corner ∈ rootedRetainedGridCorners (B := B) digits n G ∧
    completeLineAtSite (B := B) corner x (Active ω (keptBonds W (cutSet cut))))
  rw [hbase,ha]

/-- Consequently the common-threshold escaping-root geometry has
the original zero-rate marked core in every fixed local observation. -/
theorem finiteMarkedGridCore_forceEscapingRoot_eventually
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (hroot : Nonreturning ω root) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (x : Site d) :
    ∀ᶠ n in atTop,
      x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (forceRootCut (physicalBond root) (cuts n)) n ↔
      x ∈ zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits := by
  filter_upwards [zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion
    mark ω hb digits cuts hex hcuts x] with n hn
  rwa [finiteMarkedGridCore_forceEscapingRoot_eq lineCap trailCap incompleteCap expansion
    mark ω digits root hroot (cuts n) n]

end LorentzMirror.Homogenization
