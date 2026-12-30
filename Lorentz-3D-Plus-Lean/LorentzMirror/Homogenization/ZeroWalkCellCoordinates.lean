import LorentzMirror.Homogenization.RootedCoreCellTranslation

open MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d B : ℕ} [NeZero B]

/-- A lattice site's actual elementary cell index. -/
def walkCellIndex (B : ℕ) (x : Site d) : Site d := fun j => x j / (B : ℤ)

/-- The physical residue of a site within its elementary cell. -/
def walkWithinCell (B : ℕ) [NeZero B] (x : Site d) : AmbientCell d B :=
  fun j => ⟨(x j % (B : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ (show (B : ℤ) ≠ 0 by exact_mod_cast NeZero.ne B))).mpr
    (Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos B))⟩

/-- Position of a named within-cell site in physical lattice units. -/
def walkCellSite (B : ℕ) (q : Site d) (t : AmbientCell d B) : Site d :=
  fun j => (B : ℤ) * q j + (t j).val

@[simp] theorem walkCellIndex_site (q : Site d) (t : AmbientCell d B) :
    walkCellIndex B (walkCellSite B q t) = q := by
  funext j
  have hp : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  apply ((Int.ediv_emod_unique (q := q j) (r := (t j).val) hp).mpr ?_).1
  refine ⟨?_,by positivity,?_⟩
  · dsimp [walkCellSite]
    ring
  · exact_mod_cast (t j).isLt

@[simp] theorem walkWithinCell_site (q : Site d) (t : AmbientCell d B) :
    walkWithinCell B (walkCellSite B q t) = t := by
  funext j
  apply Fin.ext
  have hp : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  change (((B : ℤ) * q j + (t j).val) % B).toNat = _
  rw [add_comm,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (t j).isLt)]
  simp

@[simp] theorem walkCellSite_reconstruct (x : Site d) :
    walkCellSite B (walkCellIndex B x) (walkWithinCell B x) = x := by
  funext j
  change (B : ℤ) * (x j / B) + ((x j % (B : ℤ)).toNat : ℤ) = x j
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (show (B : ℤ) ≠ 0 by exact_mod_cast NeZero.ne B))]
  linarith [Int.emod_add_ediv_mul (x j) (B : ℤ),mul_comm (B : ℤ) (x j / B)]

theorem walkCellSite_translate (q r : Site d) (t : AmbientCell d B) :
    cellOffset B q + walkCellSite B r t = walkCellSite B (q+r) t := by
  funext j
  simp [cellOffset,walkCellSite,Pi.add_apply,mul_add,add_assoc]

theorem walkCellIndex_translate (q : Site d) (x : Site d) :
    walkCellIndex B (cellOffset B q + x) = q + walkCellIndex B x := by
  rw [← walkCellSite_reconstruct (B := B) x,walkCellSite_translate]
  simp only [walkCellIndex_site]

theorem walkWithinCell_translate (q : Site d) (x : Site d) :
    walkWithinCell B (cellOffset B q + x) = walkWithinCell B x := by
  rw [← walkCellSite_reconstruct (B := B) x,walkCellSite_translate]
  simp only [walkWithinCell_site]

end LorentzMirror.Homogenization
