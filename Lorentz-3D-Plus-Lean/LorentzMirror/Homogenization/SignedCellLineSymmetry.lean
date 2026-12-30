import LorentzMirror.Homogenization.SignedPhysicalInputLaw
import LorentzMirror.Moments.FullCellExpansion

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d : ℕ} [NeZero B]

def signedAxisOffset (flip : Fin d → Bool) (i : Fin d) : Equiv.Perm (Fin B) :=
  if flip i then Fin.revPerm else Equiv.refl _

/-- The residue coordinates within a physical elementary cell transform
by permutation and finite reflection at the same affine center. -/
def signedCellResidue (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    AmbientCell d B ≃ AmbientCell d B where
  toFun := fun r i => signedAxisOffset flip i (r (e.symm i))
  invFun := fun r i => (signedAxisOffset flip (e i)).symm (r (e i))
  left_inv := by intro r; funext i; simp
  right_inv := by intro r; funext i; simp

theorem signedCellSite_gridCellResidue
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (q : Site d) (r : AmbientCell d B) :
    signedCellSite B e flip (fun i => gridCellCorner B q i + (r i : ℤ)) =
      fun i => gridCellCorner B (signedCellName e flip q) i + (signedCellResidue e flip r i : ℤ) := by
  ext i
  by_cases hi : flip i = true
  · let u := r (e.symm i)
    have hu : u.val+1 ≤ B := u.isLt
    simp only [signedCellSite,hi,ite_true,gridCellCorner,signedCellName]
    change (B : ℤ) - 1 - (B * q (e.symm i) + (u : ℤ)) =
      (B : ℤ) * -q (e.symm i) + ((signedAxisOffset flip i u).val : ℤ)
    rw [show signedAxisOffset flip i u = u.rev by simp [signedAxisOffset,hi,Fin.revPerm]]
    rw [Fin.val_rev,Nat.cast_sub hu,Nat.cast_add,Nat.cast_one]
    ring
  · simp [signedCellSite,signedCellName,signedCellResidue,signedAxisOffset,hi,gridCellCorner]

noncomputable def signedCellLine (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (L : CellLine d B) : CellLine d B :=
  CellLine.atOffset (e L.axis) (signedCellResidue e flip L.base)

theorem signedCellLine_injective (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    Function.Injective (signedCellLine (B := B) e flip) := by
  rintro ⟨i,u,hu⟩ ⟨j,v,hv⟩ h
  have hij : i = j := e.injective (congrArg CellLine.axis h)
  subst j
  have hbase : u = v := by
    funext k
    by_cases hk : k = i
    · subst k
      exact Fin.ext (hu.trans hv.symm)
    · have ht : e k ≠ e i := fun h => hk (e.injective h)
      have H := congrFun (congrArg CellLine.base h) (e k)
      simpa [signedCellLine,CellLine.atOffset,Function.update_of_ne ht,signedCellResidue]
        using H
  subst v
  rfl

noncomputable def signedCellLineEquiv (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    CellLine d B ≃ CellLine d B :=
  Equiv.ofBijective (signedCellLine e flip) ⟨signedCellLine_injective e flip,
    Finite.surjective_of_injective (signedCellLine_injective e flip)⟩

/-- An axial physical mark and its location along the relabelled
complete line agree exactly, including reflected order on that line. -/
theorem signedCellLine_site (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (q : Site d) (L : CellLine d B) (k : Fin B) :
    signedCellSite B e flip (L.site (gridCellCorner B q) k) =
      (signedCellLine e flip L).site (gridCellCorner B (signedCellName e flip q))
        (signedAxisOffset flip (e L.axis) k) := by
  unfold CellLine.site
  rw [signedCellSite_gridCellResidue]
  funext i
  congr 2
  by_cases hi : i = e L.axis
  · subst i
    simp [signedCellLine,signedCellResidue,CellLine.atOffset]
  · have ht : e.symm i ≠ L.axis := fun h => hi ((Equiv.symm_apply_eq e).mp h)
    simp [signedCellLine,signedCellResidue,CellLine.atOffset,Function.update_of_ne hi,
      Function.update_of_ne ht]

end LorentzMirror.Homogenization
