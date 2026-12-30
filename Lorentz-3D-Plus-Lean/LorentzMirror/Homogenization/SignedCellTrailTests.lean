import LorentzMirror.Homogenization.SignedCellMarkTests
import LorentzMirror.Escape.Retention.ClippedTripleGeometry

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d : ℕ} [NeZero B]

theorem signedCellSite_mem_markedCellTriple (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (q x : Site d) :
    signedCellSite B e flip x ∈ markedCellTriple B (gridCellCorner B (signedCellName e flip q)) ↔
      x ∈ markedCellTriple B (gridCellCorner B q) := by
  simp only [markedCellTriple,mem_cellSites_iff_coordinates,gridCellCorner]
  constructor
  · intro h i
    have hh := h (e i)
    have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
    cases hi : flip (e i) <;> simp [signedCellName,signedCellSite,hi] at hh <;> omega
  · intro h i
    have hh := h (e.symm i)
    have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
    cases hi : flip i <;> simp [signedCellName,signedCellSite,hi] <;> omega

theorem signedCellSiteEquiv_displacement (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (x : Site d) (v : Port d) :
    signedCellSiteEquiv B e flip (x+v.displacement) =
      signedCellSiteEquiv B e flip x + ((signedLatticeSymmetry e flip).port v).displacement := by
  let g := signedLatticeSymmetry e flip
  let t := signedCellOffset B flip
  change t + g.site (x+v.displacement) = (t+g.site x)+(g.port v).displacement
  rw [map_add,g.displacement,add_assoc]

/-- Pull back the entire physical bond-simple test trail, including its
straight successors at actually unmarked sites. -/
def signedMarkedTestTrail_pullback (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (m : ℕ)
    (w : MarkedTestTrail (fun x => (signedMarkedEnvironment B e flip f x).1) m) :
    MarkedTestTrail (fun x => (f x).1) m where
  site j := (signedCellSiteEquiv B e flip).symm (w.site j)
  port j := (signedLatticeSymmetry e flip).port.symm (w.port j)
  step j := by
    apply (signedCellSiteEquiv B e flip).injective
    rw [signedCellSiteEquiv_displacement,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact w.step j
  distinct := by
    intro j k he
    apply w.distinct
    have hm (i : Fin (m+1)) :
        signedCellState B e flip ((signedCellSiteEquiv B e flip).symm (w.site i),
          (signedLatticeSymmetry e flip).port.symm (w.port i)) = (w.site i,w.port i) := by
      exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
    dsimp only at he ⊢
    rw [← hm j,← hm k,signedCellState_bond,signedCellState_bond,he]
  straight j hj := by
    apply (signedLatticeSymmetry e flip).port.injective
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    apply w.straight
    have he := signedMarkedEnvironment_mark (B := B) e flip f
      ((signedCellSiteEquiv B e flip).symm (w.site j.succ))
    rw [← signedCellSiteEquiv_apply,Equiv.apply_symm_apply] at he
    exact he.trans hj

/-- The marked visits remain the exact same finite set of time indices
under physical reflection of a test trail. -/
theorem signedMarkedTestTrail_pullback_markCount (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (m : ℕ)
    (w : MarkedTestTrail (fun x => (signedMarkedEnvironment B e flip f x).1) m) :
    (Finset.univ.filter fun i : Fin m =>
      (f ((signedMarkedTestTrail_pullback e flip f m w).site i.succ)).1 = true) =
    (Finset.univ.filter fun i : Fin m => (signedMarkedEnvironment B e flip f (w.site i.succ)).1 = true) := by
  ext i
  have he := signedMarkedEnvironment_mark (B := B) e flip f
    ((signedCellSiteEquiv B e flip).symm (w.site i.succ))
  rw [← signedCellSiteEquiv_apply,Equiv.apply_symm_apply] at he
  constructor
  · intro hi
    have hd := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hd⟩
  · intro hi
    have hd := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm.trans hd⟩

end LorentzMirror.Homogenization
