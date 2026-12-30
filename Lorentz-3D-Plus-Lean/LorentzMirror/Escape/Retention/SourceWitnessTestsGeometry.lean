import LorentzMirror.Escape.Retention.ActualWitnessEligibleSelection

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

theorem mem_witnessClippedTriple_iff (ambient : Finset (Site (n+3))) (origin y z : Site (n+3))
    (B : ℕ) :
    z ∈ clippedTripleCell ambient origin B y ↔ z ∈ ambient ∧ ∀ j,
      witnessCellCorner origin B y j-(B:ℤ) ≤ z j ∧
        z j < witnessCellCorner origin B y j+2*(B:ℤ) := by
  have h₁ (j : Fin (n+3)) : origin j+(B:ℤ)*(y j-1) = witnessCellCorner origin B y j-(B:ℤ) := by
    unfold witnessCellCorner
    ring
  have h₂ (j : Fin (n+3)) : origin j+(B:ℤ)*(y j-1)+((3*B:ℕ):ℤ) =
      witnessCellCorner origin B y j+2*(B:ℤ) := by
    unfold witnessCellCorner
    push_cast
    ring
  simp only [clippedTripleCell,Finset.mem_inter,mem_cellSites_iff_coordinates,h₁]
  simp only [← h₁,h₂,and_comm]

theorem witnessMarkedContacts_eq_completeContactBoundary (p : ℝ) (V : CutVolume (n+3))
    (corner : Site (n+3)) (hc : cellSites corner (box p) ⊆ V.sites)
    (η : MarkedEnvironment (n+3)) (U S : Finset (CellLine (n+3) (box p))) :
    contactsCut (V.physicalMarkedContacts corner hc (V.sites.restrict η))
      CellLine.fullContactTail CellLine.fullContactHead U S =
      (CellLine.completeContactBoundary U S).filter
        (fun e => (η (fun i => corner i+(e.2 i:ℤ))).1 = true) := by
  classical
  ext e
  have hflag : e ∈ V.physicalMarkedContacts corner hc (V.sites.restrict η) ↔
      (η (fun i => corner i+(e.2 i:ℤ))).1 = true := by
    unfold physicalMarkedContacts
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    rfl
  simp only [contactsCut,CellLine.completeContactBoundary,contactBoundary,
    Finset.mem_filter,Finset.mem_univ,true_and,hflag]
  tauto

end LorentzMirror.Retention.ClippedProbeScale
