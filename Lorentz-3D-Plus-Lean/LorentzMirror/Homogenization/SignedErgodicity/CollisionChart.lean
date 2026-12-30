import LorentzMirror.Homogenization.SignedErgodicity.CollisionExhaustion
import LorentzMirror.Homogenization.RootedFairShift

open scoped Classical

namespace LorentzMirror.Homogenization

open Moments Affine.Raw

variable {d : ℕ}

/-- An identical active-path label means that the physical path entries
agree after at most one reversal. -/
theorem pathEntry_eq_or_reverse_of_label {V : CutVolume d} {ω : Environment d}
    {a b : V.ActiveDart ω} (h : activePathLabel a = activePathLabel b) :
    V.pathEntry ω b = V.pathEntry ω a ∨
      V.pathEntry ω b = V.reverseJump ω ∅ (V.pathEntry ω a) := by
  change entryPathLabel (V.pathEntry ω a) = entryPathLabel (V.pathEntry ω b) at h
  unfold entryPathLabel at h
  split at h <;> split at h
  · exact Or.inl (congrArg Subtype.val h).symm
  · right
    have he := congrArg (fun j : V.PathRepresentative ω => V.reverseJump ω ∅ j.val) h
    simpa only [V.reverseJump_reverseJump] using he.symm
  · exact Or.inr (congrArg Subtype.val h).symm
  · left
    have he := congrArg (fun j : V.PathRepresentative ω => V.reverseJump ω ∅ j.val) h
    simpa only [V.reverseJump_reverseJump] using he.symm

/-- Recentring the observation chart preserves each physical selected
pair of incidences and its equality of unoriented path labels. -/
theorem selectedSamePathPairs_rebase_le (V : CutVolume d) (ω : Environment d)
    (K region : Finset (Site d)) (x : Site d) :
    (selectedSamePathPairs (rebaseVolume V x) (translate x ω) (rebaseBox K x)
      (rebaseBox region x)).card ≤ (selectedSamePathPairs V ω K region).card := by
  let U := rebaseVolume V x
  let J := rebaseJumpEquiv V x ω K
  let A := selectedFaceJumps (V := U) (ω := translate x ω) (core := rebaseBox K x) (rebaseBox region x)
  let B := selectedFaceJumps (V := V) (ω := ω) (core := K) region
  have hJ (e : A) : J e.val ∈ B := by
    obtain ⟨u,hu,hr⟩ := (Finset.mem_filter.mp e.property).2
    unfold B selectedFaceJumps
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨rebasePortEquiv V x u,?_ ,(mem_rebaseBox region x u.1.val).mp hr⟩
    change rebaseDartEquiv V x e.val.val.val = _
    rw [hu]
    rfl
  let j (e : A) : B := ⟨J e.val,hJ e⟩
  have hj : Function.Injective j := fun _ _ he =>
    Subtype.ext (J.injective (congrArg Subtype.val he))
  let src := selectedSamePathPairs U (translate x ω) (rebaseBox K x) (rebaseBox region x)
  let dst := selectedSamePathPairs V ω K region
  have hmap (e : src) : (j e.val.1,j e.val.2) ∈ dst := by
    have hh := (Finset.mem_filter.mp e.property).2
    change activePathLabel e.val.1.val.val = activePathLabel e.val.2.val.val at hh
    unfold dst selectedSamePathPairs
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
    change activePathLabel (J e.val.1.val).val = activePathLabel (J e.val.2.val).val
    let E := rebaseFullJumpEquiv V x ω
    rcases pathEntry_eq_or_reverse_of_label hh with h | h
    · apply activePathLabel_of_entry_eq
      exact ((rebaseFullJumpEquiv_pathEntry V x ω _).symm.trans
        (congrArg E h.symm)).trans (rebaseFullJumpEquiv_pathEntry V x ω _)
    · apply activePathLabel_of_entry_reverse
      calc
        _ = E (U.pathEntry (translate x ω) e.val.2.val.val) :=
          (rebaseFullJumpEquiv_pathEntry V x ω _).symm
        _ = E (U.reverseJump (translate x ω) ∅ (U.pathEntry (translate x ω) e.val.1.val.val)) :=
          congrArg E h
        _ = _ := (rebaseFullJumpEquiv_reverse V x ω _).trans
          (congrArg (V.reverseJump ω ∅) (rebaseFullJumpEquiv_pathEntry V x ω _))
  let f (e : src) : dst := ⟨(j e.val.1,j e.val.2),hmap e⟩
  have hf : Function.Injective f := by
    intro a b hh
    apply Subtype.ext
    exact Prod.ext (hj (congrArg (fun z : dst => z.val.1) hh))
      (hj (congrArg (fun z : dst => z.val.2) hh))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

end LorentzMirror.Homogenization
