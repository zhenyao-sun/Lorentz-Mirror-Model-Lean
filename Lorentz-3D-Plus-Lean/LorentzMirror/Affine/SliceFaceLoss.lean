import LorentzMirror.Moments.PhysicalFaceDensity
import LorentzMirror.Moments.RetainedCellExpansionLaw

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments CutVolume

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d}

private theorem cellLine_eq_of_fields {L R : CellLine d B}
    (h₁ : L.axis = R.axis) (h₂ : L.base = R.base) : L = R := by
  cases L
  cases R
  simp_all

/-- Summing the actual incomplete axes in disjoint coordinate
two-slices gives the required bound on missing physical face ports. -/
theorem incompleteFacePorts_card_of_slices
    {corner : Site d} (hcell : cellSites corner B ⊆ V.sites)
    (axis tangent : Fin d) (hne : axis ≠ tangent) (K : ℕ)
    (hslice : ∀ L : CellLine d B, L.axis = tangent →
      (Finset.univ.filter (fun k : Fin B =>
        ¬ V.CompleteLine ω hcell (CellLine.atOffset axis (Function.update L.base tangent k)))).card ≤ K) :
    (Finset.univ \ V.completeFacePorts ω hcell axis).card ≤ K * B^(d-2) := by
  let I := {j : Fin d // j ≠ axis ∧ j ≠ tangent}
  let tag (p : FacePort axis B) : I → Fin B := fun j => p.val.base j.val
  let line (u : I → Fin B) : CellLine d B :=
    CellLine.atOffset tangent (fun j =>
      if hj : j ≠ axis ∧ j ≠ tangent then u ⟨j,hj⟩ else 0)
  let bad := Finset.univ \ V.completeFacePorts ω hcell axis
  have hcard : Fintype.card I = d-2 := by
    have hh : Fintype.card {j : Fin d // j ∈ ({axis,tangent} : Finset _)} = 2 := by
      rw [Fintype.card_coe, Finset.card_pair hne]
    have hc := Fintype.card_subtype_compl (fun j : Fin d => j ∈ ({axis,tangent} : Finset _))
    rw [hh] at hc
    simpa [I,Finset.mem_insert,Finset.mem_singleton, not_or] using hc
  have hf := Finset.card_eq_sum_card_fiberwise (s := bad)
      (t := (Finset.univ : Finset (I → Fin B))) (f := tag) (fun _ _ => Finset.mem_univ _)
  rw [hf]
  calc
    _ ≤ ∑ _u : I → Fin B, K := by
      apply Finset.sum_le_sum
      intro u _
      let L := line u
      apply le_trans _ (hslice L rfl)
      apply Finset.card_le_card_of_injOn (fun p : FacePort axis B => p.val.base tangent)
      · intro p hp
        obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
        have hb := (Finset.mem_sdiff.mp hp).2
        rw [V.mem_completeFacePorts ω hcell] at hb
        have he : CellLine.atOffset axis (Function.update L.base tangent (p.val.base tangent)) = p.val := by
          cases p with
          | mk P hP =>
            change P.axis = axis at hP
            subst axis
            apply cellLine_eq_of_fields
            · rfl
            · funext j
              by_cases ha : j = P.axis
              · subst j
                simpa [CellLine.atOffset] using (Fin.ext P.axial_zero).symm
              · by_cases ht : j = tangent
                · subst j
                  simp [CellLine.atOffset,ha]
                · have h := congrFun hu ⟨j,ha,ht⟩
                  change P.base j = u ⟨j,ha,ht⟩ at h
                  simp [L,line,CellLine.atOffset,ha,ht,h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hb⟩
      · intro p hp q hq he
        have hu := (Finset.mem_filter.mp hp).2.trans ((Finset.mem_filter.mp hq).2.symm)
        apply Subtype.ext
        apply cellLine_eq_of_fields
        · exact p.property.trans q.property.symm
        · funext j
          by_cases ha : j = axis
          · subst j
            exact Fin.ext ((p.property ▸ p.val.axial_zero).trans (q.property ▸ q.val.axial_zero).symm)
          · by_cases ht : j = tangent
            · exact ht.symm ▸ he
            · exact congrFun hu ⟨j,ha,ht⟩
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,hcard,Fintype.card_fin]; simp [mul_comm]

/-- The retained-cell slice test gives a uniform physical port loss.
Each axis is paired with a different actual coordinate direction. -/
theorem retainedFaceLoss_of_slices {n : ℕ} {V : CutVolume (n+3)} {ω : Environment (n+3)}
    {mark : Site (n+3) → Bool} {cells : Finset (Site (n+3))}
    (X : PhysicalCellMeans V ω mark B cells) (K : ℕ)
    (hslice : ∀ (i : cells) (axis tangent : Fin (n+3)), axis ≠ tangent →
      ∀ L : CellLine (n+3) B, L.axis = tangent →
      (Finset.univ.filter (fun k : Fin B =>
        ¬ V.CompleteLine ω (X.inside i)
          (CellLine.atOffset axis (Function.update L.base tangent k)))).card ≤ K) :
    X.HasFaceLoss (K * B^(n+1)) := by
  intro i a
  obtain ⟨t,ht⟩ := exists_ne a
  exact incompleteFacePorts_card_of_slices (X.inside i) a t ht.symm K (hslice i a t ht.symm)

end LorentzMirror.Affine.Raw
