import LorentzMirror.Moments.RetainedCell

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ}

namespace CellLine

/-- Inside one cell, a site and an axis identify at most one coordinate
line. The zero axial base convention removes duplicate line labels. -/
theorem eq_of_site_eq_of_axis_eq {c : Site d} {L K : CellLine d B}
    {i j : Fin B} (hs : L.site c i = K.site c j) (ha : L.axis = K.axis) : L = K := by
  obtain ⟨axis, p, hp⟩ := L
  obtain ⟨axis', q, hq⟩ := K
  change axis = axis' at ha
  subst axis'
  have hbase : p = q := by
    funext k
    apply Fin.ext
    by_cases hk : k = axis
    · subst k
      exact hp.trans hq.symm
    · have hks := congrFun hs k
      simp only [site, Function.update_of_ne hk, add_left_cancel_iff] at hks
      exact_mod_cast hks
  subst q
  rfl

/-- The cell across a positive axial face. -/
def acrossCorner (c : Site d) (axis : Fin d) (B : ℕ) : Site d :=
  fun j => c j + if j = axis then (B : ℤ) else 0

theorem across_sites_adjacent (L : CellLine d B) (c : Site d) (i j : Fin B)
    (hi : (i : ℕ) + 1 = B) (hj : (j : ℕ) = 0) :
    L.site c i + Port.displacement (L.axis, true) = L.site (acrossCorner c L.axis B) j := by
  ext k
  change L.site c i k + Port.displacement (L.axis, true) k =
    L.site (acrossCorner c L.axis B) j k
  by_cases hk : k = L.axis
  · subst k
    simp only [site, Function.update_self, acrossCorner, Port.displacement, ite_true]
    have hi' : (i : ℤ) + 1 = B := by exact_mod_cast hi
    have hj' : (j : ℤ) = 0 := by exact_mod_cast hj
    omega
  · simp [site, acrossCorner, Port.displacement, hk]

end CellLine

/-- Port loss from one side of a neighbouring pair can only remove its
own incomplete labels. The subtraction therefore charges both sets of
incomplete ports, counted on the common transverse index set. -/
theorem shared_complete_ports_lower {P : Type*} [Fintype P] [DecidableEq P]
    (left right : Finset P) :
    Fintype.card P - ((Finset.univ \ left).card + (Finset.univ \ right).card) ≤
      (left ∩ right).card := by
  classical
  have hset : Finset.univ \ (left ∩ right) =
      (Finset.univ \ left) ∪ (Finset.univ \ right) := by
    ext x
    simp
    tauto
  have hcard : (Finset.univ \ (left ∩ right)).card ≤
      (Finset.univ \ left).card + (Finset.univ \ right).card := by
    rw [hset]
    exact Finset.card_union_le _ _
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (left ∩ right))
  rw [Finset.card_univ] at hs
  omega

/-- Common transverse labels on one face, expressed as the genuine
coordinate lines of either neighboring cell. -/
abbrev FacePort (axis : Fin d) (B : ℕ) := {L : CellLine d B // L.axis = axis}

noncomputable instance (axis : Fin d) : DecidableEq (FacePort axis B) := Classical.decEq _

noncomputable instance (axis : Fin d) : Fintype (FacePort axis B) := by
  let f (L : FacePort axis B) := L.val.base
  have hf : Function.Injective f := by
    rintro ⟨⟨i,u,hu⟩, hi⟩ ⟨⟨j,v,hv⟩, hj⟩ h
    change i = axis at hi
    change j = axis at hj
    subst i
    subst j
    change u = v at h
    subst v
    rfl
  let _ : Finite (FacePort axis B) := Finite.of_injective f hf
  exact Fintype.ofFinite _

theorem card_facePort [NeZero B] (axis : Fin d) :
    Fintype.card (FacePort axis B) = B^(d-1) := by
  classical
  let P := {j : Fin d // j ≠ axis}
  let e : FacePort axis B ≃ (P → Fin B) :=
    { toFun := fun L j => L.val.base j.val
      invFun := fun p => ⟨⟨axis, fun j => if hj : j = axis then 0 else p ⟨j, hj⟩,
        by simp⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨a,v,hv⟩, ha⟩
        change a = axis at ha
        subst a
        simp only [Subtype.mk.injEq, CellLine.mk.injEq, true_and]
        funext j
        by_cases hj : j = axis
        · subst j
          simpa only [dite_true] using (Fin.ext hv).symm
        · simp [hj]
      right_inv := by
        intro p
        funext j
        exact dite_eq_right j.property }
  have hj : Fintype.card P = d - 1 := by
    have hc := Fintype.card_subtype_compl (fun j : Fin d => j = axis)
    simpa only [P, ne_eq, Fintype.card_fin, Fintype.card_unique] using hc
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hj]

/-- The two ports of each shared transverse label are tested by the
actual complete-line predicates in their respective cells. -/
noncomputable def completeFacePorts (V : CutVolume d) (ω : Environment d) {c : Site d}
    (hc : cellSites c B ⊆ V.sites) (axis : Fin d) : Finset (FacePort axis B) := by
  classical
  exact Finset.univ.filter fun L => V.CompleteLine ω hc L.val

theorem mem_completeFacePorts (V : CutVolume d) (ω : Environment d) {c : Site d}
    (hc : cellSites c B ⊆ V.sites) (axis : Fin d) (L : FacePort axis B) :
    L ∈ V.completeFacePorts ω hc axis ↔ V.CompleteLine ω hc L.val := by
  classical
  simp only [completeFacePorts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Quantitative common-port count for a real pair of cells. Each loss
is counted over the physical transverse face of exactly (B^{d-1})
labels, and any port in the intersection gives the same line on both
sides. -/
theorem shared_physicalFacePorts_lower [NeZero B]
    (V : CutVolume d) (ω : Environment d) {c : Site d} (axis : Fin d)
    (hc : cellSites c B ⊆ V.sites)
    (hc' : cellSites (CellLine.acrossCorner c axis B) B ⊆ V.sites) (leftLoss rightLoss : ℕ)
    (hl : (Finset.univ \ V.completeFacePorts ω hc axis).card ≤ leftLoss)
    (hr : (Finset.univ \ V.completeFacePorts ω hc' axis).card ≤ rightLoss) :
    B^(d-1) - (leftLoss + rightLoss) ≤
      (V.completeFacePorts ω hc axis ∩ V.completeFacePorts ω hc' axis).card := by
  classical
  have h := shared_complete_ports_lower (V.completeFacePorts ω hc axis) (V.completeFacePorts ω hc' axis)
  rw [card_facePort] at h
  exact (Nat.sub_le_sub_left (Nat.add_le_add hl hr) _).trans h

end LorentzMirror.Moments.CutVolume
