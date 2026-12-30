import LorentzMirror.Moments.PhysicalCellMeans
import LorentzMirror.Moments.SupersetExpansion

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped Classical BigOperators

private theorem offset_line_site {d width : ℕ} [NeZero width]
    (a : Fin d) (x : Fin d → Fin width) (c : Site d) :
    (CellLine.atOffset a x).site c (x a) = fun j => c j + (x j : ℤ) := by
  funext j
  by_cases hj : j = a
  · subst j
    simp [CellLine.atOffset, CellLine.site]
  · simp [CellLine.atOffset, CellLine.site, Function.update_of_ne hj]

section CellTests

variable {d width : ℕ} [NeZero width] {V : CutVolume d} {ω : Environment d}
    {mark : Site d → Bool} {c : Site d} (hc : cellSites c width ⊆ V.sites)

/-- A positive singleton cut in the physical marked expansion test
forces a mark on the complete line itself. -/
theorem lineMarks_pos_of_singletonCut (z : MarkedSample V.sites)
    (hz : ∀ j : ↥V.sites, (z j).1 = mark j.val) (L : CellLine d width)
    (hL : 0 < (V.markedCompleteContactBoundary c hc ω {L} z).card) :
    0 < (lineMarks (c := c) L mark).card := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hL
  obtain ⟨he, hm⟩ := Finset.mem_filter.mp he
  have hcross := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hmark : mark (V.cellOffsetSite c hc e.2).val = true := by rw [← hz]; exact hm
  have hit (a : Fin d) (h : CellLine.atOffset a e.2 = L) :
      0 < (lineMarks (c := c) L mark).card := by
    apply Finset.card_pos.mpr
    refine ⟨e.2 a, (mem_lineMarks _ _ _).mpr ?_⟩
    rw [← h, offset_line_site]
    exact hmark
  by_cases h : CellLine.fullContactTail e ∈ ({L} : Finset (CellLine d width))
  · exact hit e.1.1 (Finset.mem_singleton.mp h)
  · have h' : CellLine.fullContactHead e ∈ ({L} : Finset (CellLine d width)) := by
      by_contra hn
      exact hcross ⟨fun hh => (h hh).elim, fun hh => (hn hh).elim⟩
    exact hit e.1.2 (Finset.mem_singleton.mp h')

end CellTests

section BuildMeans

variable {d width : ℕ} [NeZero width] {V : CutVolume d} {ω : Environment d}
    {mark : Site d → Bool} {real : Finset (Site d)}

/-- Build the physical means from the finite mark cap and the actual
base-cell cuts. The singleton cuts supply the positive mark counts. -/
def ofMarkedCuts (origin : Site d)
    (inside : ∀ i : real, cellSites (scaledCellCorner origin width i.val) width ⊆ V.sites)
    (z : MarkedSample V.sites) (hz : ∀ j : ↥V.sites, (z j).1 = mark j.val)
    (h : ℝ) (hh : 0 < h) (M : ℕ)
    (count : ∀ i : real, 2 ≤ (V.actualCompleteLines _ (inside i) ω).card)
    (cap : ∀ (i : real) (L : CellLine d width),
      (lineMarks (c := scaledCellCorner origin width i.val) L mark).card ≤ M)
    (expand : ∀ (i : real) (S : Finset (CellLine d width)),
      S ⊆ V.actualCompleteLines _ (inside i) ω →
      2 * S.card ≤ (V.actualCompleteLines _ (inside i) ω).card →
      h * (S.card : ℝ) ≤ (V.markedCompleteContactBoundary _ (inside i) ω S z).card)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d) :
    PhysicalCellMeans V ω mark width real where
  origin := origin
  inside := inside
  markCount i L _ := (lineMarks (c := scaledCellCorner origin width i.val) L mark).card-1
  marks i L hL := by
    have hsub : ({L} : Finset (CellLine d width)) ⊆ V.actualCompleteLines _ (inside i) ω := by
      simpa [actualCompleteLines] using hL
    have hex := expand i {L} hsub (by simpa using count i)
    have hcard : 0 < (V.markedCompleteContactBoundary _ (inside i) ω {L} z).card := by
      have hreal : (0 : ℝ) < (V.markedCompleteContactBoundary _ (inside i) ω {L} z).card :=
        hh.trans_le (by simpa using hex)
      exact_mod_cast hreal
    exact (Nat.sub_add_cancel (lineMarks_pos_of_singletonCut (inside i) z hz L hcard)).symm
  maxMarks := M-1
  count_le i L _ := Nat.sub_le_sub_right (cap i L) 1
  blank := blank

end BuildMeans

variable {d width : ℕ} [NeZero width] {V : CutVolume d} {ω : Environment d}
    {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark width real)

/-- Transfer the physical ordered contact labels from the base-cell
expansion test into the marked-incidence network of the face means.
Each label keeps both its axes and its actual lattice offset. -/
theorem markedCompleteBoundary_le_meanBoundary (z : MarkedSample V.sites)
    (hz : ∀ j : ↥V.sites, (z j).1 = mark j.val)
    (i : real) (S : Finset (X.Lines i)) :
    let forget : X.Lines i ↪ CellLine d width := ⟨Subtype.val, Subtype.val_injective⟩
    (V.markedCompleteContactBoundary (X.corner i) (X.inside i) ω (S.map forget) z).card ≤
      (contactBoundary (fun e : X.Contacts i => e.val.1.1)
        (fun e : X.Contacts i => e.val.2.1) S).card := by
  classical
  intro forget
  let cut := V.markedCompleteContactBoundary (X.corner i) (X.inside i) ω (S.map forget) z
  let tag (e : ↥cut) (a : Fin d)
      (ha : CellLine.atOffset a e.val.2 ∈ V.actualCompleteLines (X.corner i) (X.inside i) ω) :
      X.Lines i :=
    ⟨CellLine.atOffset a e.val.2, (Finset.mem_filter.mp ha).2⟩
  have parts (e : ↥cut) :
      CellLine.fullContactTail e.val ∈ V.actualCompleteLines (X.corner i) (X.inside i) ω ∧
      CellLine.fullContactHead e.val ∈ V.actualCompleteLines (X.corner i) (X.inside i) ω ∧
      ¬ (CellLine.fullContactTail e.val ∈ S.map forget ↔
        CellLine.fullContactHead e.val ∈ S.map forget) := by
    have h := Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1
    exact ⟨h.2.1, h.2.2, (Finset.mem_filter.mp h.1).2⟩
  let l (e : ↥cut) := tag e e.val.1.1 (parts e).1
  let r (e : ↥cut) := tag e e.val.1.2 (parts e).2.1
  have marked (e : ↥cut) : mark (V.cellOffsetSite (X.corner i) (X.inside i) e.val.2).val = true := by
    rw [← hz]
    exact (Finset.mem_filter.mp e.property).2
  let atMark (L : X.Lines i) :=
    (lineMarks (c := X.corner i) L.val mark).orderIsoOfFin (X.marks i L.val L.property)
  have occurrence (e : ↥cut) (a : Fin d)
      (ha : CellLine.atOffset a e.val.2 ∈ V.actualCompleteLines (X.corner i) (X.inside i) ω) :
      e.val.2 a ∈ lineMarks (c := X.corner i) (tag e a ha).val mark := by
    apply (mem_lineMarks _ _ _).2
    rw [show (tag e a ha).val = CellLine.atOffset a e.val.2 from rfl, offset_line_site]
    exact marked e
  let left (e : ↥cut) := (atMark (l e)).symm ⟨e.val.2 e.val.1.1, occurrence e _ (parts e).1⟩
  let right (e : ↥cut) := (atMark (r e)).symm ⟨e.val.2 e.val.1.2, occurrence e _ (parts e).2.1⟩
  have leftSite (e : ↥cut) :
      (l e).val.site (X.corner i) (X.point (l e) (left e)) =
        (V.cellOffsetSite (X.corner i) (X.inside i) e.val.2).val := by
    change (l e).val.site (X.corner i) (↑(atMark (l e) (left e))) = _
    rw [show atMark (l e) (left e) = ⟨e.val.2 e.val.1.1, occurrence e _ (parts e).1⟩ from
      (atMark (l e)).apply_symm_apply _]
    exact offset_line_site _ _ _
  have rightSite (e : ↥cut) :
      (r e).val.site (X.corner i) (X.point (r e) (right e)) =
        (V.cellOffsetSite (X.corner i) (X.inside i) e.val.2).val := by
    change (r e).val.site (X.corner i) (↑(atMark (r e) (right e))) = _
    rw [show atMark (r e) (right e) = ⟨e.val.2 e.val.1.2, occurrence e _ (parts e).2.1⟩ from
      (atMark (r e)).apply_symm_apply _]
    exact offset_line_site _ _ _
  let f (e : ↥cut) : X.Contacts i :=
    ⟨(⟨l e, left e⟩, ⟨r e, right e⟩), rfl, (leftSite e).trans (rightSite e).symm, by
      intro he
      exact (parts e).2.2 (by
        change CellLine.atOffset e.val.1.1 e.val.2 ∈ S.map forget ↔
          CellLine.atOffset e.val.1.2 e.val.2 ∈ S.map forget
        change e.val.1.1 = e.val.1.2 at he
        rw [he])⟩
  have hf : Function.Injective f := by
    intro e e' he
    have hl : e.val.1.1 = e'.val.1.1 :=
      congrArg (fun a : X.Contacts i => a.val.1.1.val.axis) he
    have hr : e.val.1.2 = e'.val.1.2 :=
      congrArg (fun a : X.Contacts i => a.val.2.1.val.axis) he
    have hs := congrArg (fun a : X.Contacts i =>
      a.val.1.1.val.site (X.corner i) (X.point a.val.1.1 a.val.1.2)) he
    change (l e).val.site (X.corner i) (X.point (l e) (left e)) =
      (l e').val.site (X.corner i) (X.point (l e') (left e')) at hs
    rw [leftSite, leftSite] at hs
    have ht := (V.cellOffsetSite (X.corner i) (X.inside i)).injective (Subtype.ext hs)
    exact Subtype.ext (Prod.ext (Prod.ext hl hr) ht)
  have hmem (e : ↥cut) : f e ∈ contactBoundary
      (fun a : X.Contacts i => a.val.1.1) (fun a => a.val.2.1) S := by
    simp only [contactBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬ (l e ∈ S ↔ r e ∈ S)
    have h := (parts e).2.2
    change ¬ (forget (l e) ∈ S.map forget ↔ forget (r e) ∈ S.map forget) at h
    simpa only [Finset.mem_map' forget] using h
  let g : ↥cut ↪ ↥(contactBoundary (fun e : X.Contacts i => e.val.1.1)
      (fun e : X.Contacts i => e.val.2.1) S) :=
    ⟨fun e => ⟨f e, hmem e⟩, fun _ _ he => hf (congrArg Subtype.val he)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g g.injective

/-- The actual marked complete-line cut test supplies the expansion
used by the normalized retained-face dual. -/
theorem expands_of_markedCompleteBoundary (z : MarkedSample V.sites)
    (hz : ∀ j : ↥V.sites, (z j).1 = mark j.val) (h : ℝ)
    (expand : ∀ (i : real) (S : Finset (CellLine d width)),
      S ⊆ V.actualCompleteLines (X.corner i) (X.inside i) ω →
      2 * S.card ≤ (V.actualCompleteLines (X.corner i) (X.inside i) ω).card →
      h * (S.card : ℝ) ≤
        (V.markedCompleteContactBoundary (X.corner i) (X.inside i) ω S z).card) : X.Expands h := by
  intro i S hhalf
  let C := V.actualCompleteLines (X.corner i) (X.inside i) ω
  have hmem (L : CellLine d width) : L ∈ C ↔ V.CompleteLine ω (X.inside i) L := by
    simp [C, actualCompleteLines]
  let e : X.Lines i ≃ ↥C := Equiv.subtypeEquivRight (fun L => (hmem L).symm)
  have hcard : Fintype.card (X.Lines i) = C.card := by rw [Fintype.card_congr e, Fintype.card_coe]
  let forget : X.Lines i ↪ CellLine d width := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : S.map forget ⊆ C := by
    rintro L hL
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hL
    exact (hmem _).2 a.property
  have hex := expand i (S.map forget) hsub (by rwa [Finset.card_map, ← hcard])
  rw [Finset.card_map] at hex
  exact hex.trans (by exact_mod_cast X.markedCompleteBoundary_le_meanBoundary z hz i S)

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
