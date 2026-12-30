import LorentzMirror.Moments.PhysicalCellMeans
import LorentzMirror.Moments.CoreMarkSelection

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped BigOperators Classical

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- Choose the physical cell of each actual core vertex independently
of the potential. The first replacement in (14) uses this same
choice for all tests, with at most the cell volume many vertices at
each destination. -/
theorem coreCellCharges (O : V.Orientation ω X.core) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    ∃ q : V.Interior ω X.core → real,
      (∀ x, x.val.val ∈ cellSites (X.corner (q x)) B) ∧
      (∀ i, (Finset.univ.filter fun x => q x = i).card ≤ B^d) ∧
      ∀ (u : V.Interior ω X.core → ℝ) (flow : V.Interior ω X.core → ℝ),
        (∑ x, flow x * (u x - X.mean u (q x)))^2 ≤
          (∑ x, (flow x)^2) *
            ((8 * (X.maxMarks : ℝ) * (X.maxMarks + 1) + 128 * (d : ℝ)^2 *
              X.maxMarks * (X.maxMarks + 1)^3 / h^2) * (V.directed ω X.core O).energy u) := by
  classical
  have hcover (c) (hc : c ∈ X.corners) (L : CellLine d B)
      (hl : V.CompleteLine ω (X.corners_inside c hc) L) :
      ∃ (i : real) (j : X.Lines i), X.corner i = c ∧ j.val = L := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨x,hx⟩, ⟨L,hl⟩, rfl, rfl⟩
  obtain ⟨q, hregion, hq⟩ := selectCoreMarks_sum_le V ω mark X.corner X.corners X.corner_mem
    X.corners_inside (fun _ (L : X.Lines _) => L.val) (fun _ L => L.property) hcover
    (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
  refine ⟨q, hregion, ?_, ?_⟩
  · intro i
    let S := Finset.univ.filter fun x => q x = i
    let f (x : S) : ↥(cellSites (X.corner i) B) :=
      ⟨x.val.val.val, by
        have hx : q x.val = i := (Finset.mem_filter.mp x.property).2
        simpa only [hx] using hregion x.val⟩
    have hf : Function.Injective f := fun x y he =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : ↥(cellSites (X.corner i) B) => z.val) he)))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_coe] at hc
    have hcard : (cellSites (X.corner i) B).card ≤ B^d := by
      unfold cellSites
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin d → Fin B))))
    exact hc.trans hcard
  · intro u flow
    have he := actualCellMarkDeviations_energy V ω mark X.corner X.corner_injective X.corners
      X.corner_mem X.corners_inside X.corners_disjoint (fun _ (L : X.Lines _) => L.val)
      (fun _ _ _ => Subtype.ext) (fun _ L => L.property) X.blank
      (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
      X.maxMarks (fun i L => X.count_le i L.val L.property) O u hh expand
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ flow (fun x => u x - X.mean u (q x))).trans
      (mul_le_mul_of_nonneg_left ((hq u (X.mean u)).trans he) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
