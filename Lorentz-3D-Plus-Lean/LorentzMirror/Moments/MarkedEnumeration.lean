import LorentzMirror.Moments.LinePoincare
import Mathlib.Data.Finset.Sort

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {c : Site d} (L : CellLine d B)

/-- The marks on a coordinate line, indexed by their axial positions. -/
def lineMarks (mark : Site d → Bool) : Finset (Fin B) :=
  Finset.univ.filter fun k => mark (L.site c k) = true

theorem mem_lineMarks (mark : Site d → Bool) (k : Fin B) :
    k ∈ lineMarks (c := c) L mark ↔ mark (L.site c k) = true := by
  simp [lineMarks]

/-- The outward marked endpoint for either signed face. Its
strictly outward tail contains only blank sites. -/
def outerMark (mark : Site d → Bool) (h : (lineMarks (c := c) L mark).Nonempty)
    (side : Bool) : Fin B :=
  if side then (lineMarks (c := c) L mark).max' h else (lineMarks (c := c) L mark).min' h

theorem outerMark_isMarked (mark : Site d → Bool) (h : (lineMarks (c := c) L mark).Nonempty)
    (side : Bool) : mark (L.site c (outerMark L mark h side)) = true := by
  apply (mem_lineMarks L mark _).mp
  cases side
  · exact Finset.min'_mem _ h
  · exact Finset.max'_mem _ h

theorem outerMark_blank_positive (mark : Site d → Bool) (h : (lineMarks (c := c) L mark).Nonempty)
    (k : Fin B) (hk : outerMark L mark h true < k) : mark (L.site c k) = false := by
  by_contra! hm
  have hm' : k ∈ lineMarks (c := c) L mark := (mem_lineMarks L mark _).mpr (Bool.eq_true_of_not_eq_false hm)
  exact (not_le_of_gt hk) (Finset.le_max' _ _ hm')

theorem outerMark_blank_negative (mark : Site d → Bool) (h : (lineMarks (c := c) L mark).Nonempty)
    (k : Fin B) (hk : k < outerMark L mark h false) : mark (L.site c k) = false := by
  by_contra! hm
  have hm' : k ∈ lineMarks (c := c) L mark := (mem_lineMarks L mark _).mpr (Bool.eq_true_of_not_eq_false hm)
  exact (not_le_of_gt hk) (Finset.min'_le _ _ hm')

/-- Every successive pair in the ordered list of actual marks gives an
interval of exactly the form checked by the first-cut comparison. -/
theorem lineMarks_consecutiveInterval (ω : Environment d) (mark : Site d → Bool)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    {m : ℕ} (hcard : (lineMarks (c := c) L mark).card = m + 1) (i : Fin m) :
    let markAt := (lineMarks (c := c) L mark).orderEmbOfFin hcard
    ∃ N idx, MarkedInterval (corner := c) ω mark L N idx ∧
      idx 0 = markAt i.castSucc ∧ idx (N + 1) = markAt i.succ := by
  intro markAt
  let marks := lineMarks (c := c) L mark
  let a := markAt i.castSucc
  let b := markAt i.succ
  have hab : a < b := markAt.strictMono (show i.castSucc < i.succ by
    change i.val < i.val + 1
    omega)
  let N := b.val - a.val - 1
  have hlen : a.val + (N + 1) = b.val := by
    change a.val < b.val at hab
    dsimp [N]
    omega
  let idx (j : ℕ) : Fin B :=
    if hj : j ≤ N + 1 then
      ⟨a.val + j, by have hb := b.isLt; omega⟩
    else b
  have hi (j : ℕ) (hj : j ≤ N + 1) : (idx j).val = a.val + j := by
    simp [idx, hj]
  have hfirst : idx 0 = a := Fin.ext (by rw [hi 0 (Nat.zero_le _), Nat.add_zero])
  have hlast : idx (N + 1) = b := Fin.ext ((hi _ le_rfl).trans hlen)
  have hbetween {k : Fin B} (hak : a < k) (hkb : k < b) :
      mark (L.site c k) = false := by
    cases hk : mark (L.site c k) with
    | false => rfl
    | true =>
      have hkm : k ∈ marks := (mem_lineMarks (c := c) L mark k).2 hk
      let j := (marks.orderIsoOfFin hcard).symm ⟨k, hkm⟩
      have hj : markAt j = k := by
        change marks.orderEmbOfFin hcard j = k
        rw [← Finset.coe_orderIsoOfFin_apply]
        dsimp only [j]
        exact congrArg (fun x : marks => x.val) ((marks.orderIsoOfFin hcard).apply_symm_apply ⟨k, hkm⟩)
      have hlo : i.castSucc < j := markAt.lt_iff_lt.mp (by rw [hj]; exact hak)
      have hhi : j < i.succ := markAt.lt_iff_lt.mp (by rw [hj]; exact hkb)
      change i.val < j.val at hlo
      change j.val < i.val + 1 at hhi
      omega
  have hb (j : ℕ) (hj : j < N) : mark (L.site c (idx (j + 1))) = false := by
    apply hbetween
    · change a.val < (idx (j + 1)).val
      rw [hi _ (by omega)]
      omega
    · change (idx (j + 1)).val < b.val
      rw [hi _ (by omega)]
      omega
  refine ⟨N, idx, ⟨?_, ?_, ?_, hb, fun j hj => hblank _ (hb j hj)⟩, hfirst, hlast⟩
  · rw [hfirst]
    exact (mem_lineMarks (c := c) L mark _).1 (marks.orderEmbOfFin_mem hcard _)
  · rw [hlast]
    exact (mem_lineMarks (c := c) L mark _).1 (marks.orderEmbOfFin_mem hcard _)
  · intro j hj
    rw [hi _ (by omega), hi _ (by omega)]
    omega

theorem lineMarks_isMarked (mark : Site d → Bool) {m : ℕ}
    (hcard : (lineMarks (c := c) L mark).card = m + 1) (j : Fin (m + 1)) :
    mark (L.site c ((lineMarks (c := c) L mark).orderEmbOfFin hcard j)) = true :=
  (mem_lineMarks (c := c) L mark _).1 (Finset.orderEmbOfFin_mem _ hcard _)

open scoped BigOperators

/-- The mean of the actual marks, as computed from the given field,
has the per-line comparison without supplying any auxiliary interval list. -/
theorem actualMarkedLine_mean_comparison (V : CutVolume d)
    (ω : Environment d) (mark : Site d → Bool)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (corners : Finset (Site d)) (hcell : ∀ t ∈ corners, cellSites t B ⊆ V.sites)
    (hc : c ∈ corners) (hcomplete : V.CompleteLine ω (hcell c hc) L)
    {m : ℕ} (hcard : (lineMarks (c := c) L mark).card = m + 1)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) (j : Fin (m + 1)) :
    let point := (lineMarks (c := c) L mark).orderEmbOfFin hcard
    let value := fun k => u (V.markedLineVertex ω mark corners hcell hc L hcomplete
      (point k) (lineMarks_isMarked L mark hcard k))
    (value j - (∑ k, value k) / (m + 1 : ℝ)) ^ 2 ≤
      (4 * (m : ℝ)) * (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro point value
  choose N idx h hs he using lineMarks_consecutiveInterval L ω mark hblank hcard
  exact V.markedLine_mean_comparison ω mark corners hcell hc L hcomplete m point
    point.injective (lineMarks_isMarked L mark hcard) N idx h hs he O u j

end LorentzMirror.Moments.CutVolume
