import LorentzMirror.Moments.RetainedCell
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace LorentzMirror.Affine.Raw

open Moments

variable {d B : ℕ} {V : CutVolume d} {corner : Site d}

theorem exists_line_through_cell_site (x : Site d) (hx : x ∈ CutVolume.cellSites corner B)
    (axis : Fin d) : ∃ (L : CutVolume.CellLine d B) (k : Fin B),
    L.axis = axis ∧ L.site corner k = x := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
  let zero : Fin B := ⟨0, Nat.zero_lt_of_lt (q axis).isLt⟩
  let L : CutVolume.CellLine d B := ⟨axis, Function.update q axis zero, by simp [zero]⟩
  refine ⟨L, q axis, rfl, ?_⟩
  ext i
  by_cases hi : i = axis
  · subst i; simp [CutVolume.CellLine.site, L]
  · simp [CutVolume.CellLine.site, L, hi]

/-- If a marked site in a retained cell is absent from the core, its
coordinate line on any specified axis is incomplete. -/
theorem noncore_mark_on_incomplete_line (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) {x : Site d} (hx : x ∈ CutVolume.cellSites corner B)
    (hm : mark x = true) (hn : x ∉ V.retainedCore ω mark corners hcell) (axis : Fin d) :
    ∃ (L : CutVolume.CellLine d B) (k : Fin B), L.axis = axis ∧ L.site corner k = x ∧
      ¬ V.CompleteLine ω (hcell corner hc) L := by
  obtain ⟨L, k, hi, hk⟩ := exists_line_through_cell_site x hx axis
  refine ⟨L, k, hi, hk, fun h => hn ?_⟩
  rw [← hk]
  exact V.line_mark_mem_retainedCore ω mark corners hcell hc L k h (hk.symm ▸ hm)

/-- An inactive port locates an incomplete line in its own coordinate
direction. This implication holds even if the mark is in the core
because it lies on a different complete line. -/
theorem inactive_on_incomplete_line (ω : Environment d)
    (hcell : CutVolume.cellSites corner B ⊆ V.sites)
    (x : V.PortAt) (hx : x.1.val ∈ CutVolume.cellSites corner B)
    (hinactive : ¬V.Active ω (.inl x)) :
    ∃ (L : CutVolume.CellLine d B) (k : Fin B), L.axis = x.2.1 ∧ L.site corner k = x.1.val ∧
      ¬V.CompleteLine ω hcell L := by
  obtain ⟨L, k, hi, hk⟩ := exists_line_through_cell_site _ hx x.2.1
  refine ⟨L, k, hi, hk, fun hc => hinactive ?_⟩
  have he : V.lineDart hcell L k x.2.2 = x := by
    apply Prod.ext (Subtype.ext hk)
    exact Prod.ext hi rfl
  simpa only [he] using hc k x.2.2

noncomputable instance : Fintype (CutVolume.CellLine d B) := by
  classical
  let inj (L : CutVolume.CellLine d B) := (L.axis, L.base)
  exact Fintype.ofInjective inj (by
    intro a b he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    cases a
    cases b
    simp_all [inj])

noncomputable def incompleteLines (ω : Environment d)
    (hcell : CutVolume.cellSites corner B ⊆ V.sites) : Finset (CutVolume.CellLine d B) := by
  classical
  exact Finset.univ.filter (fun L => ¬V.CompleteLine ω hcell L)

noncomputable def markedLineSites (mark : Site d → Bool) (L : CutVolume.CellLine d B)
    (corner : Site d) : Finset (Site d) := by
  classical
  exact (Finset.univ.image (L.site corner)).filter fun x => mark x = true

noncomputable def retainedDefects (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (corner : Site d) : Finset (Site d) := by
  classical
  exact (CutVolume.cellSites corner B).filter (fun x =>
    mark x = true ∧ (x ∉ V.retainedCore ω mark corners hcell ∨
      ∃ (hx : x ∈ V.sites) (v : Port d), ¬ V.Active ω (.inl (⟨x, hx⟩, v))))

/-- Count all marked defects in the actual retained cell by incomplete
lines, using the realized count per line. Each marked site is charged
only once on the left, even if several lines witness it. -/
theorem retained_defect_card (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) (axis : Fin d) (cap : ℕ)
    (hcap : ∀ L ∈ incompleteLines ω (hcell corner hc), (markedLineSites mark L corner).card ≤ cap) :
    (retainedDefects ω mark corners hcell corner).card ≤
      (incompleteLines ω (hcell corner hc)).card * cap := by
  classical
  unfold retainedDefects
  let lines := incompleteLines ω (hcell corner hc)
  let cover (L : CutVolume.CellLine d B) := markedLineSites mark L corner
  calc
    _ ≤ (lines.biUnion cover).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxc, hm, hd⟩ := Finset.mem_filter.mp hx
      have hex : ∃ (L : CutVolume.CellLine d B) (k : Fin B), L.site corner k = x ∧
          ¬V.CompleteLine ω (hcell corner hc) L := by
        rcases hd with hd | ⟨hxv, v, hv⟩
        · obtain ⟨L, k, _, he, hf⟩ := noncore_mark_on_incomplete_line ω mark corners hcell hc hxc hm hd axis
          exact ⟨L, k, he, hf⟩
        · obtain ⟨L, k, _, he, hf⟩ := inactive_on_incomplete_line ω (hcell corner hc)
            (⟨x, hxv⟩, v) hxc hv
          exact ⟨L, k, he, hf⟩
      obtain ⟨L, k, he, hf⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he⟩, hm⟩⟩
    _ ≤ ∑ L ∈ lines, (cover L).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ lines, cap := Finset.sum_le_sum hcap
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

end LorentzMirror.Affine.Raw
