import LorentzMirror.Moments.CutGraph
import LorentzMirror.Escape.Retention.MarkedLaw

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d)

/-- A cell of side length `B`, anchored at its least lattice corner.
The finite-volume tile used in the moment argument consists of such cells. -/
def cellSites (corner : Site d) (B : ℕ) : Finset (Site d) :=
  Finset.univ.image fun q : Fin d → Fin B => fun j => corner j + (q j : ℤ)

/-- A coordinate line is indexed by its axis and its transverse offsets.
The axial offset is fixed at zero so each line is counted once. -/
structure CellLine (d B : ℕ) where
  axis : Fin d
  base : Fin d → Fin B
  axial_zero : (base axis).val = 0

namespace CellLine

variable (L : CellLine d B) (corner : Site d)

def site (k : Fin B) : Site d := fun j => corner j + (Function.update L.base L.axis k j : ℤ)

theorem site_mem_cell (k : Fin B) : L.site corner k ∈ cellSites corner B :=
  Finset.mem_image.mpr ⟨Function.update L.base L.axis k, Finset.mem_univ _, rfl⟩

theorem site_injective : Function.Injective (L.site corner) := by
  intro i j h
  have he := congrFun h L.axis
  simp only [site, Function.update_self, add_left_cancel_iff] at he
  apply Fin.ext
  exact_mod_cast he

theorem succ_site (k l : Fin B) (h : (l : ℕ) = k + 1) :
    L.site corner k + Port.displacement (L.axis, true) = L.site corner l := by
  ext j
  change L.site corner k j + Port.displacement (L.axis, true) j = L.site corner l j
  by_cases hj : j = L.axis
  · subst j
    simp only [site, Function.update_self, Port.displacement, ite_true]
    exact_mod_cast (show (l : ℤ) = (k : ℤ) + 1 by exact_mod_cast h) ▸
      (show corner L.axis + (k : ℤ) + 1 = corner L.axis + ((k : ℤ) + 1) by omega)
  · simp [site, Port.displacement, hj]

end CellLine

variable {corner : Site d} {B : ℕ}

/-- Both signed darts are tested at every site on a complete line.
At an endpoint its outward dart is its actual face port. All tests use
post-cut activity, so a terminal produced by a cut is active. -/
def lineDart (hcell : cellSites corner B ⊆ V.sites) (L : CellLine d B)
    (k : Fin B) (side : Bool) : V.PortAt :=
  (⟨L.site corner k, hcell (L.site_mem_cell corner k)⟩, L.axis, side)

def CompleteLine (ω : Environment d) (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) : Prop :=
  ∀ k side, V.Active ω (.inl (V.lineDart hcell L k side))

/-- Marks on at least one complete line in a retained cell are exactly the
sites where the cut-network construction keeps its core vertices. The
finite list of cells supplies the retained corners. -/
noncomputable def retainedCore (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites) : Finset (Site d) := by
  classical
  exact V.sites.filter fun x => mark x = true ∧
    ∃ (c : Site d) (hc : c ∈ corners) (L : CellLine d B) (k : Fin B),
      V.CompleteLine ω (hcell c hc) L ∧ L.site c k = x

theorem line_mark_mem_retainedCore (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) (L : CellLine d B) (k : Fin B)
    (hcomplete : V.CompleteLine ω (hcell corner hc) L)
    (hmark : mark (L.site corner k) = true) :
    L.site corner k ∈ V.retainedCore ω mark corners hcell := by
  classical
  exact Finset.mem_filter.mpr ⟨hcell corner hc (L.site_mem_cell corner k),
    hmark, corner, hc, L, k, hcomplete, rfl⟩

theorem lineDart_positive_cross (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) (k l : Fin B) (h : (l : ℕ) = k + 1)
    (hcut : ¬ V.IsTerminated (V.lineDart hcell L k true)) :
    V.cross (.inl (V.lineDart hcell L k true)) = .inl (V.lineDart hcell L l false) := by
  classical
  rw [cross, dite_eq_right hcut]
  apply congrArg Sum.inl
  apply Prod.ext
  · apply Subtype.ext
    exact L.succ_site corner k l h
  · rfl

/-- The same elementary bond read from its upper axial coordinate. -/
theorem lineDart_negative_cross (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) (k l : Fin B) (h : (k : ℕ) = l + 1)
    (hcut : ¬ V.IsTerminated (V.lineDart hcell L k false)) :
    V.cross (.inl (V.lineDart hcell L k false)) = .inl (V.lineDart hcell L l true) := by
  classical
  rw [cross, dite_eq_right hcut]
  apply congrArg Sum.inl
  apply Prod.ext
  · apply Subtype.ext
    change L.site corner k + Port.displacement (L.axis, false) = L.site corner l
    have he : Port.displacement (L.axis, false) = -Port.displacement (L.axis, true) :=
      Port.displacement_opposite (L.axis, true)
    rw [he, ← L.succ_site corner l k h, add_neg_cancel_right]
  · rfl

/-- Adjacency in the actual direction of a signed line traversal. -/
def AxialStep (side : Bool) (k l : Fin B) : Prop :=
  if side then (l : ℕ) = k + 1 else (k : ℕ) = l + 1

theorem lineDart_cross_axial (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) (side : Bool) (k l : Fin B) (h : AxialStep side k l)
    (hcut : ¬ V.IsTerminated (V.lineDart hcell L k side)) :
    V.cross (.inl (V.lineDart hcell L k side)) = .inl (V.lineDart hcell L l (!side)) := by
  cases side
  · exact V.lineDart_negative_cross hcell L k l h hcut
  · exact V.lineDart_positive_cross hcell L k l h hcut

/-- The two darts of an internal axial bond report the same cut flag.
Their terminals, when cut, are still separately labelled. -/
theorem lineDart_internal_cut_iff (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) (k l : Fin B) (h : (l : ℕ) = k + 1) :
    V.IsTerminated (V.lineDart hcell L k true) ↔
      V.IsTerminated (V.lineDart hcell L l false) := by
  classical
  constructor
  · intro hk
    by_contra hl
    have hf := V.lineDart_negative_cross hcell L l k h hl
    have hb := congrArg V.cross hf
    rw [V.cross_involutive, cross, dite_eq_left hk] at hb
    cases hb
  · intro hl
    by_contra hk
    have hf := V.lineDart_positive_cross hcell L k l h hk
    have hb := congrArg V.cross hf
    rw [V.cross_involutive, cross, dite_eq_left hl] at hb
    cases hb

/-- At an unmarked interior point the exposed matching follows the
straight coordinate row. The core is filtered by the same mark flags. -/
theorem exposedTurn_line_blank (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) (L : CellLine d B) (k : Fin B) (side : Bool)
    (hblank : mark (L.site corner k) = false)
    (hstraight : ω (L.site corner k) = Matching.straight d) :
    V.exposedTurn ω (V.retainedCore ω mark corners hcell)
      (.inl (V.lineDart (hcell corner hc) L k side)) =
        .inl (V.lineDart (hcell corner hc) L k (!side)) := by
  classical
  have hn : L.site corner k ∉ V.retainedCore ω mark corners hcell := by
    intro hm
    have ht := (Finset.mem_filter.mp hm).2.1
    simp [hblank] at ht
  simp only [exposedTurn, lineDart, hn, ite_false, scatter, hstraight]
  rfl

end LorentzMirror.Moments.CutVolume
