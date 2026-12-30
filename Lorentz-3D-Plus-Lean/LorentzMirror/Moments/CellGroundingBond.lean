import LorentzMirror.Moments.MarkedEnumeration
import LorentzMirror.Moments.ActivityBridge
import LorentzMirror.Moments.CutClock
import LorentzMirror.Moments.GroundingVariance

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {corner : Site d}

/-- A bond from the positive axial port of a specified mark. Both
the mark and this choice can be fixed before the cuts. -/
def markedLineGroundBond (L : CellLine d B) (k : Fin B) : PhysicalBond d :=
  physicalBond (L.site corner k, L.axis, true)

/-- A complete line with at least two marks provides a fixed internal
bond at a mark, so a cut at that bond immediately grounds that mark. -/
theorem markedLineGroundBond_exists (L : CellLine d B) (mark : Site d → Bool)
    {m : ℕ} (hm : 0 < m) (hcard : (lineMarks (c := corner) L mark).card = m + 1) :
    let point := (lineMarks (c := corner) L mark).orderEmbOfFin hcard
    let k := point ⟨0, by omega⟩
    ∃ l : Fin B, l.val = k.val + 1 ∧
      mark (L.site corner k) = true ∧
      (L.site corner k + Port.displacement (L.axis, true)) ∈ cellSites corner B := by
  intro point k
  let t := point ⟨1, by omega⟩
  have hkt : k < t := point.strictMono (show (⟨0, by omega⟩ : Fin (m + 1)) < ⟨1, by omega⟩ by
    change 0 < 1
    decide)
  have hk : k.val + 1 < B := by have ht := t.isLt; exact (Nat.succ_le_of_lt hkt).trans_lt ht
  let l : Fin B := ⟨k.val + 1, hk⟩
  refine ⟨l, rfl, lineMarks_isMarked L mark hcard _, ?_⟩
  rw [L.succ_site corner k l rfl]
  exact L.site_mem_cell corner l

/-- Bonds chosen strictly inside disjoint cells are distinct, including
when the unordered endpoints are presented in reverse. -/
theorem chosen_cell_bond_ne {c' : Site d} (L K : CellLine d B) (i j : Fin B)
    (disjoint : Disjoint (cellSites corner B) (cellSites c' B))
    (hinside : L.site corner i + Port.displacement (L.axis, true) ∈ cellSites corner B) :
    markedLineGroundBond (corner := corner) L i ≠ markedLineGroundBond (corner := c') K j := by
  intro h
  rcases physicalBond_eq_iff.mp h with he | he
  · have hx := congrArg Prod.fst he
    change K.site c' j = L.site corner i at hx
    exact Finset.disjoint_left.mp disjoint (L.site_mem_cell corner i)
      (hx ▸ K.site_mem_cell c' j)
  · exact Finset.disjoint_left.mp disjoint hinside (by
      have hx := congrArg Prod.fst he
      change K.site c' j = L.site corner i + Port.displacement (L.axis, true) at hx
      exact hx ▸ K.site_mem_cell c' j)

/-- An old complete line remains complete after adding cuts, with the
same physical sites and both axial port labels. -/
theorem completeLine_mono_cuts (sites : Finset (Site d)) (ω : Environment d)
    (cut cut' : PhysicalBond d → Bool) (hcut : ∀ b, cut b = true → cut' b = true)
    (hc : cellSites corner B ⊆ sites) (L : CellLine d B) :
    (⟨sites, cut⟩ : CutVolume d).CompleteLine ω hc L →
      (⟨sites, cut'⟩ : CutVolume d).CompleteLine ω hc L := by
  intro h k side
  exact active_mono_cuts ω sites cut cut' hcut _ (h k side)

/-- The chosen cut grounds the mean of the actual marks of the old
complete line in the post-cut graph. This is the deterministic
per-chosen-bond grounding input; it holds for all other cut flags. -/
theorem oldLineMean_grounded_on_chosenCut (sites : Finset (Site d)) (ω : Environment d)
    (cut cut' : PhysicalBond d → Bool) (hcut : ∀ b, cut b = true → cut' b = true)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ sites)
    (hc : corner ∈ corners) (L : CellLine d B) (mark : Site d → Bool)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (oldComplete : (⟨sites, cut⟩ : CutVolume d).CompleteLine ω (hcell corner hc) L)
    {m : ℕ} (hcard : (lineMarks (c := corner) L mark).card = m + 1)
    (j : Fin (m + 1))
    (flag : cut' (markedLineGroundBond (corner := corner) L
      ((lineMarks (c := corner) L mark).orderEmbOfFin hcard j)) = true) :
    let V : CutVolume d := ⟨sites, cut'⟩
    let core := V.retainedCore ω mark corners hcell
    let hcomplete := completeLine_mono_cuts sites ω cut cut' hcut _ L oldComplete
    let point := (lineMarks (c := corner) L mark).orderEmbOfFin hcard
    ∀ (O : V.Orientation ω core) (u : V.Interior ω core → ℝ),
      let _ : Fintype (V.Arrow ω core O) := V.instFintypeArrow ω core O
      let value := fun k => u (V.markedLineVertex ω mark corners hcell hc L hcomplete
        (point k) (lineMarks_isMarked L mark hcard k))
      ((∑ k, value k) / (m + 1 : ℝ)) ^ 2 ≤
        (8 * (m : ℝ) + 2) * (V.directed ω core O).energy u := by
  intro V core hcomplete point O u fin value
  let _ : Fintype (V.Arrow ω core O) := fin
  have hg := V.actualMarkedLine_mean_comparison L ω mark hblank corners hcell hc hcomplete hcard O u j
  have hterm : V.IsTerminated (V.lineDart (hcell corner hc) L (point j) true) := Or.inr flag
  let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (point j) true
    (lineMarks_isMarked L mark hcard j)
  have he := (V.lineMarkJump_to_ground ω mark corners hcell hc L hcomplete
    (point j) true (lineMarks_isMarked L mark hcard j) hterm).2
  have hbound := V.tail_sq_le_energy_of_terminal_jump ω core O u e _ he
  have hv : value j ^ 2 ≤ (V.directed ω core O).energy u := by
    have ht : V.activeTail ω core e =
        .inl (V.markedLineVertex ω mark corners hcell hc L hcomplete
          (point j) (lineMarks_isMarked L mark hcard j)) :=
      V.activeTail_lineMarkJump ω mark corners hcell hc L hcomplete _ _ _
    rw [ht, DirectedNetwork.zeroExtend_inl] at hbound
    exact hbound
  have hh := sq_drop_le_two_grounded (value j) (value j - (∑ k, value k) / (m + 1 : ℝ))
  change (value j - (∑ k, value k) / (m + 1 : ℝ)) ^ 2 ≤
    4 * (m : ℝ) * (V.directed ω core O).energy u at hg
  nlinarith only [hh, hv, hg]

/-- Choosing one internal mark-adjacent bond in each disjoint cell
gives independent flags in the actual lattice cut law. Apply the
fixed-representer calculation to those exact physical bonds. -/
theorem cellGroundingBonds_variance {F E : Type*} [Fintype F] [Fintype E]
    (c : F → Site d)
    (disjoint : ∀ a b, a ≠ b → Disjoint (cellSites (c a) B) (cellSites (c b) B))
    (line : F → CellLine d B) (atMark : F → Fin B)
    (inside : ∀ a, (line a).site (c a) (atMark a) +
      Port.displacement ((line a).axis, true) ∈ cellSites (c a) B)
    (rate : I) (hr : 0 < (rate : ℝ)) (v : F → E → ℝ) :
    let bond := fun a => markedLineGroundBond (corner := c a) (line a) (atMark a)
    (∫ cuts, ∑ e, (∑ a, groundingWeight rate (cuts (bond a)) * v a e) ^ 2
      ∂latticeCutLaw d rate) =
      ((1 - (rate : ℝ)) / (rate : ℝ)) * ∑ a, ∑ e, (v a e) ^ 2 := by
  classical
  intro bond
  have hi : Function.Injective bond := by
    intro a b he
    by_contra! hn
    exact chosen_cell_bond_ne (line a) (line b) (atMark a) (atMark b)
      (disjoint a b hn) (inside a) he
  let projection (cuts : PhysicalBond d → Bool) (a : F) := cuts (bond a)
  let f (flags : F → Bool) : ℝ := ∑ e, (∑ a, groundingWeight rate (flags a) * v a e) ^ 2
  have hm : Measurable projection := Measurable.of_eval fun a => measurable_pi_apply (bond a)
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  change (∫ cuts, f (projection cuts) ∂latticeCutLaw d rate) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    show (latticeCutLaw d rate).map projection = independentBernoulli F rate from
      latticeCutLaw_map_injective rate bond hi]
  exact fixed_representers_grounding_variance rate hr v

/-- On all cells whose chosen bond has been cut, the selected marks
are grounded by distinct labelled jumps. Their total squared values
cost at most twice the post-cut energy. -/
theorem cellGrounding_selected_marks_energy {F : Type*} [Fintype F]
    (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (c : F → Site d) (mem : ∀ i, c i ∈ corners)
    (disjoint : ∀ a b, a ≠ b → Disjoint (cellSites (c a) B) (cellSites (c b) B))
    (line : F → CellLine d B) (k : F → Fin B)
    (complete : ∀ i, V.CompleteLine ω (hcell _ (mem i)) (line i))
    (marked : ∀ i, mark ((line i).site (c i) (k i)) = true)
    (flag : ∀ i, V.cut (markedLineGroundBond (corner := c i) (line i) (k i)) = true) :
    let core := V.retainedCore ω mark corners hcell
    ∀ (O : V.Orientation ω core) (u : V.Interior ω core → ℝ),
      (∑ i, (u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i) (k i) (marked i))) ^ 2)
        ≤ 2 * (V.directed ω core O).energy u := by
  classical
  intro core O u
  let e (i : F) := V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i) (k i) true (marked i)
  have hi : Function.Injective e := by
    intro i j he
    by_contra! hn
    have he' := congrArg (fun e : V.Jump ω core => e.val.val) he
    change Sum.inl (V.lineDart (hcell _ (mem i)) (line i) (k i) true) =
      Sum.inl (V.lineDart (hcell _ (mem j)) (line j) (k j) true) at he'
    have hs := congrArg (fun a : V.PortAt => a.1.val) (Sum.inl.inj he')
    change (line i).site (c i) (k i) = (line j).site (c j) (k j) at hs
    exact Finset.disjoint_left.mp (disjoint i j hn) ((line i).site_mem_cell (c i) (k i))
      (by rw [hs]; exact (line j).site_mem_cell (c j) (k j))
  have he (i : F) : V.jumpDrop ω core u (e i) ^ 2 =
      (u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i) (k i) (marked i))) ^ 2 := by
    have ht : V.IsTerminated (V.lineDart (hcell _ (mem i)) (line i) (k i) true) := Or.inr (flag i)
    have hf := (V.lineMarkJump_to_ground ω mark corners hcell (mem i) (line i)
      (complete i) (k i) true (marked i) ht).2
    rw [jumpDrop, hf, V.activeTail_terminalJump, DirectedNetwork.zeroExtend_inr]
    change (0 - DirectedNetwork.zeroExtend u (V.activeTail ω core
      (V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i) (k i) true (marked i)))) ^ 2 = _
    rw [V.activeTail_lineMarkJump, DirectedNetwork.zeroExtend_inl, zero_sub, neg_sq]
  simpa only [he] using V.sum_distinct_jumpDrop_sq_le ω core O u e hi

end LorentzMirror.Moments.CutVolume
