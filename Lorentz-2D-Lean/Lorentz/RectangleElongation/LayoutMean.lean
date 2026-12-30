module

public import Lorentz.RectangleElongation.Layout
public import Lorentz.RectangleElongation.Selection

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.LocalCounts

noncomputable def Layout.leftCrossings (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) : Finset (CutStub (boxCut W axis D.leftSeed)) :=
  crossingStarts _ (LeftGate axis D.leftSeed) (RightGate axis D.leftSeed) ω

noncomputable def Layout.rightCrossings (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) : Finset (CutStub (boxCut W axis D.rightSeed)) :=
  crossingStarts _ (RightGate axis D.rightSeed) (LeftGate axis D.rightSeed) ω

noncomputable def Layout.transverseCrossings (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) : Finset (CutStub (boxCut W axis D.transverse)) :=
  crossingStarts _ (BottomGate axis D.transverse) (TopGate axis D.transverse) ω

theorem Layout.left_outside (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) (a : CutStub (boxCut W axis D.leftSeed)) (ha : a ∈ D.leftCrossings W axis ω) :
    a.dart.tail ∉ boxCut W axis D.whole := by
  intro h
  exact (mem_boxCut.mp h).2.1.not_ge (Finset.mem_filter.mp ha).2.1

theorem Layout.right_outside (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) (a : CutStub (boxCut W axis D.rightSeed)) (ha : a ∈ D.rightCrossings W axis ω) :
    a.dart.tail ∉ boxCut W axis D.whole := by
  intro h
  exact (mem_boxCut.mp h).2.2.1.not_ge (Finset.mem_filter.mp ha).2.1

theorem Layout.transverse_outside (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) (a : CutStub (boxCut W axis D.transverse))
    (ha : a ∈ D.transverseCrossings W axis ω) : a.dart.tail ∉ boxCut W axis D.whole := by
  intro h
  exact (mem_boxCut.mp h).2.2.2.1.not_ge (Finset.mem_filter.mp ha).2.1

noncomputable def Layout.leftInlets (D : Layout) (W : Finset Vertex) (axis : SeedData) (ω : Config) :
    Finset (CutStub (boxCut W axis D.whole)) :=
  liftedStarts ((D.leftSeed_subset W axis).trans (D.leftStop_subset W axis))
    (D.leftCrossings W axis ω) (D.left_outside W axis ω)

noncomputable def Layout.rightInlets (D : Layout) (W : Finset Vertex) (axis : SeedData) (ω : Config) :
    Finset (CutStub (boxCut W axis D.whole)) :=
  liftedStarts ((D.rightSeed_subset W axis).trans (D.rightStop_subset W axis))
    (D.rightCrossings W axis ω) (D.right_outside W axis ω)

noncomputable def Layout.transverseInlets (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (ω : Config) : Finset (CutStub (boxCut W axis D.whole)) :=
  liftedStarts (D.transverse_subset W axis)
    (D.transverseCrossings W axis ω) (D.transverse_outside W axis ω)

private theorem gate_windowCount (inside : Finset Vertex) (start finish : Set Vertex) (ω : Config) :
    windowCount (fun _ : CutStub inside ↦ ()) (fun _ ↦ inside) id
      (fun _ l ↦ ∃ d e : Dart, l.head? = some d ∧ l.getLast? = some e ∧
        d.tail ∈ start ∧ e.head ∈ finish) ω = (crossingStarts inside start finish ω).card := by
  unfold windowCount Adaptive.terminalCount crossingStarts
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  simp [FullCrossing,Surgery.terminal_head?_eq,AxialSeed.terminal_last,AxialSeed.terminalExit]

theorem gate_count_lower_tail (inside : Finset Vertex) (start finish : Set Vertex)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ)
    (hK : K ≤ ∫ ω, ((crossingStarts inside start finish ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | ((crossingStarts inside start finish ω).card : ℝ) ≤ K/2} ≤
      Real.exp (-K/1536) := by
  have h := windowCount_lower_tail_half_scale (sites := inside)
    (fun _ : CutStub inside ↦ ()) (fun _ ↦ inside) id
    (fun _ l ↦ ∃ d e : Dart, l.head? = some d ∧ l.getLast? = some e ∧
      d.tail ∈ start ∧ e.head ∈ finish)
    (fun _ ↦ le_rfl) (fun a b hne ↦ (hne (Subsingleton.elim a b)).elim)
    (fun _ _ he ↦ stub_eq_of_dart_eq he) q hq K
    (by simpa only [gate_windowCount] using hK)
  simpa only [gate_windowCount] using h

/-- A full quantitative elongation step for actual rotated or axial
lattice rectangles, in terms of the three seed means and the full-cut
long-path mean. -/
theorem Layout.iid_mean_step (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (hUnit : axis.1.1^2+axis.1.2^2 = 1) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (kL kR kV U : ℕ) (M : ℝ) (hM : 0 ≤ M) (hU : 2*M ≤ U)
    (hLeft : 4*(kL : ℝ) ≤ ∫ ω, ((D.leftCrossings W axis ω).card : ℝ) ∂iidLaw q hq)
    (hRight : 2*(kR : ℝ) ≤ ∫ ω, ((D.rightCrossings W axis ω).card : ℝ) ∂iidLaw q hq)
    (hTransverse : 2*(kV : ℝ) ≤ ∫ ω, ((D.transverseCrossings W axis ω).card : ℝ) ∂iidLaw q hq)
    (hLong : (∫ ω, (longCount (boxCut W axis D.whole) Set.univ D.span ω : ℝ) ∂iidLaw q hq) ≤ M)
    (hBudget : Real.exp (-(4*(kL : ℝ))/1536) + Real.exp (-(2*(kR : ℝ))/1536) +
      Real.exp (-(2*(kV : ℝ))/1536) + Real.exp (-M/192) ≤ 1/4) :
    min ((kL : ℝ)/4)
      ((kL : ℝ)*kR*kV / (16*(finiteEnergy q).toReal^2*(2*((U : ℝ)+4))^2)) ≤
      ∫ ω, ((crossingStarts (boxCut W axis D.whole) (LeftGate axis D.whole)
        (RightGate axis D.whole) ω).card : ℝ) ∂iidLaw q hq := by
  let whole := boxCut W axis D.whole
  let fill := Adaptive.extendFilling whole
  let restriction (ω : Config) (v : whole) := ω v.val
  have hSame (ω : Config) (x : Vertex) (hx : x ∈ whole) : fill (restriction ω) x = ω x :=
    Adaptive.extendFilling_apply _ ⟨x,hx⟩
  let leftBad := Real.exp (-(4*(kL : ℝ))/1536)
  let rightBad := Real.exp (-(2*(kR : ℝ))/1536)
  let transverseBad := Real.exp (-(2*(kV : ℝ))/1536)
  let longBad := Real.exp (-M/192)
  apply rectangle_mean_with_shared_case whole _ _ (D.leftStop_subset W axis) (D.rightStop_subset W axis)
    (LeftGate axis D.whole) (RightGate axis D.whole) D.span q hq kL kR kV U
    (fun f ↦ D.leftInlets W axis (fill f)) (fun f ↦ D.rightInlets W axis (fill f))
    (fun f ↦ D.transverseInlets W axis (fill f)) leftBad rightBad transverseBad longBad hBudget
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (gate_count_lower_tail _ _ _ q hq (4*(kL : ℝ)) hLeft)
    intro ω h
    change (D.leftInlets W axis (fill (restriction ω))).card < 2*kL at h
    have hc := liftedStarts_card ((D.leftSeed_subset W axis).trans (D.leftStop_subset W axis))
      (D.leftCrossings W axis (fill (restriction ω))) (D.left_outside W axis (fill (restriction ω)))
    rw [show (D.leftInlets W axis (fill (restriction ω))).card = _ from hc] at h
    have hC := crossingStarts_congr (left := LeftGate axis D.leftSeed) (right := RightGate axis D.leftSeed)
      (fun x hx ↦ hSame ω x ((D.leftSeed_subset W axis).trans (D.leftStop_subset W axis) hx))
    change (crossingStarts _ _ _ (fill (restriction ω))).card < _ at h
    rw [hC] at h
    have hh : (((D.leftCrossings W axis ω).card : ℕ) : ℝ) < 2*(kL : ℝ) := by exact_mod_cast h
    exact hh.le.trans (by ring_nf; exact le_rfl)
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (gate_count_lower_tail _ _ _ q hq (2*(kR : ℝ)) hRight)
    intro ω h
    change (D.rightInlets W axis (fill (restriction ω))).card < kR at h
    have hc := liftedStarts_card ((D.rightSeed_subset W axis).trans (D.rightStop_subset W axis))
      (D.rightCrossings W axis (fill (restriction ω))) (D.right_outside W axis (fill (restriction ω)))
    rw [show (D.rightInlets W axis (fill (restriction ω))).card = _ from hc] at h
    have hC := crossingStarts_congr (left := RightGate axis D.rightSeed) (right := LeftGate axis D.rightSeed)
      (fun x hx ↦ hSame ω x ((D.rightSeed_subset W axis).trans (D.rightStop_subset W axis) hx))
    change (crossingStarts _ _ _ (fill (restriction ω))).card < _ at h
    rw [hC] at h
    have hh : (((D.rightCrossings W axis ω).card : ℕ) : ℝ) < kR := by exact_mod_cast h
    exact hh.le.trans (by ring_nf; exact le_rfl)
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (gate_count_lower_tail _ _ _ q hq (2*(kV : ℝ)) hTransverse)
    intro ω h
    change (D.transverseInlets W axis (fill (restriction ω))).card < kV at h
    have hc := liftedStarts_card (D.transverse_subset W axis)
      (D.transverseCrossings W axis (fill (restriction ω))) (D.transverse_outside W axis (fill (restriction ω)))
    rw [show (D.transverseInlets W axis (fill (restriction ω))).card = _ from hc] at h
    have hC := crossingStarts_congr (left := BottomGate axis D.transverse) (right := TopGate axis D.transverse)
      (fun x hx ↦ hSame ω x (D.transverse_subset W axis hx))
    change (crossingStarts _ _ _ (fill (restriction ω))).card < _ at h
    rw [hC] at h
    have hh : (((D.transverseCrossings W axis ω).card : ℕ) : ℝ) < kV := by exact_mod_cast h
    exact hh.le.trans (by ring_nf; exact le_rfl)
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (longCount_upper_tail_twice_scale _ _ _ q hq M hM hLong)
    intro ω h
    exact hU.trans (Nat.cast_le.mpr (Nat.le_of_lt h))
  · intro f a ha
    obtain ⟨b,hb,he,_⟩ := mem_liftedStarts _ _ _ ha (fill f)
    exact he ▸ (Finset.mem_filter.mp hb).2.1
  · intro f a ha
    obtain ⟨b,hb,he,_⟩ := mem_liftedStarts _ _ _ ha (fill f)
    exact he ▸ (Finset.mem_filter.mp hb).2.1
  · intro f a ha hNo b hb v hv
    obtain ⟨a',ha',hea,_⟩ := mem_liftedStarts _ _ _ ha (fill f)
    obtain ⟨b',hb',heb,_⟩ := mem_liftedStarts _ _ _ hb (fill f)
    obtain ⟨v',hv',hev,_⟩ := mem_liftedStarts _ _ _ hv (fill f)
    obtain ⟨a₀,b₀,v₀,heA,heB,heV,h⟩ := D.extend W axis hUnit (fill f) a' b' v'
      (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 (Finset.mem_filter.mp hv').2
    have ha₀ : a₀ = a := stub_eq_of_dart_eq (heA.trans hea)
    have hb₀ : b₀ = b := stub_eq_of_dart_eq (heB.trans heb)
    have hv₀ : v₀ = v := stub_eq_of_dart_eq (heV.trans hev)
    subst a₀ b₀ v₀
    exact h.resolve_left hNo

end Lorentz.RectangleElongation
