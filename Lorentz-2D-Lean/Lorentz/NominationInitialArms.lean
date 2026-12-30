module

public import Lorentz.NominationTileCapture
public import Lorentz.NominationRouteWeight

@[expose] public section

namespace Lorentz.Exposure

open Lorentz.Geometry Lorentz.Surgery
open unitInterval
open scoped ENNReal

private noncomputable def tileQuadruple {inside : Finset Vertex} (a b : CutStub inside) (ω : Config) :
    RectSide → CutStub inside
  | .left => a
  | .right => LocalCounts.otherEnd a ω
  | .bottom => b
  | .top => LocalCounts.otherEnd b ω

private def oppositeWindow : RectSide → RectSide
  | .left => .right
  | .right => .left
  | .bottom => .top
  | .top => .bottom

private theorem tileQuadruple_otherEnd {inside : Finset Vertex} (a b : CutStub inside)
    (ω : Config) (s : RectSide) :
    LocalCounts.otherEnd (tileQuadruple a b ω s) ω = tileQuadruple a b ω (oppositeWindow s) := by
  cases s <;> simp [tileQuadruple,oppositeWindow,LocalCounts.otherEnd_otherEnd]

private theorem tileQuadruple_pairing (Q : NominationSquare) (a b : CutStub Q.rectangle.vertices)
    (ω : Config) (h : ∀ s, Q.inWindow s (tileQuadruple a b ω s)) :
    Q.windowPairing ω (tileQuadruple a b ω) oppositeWindow := by
  refine ⟨fun s t he ↦ Q.window_unique (h s) (he.symm ▸ h t),?_,?_,?_⟩
  · intro s
    cases s <;> rfl
  · intro s
    cases s <;> decide
  · intro s
    rw [← tileQuadruple_otherEnd]
    exact ⟨h s,lastOutward_eq (tileQuadruple a b ω s) ω⟩

private theorem traceSupport_nonempty {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (TraceSegment.support (a.trace ω)).Nonempty := by
  refine ⟨a.dart.bond, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.dart,?_,rfl⟩)⟩
  exact List.mem_of_head? (terminal_head?_eq a ω)

private theorem traceSupport_mono {l r : List Dart} (h : l.Sublist r) :
    TraceSegment.support l ⊆ TraceSegment.support r := by
  intro bond hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (h.subset hd))

private theorem otherEnd_support_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    TraceSegment.support ((LocalCounts.otherEnd a ω).trace ω) = TraceSegment.support (a.trace ω) := by
  rw [LocalCounts.trace_otherEnd]
  ext x
  simp [TraceSegment.support,Dart.bond_reverse,List.map_map,Function.comp_def]

private theorem outerQuadruple_injective {inside : Finset Vertex} (a b : CutStub inside) (ω : Config)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    Function.Injective (tileQuadruple a b ω) := by
  have hA := LocalCounts.otherEnd_ne a ω
  have hB := LocalCounts.otherEnd_ne b ω
  have different {p q : CutStub inside} (hp : TraceSegment.support (p.trace ω) =
      TraceSegment.support (a.trace ω)) (hq : TraceSegment.support (q.trace ω) =
      TraceSegment.support (b.trace ω)) : p ≠ q := by
    intro he
    obtain ⟨d,hd⟩ := traceSupport_nonempty p ω
    exact Finset.disjoint_left.mp hdis (hp ▸ hd) (hq ▸ (he ▸ hd))
  have hab := different (p := a) (q := b) rfl rfl
  have hab' := different (p := a) (q := LocalCounts.otherEnd b ω) rfl (otherEnd_support_eq b ω)
  have ha'b := different (q := b) (otherEnd_support_eq a ω) rfl
  have ha'b' := different (otherEnd_support_eq a ω) (otherEnd_support_eq b ω)
  intro s t he
  cases s <;> cases t <;> simp only [tileQuadruple] at he
  all_goals first
  | rfl
  | exact (hA he).elim
  | exact (hA he.symm).elim
  | exact (hB he).elim
  | exact (hB he.symm).elim
  | exact (hab he).elim
  | exact (hab he.symm).elim
  | exact (hab' he).elim
  | exact (hab' he.symm).elim
  | exact (ha'b he).elim
  | exact (ha'b he.symm).elim
  | exact (ha'b' he).elim
  | exact (ha'b' he.symm).elim

private theorem quadruple_trace_contains {inner outer : Finset Vertex}
    (a b : CutStub inner) (A B : CutStub outer) (ω : Config)
    (ha : (a.trace ω).Sublist (A.trace ω)) (hb : (b.trace ω).Sublist (B.trace ω)) (s : RectSide) :
    ((tileQuadruple a b ω s).trace ω).Sublist ((tileQuadruple A B ω s).trace ω) := by
  cases s
  · exact ha
  · simpa only [tileQuadruple,LocalCounts.trace_otherEnd] using ha.reverse.map Dart.reverse
  · exact hb
  · simpa only [tileQuadruple,LocalCounts.trace_otherEnd] using hb.reverse.map Dart.reverse

private theorem readSites_subset_of_trace_sublist {inner outer : Finset Vertex}
    (a : CutStub inner) (A : CutStub outer) (ω : Config) (hsub : (a.trace ω).Sublist (A.trace ω))
    {x : Vertex} (hx : x ∈ a.readSites ω) (ho : x ∈ outer) : x ∈ A.readSites ω := by
  obtain ⟨d,hd,he⟩ := readSites_exists_trace_head a ω hx
  rw [← terminalSites_eq_readSites]
  exact terminalSites_of_incident A ω ho ⟨d,hsub.subset hd,Or.inr he⟩

/-- The physical input for initial arms is a crossing of the central narrow
strip in a fixed larger cut. The stronger exterior endpoint information is
available directly from the two axial rectangle gates. -/
def NominationSquare.outerCentered (Q : NominationSquare) (axis : Axis)
    {outer : Finset Vertex} (src : CutStub outer) (ω : Config) : Prop :=
  ∃ last : Dart, (src.trace ω).getLast? = some last ∧
    axis.coord src.dart.tail.toPoint ≤ (Q.rectangle.sideLine (enteringSide axis)).level ∧
    (Q.rectangle.sideLine (exitingSide axis)).level ≤ axis.coord last.head.toPoint ∧
    ∀ d ∈ src.trace ω, ∀ t : I,
      |axis.other.coord (d.point t) - axis.other.coord Q.center| ≤ Q.size / 80

/-- From two bond-disjoint families of long centered crossings, every pair
produces its own legal nominee with all four blank arms reaching the
larger cut. -/
theorem NominationSquare.initialArm_choices_card_le (Q : NominationSquare) (ω : Config)
    (cap : ℕ) (hcap : Q.longCount ω ≤ 2 * cap) (hWidth : 1 < Q.size)
    {outer : Finset Vertex} (hOut : Q.rectangle.vertices ⊆ outer)
    (H V : Finset (CutStub outer))
    (hH : ∀ a ∈ H, Q.outerCentered .horizontal a ω)
    (hV : ∀ b ∈ V, Q.outerCentered .vertical b ω)
    (hHH : ∀ a ∈ H, ∀ b ∈ H, a ≠ b →
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hVV : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hHV : ∀ a ∈ H, ∀ b ∈ V,
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    ∃ choices : Finset Vertex, choices ⊆ Q.choices cap ω ∧ H.card * V.card ≤ choices.card ∧
      ∀ x ∈ choices, ∃ hx : x ∈ outer, FourBlankArms outer ω x hx := by
  classical
  have capture (axis : Axis) (a : CutStub outer) (ha : Q.outerCentered axis a ω) :
      ∃ c : CutStub Q.rectangle.vertices, (c.trace ω).Sublist (a.trace ω) ∧
        Q.inWindow (enteringSide axis) c ∧
        Q.inWindow (exitingSide axis) (LocalCounts.otherEnd c ω) ∧
        ∀ d ∈ c.trace ω, ∀ t : I,
          |axis.other.coord (d.point t) - axis.other.coord Q.center| ≤ Q.size / 80 := by
    obtain ⟨last,hl,hs,he,hn⟩ := ha
    exact Q.capture_centered_terminal axis ω a last hl hWidth hs he hn
  choose left hLeft using fun a : H ↦ capture .horizontal a (hH a a.property)
  choose bottom hBottom using fun b : V ↦ capture .vertical b (hV b b.property)
  let pairs := H.attach ×ˢ V.attach
  have witness (p : pairs) : ∃ x ∈ Q.choices cap ω,
      (∀ s, x ∈ (tileQuadruple (left p.val.1) (bottom p.val.2) ω s).readSites ω) ∧
      ∃ hx : x ∈ outer, FourBlankArms outer ω x hx := by
    let A := p.val.1
    let B := p.val.2
    let stub := tileQuadruple (left A) (bottom B) ω
    have hw (s : RectSide) : Q.inWindow s (stub s) := by
      cases s
      · exact (hLeft A).2.1
      · exact (hLeft A).2.2.1
      · exact (hBottom B).2.1
      · exact (hBottom B).2.2.1
    have hC : Q.centeredCrossings ω stub :=
      ⟨tileQuadruple_pairing Q _ _ ω hw,(hLeft A).2.2.2,(hBottom B).2.2.2⟩
    obtain ⟨x,hx,hReads⟩ := Q.centeredCrossings_choice ω cap hcap stub hC
    have hInside := hOut ((Q.mem_choices cap ω x).mp hx).1
    let outStub := tileQuadruple A.val B.val ω
    have hInj := outerQuadruple_injective A.val B.val ω (hHV A A.property B B.property)
    have hOutReads (s : RectSide) : x ∈ (outStub s).readSites ω :=
      readSites_subset_of_trace_sublist (stub s) (outStub s) ω
        (quadruple_trace_contains _ _ _ _ ω (hLeft A).1 (hBottom B).1 s) (hReads s) hInside
    exact ⟨x,hx,hReads,hInside,fourBlankArms_of_four_terminal_starts ω x hInside outStub hInj hOutReads⟩
  choose hit hh using witness
  have hInj : Function.Injective hit := by
    intro p q he
    have windows (p : pairs) (s : RectSide) :
        Q.inWindow s (tileQuadruple (left p.val.1) (bottom p.val.2) ω s) := by
      cases s
      · exact (hLeft p.val.1).2.1
      · exact (hLeft p.val.1).2.2.1
      · exact (hBottom p.val.2).2.1
      · exact (hBottom p.val.2).2.2.1
    have hQuad := Q.windowQuadruple_eq_of_common_site ω (hit p)
      (tileQuadruple_pairing Q _ _ ω (windows q)).1 (windows p) (windows q)
      (hh p).2.1 (he.symm ▸ (hh q).2.1)
    have hEq {a b : CutStub outer} {c d : CutStub Q.rectangle.vertices}
        (hc : (c.trace ω).Sublist (a.trace ω)) (hd : (d.trace ω).Sublist (b.trace ω))
        (h : c = d) : ¬ Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)) := by
      intro hDis
      obtain ⟨k,hk⟩ := traceSupport_nonempty c ω
      exact Finset.disjoint_left.mp hDis (traceSupport_mono hc hk) (traceSupport_mono hd (h ▸ hk))
    have hLeftEq : p.val.1.val = q.val.1.val := by
      by_contra! h
      exact hEq (hLeft p.val.1).1 (hLeft q.val.1).1 (congrFun hQuad .left)
        (hHH _ p.val.1.property _ q.val.1.property h)
    have hBottomEq : p.val.2.val = q.val.2.val := by
      by_contra! h
      exact hEq (hBottom p.val.2).1 (hBottom q.val.2).1 (congrFun hQuad .bottom)
        (hVV _ p.val.2.property _ q.val.2.property h)
    exact Subtype.ext (Prod.ext (Subtype.ext hLeftEq) (Subtype.ext hBottomEq))
  refine ⟨pairs.attach.image hit,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hh p).1
  · rw [Finset.card_image_of_injective _ hInj,Finset.card_attach,Finset.card_product]
    simp
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hh p).2.2

/-- Each of the initial-arm choices individually contributes at least
the common nomination constant to the physical conditional kernel. -/
theorem NominationSquare.initialArm_mass_ge (Q : NominationSquare) (ω : Config)
    (cap : ℕ) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (choices : Finset Vertex) (hchoices : choices ⊆ Q.choices cap ω) :
    (choices.card : ℝ≥0∞) * c ≤
      ∑ x ∈ choices, (Q.nominationTile cap).siteMass q c ω x := by
  calc
    _ = ∑ _ ∈ choices, c := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun x hx ↦ by
      have hw := pairingWeight_le_one q hq (ω x)
      have hc : x ∈ (Q.nominationTile cap).choices ω := hchoices hx
      rw [NominationTile.siteMass,ite_eq_left hc]
      simpa only [div_one] using ENNReal.div_le_div le_rfl hw

/-- Crossings sampled in separate thin strips can be clipped to the same
outer square before constructing four blank arms. The transverse
confinement relative to the nomination tile survives both cut operations. -/
theorem NominationSquare.initialArm_choices_of_strip_crossings (Q O : NominationSquare) (ω : Config)
    (cap : ℕ) (hcap : Q.longCount ω ≤ 2 * cap) (hWidth : 1 < Q.size) (hOuter : 1 < O.size)
    (hOut : Q.rectangle.vertices ⊆ O.rectangle.vertices)
    (hLeft : O.rectangle.left.level ≤ Q.rectangle.left.level)
    (hRight : Q.rectangle.right.level ≤ O.rectangle.right.level)
    (hBottom : O.rectangle.bottom.level ≤ Q.rectangle.bottom.level)
    (hTop : Q.rectangle.top.level ≤ O.rectangle.top.level)
    {horizontal vertical : Finset Vertex}
    (H : Finset (CutStub horizontal)) (V : Finset (CutStub vertical))
    (hH : ∀ a ∈ H, O.outerCentered .horizontal a ω)
    (hV : ∀ b ∈ V, O.outerCentered .vertical b ω)
    (hHQ : ∀ a ∈ H, ∀ d ∈ a.trace ω, ∀ t : I, |(d.point t).2 - Q.center.2| ≤ Q.size / 80)
    (hVQ : ∀ b ∈ V, ∀ d ∈ b.trace ω, ∀ t : I, |(d.point t).1 - Q.center.1| ≤ Q.size / 80)
    (hHH : ∀ a ∈ H, ∀ b ∈ H, a ≠ b →
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hVV : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    ∃ choices : Finset Vertex, choices ⊆ Q.choices cap ω ∧ H.card * V.card ≤ choices.card ∧
      ∀ x ∈ choices, ∃ hx : x ∈ O.rectangle.vertices, FourBlankArms O.rectangle.vertices ω x hx := by
  classical
  have capture (axis : Axis) {inside : Finset Vertex} (a : CutStub inside)
      (ha : O.outerCentered axis a ω) :
      ∃ c : CutStub O.rectangle.vertices, (c.trace ω).Sublist (a.trace ω) ∧
        O.inWindow (enteringSide axis) c ∧ O.inWindow (exitingSide axis) (LocalCounts.otherEnd c ω) := by
    obtain ⟨last, hlast, hl, hr, hstrip⟩ := ha
    obtain ⟨c, hc, hi, ho, _⟩ := O.capture_centered_terminal axis ω a last hlast hOuter hl hr hstrip
    exact ⟨c, hc, hi, ho⟩
  choose h hspec using fun a : H ↦ capture .horizontal a.val (hH a a.property)
  choose v vspec using fun b : V ↦ capture .vertical b.val (hV b b.property)
  have injective_capture {inside : Finset Vertex} (S : Finset (CutStub inside))
      (f : S → CutStub O.rectangle.vertices)
      (hsub : ∀ a : S, ((f a).trace ω).Sublist (a.val.trace ω))
      (hdis : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
      Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hab
    obtain ⟨bond, hb⟩ := traceSupport_nonempty (f a) ω
    exact Finset.disjoint_left.mp (hdis a a.property b b.property hab)
      (traceSupport_mono (hsub a) hb) (traceSupport_mono (hsub b) (he ▸ hb))
  let H' := H.attach.image h
  let V' := V.attach.image v
  have hH' (a : CutStub O.rectangle.vertices) (ha : a ∈ H') : Q.outerCentered .horizontal a ω := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have hs := O.window_tail_exterior .left (h b) (hspec b).2.1
    have hf := O.window_tail_exterior .right
      (LocalCounts.otherEnd (h b) ω) (hspec b).2.2
    have head := lastOutward_eq (h b) ω
    exact ⟨(LocalCounts.otherEnd (h b) ω).dart.reverse, head,
      hs.trans hLeft, hRight.trans (by simpa [Dart.head_reverse, Axis.coord] using hf),
      fun d hd t ↦ hHQ b b.property d ((hspec b).1.subset hd) t⟩
  have hV' (a : CutStub O.rectangle.vertices) (ha : a ∈ V') : Q.outerCentered .vertical a ω := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have hs := O.window_tail_exterior .bottom (v b) (vspec b).2.1
    have hf := O.window_tail_exterior .top
      (LocalCounts.otherEnd (v b) ω) (vspec b).2.2
    have head := lastOutward_eq (v b) ω
    exact ⟨(LocalCounts.otherEnd (v b) ω).dart.reverse, head,
      hs.trans hBottom, hTop.trans (by simpa [Dart.head_reverse, Axis.coord] using hf),
      fun d hd t ↦ hVQ b b.property d ((vspec b).1.subset hd) t⟩
  have hSH (a : CutStub O.rectangle.vertices) (ha : a ∈ H') :
      O.inWindow .left a ∧ O.inWindow .right (LocalCounts.otherEnd a ω) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hspec i).2
  have hSV (a : CutStub O.rectangle.vertices) (ha : a ∈ V') :
      O.inWindow .bottom a ∧ O.inWindow .top (LocalCounts.otherEnd a ω) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (vspec i).2
  obtain ⟨choices, hc, hcv, hh⟩ := Q.initialArm_choices_card_le ω cap hcap hWidth hOut H' V' hH' hV'
    (fun a ha b hb hab ↦ terminalSupports_disjoint ω a b hab
      (fun he ↦ by cases he; exact (by decide : RectSide.left ≠ .right) (O.window_unique (hSH _ ha).1 (hSH _ hb).2)))
    (fun a ha b hb hab ↦ terminalSupports_disjoint ω a b hab
      (fun he ↦ by cases he; exact (by decide : RectSide.bottom ≠ .top) (O.window_unique (hSV _ ha).1 (hSV _ hb).2)))
    (fun a ha b hb ↦ terminalSupports_disjoint ω a b
      (fun he ↦ by cases he; exact (by decide : RectSide.left ≠ .bottom) (O.window_unique (hSH _ ha).1 (hSV _ hb).1))
      (fun he ↦ by cases he; exact (by decide : RectSide.left ≠ .top) (O.window_unique (hSH _ ha).1 (hSV _ hb).2)))
  have hCard : H'.card = H.card := by
    rw [Finset.card_image_of_injective _ (injective_capture H h (fun i ↦ (hspec i).1) hHH), Finset.card_attach]
  have vCard : V'.card = V.card := by
    rw [Finset.card_image_of_injective _ (injective_capture V v (fun i ↦ (vspec i).1) hVV), Finset.card_attach]
  exact ⟨choices, hc, by simpa only [hCard, vCard] using hcv, hh⟩

end Lorentz.Exposure
