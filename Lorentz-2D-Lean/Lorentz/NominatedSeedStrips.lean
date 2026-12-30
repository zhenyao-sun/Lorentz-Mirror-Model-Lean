module

public import Lorentz.NominatedSeedInstantiation
public import Lorentz.LowerUAxialTemplates

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery unitInterval Function
open scoped Classical

/-- The centered axial strip across the exact enclosing seed square.
Its transverse half-width is a fixed dyadic fraction of the tile size. -/
def nominatedSeedStrip (axis : Axis) (a : Vertex) (b : ℕ) : Finset Vertex :=
  let L : ℤ := ((2 ^ (b + 12) : ℕ) : ℤ)
  let W : ℤ := ((2 ^ (b - 8) : ℕ) : ℤ)
  match axis with
  | .horizontal => latticeBox (a.1 - L) (a.1 + L) (a.2 - W) (a.2 + W)
  | .vertical => latticeBox (a.1 - W) (a.1 + W) (a.2 - L) (a.2 + L)

def nominatedSeedStripGate (axis : Axis) (a : Vertex) (b : ℕ) : List Dart → Prop :=
  let L : ℤ := ((2 ^ (b + 12) : ℕ) : ℤ)
  let W : ℤ := ((2 ^ (b - 8) : ℕ) : ℤ)
  match axis with
  | .horizontal => axialBoxGateTest .east (a.1 - L) (a.1 + L) (a.2 - W) (a.2 + W)
  | .vertical => axialBoxGateTest .north (a.1 - W) (a.1 + W) (a.2 - L) (a.2 + L)

theorem nominatedSeedStrip_subset (axis : Axis) (a : Vertex) (b : ℕ) :
    nominatedSeedStrip axis a b ⊆ square a (2 ^ (b + 12)) := by
  have h : (2 : ℤ) ^ (b - 8) ≤ 2 ^ (b + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
  intro z hz
  rw [mem_square]
  push_cast
  cases axis <;> simp [nominatedSeedStrip] at hz <;> omega

private theorem nominatedStrip_outer_ends (axis : Axis) (a : Vertex) (b : ℕ)
    (ω : Config) (stub : CutStub (nominatedSeedStrip axis a b))
    (h : nominatedSeedStripGate axis a b (stub.trace ω)) :
    ∃ last, (stub.trace ω).getLast? = some last ∧
      stub.dart.tail ∉ square a (2 ^ (b + 12)) ∧ last.head ∉ square a (2 ^ (b + 12)) ∧
      axis.coord stub.dart.tail.toPoint < axis.coord a.toPoint - (2 : ℝ) ^ (b + 12) ∧
      axis.coord a.toPoint + (2 : ℝ) ^ (b + 12) < axis.coord last.head.toPoint := by
  cases axis <;> simp only [nominatedSeedStripGate, axialBoxGateTest, axialBoxLimits,
    axialCoordinates] at h
  all_goals
    obtain ⟨first,last,hfirst,hlast,ha,hb⟩ := h
    have hIntro := terminal_head?_eq stub ω
    have hf : first = stub.dart := Option.some.inj (hfirst.symm.trans hIntro)
    subst first
    have hL : ((2 ^ (b + 12) : ℕ) : ℤ) = (2 : ℤ) ^ (b + 12) := by push_cast; rfl
    refine ⟨last,hlast,?_,?_,?_,?_⟩
    · intro hn; rw [mem_square] at hn; omega
    · intro hn; rw [mem_square] at hn; omega
    · simp only [Axis.coord, Vertex.toPoint]
      exact_mod_cast (by omega : _)
    · simp only [Axis.coord, Vertex.toPoint]
      exact_mod_cast (by omega : _)

/-- A physical terminal crossing of the exact strip lifts unchanged to
the enclosing square and is centered on the actual tile windows. -/
theorem nominatedSeedStrip_lift (axis : Axis) (a : Vertex) (b : ℕ) (hb : 10 ≤ b)
    (ω : Config) (stub : CutStub (nominatedSeedStrip axis a b))
    (h : nominatedSeedStripGate axis a b (stub.trace ω)) :
    ∃ outer : CutStub (square a (2 ^ (b + 12))),
      outer.dart = stub.dart ∧ outer.trace ω = stub.trace ω ∧
      (centredNominationSquare a (2 ^ (b - 1)) (by positivity)).outerCentered axis outer ω := by
  obtain ⟨last,hlast,hin,hout,hlo,hhi⟩ := nominatedStrip_outer_ends axis a b ω stub h
  let outer := liftCutStub (nominatedSeedStrip_subset axis a b) stub hin
  have ht : outer.trace ω = stub.trace ω :=
    liftCutStub_trace_eq (nominatedSeedStrip_subset axis a b) stub hin ω last hlast hout
  have hR : (2 : ℝ) ^ (b - 1) + 1 ≤ 2 ^ (b + 12) := by
    have hp : (1 : ℝ) ≤ 2 ^ (b - 1) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2 : ℝ) ^ b := by
        conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_add]
        linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨outer,rfl,ht,last,ht.symm ▸ hlast,?_,?_,?_⟩
  · cases axis <;>
      simp [enteringSide, ShiftedRectangle.sideLine, centredNominationSquare, halfIntegerCut,
        outer, liftCutStub, Axis.coord, Vertex.toPoint] at hlo ⊢ <;> linarith
  · cases axis <;>
      simp [exitingSide, ShiftedRectangle.sideLine, centredNominationSquare, halfIntegerCut,
        Axis.coord, Vertex.toPoint] at hhi ⊢ <;> norm_num at * <;> linarith
  · intro d hd t
    rw [ht] at hd
    let W : ℤ := ((2 ^ (b - 8) : ℕ) : ℤ)
    have hSmall : (W : ℝ) + 1/2 ≤ ((2 : ℝ) * (2 : ℝ) ^ (b - 1)) / 80 := by
      have hP : (1 : ℝ) ≤ 2 ^ (b - 8) := one_le_pow₀ (by norm_num)
      have hEq : (2 : ℝ) ^ (b - 1) = 128 * (2 : ℝ) ^ (b - 8) := by
        rw [show b - 1 = (b - 8) + 7 by omega, pow_add]
        ring
      dsimp [W]
      push_cast
      rw [hEq]
      linarith
    have hcross : ∀ z ∈ nominatedSeedStrip axis a b,
        |axis.other.coord z.toPoint - axis.other.coord a.toPoint| ≤ W := by
      intro z hz
      cases axis <;> simp [nominatedSeedStrip] at hz <;>
        simp only [Axis.other, Axis.coord, Vertex.toPoint] <;>
        apply abs_le.mpr <;> constructor <;> exact_mod_cast (by dsimp [W]; omega : _)
    have hL : ((2 ^ (b + 12) : ℕ) : ℤ) = (2 : ℤ) ^ (b + 12) := by push_cast; rfl
    have hCrossEnds : |axis.other.coord stub.dart.tail.toPoint - axis.other.coord a.toPoint| ≤ W ∧
        |axis.other.coord last.head.toPoint - axis.other.coord a.toPoint| ≤ W := by
      have hhead := stub.head_inside
      have hlastTail : last.tail ∈ nominatedSeedStrip axis a b := by
        have he := hlast
        rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by simp), stub.trace_getElem, Option.some.injEq] at he
        have hzero : stub.exitIndex ω ≠ 0 := fun h ↦ stub.head_exitIndex ω
          (by simpa only [h, iterate_zero_apply] using stub.head_inside)
        exact he ▸ CutStub.iterate_tail_inside stub ω _ (Nat.pos_of_ne_zero hzero) le_rfl
      have hEntry : axis.other.coord stub.dart.tail.toPoint =
          axis.other.coord stub.dart.head.toPoint := by
        cases axis with
        | horizontal =>
          have hLow : stub.dart.tail.1 < a.1 - ((2 ^ (b + 12) : ℕ) : ℤ) := by
            have h := hlo
            simp only [Axis.coord, Vertex.toPoint] at h
            exact_mod_cast h
          have hIn := (mem_latticeBox _ _ _ _ _).mp hhead
          cases ds : stub.dart.direction <;>
            simp [Axis.other, Axis.coord, Vertex.toPoint, Dart.head, Direction.step, ds] at hIn ⊢ <;> omega
        | vertical =>
          have hLow : stub.dart.tail.2 < a.2 - ((2 ^ (b + 12) : ℕ) : ℤ) := by
            have h := hlo
            simp only [Axis.coord, Vertex.toPoint] at h
            exact_mod_cast h
          have hIn := (mem_latticeBox _ _ _ _ _).mp hhead
          cases ds : stub.dart.direction <;>
            simp [Axis.other, Axis.coord, Vertex.toPoint, Dart.head, Direction.step, ds] at hIn ⊢ <;> omega
      have hExit : axis.other.coord last.head.toPoint = axis.other.coord last.tail.toPoint := by
        cases axis with
        | horizontal =>
          have hHigh : a.1 + ((2 ^ (b + 12) : ℕ) : ℤ) < last.head.1 := by
            have h := hhi
            simp only [Axis.coord, Vertex.toPoint] at h
            exact_mod_cast h
          have hIn := (mem_latticeBox _ _ _ _ _).mp hlastTail
          cases dl : last.direction <;>
            simp [Axis.other, Axis.coord, Vertex.toPoint, Dart.head, Direction.step, dl] at hHigh ⊢ <;> omega
        | vertical =>
          have hHigh : a.2 + ((2 ^ (b + 12) : ℕ) : ℤ) < last.head.2 := by
            have h := hhi
            simp only [Axis.coord, Vertex.toPoint] at h
            exact_mod_cast h
          have hIn := (mem_latticeBox _ _ _ _ _).mp hlastTail
          cases dl : last.direction <;>
            simp [Axis.other, Axis.coord, Vertex.toPoint, Dart.head, Direction.step, dl] at hHigh ⊢ <;> omega
      exact ⟨by rw [hEntry]; exact hcross _ hhead, by rw [hExit]; exact hcross _ hlastTail⟩
    have hAll := terminal_vertices_of_endpoints stub ω last hlast
      (fun z ↦ |axis.other.coord z.toPoint - axis.other.coord a.toPoint| ≤ W)
      hcross hCrossEnds.1 hCrossEnds.2 d hd
    have hAbs : |axis.other.coord (d.point t) - axis.other.coord a.toPoint| ≤ W := by
      have htl := t.property.1
      have htu := t.property.2
      obtain ⟨ha,hb⟩ := abs_le.mp hAll.1
      obtain ⟨hc,he⟩ := abs_le.mp hAll.2
      rw [Axis.coord_dart_point]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg htl (sub_nonneg.mpr he),
        mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hb),
        mul_nonneg htl (show 0 ≤ axis.other.coord d.head.toPoint - axis.other.coord a.toPoint + W by linarith),
        mul_nonneg (sub_nonneg.mpr htu)
          (show 0 ≤ axis.other.coord d.tail.toPoint - axis.other.coord a.toPoint + W by linarith)]
    have hc : axis.other.coord (centredNominationSquare a (2 ^ (b - 1)) (by positivity)).center =
        axis.other.coord a.toPoint + 1/2 := by
      cases axis <;> simp [NominationSquare.center, centredNominationSquare, halfIntegerCut,
        Axis.other, Axis.coord, Vertex.toPoint] <;> ring
    rw [hc]
    calc
      _ ≤ |axis.other.coord (d.point t) - axis.other.coord a.toPoint| + 1/2 := by
        rw [show axis.other.coord (d.point t) - (axis.other.coord a.toPoint + 1/2) =
          (axis.other.coord (d.point t) - axis.other.coord a.toPoint) + -(1/2) by ring]
        exact (abs_add_le _ _).trans_eq (by norm_num)
      _ ≤ (W : ℝ) + 1/2 := add_le_add_left hAbs _
      _ ≤ _ := by simpa [centredNominationSquare] using hSmall

noncomputable def nominatedSeedCrossings (axis : Axis) (a : Vertex) (b : ℕ) (ω : Config) :
    Finset (CutStub (nominatedSeedStrip axis a b)) := by
  classical
  exact Finset.univ.filter fun s ↦ nominatedSeedStripGate axis a b (s.trace ω)

theorem nominatedSeedCrossings_card_eq (axis : Axis) (a : Vertex) (b : ℕ) (ω : Config) :
    (nominatedSeedCrossings axis a b ω).card =
      LocalCounts.orientedWindowCount (nominatedSeedStrip axis a b) (nominatedSeedStripGate axis a b) ω := by
  classical
  unfold nominatedSeedCrossings LocalCounts.orientedWindowCount LocalCounts.windowCount Adaptive.terminalCount
  rfl

/-- Every pair of the two exact axial strip crossings contributes
a distinct nominee at the required initial arm radius. -/
theorem nominated_seed_choices_of_strip_counts (a : Vertex) (b cap : ℕ) (hb : 10 ≤ b)
    (ω : Config)
    (hcap : (centredNominationSquare a (2 ^ (b - 1)) (by positivity)).longCount ω ≤ 2 * cap) :
    let Q := centredNominationSquare a (2 ^ (b - 1)) (by positivity)
    (nominatedSeedCrossings .horizontal a b ω).card * (nominatedSeedCrossings .vertical a b ω).card ≤
      ((Q.choices cap ω).filter fun x ↦ ¬ blankReturn ω x (b + 10)).card := by
  classical
  intro Q
  let F (axis : Axis) := nominatedSeedCrossings axis a b ω
  have hGate (axis : Axis) (s : F axis) : nominatedSeedStripGate axis a b (s.val.trace ω) :=
    (Finset.mem_filter.mp s.property).2
  choose lift hD hT hC using fun (axis : Axis) (s : F axis) ↦
    nominatedSeedStrip_lift axis a b hb ω s.val (hGate axis s)
  have hinj (axis : Axis) : Injective (lift axis) := by
    intro s t h
    apply Subtype.ext
    have he : s.val.dart = t.val.dart := by rw [← hD axis s, ← hD axis t, h]
    have hExt {inside : Finset Vertex} (u v : CutStub inside) (hd : u.dart = v.dart) : u = v := by
      cases u
      cases v
      cases hd
      rfl
    exact hExt _ _ he
  let L (axis : Axis) := (F axis).attach.map ⟨lift axis, hinj axis⟩
  have hCentre (axis : Axis) (s : CutStub (square a (2 ^ (b + 12)))) (hs : s ∈ L axis) :
      Q.outerCentered axis s ω := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hs
    exact hC axis z
  have hEnd (axis : Axis) (s : CutStub (square a (2 ^ (b + 12)))) (hs : s ∈ L axis) :
      ∃ last, (s.trace ω).getLast? = some last ∧
        axis.coord s.dart.tail.toPoint < axis.coord a.toPoint - (2 : ℝ)^(b + 12) ∧
        axis.coord a.toPoint + (2 : ℝ)^(b + 12) < axis.coord last.head.toPoint := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨last,hLast,_,_,hLo,hHi⟩ := nominatedStrip_outer_ends axis a b ω z.val (hGate axis z)
    exact ⟨last, (hT axis z).symm ▸ hLast, (hD axis z).symm ▸ hLo, hHi⟩
  have hSame (axis : Axis) (s : CutStub (square a (2 ^ (b + 12)))) (hs : s ∈ L axis)
      (t : CutStub (square a (2 ^ (b + 12)))) (ht : t ∈ L axis) (hne : s ≠ t) :
      Disjoint (TraceSegment.support (s.trace ω)) (TraceSegment.support (t.trace ω)) := by
    obtain ⟨_,_,hlo,_⟩ := hEnd axis s hs
    obtain ⟨e,he,_,hhi⟩ := hEnd axis t ht
    apply terminalSupports_disjoint _ _ _ hne
    intro h
    rw [h, reverseStub_dart_of_last t ω e he, show e.reverse.tail = e.head from rfl] at hlo
    linarith [show (0 : ℝ) < 2 ^ (b + 12) by positivity]
  have hOpp (s : CutStub (square a (2 ^ (b + 12)))) (hs : s ∈ L .horizontal)
      (t : CutStub (square a (2 ^ (b + 12)))) (ht : t ∈ L .vertical) :
      Disjoint (TraceSegment.support (s.trace ω)) (TraceSegment.support (t.trace ω)) := by
    obtain ⟨_,_,hlo,_⟩ := hEnd .horizontal s hs
    obtain ⟨e,he,_,_,hc⟩ := hCentre .vertical t ht
    have ht₀ := hc t.dart (List.mem_of_head? (terminal_head?_eq t ω)) 0
    have ht₁ : e ∈ t.trace ω := by
      have hw := List.mem_of_getLast? he
      exact hw
    have hEnd₁ := hc e ht₁ 1
    have hSmall : Q.size / 80 + 1/2 ≤ (2 : ℝ) ^ (b + 12) := by
      have hp : (1 : ℝ) ≤ 2 ^ (b - 1) := one_le_pow₀ (by norm_num)
      have hm : (2 : ℝ) ^ (b - 1) ≤ 2 ^ (b + 12) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      change (2 * ((2 ^ (b - 1) : ℕ) : ℝ)) / 80 + 1/2 ≤ _
      push_cast
      linarith
    have hC : Q.center.1 = (a.1 : ℝ) + 1/2 := by
      simp only [Q, NominationSquare.center, centredNominationSquare, halfIntegerCut]
      push_cast
      ring
    have hAtStart : (a.1 : ℝ) - (2 : ℝ) ^ (b + 12) ≤ t.dart.tail.1 := by
      simp [Axis.other, Axis.coord, Dart.point, Vertex.toPoint, hC] at ht₀
      linarith [(abs_le.mp ht₀).1]
    have hAtEnd : (a.1 : ℝ) - (2 : ℝ) ^ (b + 12) ≤ e.head.1 := by
      simp [Axis.other, Axis.coord, Dart.point, Vertex.toPoint, hC] at hEnd₁
      linarith [(abs_le.mp hEnd₁).1]
    apply terminalSupports_disjoint
    · intro h
      rw [h] at hlo
      exact (not_lt_of_ge hAtStart) hlo
    · intro h
      rw [h, reverseStub_dart_of_last t ω e he, show e.reverse.tail = e.head from rfl] at hlo
      exact (not_lt_of_ge hAtEnd) hlo
  have hsize : 1 < Q.size := by
    have hp : (1 : ℝ) ≤ 2 ^ (b - 1) := one_le_pow₀ (by norm_num)
    change 1 < 2 * ((2 ^ (b - 1) : ℕ) : ℝ)
    push_cast
    linarith
  have hTile : Q.rectangle.vertices ⊆ square a (2 ^ b) :=
    (centredNominationSquare_vertices_subset a _ _).trans
      (square_mono _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have h := nominated_seed_choices_of_axial_crossings Q a b cap ω hsize hcap hTile
    (L .horizontal) (L .vertical) (hCentre _) (hCentre _) (hSame _) (hSame _) hOpp
  simpa [L,F] using h

/-- Exact half-edge gate data for the horizontal and vertical seed
rectangles used by the axial crossing mean. -/
noncomputable def nominatedSeedStripTemplate (axis : Axis) (a : Vertex) (b : ℕ)
    (mesh ε : ℝ) : SeedData :=
  let L : ℤ := ((2 ^ (b + 12) : ℕ) : ℤ)
  let W : ℤ := ((2 ^ (b - 8) : ℕ) : ℤ)
  match axis with
  | .horizontal => axialBoxTemplate .east (a.1 - L) (a.1 + L) (a.2 - W) (a.2 + W) mesh ε
  | .vertical => axialBoxTemplate .north (a.1 - W) (a.1 + W) (a.2 - L) (a.2 + L) mesh ε

theorem nominatedSeedStripTemplate_card (axis : Axis) (a : Vertex) (b : ℕ)
    {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (nominatedSeedStrip axis a b) 0 mesh ε
      (nominatedSeedStripTemplate axis a b mesh ε) ω).card =
      (nominatedSeedCrossings axis a b ω).card := by
  rw [nominatedSeedCrossings_card_eq]
  cases axis
  · exact axialBoxTemplate_card .east _ _ _ _ hm ω
  · exact axialBoxTemplate_card .north _ _ _ _ hm ω

/-- The actual half-edge strip width is within the frozen central
strip of width one hundredth of the tile side. -/
theorem nominatedSeedStrip_width_le (b : ℕ) (hb : 10 ≤ b) :
    2 * (2 : ℝ) ^ (b - 8) + 1 ≤ (2 : ℝ) ^ b / 100 := by
  have hp : (4 : ℝ) ≤ 2 ^ (b - 8) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ b - 8 by omega)
    norm_num at h
    exact h
  have he : (2 : ℝ) ^ b = 256 * (2 : ℝ) ^ (b - 8) := by
    conv_lhs => rw [show b = (b - 8) + 8 by omega, pow_add]
    ring
  rw [he]
  linarith

end Lorentz.ArmCollisionSums
