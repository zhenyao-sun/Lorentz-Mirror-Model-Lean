module

public import Lorentz.Exposure
public import Lorentz.Geometry
public import Lorentz.LocalCounts

@[expose] public section

namespace Lorentz.Exposure

open Geometry Function
open scoped ENNReal

/-- A deterministic tile cut between lattice rows and columns. -/
structure NominationSquare where
  rectangle : ShiftedRectangle
  size : ℝ
  size_pos : 0 < size
  width : rectangle.right.level - rectangle.left.level = size
  height : rectangle.top.level - rectangle.bottom.level = size

noncomputable def NominationSquare.center (Q : NominationSquare) : Point :=
  ((Q.rectangle.left.level + Q.rectangle.right.level) / 2,
    (Q.rectangle.bottom.level + Q.rectangle.top.level) / 2)

noncomputable def NominationSquare.parallelCoordinate (Q : NominationSquare) (side : RectSide) (p : Point) : ℝ :=
  match side with
  | .left | .right => p.2 - Q.center.2
  | .bottom | .top => p.1 - Q.center.1

/-- The middle window has total length d/40. -/
def NominationSquare.inWindow (Q : NominationSquare) (side : RectSide)
    (a : CutStub Q.rectangle.vertices) : Prop :=
  ∃ u ∈ Set.Ioo (0 : ℝ) 1, Q.rectangle.OnOpenSide side (a.dart.point u) ∧
    |Q.parallelCoordinate side (a.dart.point u)| ≤ Q.size / 80

/-- Use the same clipped geometric region as the physical terminal count. -/
def NominationSquare.closedRegion (Q : NominationSquare) : Set Point :=
  Set.Icc Q.rectangle.left.level Q.rectangle.right.level ×ˢ
    Set.Icc Q.rectangle.bottom.level Q.rectangle.top.level

theorem NominationSquare.onOpenSide_mem_closedRegion (Q : NominationSquare)
    {side : RectSide} {p : Point} (h : Q.rectangle.OnOpenSide side p) :
    p ∈ Q.closedRegion := by
  change (Q.rectangle.left.level ≤ p.1 ∧ p.1 ≤ Q.rectangle.right.level) ∧
    (Q.rectangle.bottom.level ≤ p.2 ∧ p.2 ≤ Q.rectangle.top.level)
  cases side <;>
    simp [ShiftedRectangle.OnOpenSide, ShiftedRectangle.sideLine,
      Q.rectangle.left_axis, Q.rectangle.right_axis, Q.rectangle.bottom_axis,
      Q.rectangle.top_axis, Axis.coord] at h <;>
    rw [h.1] <;> simp [Q.rectangle.horizontal_order.le, Q.rectangle.vertical_order.le,
      h.2.1.le, h.2.2.le]

/-- Long terminal passages with both orientations. -/
def NominationSquare.longInward (Q : NominationSquare) (a : CutStub Q.rectangle.vertices)
    (ω : Config) : Prop :=
  LocalCounts.spanTest Q.closedRegion (Q.size / 4) (a.trace ω)

noncomputable def NominationSquare.longCount (Q : NominationSquare) (ω : Config) : ℕ := by
  classical
  exact (Finset.univ.filter fun a ↦ Q.longInward a ω).card

def NominationSquare.windowPairing (Q : NominationSquare) (ω : Config)
    (stub : RectSide → CutStub Q.rectangle.vertices) (mate : RectSide → RectSide) : Prop :=
  Function.Injective stub ∧ Function.Involutive mate ∧
    (∀ side, mate side ≠ side) ∧
    ∀ side, Q.inWindow side (stub side) ∧
      ((stub side).trace ω).getLast? = some (stub (mate side)).dart.reverse

/-- The concrete four-window choice criterion. The other path is represented
by an oriented stub at a window outside the pair containing the left stub. -/
def NominationSquare.isChoice (Q : NominationSquare) (cap : ℕ) (ω : Config) (x : Vertex) : Prop :=
  x ∈ Q.rectangle.vertices ∧ dist Q.center x.toPoint ≤ Q.size / 20 ∧
    Q.longCount ω ≤ 2 * cap ∧
    ∃ (stub : RectSide → CutStub Q.rectangle.vertices) (mate : RectSide → RectSide),
      Q.windowPairing ω stub mate ∧
      ∃ side, side ≠ .left ∧ side ≠ mate .left ∧
        ∃ contact : Surgery.Arrival, contact.site = x ∧
          Surgery.firstContact (fun y ↦ decide (y ∈ (stub side).readSites ω))
            (Surgery.eraseCutTrace (stub .left) ω) = some contact

noncomputable def NominationSquare.choices (Q : NominationSquare) (cap : ℕ) (ω : Config) :
    Finset Vertex := by
  classical
  exact Q.rectangle.vertices.filter (Q.isChoice cap ω)

theorem NominationSquare.mem_choices (Q : NominationSquare) (cap : ℕ) (ω : Config)
    (x : Vertex) : x ∈ Q.choices cap ω ↔ Q.isChoice cap ω x := by
  classical
  unfold choices
  exact Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

theorem NominationSquare.choices_congr (Q : NominationSquare) (cap : ℕ) {ω ω' : Config}
    (h : ∀ x ∈ Q.rectangle.vertices, ω x = ω' x) : Q.choices cap ω = Q.choices cap ω' := by
  classical
  have ht (a : CutStub Q.rectangle.vertices) : a.trace ω = a.trace ω' :=
    a.trace_eq_of_agree h
  have hr (a : CutStub Q.rectangle.vertices) : a.readSites ω = a.readSites ω' :=
    a.readSites_eq_of_agree_on_reads (fun x hx ↦ h x (a.readSites_subset ω hx))
  have he (a : CutStub Q.rectangle.vertices) : Surgery.eraseCutTrace a ω = Surgery.eraseCutTrace a ω' :=
    Surgery.eraseCutTrace_eq_of_agree_on_reads a (fun x hx ↦ h x (a.readSites_subset ω hx))
  have hl (a : CutStub Q.rectangle.vertices) : Q.longInward a ω ↔ Q.longInward a ω' := by
    unfold longInward
    rw [ht a]
  have hc : Q.longCount ω = Q.longCount ω' := by
    unfold longCount
    exact congrArg Finset.card (Finset.filter_congr fun a _ ↦ hl a)
  ext x
  simp only [mem_choices, isChoice, hc, windowPairing, ht, hr, he]

/-- The geometry obligation for the concrete four-window rule is exactly the
invariance under changing the candidate's own pairing. -/
noncomputable def NominationSquare.tile (Q : NominationSquare) (cap : ℕ)
    (hupdate : ∀ {ω x}, Q.isChoice cap ω x → ∀ p, Q.isChoice cap (Function.update ω x p) x) :
    NominationTile where
  sites := Q.rectangle.vertices
  choices := Q.choices cap
  choices_subset := fun ω x hx ↦ ((Q.mem_choices cap ω x).mp hx).1
  choices_congr := Q.choices_congr cap
  choice_update := fun {ω x} hx p ↦
    (Q.mem_choices cap (Function.update ω x p) x).mpr (hupdate ((Q.mem_choices cap ω x).mp hx) p)

/-- The four blank arms are the ordinary wires with only the candidate left
unpaired. They can be read before any switch at that site. -/
def NominationSquare.blankArm (Q : NominationSquare) (x : Vertex)
    (hx : x ∈ Q.rectangle.vertices) (d : Direction) : WireEnd Q.rectangle.vertices {x} :=
  ⟨⟨x, d⟩, fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp), Or.inl hx⟩

theorem NominationSquare.blankArm_update (Q : NominationSquare) {x : Vertex}
    (hx : x ∈ Q.rectangle.vertices) (d : Direction) (ω : Config) (p : Pairing) :
    (Q.blankArm x hx d).trace (Function.update ω x p) = (Q.blankArm x hx d).trace ω :=
  WireEnd.trace_eq_of_agree_inactive _ fun _ hy ↦
    Function.update_of_ne (by simpa using (Finset.mem_sdiff.mp hy).2) p ω

theorem readSites_update_eq_of_not_mem {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (p : Pairing) (h : x ∉ a.readSites ω) :
    a.readSites (Function.update ω x p) = a.readSites ω :=
  ((a.readSites_eq_of_agree_on_reads (ω := ω) (ω' := Function.update ω x p)
    fun y hy ↦ (Function.update_of_ne (fun hne ↦ by subst y; exact h hy) p ω).symm)).symm

theorem readSites_update_mem_iff {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (p : Pairing) :
    x ∈ a.readSites (Function.update ω x p) ↔ x ∈ a.readSites ω := by
  constructor
  · intro h
    by_contra hn
    rw [readSites_update_eq_of_not_mem a ω x p hn] at h
    exact hn h
  · intro h
    by_contra hn
    have he := readSites_update_eq_of_not_mem a (Function.update ω x p) x (ω x) hn
    change a.readSites (Surgery.switch (Surgery.switch ω x p) x (ω x)) = _ at he
    rw [Surgery.switch_restore] at he
    exact hn (he ▸ h)

/-- The cap is preserved when all passages using either passage at the
candidate are long before and after the local change. Other passages replay
the same darts, including both cut stubs. -/
theorem NominationSquare.longCount_update_eq (Q : NominationSquare) (ω : Config)
    (x : Vertex) (p : Pairing)
    (hlong : ∀ a : CutStub Q.rectangle.vertices, x ∈ a.readSites ω →
      Q.longInward a ω ∧ Q.longInward a (Function.update ω x p)) :
    Q.longCount (Function.update ω x p) = Q.longCount ω := by
  classical
  unfold longCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  by_cases h : x ∈ a.readSites ω
  · exact iff_of_true (hlong a h).2 (hlong a h).1
  · have he : a.trace (Function.update ω x p) = a.trace ω :=
      (a.trace_eq_of_agree_on_reads fun y hy ↦
        (Function.update_of_ne (fun hne ↦ by subst y; exact h hy) p ω).symm).symm
    unfold longInward
    rw [he]

/-- The common exposure/concentration read set counts at most four oriented
terminal starts through the candidate site, in any physical filling. -/
theorem NominationSquare.affectedStarts_card_le (Q : NominationSquare) (ω : Config)
    (x : Q.rectangle.vertices) :
    ((Finset.univ : Finset (CutStub Q.rectangle.vertices)).filter
      (fun a ↦ x.val ∈ a.readSites ω)).card ≤ 4 := by
  classical
  let filling : Q.rectangle.vertices → Pairing := fun y ↦ ω y
  have hb := Adaptive.traceQuery_multiplicity_le_four (sites := Q.rectangle.vertices)
    (inside := Q.rectangle.vertices) (le_rfl : Q.rectangle.vertices ⊆ Q.rectangle.vertices)
    (id : CutStub Q.rectangle.vertices → CutStub Q.rectangle.vertices) Function.injective_id filling x
  unfold Adaptive.multiplicity at hb
  convert hb using 1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  rw [Adaptive.mem_traceQuery_sites]
  change x.val ∈ a.readSites ω ↔
    x.val ∈ a.readSites (Adaptive.extendFilling Q.rectangle.vertices filling)
  have he : a.readSites ω = a.readSites (Adaptive.extendFilling Q.rectangle.vertices filling) := by
    apply a.readSites_eq_of_agree_on_reads
    intro y hy
    have hy' := a.readSites_subset ω hy
    simp [Adaptive.extendFilling, hy', filling]
  rw [he]

/-- Any two distinct windows are separated by at least the long-path
threshold, including adjacent sides. -/
theorem NominationSquare.window_separation (Q : NominationSquare)
    {s t : RectSide} {p q : Point} (hst : s ≠ t)
    (hp : Q.rectangle.OnOpenSide s p) (hq : Q.rectangle.OnOpenSide t q)
    (wp : |Q.parallelCoordinate s p| ≤ Q.size / 80)
    (wq : |Q.parallelCoordinate t q| ≤ Q.size / 80) :
    Q.size / 4 ≤ euclideanDistance p q := by
  have hx : |p.1 - q.1| ≤ euclideanDistance p q := by
    rw [euclideanDistance, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hy : |p.2 - q.2| ≤ euclideanDistance p q := by
    rw [euclideanDistance, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  by_contra! h
  obtain ⟨hx1, hx2⟩ := abs_lt.mp (hx.trans_lt h)
  obtain ⟨hy1, hy2⟩ := abs_lt.mp (hy.trans_lt h)
  have hp' := abs_le.mp wp
  have hq' := abs_le.mp wq
  cases s <;> cases t <;> first
  | exact hst rfl
  | simp only [ShiftedRectangle.OnOpenSide, ShiftedRectangle.sideLine,
      Q.rectangle.left_axis, Q.rectangle.right_axis, Q.rectangle.bottom_axis,
      Q.rectangle.top_axis, Axis.coord, parallelCoordinate, center] at hp hq hp' hq'
    linarith only [hp.1, hq.1, hp'.1, hp'.2, hq'.1, hq'.2,
      hx1, hx2, hy1, hy2, Q.width, Q.height, Q.size_pos]

theorem NominationSquare.longInward_of_windows (Q : NominationSquare) (ω : Config)
    {s t : RectSide} {a b : CutStub Q.rectangle.vertices}
    (hst : s ≠ t) (ha : Q.inWindow s a) (hb : Q.inWindow t b)
    (hjoin : (a.trace ω).getLast? = some b.dart.reverse) :
    Q.longInward a ω := by
  obtain ⟨u, hu, hsu, hwu⟩ := ha
  obtain ⟨v, hv, htv, hwv⟩ := hb
  have hflip := Dart.point_reverse b.dart v
  have hm : a.dart ∈ a.trace ω := by
    have hi : 0 < (a.trace ω).length := by simp
    exact List.mem_iff_getElem.mpr ⟨0, hi, by simp [CutStub.trace_getElem]⟩
  have hn : b.dart.reverse ∈ a.trace ω := by
    rw [List.getLast?_eq_getElem?] at hjoin
    exact List.mem_iff_getElem?.mpr ⟨_, hjoin⟩
  exact ⟨a.dart.point u, ⟨Q.onOpenSide_mem_closedRegion hsu, a.dart, hm,
      u, ⟨hu.1.le, hu.2.le⟩, rfl⟩,
    b.dart.point v, ⟨Q.onOpenSide_mem_closedRegion htv, b.dart.reverse, hn,
      1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, hflip⟩,
    Q.window_separation hst hsu htv hwu hwv⟩

theorem NominationSquare.longCount_eq_twice (Q : NominationSquare) (ω : Config) :
    Q.longCount ω =
      2 * LocalCounts.longCount Q.rectangle.vertices Q.closedRegion (Q.size / 4) ω :=
  LocalCounts.orientedLongCount_eq _ _ _ _

open MeasureTheory in
/-- The count cap in the nomination test now uses the proved iid local
concentration bound with the same clipping and orientation convention. -/
theorem NominationSquare.count_cap_tail (Q : NominationSquare) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (K : ℝ) (hK : 0 ≤ K)
    (hmean : (∫ ω, (LocalCounts.longCount Q.rectangle.vertices Q.closedRegion
      (Q.size / 4) ω : ℝ) ∂iidLaw q hq) ≤ K) :
    (iidLaw q hq).real {ω | 4 * K ≤ (Q.longCount ω : ℝ)} ≤ Real.exp (-K / 192) := by
  have he : {ω | 4 * K ≤ (Q.longCount ω : ℝ)} =
      {ω | 2 * K ≤ (LocalCounts.longCount Q.rectangle.vertices Q.closedRegion (Q.size / 4) ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Q.longCount_eq_twice, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  rw [he]
  exact LocalCounts.longCount_upper_tail_twice_scale _ _ _ q hq K hK hmean

/-- Reversing a terminal path preserves the set of queried sites. -/
theorem readSites_otherEnd_mem {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (hx : x ∈ a.readSites ω) :
    x ∈ (LocalCounts.otherEnd a ω).readSites ω := by
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
  have hj' : j < a.exitIndex ω := Finset.mem_range.mp hj
  let k := a.exitIndex ω - (j + 1)
  have hk : k < a.exitIndex ω := by dsimp [k]; omega
  apply Finset.mem_image.mpr
  refine ⟨k, Finset.mem_range.mpr (by simpa using hk), ?_⟩
  rw [LocalCounts.iterate_otherEnd a ω k hk.le, Dart.head_reverse,
    show a.exitIndex ω - k = j + 1 by dsimp [k]; omega,
    Function.iterate_succ_apply', successor_tail, he]

theorem lastOutward_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).getLast? = some (LocalCounts.otherEnd a ω).dart.reverse := by
  have hi : a.exitIndex ω < (a.trace ω).length := by simp
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hi, CutStub.trace_getElem]
  simp [LocalCounts.otherEnd]

theorem NominationSquare.windowPairing_otherEnd (Q : NominationSquare) {ω : Config}
    {stub : RectSide → CutStub Q.rectangle.vertices} {mate : RectSide → RectSide}
    (hw : Q.windowPairing ω stub mate) (s : RectSide) :
    LocalCounts.otherEnd (stub s) ω = stub (mate s) := by
  apply LocalCounts.stub_eq_of_dart_eq
  have he := Option.some.inj ((lastOutward_eq (stub s) ω).symm.trans (hw.2.2.2 s).2)
  simpa using congrArg Dart.reverse he

theorem firstContact_mem_readSites {inside : Finset Vertex}
    (a b : CutStub inside) (ω : Config) (contact : Surgery.Arrival)
    (h : Surgery.firstContact (fun y ↦ decide (y ∈ b.readSites ω))
      (Surgery.eraseCutTrace a ω) = some contact) :
    contact.site ∈ a.readSites ω ∧ contact.site ∈ b.readSites ω := by
  unfold Surgery.firstContact at h
  have htest := List.find?_some h
  refine ⟨?_, of_decide_eq_true htest⟩
  have hm := List.mem_of_find?_eq_some h
  have hma := (Surgery.eraseCutTrace_sublist a ω).subset hm
  obtain ⟨⟨e, j⟩, he, hcontact⟩ := List.mem_map.mp hma
  obtain ⟨hj, hjd⟩ := List.mem_zipIdx' he
  have hj' : j < a.exitIndex ω := by simpa using hj
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_range.mpr hj', ?_⟩
  rw [List.getElem_dropLast, CutStub.trace_getElem] at hjd
  exact (congrArg Dart.head hjd).symm.trans (congrArg Surgery.Arrival.site hcontact)

local instance : Fintype RectSide where
  elems := {.left, .right, .bottom, .top}
  complete s := by cases s <;> simp

/-- Changing the shared site only reconnects the same four windows. The
affected-start cap is attained, so no other terminal start can join them. -/
theorem NominationSquare.reconnect_four_windows (Q : NominationSquare) {ω : Config}
    (x : Q.rectangle.vertices)
    {stub : RectSide → CutStub Q.rectangle.vertices} {mate : RectSide → RectSide}
    (hw : Q.windowPairing ω stub mate) {side : RectSide}
    (hside : side ≠ .left) (hother : side ≠ mate .left)
    (hread : x.val ∈ (stub .left).readSites ω ∧ x.val ∈ (stub side).readSites ω)
    (p : Pairing) :
    (∃ mate', Q.windowPairing (Function.update ω x p) stub mate') ∧
    Q.longCount (Function.update ω x p) = Q.longCount ω := by
  classical
  let affected := (Finset.univ : Finset (CutStub Q.rectangle.vertices)).filter
    (fun a ↦ x.val ∈ a.readSites ω)
  let windows := (Finset.univ : Finset RectSide).image stub
  have hi := hw.1
  have hm := hw.2.1
  have hne := hw.2.2.1
  have hleft : x.val ∈ (stub (mate .left)).readSites ω := by
    rw [← Q.windowPairing_otherEnd hw .left]
    exact readSites_otherEnd_mem _ _ _ hread.1
  have hright : x.val ∈ (stub (mate side)).readSites ω := by
    rw [← Q.windowPairing_otherEnd hw side]
    exact readSites_otherEnd_mem _ _ _ hread.2
  let four : Finset RectSide := {.left, mate .left, side, mate side}
  have hd1 : mate side ≠ .left := fun he ↦ hother (hm side ▸ congrArg mate he)
  have hd2 : mate side ≠ mate .left := fun he ↦ hside (hm.injective he)
  have hfour : four.card = 4 := by
    simp [four, Ne.symm (hne .left), Ne.symm hside, Ne.symm hother,
      Ne.symm hd1, Ne.symm hd2, Ne.symm (hne side)]
  have hfourAll : four = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hfour, Finset.card_univ]
    decide
  have hall (s : RectSide) : x.val ∈ (stub s).readSites ω := by
    have hs : s ∈ four := hfourAll ▸ Finset.mem_univ s
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (rfl | rfl | rfl | rfl)
    · exact hread.1
    · exact hleft
    · exact hread.2
    · exact hright
  have hwinaffected : windows = affected := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall s⟩
    · have hcard : windows.card = 4 := by
        change ((Finset.univ : Finset RectSide).image stub).card = 4
        rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
        decide
      rw [hcard]
      exact Q.affectedStarts_card_le ω x
  let new := Function.update ω x.val p
  have hreconnect (s : RectSide) : ∃ t, stub t = LocalCounts.otherEnd (stub s) new := by
    have hr : x.val ∈ (stub s).readSites new :=
      (readSites_update_mem_iff _ _ _ _).mpr (hall s)
    have hr' := readSites_otherEnd_mem (stub s) new x.val hr
    have ho : x.val ∈ (LocalCounts.otherEnd (stub s) new).readSites ω :=
      (readSites_update_mem_iff _ _ _ _).mp hr'
    have hmem : LocalCounts.otherEnd (stub s) new ∈ affected :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
    rw [← hwinaffected] at hmem
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    exact ⟨t, ht⟩
  choose mate' hm' using hreconnect
  have hn' (s : RectSide) : mate' s ≠ s := by
    intro he
    exact LocalCounts.otherEnd_ne (stub s) new ((hm' s).symm.trans (congrArg stub he))
  have hw' : Q.windowPairing new stub mate' := by
    refine ⟨hi, ?_, hn', fun s ↦ ⟨(hw.2.2.2 s).1, ?_⟩⟩
    · intro s
      apply hi
      rw [hm', hm', LocalCounts.otherEnd_otherEnd]
    · rw [lastOutward_eq, hm']
  refine ⟨⟨mate', hw'⟩, Q.longCount_update_eq ω x.val p fun a ha ↦ ?_⟩
  have ha' : a ∈ affected := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  rw [← hwinaffected] at ha'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha'
  exact ⟨Q.longInward_of_windows ω (Ne.symm (hne s)) (hw.2.2.2 s).1
    (hw.2.2.2 (mate s)).1 (hw.2.2.2 s).2,
    Q.longInward_of_windows new (Ne.symm (hn' s)) (hw'.2.2.2 s).1
      (hw'.2.2.2 (mate' s)).1 (hw'.2.2.2 s).2⟩

private theorem four_window_arrivals {inside : Finset Vertex} (ω : Config) (x : Vertex)
    (stub : RectSide → CutStub inside) (hinj : Function.Injective stub)
    (hreads : ∀ s, x ∈ (stub s).readSites ω) :
    ∃ n : RectSide → ℕ,
      (∀ s, n s < (stub s).exitIndex ω ∧ ((successor ω)^[n s] (stub s).dart).head = x) ∧
      Function.Surjective (fun s ↦ ((successor ω)^[n s] (stub s).dart).direction) := by
  classical
  have hv (t : RectSide) :
      ∃ n, n < (stub t).exitIndex ω ∧ ((successor ω)^[n] (stub t).dart).head = x := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hreads t)
    exact ⟨n, Finset.mem_range.mp hn, he⟩
  choose n hn using hv
  let e (t : RectSide) : Dart := (successor ω)^[n t] (stub t).dart
  have head_direction_eq {a b : Dart} (hh : a.head = b.head) (hd : a.direction = b.direction) :
      a = b := by
    have hr : a.reverse = b.reverse := Dart.ext hh (congrArg Direction.opposite hd)
    simpa using congrArg Dart.reverse hr
  have hports : Function.Injective (fun t ↦ (e t).direction) := by
    intro a b he
    have hd : e a = e b := head_direction_eq ((hn a).2.trans (hn b).2.symm) he
    have ha := recoverLocalStub_eq ω (stub a) (hn a).1.le
    have hb := recoverLocalStub_eq ω (stub b) (hn b).1.le
    change recoverLocalStub inside ω (e a) = some (stub a) at ha
    change recoverLocalStub inside ω (e b) = some (stub b) at hb
    rw [hd, hb] at ha
    exact (hinj (Option.some.inj ha)).symm
  have hsurj : Function.Surjective (fun t ↦ (e t).direction) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hports, by decide⟩).2
  exact ⟨n, hn, hsurj⟩

/-- Every physical incoming dart at the common read site is included in
one of the four distinct terminal traces. -/
theorem four_window_arrival_for_port {inside : Finset Vertex} (ω : Config) (x : Vertex)
    (stub : RectSide → CutStub inside) (hinj : Function.Injective stub)
    (hreads : ∀ s, x ∈ (stub s).readSites ω) (dir : Direction) :
    ∃ s n, n < (stub s).exitIndex ω ∧ ((successor ω)^[n] (stub s).dart).head = x ∧
      ((successor ω)^[n] (stub s).dart).direction = dir := by
  obtain ⟨n, hn, hsurj⟩ := four_window_arrivals ω x stub hinj hreads
  obtain ⟨s, hs⟩ := hsurj dir
  exact ⟨s, n s, (hn s).1, (hn s).2, hs⟩

/-- The four distinct window starts exhaust the four incoming ports.
Consequently every one of the four terminal paths visits the shared site
exactly once in its indicated orientation, even after the reconnection. -/
theorem four_window_unique_arrival {inside : Finset Vertex} (ω : Config) (x : Vertex)
    (stub : RectSide → CutStub inside) (hinj : Function.Injective stub)
    (hreads : ∀ s, x ∈ (stub s).readSites ω) (s : RectSide) :
    ∃! n : ℕ, n < (stub s).exitIndex ω ∧ ((successor ω)^[n] (stub s).dart).head = x := by
  obtain ⟨n, hn, hsurj⟩ := four_window_arrivals ω x stub hinj hreads
  let e (t : RectSide) : Dart := (successor ω)^[n t] (stub t).dart
  have head_direction_eq {a b : Dart} (hh : a.head = b.head) (hd : a.direction = b.direction) :
      a = b := by
    have hr : a.reverse = b.reverse := Dart.ext hh (congrArg Direction.opposite hd)
    simpa using congrArg Dart.reverse hr
  refine ⟨n s, hn s, fun j hj ↦ ?_⟩
  let f : Dart := (successor ω)^[j] (stub s).dart
  obtain ⟨t, ht⟩ := hsurj f.direction
  have hft : f = e t := head_direction_eq (hj.2.trans (hn t).2.symm) ht.symm
  have hs := recoverLocalStub_eq ω (stub s) hj.1.le
  have ht' := recoverLocalStub_eq ω (stub t) (hn t).1.le
  change recoverLocalStub inside ω f = some (stub s) at hs
  change recoverLocalStub inside ω (e t) = some (stub t) at ht'
  rw [hft, ht'] at hs
  have he : t = s := hinj (Option.some.inj hs)
  subst t
  apply (((stub s).trace_bond_nodup ω).getElem_inj_iff
    (i := j) (j := n s) (hi := by simpa using hj.1.le)
    (hj := by simpa using (hn s).1.le)).mp
  simp only [List.getElem_map, CutStub.trace_getElem]
  exact congrArg Dart.bond hft

theorem iterate_update_through_first {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (p : Pairing) {n : ℕ}
    (hfirst : ∀ j < n, ((successor ω)^[j] a.dart).head ≠ x) :
    ∀ j ≤ n, (successor (Function.update ω x p))^[j] a.dart = (successor ω)^[j] a.dart := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
    exact Surgery.successor_switch_eq_of_ne ω x p _ (hfirst j (by omega))

/-- The initial portion of a physical terminal path is unchanged through
its first arrival at the switched site. -/
theorem trace_prefix_update_through_first {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (p : Pairing) {n : ℕ}
    (hn : n < a.exitIndex ω)
    (hfirst : ∀ j < n, ((successor ω)^[j] a.dart).head ≠ x) :
    n < a.exitIndex (Function.update ω x p) ∧
      (a.trace (Function.update ω x p)).take (n + 1) = (a.trace ω).take (n + 1) := by
  let new := Function.update ω x p
  have replay := iterate_update_through_first a ω x p hfirst
  have hn' : n < a.exitIndex new := by
    by_contra! h
    have hb := a.head_exitIndex new
    rw [replay _ h] at hb
    exact hb (a.head_before_exitIndex ω (h.trans_lt hn))
  refine ⟨hn', ?_⟩
  apply List.ext_getElem
  · change ((a.trace new).take (n + 1)).length = _
    rw [List.length_take, List.length_take, Nat.min_eq_left, Nat.min_eq_left]
    · simp [hn.le]
    · simp [hn'.le]
  · intro j hj hj'
    rw [List.getElem_take, List.getElem_take, CutStub.trace_getElem, CutStub.trace_getElem]
    exact replay j (by rw [List.length_take] at hj; omega)

/-- The sites strictly after the marked passage, read on the forward terminal
trace, are the sites strictly before the corresponding reversed passage. -/
theorem terminal_suffix_eq_reverse_prefix {inside : Finset Vertex}
    (a : CutStub inside) (ω : Config) {n : ℕ} (hn : n < a.exitIndex ω) (y : Vertex) :
    (∃ j, n < j ∧ j < a.exitIndex ω ∧ ((successor ω)^[j] a.dart).head = y) ↔
    (∃ k, k < a.exitIndex ω - (n + 1) ∧
      ((successor ω)^[k] (LocalCounts.otherEnd a ω).dart).head = y) := by
  constructor
  · rintro ⟨j, hnj, hj, rfl⟩
    let k := a.exitIndex ω - (j + 1)
    have hk : k < a.exitIndex ω - (n + 1) := by dsimp [k]; omega
    refine ⟨k, hk, ?_⟩
    rw [LocalCounts.iterate_otherEnd a ω k (by omega), Dart.head_reverse,
      show a.exitIndex ω - k = j + 1 by dsimp [k]; omega,
      iterate_succ_apply', successor_tail]
  · rintro ⟨k, hk, rfl⟩
    let j := a.exitIndex ω - (k + 1)
    have hnj : n < j := by dsimp [j]; omega
    have hj : j < a.exitIndex ω := by dsimp [j]; omega
    refine ⟨j, hnj, hj, ?_⟩
    rw [LocalCounts.iterate_otherEnd a ω k (by omega), Dart.head_reverse,
      show a.exitIndex ω - k = j + 1 by dsimp [j]; omega,
      iterate_succ_apply', successor_tail]

def readsBefore {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (n : ℕ) : Set Vertex :=
  {y | ∃ j < n, ((successor ω)^[j] a.dart).head = y}

/-- The two oriented prefixes and the shared site are exactly the complete
read set. This separates the two physical arms of one terminal trace. -/
theorem readSites_split_at {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {n : ℕ} (hn : n < a.exitIndex ω) :
    (↑(a.readSites ω) : Set Vertex) =
      readsBefore a ω n ∪ {((successor ω)^[n] a.dart).head} ∪
        readsBefore (LocalCounts.otherEnd a ω) ω (a.exitIndex ω - (n + 1)) := by
  ext y
  simp only [Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, readsBefore, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy j n with (hlt | rfl | hgt)
    · exact Or.inl (Or.inl ⟨j, hlt, he⟩)
    · exact Or.inl (Or.inr he.symm)
    · exact Or.inr ((terminal_suffix_eq_reverse_prefix a ω hn y).mp ⟨j, hgt, hj', he⟩)
  · rintro ((⟨j, hj, he⟩ | he) | h)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (hj.trans hn), he⟩
    · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, he.symm⟩
    · obtain ⟨j, _, hj, he⟩ := (terminal_suffix_eq_reverse_prefix a ω hn y).mpr h
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, he⟩

theorem reversed_arrival_index {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {n : ℕ} (hn : n < a.exitIndex ω) :
    let k := a.exitIndex ω - (n + 1)
    k < (LocalCounts.otherEnd a ω).exitIndex ω ∧
      ((successor ω)^[k] (LocalCounts.otherEnd a ω).dart).head =
        ((successor ω)^[n] a.dart).head := by
  dsimp only
  have hk : a.exitIndex ω - (n + 1) < a.exitIndex ω := by omega
  refine ⟨by simpa using hk, ?_⟩
  rw [LocalCounts.iterate_otherEnd a ω _ hk.le, Dart.head_reverse,
    show a.exitIndex ω - (a.exitIndex ω - (n + 1)) = n + 1 by omega,
    iterate_succ_apply', successor_tail]

noncomputable def nominationArrivals {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) : List Surgery.Arrival :=
  Surgery.indexedArrivals (a.trace ω).dropLast

@[simp] theorem nominationArrivals_length {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) : (nominationArrivals a ω).length = a.exitIndex ω := by
  simp [nominationArrivals, Surgery.indexedArrivals]

theorem nominationArrivals_getElem {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (n : ℕ) (hn : n < (nominationArrivals a ω).length) :
    (nominationArrivals a ω)[n] = ⟨(successor ω)^[n] a.dart, n + 1⟩ := by
  simp [nominationArrivals, Surgery.indexedArrivals, List.getElem_zipIdx, CutStub.trace_getElem]

theorem nominationArrivals_take_update {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (x : Vertex) (p : Pairing) {n : ℕ}
    (hn : n < a.exitIndex ω) (hfirst : ∀ j < n, ((successor ω)^[j] a.dart).head ≠ x) :
    (nominationArrivals a (Function.update ω x p)).take (n + 1) =
      (nominationArrivals a ω).take (n + 1) := by
  have hn' := (trace_prefix_update_through_first a ω x p hn hfirst).1
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, Nat.min_eq_left, Nat.min_eq_left]
    · simpa using hn
    · simpa using hn'
  · intro j hj _
    have hjn : j ≤ n := by rw [List.length_take] at hj; omega
    rw [List.getElem_take, List.getElem_take, nominationArrivals_getElem,
      nominationArrivals_getElem, iterate_update_through_first a ω x p hfirst j hjn]

/-- Recover the old strict erased prefix and both avoidance facts used by the
window reconnection. -/
theorem firstContact_old_prefix
    (test : Vertex → Bool) (older oldTail : List Surgery.Arrival) (base : Surgery.Arrival)
    (hnodup : ((base :: older).map Surgery.Arrival.site).Nodup) (hunique : base ∉ oldTail)
    (hfirst : Surgery.firstContact test
      (Surgery.eraseFrom Surgery.Arrival.site (base :: older) oldTail).reverse = some base) :
    (∀ a ∈ oldTail, a.site ∉ older.map Surgery.Arrival.site) ∧
      ∀ a ∈ older, ¬ test a.site := by
  have hkeep : base ∈ Surgery.eraseFrom Surgery.Arrival.site (base :: older) oldTail :=
    List.mem_reverse.mp (List.mem_of_find?_eq_some hfirst)
  have hav : ∀ a ∈ oldTail, a.site ∉ older.map Surgery.Arrival.site :=
    Surgery.avoids_strict_prefix_of_survives Surgery.Arrival.site [] older oldTail base
      (by simpa using hnodup) hunique (by simpa using hkeep)
  refine ⟨hav, ?_⟩
  rw [← List.singleton_append, Surgery.eraseFrom_append_of_avoids _ _ _ _ hav,
    List.reverse_append, Surgery.firstContact, List.find?_append] at hfirst
  have he : older.reverse.find? (fun a ↦ test a.site) = none := by
    cases hfound : older.reverse.find? (fun a ↦ test a.site) with
    | none => rfl
    | some b =>
      rw [hfound] at hfirst
      have hb : b = base := Option.some.inj hfirst
      subst b
      exact False.elim (List.nodup_cons.mp hnodup |>.1 (List.mem_map_of_mem
        (List.mem_reverse.mp (List.mem_of_find?_eq_some hfound))))
  intro a ha ht
  exact (List.find?_eq_none.mp he a (List.mem_reverse.mpr ha)) ht

theorem nominationArrivals_drop_footprint {inside : Finset Vertex}
    (a : CutStub inside) (ω : Config) {n : ℕ} (hn : n < a.exitIndex ω) :
    {y | ∃ w ∈ (nominationArrivals a ω).drop (n + 1), w.site = y} =
      readsBefore (LocalCounts.otherEnd a ω) ω (a.exitIndex ω - (n + 1)) := by
  ext y
  change (∃ w ∈ (nominationArrivals a ω).drop (n + 1), w.site = y) ↔
    ∃ k < a.exitIndex ω - (n + 1),
      ((successor ω)^[k] (LocalCounts.otherEnd a ω).dart).head = y
  rw [← terminal_suffix_eq_reverse_prefix a ω hn]
  constructor
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ha'
    rw [List.getElem_drop, nominationArrivals_getElem] at he
    have hj' : n + 1 + j < a.exitIndex ω := by
      rw [List.length_drop, nominationArrivals_length] at hj
      omega
    exact ⟨n + 1 + j, by omega, hj', congrArg Surgery.Arrival.site he⟩
  · rintro ⟨j, hnj, hj, he⟩
    let j' := j - (n + 1)
    have hj' : j' < ((nominationArrivals a ω).drop (n + 1)).length := by
      simp only [List.length_drop, nominationArrivals_length, j']
      omega
    refine ⟨_, List.getElem_mem hj', ?_⟩
    rw [List.getElem_drop, nominationArrivals_getElem]
    change ((successor ω)^[n + 1 + j'] a.dart).head = y
    rw [show n + 1 + j' = j by dsimp [j']; omega]
    exact he

theorem nominationArrivals_erase_split {inside : Finset Vertex}
    (a : CutStub inside) (ω : Config) (prefixArrivals tailArrivals older : List Surgery.Arrival)
    (base : Surgery.Arrival)
    (hsplit : nominationArrivals a ω = prefixArrivals ++ [base] ++ tailArrivals)
    (hstack : Surgery.eraseFrom Surgery.Arrival.site [] prefixArrivals = older)
    (hfresh : base.site ∉ older.map Surgery.Arrival.site) :
    Surgery.eraseCutTrace a ω =
      (Surgery.eraseFrom Surgery.Arrival.site (base :: older) tailArrivals).reverse := by
  change (Surgery.eraseFrom Surgery.Arrival.site [] (nominationArrivals a ω)).reverse = _
  rw [hsplit, Surgery.eraseFrom_append, Surgery.eraseFrom_append, hstack,
    Surgery.eraseFrom_cons, Surgery.eraseFrom_nil, Surgery.eraseStep_of_fresh _ _ _ hfresh]

private theorem window_mates_cover {mate : RectSide → RectSide}
    (hm : Function.Involutive mate) (hne : ∀ s, mate s ≠ s)
    {other : RectSide} (ho : other ≠ .left) (ho' : other ≠ mate .left) :
    ∀ s : RectSide, s = .left ∨ s = mate .left ∨ s = other ∨ s = mate other := by
  intro s
  let four : Finset RectSide := {.left, mate .left, other, mate other}
  have h1 : mate other ≠ .left := fun he ↦ ho' (hm other ▸ congrArg mate he)
  have h2 : mate other ≠ mate .left := fun he ↦ ho (hm.injective he)
  have hcard : four.card = 4 := by
    simp [four, Ne.symm (hne .left), Ne.symm ho, Ne.symm ho', Ne.symm h1, Ne.symm h2,
      Ne.symm (hne other)]
  have hall : four = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hcard, Finset.card_univ]
    decide
  have hs : s ∈ four := hall ▸ Finset.mem_univ s
  simpa [four] using hs

/-- The first erased contact survives a switch at the nominated site.
The retained left prefix misses the old suffix and the two remaining
old arms. Those are the only arms that can be rejoined to it. -/
theorem NominationSquare.choice_update (Q : NominationSquare) (cap : ℕ) {ω : Config}
    {x : Vertex} (hchoice : Q.isChoice cap ω x) (p : Pairing) :
    Q.isChoice cap (Function.update ω x p) x := by
  classical
  obtain ⟨hx, hcore, hcap, stub, mate, hw, other, ho, ho', base, hbase, hfirst⟩ := hchoice
  have hr := firstContact_mem_readSites (stub .left) (stub other) ω base hfirst
  rw [hbase] at hr
  let ω' := Function.update ω x p
  obtain ⟨⟨mate', hw'⟩, hcount⟩ := Q.reconnect_four_windows ⟨x, hx⟩ hw ho ho' hr p
  have covers := window_mates_cover hw.2.1 hw.2.2.1 ho ho'
  have hread (s : RectSide) : x ∈ (stub s).readSites ω := by
    rcases covers s with (rfl | rfl | rfl | rfl)
    · exact hr.1
    · rw [← Q.windowPairing_otherEnd hw]
      exact readSites_otherEnd_mem _ _ _ hr.1
    · exact hr.2
    · rw [← Q.windowPairing_otherEnd hw]
      exact readSites_otherEnd_mem _ _ _ hr.2
  choose n hn huniq using fun s ↦ four_window_unique_arrival ω x stub hw.1 hread s
  have hbefore (s : RectSide) (j : ℕ) (hj : j < n s) :
      ((successor ω)^[j] (stub s).dart).head ≠ x :=
    fun h ↦ (Nat.ne_of_lt hj) (huniq s j ⟨hj.trans (hn s).1, h⟩)
  have hreplay (s : RectSide) := iterate_update_through_first (stub s) ω x p (hbefore s)
  have hn' (s : RectSide) : n s < (stub s).exitIndex ω' ∧
      ((successor ω')^[n s] (stub s).dart).head = x := by
    exact ⟨(trace_prefix_update_through_first (stub s) ω x p (hn s).1 (hbefore s)).1,
      by rw [hreplay s (n s) le_rfl, (hn s).2]⟩
  have huniq' (s : RectSide) (j : ℕ)
      (h : j < (stub s).exitIndex ω' ∧ ((successor ω')^[j] (stub s).dart).head = x) : j = n s := by
    obtain ⟨k, _, hk⟩ := four_window_unique_arrival ω' x stub hw.1
      (fun s ↦ (readSites_update_mem_iff _ _ _ _).mpr (hread s)) s
    exact (hk _ h).trans (hk _ (hn' s)).symm
  let P (s : RectSide) := readsBefore (stub s) ω (n s)
  have hP (s : RectSide) : readsBefore (stub s) ω' (n s) = P s := by
    ext y
    exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hreplay s j hj.le]
  have hno (s : RectSide) : x ∉ P s := by
    rintro ⟨j, hj, hjx⟩
    exact hbefore s j hj hjx
  have hrev (s : RectSide) : (stub s).exitIndex ω - (n s + 1) = n (mate s) := by
    have h := reversed_arrival_index (stub s) ω (hn s).1
    rw [Q.windowPairing_otherEnd hw, (hn s).2] at h
    exact huniq _ _ h
  have hrev' (s : RectSide) : (stub s).exitIndex ω' - (n s + 1) = n (mate' s) := by
    have h := reversed_arrival_index (stub s) ω' (hn' s).1
    rw [Q.windowPairing_otherEnd hw', (hn' s).2] at h
    exact huniq' _ _ h
  have holdReads (s : RectSide) : (↑((stub s).readSites ω) : Set Vertex) =
      P s ∪ {x} ∪ P (mate s) := by
    rw [readSites_split_at _ _ (hn s).1, (hn s).2, hrev, Q.windowPairing_otherEnd hw]
  have hnewReads (s : RectSide) : (↑((stub s).readSites ω') : Set Vertex) =
      P s ∪ {x} ∪ P (mate' s) := by
    rw [readSites_split_at _ _ (hn' s).1, (hn' s).2, hrev', Q.windowPairing_otherEnd hw', hP, hP]
  let a := stub RectSide.left
  let k := n RectSide.left
  let arrivals := nominationArrivals a ω
  let arrivals' := nominationArrivals a ω'
  have hk : k < arrivals.length := by simpa [k, arrivals, a] using (hn .left).1
  have hk' : k < arrivals'.length := by simpa [k, arrivals', a] using (hn' .left).1
  have hbase_mem : base ∈ arrivals :=
    (Surgery.eraseCutTrace_sublist a ω).subset (List.mem_of_find?_eq_some hfirst)
  have hbase_at : arrivals[k] = base := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hbase_mem
    have hh := nominationArrivals_getElem a ω j hj
    have hs : ((successor ω)^[j] a.dart).head = x := by
      exact (congrArg Surgery.Arrival.site (hh.symm.trans he)).trans hbase
    have hj' : j < a.exitIndex ω := by simpa [arrivals] using hj
    have h := huniq .left j ⟨hj', hs⟩
    change j = k at h
    subst j
    exact he
  have hprefix : arrivals'.take (k + 1) = arrivals.take (k + 1) :=
    nominationArrivals_take_update a ω x p (hn .left).1 (hbefore .left)
  let prefixArrivals := arrivals.take k
  let after := arrivals.drop (k + 1)
  let after' := arrivals'.drop (k + 1)
  let older := Surgery.eraseFrom Surgery.Arrival.site [] prefixArrivals
  have hpre : prefixArrivals ++ [base] = arrivals.take (k + 1) := by
    simpa [prefixArrivals, hbase_at] using List.take_append_getElem hk
  have hsplit : arrivals = prefixArrivals ++ [base] ++ after := by
    rw [hpre, List.take_append_drop]
  have hsplit' : arrivals' = prefixArrivals ++ [base] ++ after' := by
    rw [hpre, ← hprefix, List.take_append_drop]
  have holdFoot : {y | ∃ w ∈ after, w.site = y} = P (mate .left) := by
    rw [show after = (nominationArrivals a ω).drop (k + 1) by rfl,
      nominationArrivals_drop_footprint a ω (hn .left).1, hrev, Q.windowPairing_otherEnd hw]
  have hnewFoot : {y | ∃ w ∈ after', w.site = y} = P (mate' .left) := by
    rw [show after' = (nominationArrivals a ω').drop (k + 1) by rfl,
      nominationArrivals_drop_footprint a ω' (hn' .left).1, hrev', Q.windowPairing_otherEnd hw', hP]
  have hbeforeFoot : ∀ w ∈ prefixArrivals, w.site ∈ P .left := by
    intro w hw
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hw
    have hj' : j < k := by
      change j < (arrivals.take k).length at hj
      rw [List.length_take] at hj
      omega
    rw [show (prefixArrivals[j]'hj) = arrivals[j]'(hj'.trans hk) from List.getElem_take] at he
    rw [nominationArrivals_getElem] at he
    exact ⟨j, hj', congrArg Surgery.Arrival.site he⟩
  have hfresh : base.site ∉ older.map Surgery.Arrival.site := by
    intro hm
    obtain ⟨w, hw, hws⟩ := List.mem_map.mp hm
    have hwp : w ∈ prefixArrivals := by
      have he := (Surgery.eraseFrom_sublist Surgery.Arrival.site [] prefixArrivals).subset hw
      simpa [older] using he
    exact hno .left (hws.trans hbase ▸ hbeforeFoot w hwp)
  have hnodup : ((base :: older).map Surgery.Arrival.site).Nodup :=
    List.nodup_cons.mpr ⟨hfresh, Surgery.eraseFrom_nodup _ _ _ (by simp)⟩
  have hunique : base ∉ after := by
    intro hm
    have hf : x ∈ {y | ∃ w ∈ after, w.site = y} := ⟨base, hm, hbase⟩
    rw [holdFoot] at hf
    exact hno _ hf
  rw [nominationArrivals_erase_split a ω _ _ _ base hsplit rfl hfresh] at hfirst
  obtain ⟨havoid, hmiss⟩ := firstContact_old_prefix _ older after base hnodup hunique hfirst
  have holdMiss : ∀ w ∈ older, w.site ∉ (stub other).readSites ω :=
    fun w hw hm ↦ hmiss w hw (decide_eq_true hm)
  have allArmsMiss (s : RectSide) (hs : s ≠ .left) (w : Surgery.Arrival) (hw : w ∈ older) :
      w.site ∉ P s := by
    intro hv
    rcases covers s with (he | he | he | he)
    · exact hs he
    · rw [he, ← holdFoot] at hv
      obtain ⟨v, hv, hvs⟩ := hv
      exact havoid v hv (hvs ▸ List.mem_map_of_mem hw)
    · apply holdMiss w hw
      change w.site ∈ (↑((stub other).readSites ω) : Set Vertex)
      rw [holdReads]
      exact Or.inl (Or.inl (he ▸ hv))
    · apply holdMiss w hw
      change w.site ∈ (↑((stub other).readSites ω) : Set Vertex)
      rw [holdReads]
      exact Or.inr (he ▸ hv)
  have hnewAvoid : ∀ w ∈ after', w.site ∉ (base :: older).map Surgery.Arrival.site := by
    intro w hw hc
    have hfoot : w.site ∈ {y | ∃ v ∈ after', v.site = y} := ⟨w, hw, rfl⟩
    rw [hnewFoot] at hfoot
    simp only [List.map_cons, List.mem_cons] at hc
    rcases hc with he | he
    · exact hno _ (he.trans hbase ▸ hfoot)
    · obtain ⟨v, hv, heq⟩ := List.mem_map.mp he
      exact allArmsMiss _ (hw'.2.2.1 .left) v hv (heq.symm ▸ hfoot)
  obtain ⟨s, hs, hs'⟩ : ∃ s : RectSide, s ≠ .left ∧ s ≠ mate' .left := by
    by_cases h : other = mate' .left
    · exact ⟨mate other, fun e ↦ ho' (hw.2.1 other ▸ congrArg mate e),
        fun e ↦ hw.2.2.1 other (e.trans h.symm)⟩
    · exact ⟨other, ho, h⟩
  have hmate : mate' s ≠ .left := fun e ↦ hs' (hw'.2.1 s ▸ congrArg mate' e)
  have hnewMiss : ∀ w ∈ older, w.site ∉ (stub s).readSites ω' := by
    intro w hw hmem
    change w.site ∈ (↑((stub s).readSites ω') : Set Vertex) at hmem
    rw [hnewReads] at hmem
    rcases hmem with ((hp | hx) | hp)
    · exact allArmsMiss s hs w hw hp
    · apply hfresh
      rw [hbase, ← Set.mem_singleton_iff.mp hx]
      exact List.mem_map_of_mem hw
    · exact allArmsMiss (mate' s) hmate w hw hp
  have hnewBase : base.site ∈ (stub s).readSites ω' := by
    rw [hbase]
    exact (readSites_update_mem_iff _ _ _ _).mpr (hread s)
  refine ⟨hx, hcore, hcount ▸ hcap, stub, mate', hw', s, hs, hs', base, hbase, ?_⟩
  rw [nominationArrivals_erase_split a ω' _ _ _ base hsplit' rfl hfresh]
  exact Surgery.firstContact_after_suffix_replacement _ _ _ _ hnewAvoid
    (fun w hw h ↦ hnewMiss w hw (of_decide_eq_true h)) (decide_eq_true hnewBase)

/-- Nomination kernel for the concrete four-window rule. -/
noncomputable def NominationSquare.nominationTile (Q : NominationSquare) (cap : ℕ) :
    NominationTile :=
  Q.tile cap (fun {_ω _x} h p ↦ Q.choice_update cap h p)

/-- A selected site is reconstructed from the two oriented long paths
which witness it. No spatial factor is charged for the site's position. -/
theorem NominationSquare.choices_card_le (Q : NominationSquare) (cap : ℕ) (ω : Config) :
    (Q.choices cap ω).card ≤ (2 * cap) ^ 2 := by
  classical
  let choices := Q.choices cap ω
  let long := (Finset.univ : Finset (CutStub Q.rectangle.vertices)).filter
    (fun a ↦ Q.longInward a ω)
  by_cases he : choices.Nonempty
  · obtain ⟨x, hx⟩ := he
    have hcap : long.card ≤ 2 * cap := ((Q.mem_choices cap ω x).mp hx).2.2.1
    have witness (x : choices) :
        ∃ a ∈ long, ∃ b ∈ long, ∃ contact : Surgery.Arrival, contact.site = x.val ∧
          Surgery.firstContact (fun y ↦ decide (y ∈ b.readSites ω))
            (Surgery.eraseCutTrace a ω) = some contact := by
      obtain ⟨_, _, _, stub, mate, hw, side, _, _, contact, hc, hf⟩ :=
        (Q.mem_choices cap ω x).mp x.property
      have hlong (s : RectSide) : stub s ∈ long :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.longInward_of_windows ω
          (Ne.symm (hw.2.2.1 s)) (hw.2.2.2 s).1 (hw.2.2.2 (mate s)).1
          (hw.2.2.2 s).2⟩
      exact ⟨stub .left, hlong .left, stub side, hlong side, contact, hc, hf⟩
    choose a ha b hb contact hc hf using witness
    let key (y : choices) := (a y, b y)
    have hinj : Function.Injective key := by
      intro y z h
      have hleft : a y = a z := congrArg Prod.fst h
      have hright : b y = b z := congrArg Prod.snd h
      have hfy := hf y
      rw [hleft, hright, hf z] at hfy
      exact Subtype.ext ((hc y).symm.trans ((congrArg Surgery.Arrival.site
        (Option.some.inj hfy)).symm.trans (hc z)))
    calc
      choices.card = choices.attach.card := Finset.card_attach.symm
      _ ≤ (long ×ˢ long).card := Finset.card_le_card_of_injOn key
        (fun y _ ↦ Finset.mem_product.mpr ⟨ha y, hb y⟩) hinj.injOn
      _ = long.card ^ 2 := by rw [Finset.card_product, pow_two]
      _ ≤ _ := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    change choices.card ≤ _
    simp [he]

theorem NominationSquare.nomination_mass_cap (Q : NominationSquare) (cap : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (η C : ℝ) (ω : Config)
    (hη : 0 ≤ η) (hscale : (cap : ℝ) ≤ C * κ q hq b)
    (hsmall : (4 * C ^ 2) * η ≤ 1 / 2) :
    (∑ x ∈ Q.rectangle.vertices,
      (Q.nominationTile cap).siteMass q (nominationConstant q hq b η) ω x) ≤ 1 / 2 := by
  apply (Q.nominationTile cap).nominationConstant_cap q hq b η (4 * C ^ 2) ω hη _ hsmall
  change ((Q.choices cap ω).card : ℝ) ≤ (4 * C ^ 2) * κ q hq b ^ 2
  have hc := Q.choices_card_le cap ω
  calc
    _ ≤ (2 * (cap : ℝ)) ^ 2 := by exact_mod_cast hc
    _ ≤ (2 * (C * κ q hq b)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = _ := by ring

end Lorentz.Exposure
