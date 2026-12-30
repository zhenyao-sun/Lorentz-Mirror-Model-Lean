module

public import Lorentz.NominationSquare
public import Lorentz.TiltedRouteJoint

@[expose] public section

namespace Lorentz.Exposure

open Lorentz.Geometry Lorentz.Surgery
open unitInterval

theorem terminalSites_eq_readSites {inside : Finset Vertex} (stub : CutStub inside) (ω : Config) :
    terminalSites stub ω = stub.readSites ω := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hd
    have hk' : k < stub.exitIndex ω := by simpa using hk
    simp only [List.getElem_dropLast, CutStub.trace_getElem]
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk',rfl⟩
  · intro hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have hk' : k < (stub.trace ω).dropLast.length := by
      simpa using Finset.mem_range.mp hk
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨_,List.getElem_mem hk',?_⟩
    simp only [List.getElem_dropLast, CutStub.trace_getElem]

theorem readSites_exists_trace_head {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {x : Vertex} (hx : x ∈ a.readSites ω) :
    ∃ d ∈ a.trace ω, d.head = x := by
  rw [← terminalSites_eq_readSites] at hx
  obtain ⟨d,hd,hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact ⟨d,List.mem_of_mem_dropLast hd,hx⟩

private noncomputable def rectangularFrame : C(Point, ℂ) where
  toFun p := ⟨p.1,p.2⟩
  continuous_toFun := by
    convert Complex.equivRealProdCLM.symm.continuous using 1
    funext p
    apply Complex.ext <;> simp

private theorem rectangularFrame_injective : Function.Injective rectangularFrame :=
  fun _ _ h ↦ Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- The outside endpoint of a window stub is on the exterior side of
the corresponding shifted coordinate line. -/
theorem NominationSquare.window_tail_exterior (Q : NominationSquare) (side : RectSide)
    (a : CutStub Q.rectangle.vertices) (h : Q.inWindow side a) :
    match side with
    | .left => a.dart.tail.toPoint.1 ≤ Q.rectangle.left.level
    | .right => Q.rectangle.right.level ≤ a.dart.tail.toPoint.1
    | .bottom => a.dart.tail.toPoint.2 ≤ Q.rectangle.bottom.level
    | .top => Q.rectangle.top.level ≤ a.dart.tail.toPoint.2 := by
  obtain ⟨t,ht,hSide,_⟩ := h
  have hh := (Q.rectangle.mem_vertices a.dart.head).mp a.head_inside
  change (Q.rectangle.left.level < a.dart.head.toPoint.1 ∧
      a.dart.head.toPoint.1 < Q.rectangle.right.level) ∧
    (Q.rectangle.bottom.level < a.dart.head.toPoint.2 ∧
      a.dart.head.toPoint.2 < Q.rectangle.top.level) at hh
  have hEq := hSide.1
  have h₀ := ht.1
  have h₁ := ht.2
  cases side
  · rw [ShiftedRectangle.sideLine,Q.rectangle.left_axis,Axis.coord_dart_point] at hEq
    change (1-t)*a.dart.tail.toPoint.1 + t*a.dart.head.toPoint.1 = _ at hEq
    by_contra! hn
    nlinarith only [hEq, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hn),
      mul_pos h₀ (sub_pos.mpr hh.1.1)]
  · rw [ShiftedRectangle.sideLine,Q.rectangle.right_axis,Axis.coord_dart_point] at hEq
    change (1-t)*a.dart.tail.toPoint.1 + t*a.dart.head.toPoint.1 = _ at hEq
    by_contra! hn
    nlinarith only [hEq, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hn),
      mul_pos h₀ (sub_pos.mpr hh.1.2)]
  · rw [ShiftedRectangle.sideLine,Q.rectangle.bottom_axis,Axis.coord_dart_point] at hEq
    change (1-t)*a.dart.tail.toPoint.2 + t*a.dart.head.toPoint.2 = _ at hEq
    by_contra! hn
    nlinarith only [hEq, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hn),
      mul_pos h₀ (sub_pos.mpr hh.2.1)]
  · rw [ShiftedRectangle.sideLine,Q.rectangle.top_axis,Axis.coord_dart_point] at hEq
    change (1-t)*a.dart.tail.toPoint.2 + t*a.dart.head.toPoint.2 = _ at hEq
    by_contra! hn
    nlinarith only [hEq, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hn),
      mul_pos h₀ (sub_pos.mpr hh.2.2)]

/-- One inward lattice bond can enter through only one side of the tile. -/
theorem NominationSquare.window_unique (Q : NominationSquare)
    {a : CutStub Q.rectangle.vertices} {s t : RectSide}
    (hs : Q.inWindow s a) (ht : Q.inWindow t a) : s = t := by
  have h₁ := Q.window_tail_exterior s a hs
  have h₂ := Q.window_tail_exterior t a ht
  have hh := (Q.rectangle.mem_vertices a.dart.head).mp a.head_inside
  change (Q.rectangle.left.level < a.dart.head.toPoint.1 ∧
      a.dart.head.toPoint.1 < Q.rectangle.right.level) ∧
    (Q.rectangle.bottom.level < a.dart.head.toPoint.2 ∧
      a.dart.head.toPoint.2 < Q.rectangle.top.level) at hh
  have horiz := Q.rectangle.horizontal_order
  have vert := Q.rectangle.vertical_order
  have hxy : a.dart.tail.toPoint.1 = a.dart.head.toPoint.1 ∨
      a.dart.tail.toPoint.2 = a.dart.head.toPoint.2 := by
    rcases dart_same_x_or_same_y a.dart with h | h
    · exact Or.inl (congrArg (fun z : ℤ ↦ (z : ℝ)) h)
    · exact Or.inr (congrArg (fun z : ℤ ↦ (z : ℝ)) h)
  cases s <;> cases t <;> first
  | rfl
  | simp only at h₁ h₂
    rcases hxy with h | h <;> linarith [hh.1.1,hh.1.2,hh.2.1,hh.2.2]

/-- The two centered tubes in a tile have opposite window endpoints.
The perpendicular coordinate along each path is measured from the tile center,
including the incoming and exiting half-bonds. -/
def NominationSquare.centeredCrossings (Q : NominationSquare) (ω : Config)
    (stub : RectSide → CutStub Q.rectangle.vertices) : Prop :=
  Q.windowPairing ω stub (fun s ↦ match s with
    | .left => .right | .right => .left | .bottom => .top | .top => .bottom) ∧
  (∀ d ∈ (stub .left).trace ω, ∀ t : I,
    |(d.point t).2 - Q.center.2| ≤ Q.size / 80) ∧
  (∀ d ∈ (stub .bottom).trace ω, ∀ t : I,
    |(d.point t).1 - Q.center.1| ≤ Q.size / 80)

/-- A first contact of the actual left and bottom terminal paths provides a
nomination, and all four inward starts reach that same site. -/
theorem NominationSquare.centeredCrossings_choice (Q : NominationSquare) (ω : Config)
    (cap : ℕ) (hcap : Q.longCount ω ≤ 2 * cap)
    (stub : RectSide → CutStub Q.rectangle.vertices) (hcross : Q.centeredCrossings ω stub) :
    ∃ x ∈ Q.choices cap ω, ∀ s, x ∈ (stub s).readSites ω := by
  let mate : RectSide → RectSide := fun s ↦ match s with
    | .left => .right | .right => .left | .bottom => .top | .top => .bottom
  have hw : Q.windowPairing ω stub mate := hcross.1
  have hb (s : RectSide) := Q.window_tail_exterior s (stub s) (hw.2.2.2 s).1
  have hLeft := hb .left
  have hRight := hb .right
  have hBottom := hb .bottom
  have hTop := hb .top
  have hL := (hw.2.2.2 .left).2
  have hB := (hw.2.2.2 .bottom).2
  obtain ⟨contact,hcontact⟩ := tilted_strip_firstContact (stub .left) (stub .bottom)
    ω (stub .right).dart.reverse (stub .top).dart.reverse hL hB
    rectangularFrame rectangularFrame_injective
    (by
      intro d hd t
      simp only [Dart.head_reverse]
      change (stub .left).dart.tail.toPoint.1 < (d.point t).1 ∧
        (d.point t).1 < (stub .right).dart.tail.toPoint.1
      have hs := abs_le.mp (hcross.2.2 d hd t)
      have hwidth := Q.width
      have hp := Q.size_pos
      simp only [NominationSquare.center] at hs
      change (stub .left).dart.tail.toPoint.1 ≤ _ at hLeft
      change Q.rectangle.right.level ≤ (stub .right).dart.tail.toPoint.1 at hRight
      constructor <;> linarith [hs.1,hs.2])
    (by
      intro d hd t
      simp only [Dart.head_reverse]
      change (stub .bottom).dart.tail.toPoint.2 ≤ (d.point t).2 ∧
        (d.point t).2 ≤ (stub .top).dart.tail.toPoint.2
      have hs := abs_le.mp (hcross.2.1 d hd t)
      have hheight := Q.height
      have hp := Q.size_pos
      simp only [NominationSquare.center] at hs
      change (stub .bottom).dart.tail.toPoint.2 ≤ _ at hBottom
      change Q.rectangle.top.level ≤ (stub .top).dart.tail.toPoint.2 at hTop
      constructor <;> linarith [hs.1,hs.2])
  rw [terminalSites_eq_readSites] at hcontact
  have hr := firstContact_mem_readSites (stub .left) (stub .bottom) ω contact hcontact
  have hx := (stub .left).readSites_subset ω hr.1
  obtain ⟨dl,hdl,hel⟩ := readSites_exists_trace_head (stub .left) ω hr.1
  obtain ⟨db,hdb,heb⟩ := readSites_exists_trace_head (stub .bottom) ω hr.2
  have hy : |contact.site.toPoint.2 - Q.center.2| ≤ Q.size / 80 := by
    simpa [Dart.point,hel] using hcross.2.1 dl hdl 1
  have hx' : |contact.site.toPoint.1 - Q.center.1| ≤ Q.size / 80 := by
    simpa [Dart.point,heb] using hcross.2.2 db hdb 1
  have hdist : dist Q.center contact.site.toPoint ≤ Q.size / 20 := by
    rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    exact ⟨hx'.trans (by linarith [Q.size_pos]), hy.trans (by linarith [Q.size_pos])⟩
  refine ⟨contact.site,(Q.mem_choices cap ω _).mpr
    ⟨hx,hdist,hcap,stub,mate,hw,.bottom,by decide,by decide,contact,rfl,hcontact⟩,?_⟩
  intro s
  cases s with
  | left => exact hr.1
  | bottom => exact hr.2
  | right => exact (Q.windowPairing_otherEnd hw .left) ▸ readSites_otherEnd_mem (stub .left) ω contact.site hr.1
  | top => exact (Q.windowPairing_otherEnd hw .bottom) ▸ readSites_otherEnd_mem (stub .bottom) ω contact.site hr.2

private instance : Fintype RectSide where
  elems := {.left,.right,.bottom,.top}
  complete s := by cases s <;> simp

/-- The four incoming directions at one common site recover the entire
quadruple, with each stub assigned to its physical window. -/
theorem NominationSquare.windowQuadruple_eq_of_common_site (Q : NominationSquare)
    (ω : Config) (x : Vertex) {a b : RectSide → CutStub Q.rectangle.vertices}
    (hb : Function.Injective b)
    (hWa : ∀ s, Q.inWindow s (a s)) (hWb : ∀ s, Q.inWindow s (b s))
    (hRa : ∀ s, x ∈ (a s).readSites ω) (hRb : ∀ s, x ∈ (b s).readSites ω) : a = b := by
  classical
  have arrival (c : CutStub Q.rectangle.vertices) (h : x ∈ c.readSites ω) :
      ∃ k : ℕ, k < c.exitIndex ω ∧ ((successor ω)^[k] c.dart).head = x := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    exact ⟨k,Finset.mem_range.mp hk,he⟩
  choose i hi using fun s ↦ arrival (a s) (hRa s)
  choose j hj using fun s ↦ arrival (b s) (hRb s)
  let da (s : RectSide) := ((successor ω)^[i s] (a s).dart)
  let db (s : RectSide) := ((successor ω)^[j s] (b s).dart)
  have same_dart {e f : Dart} (hh : e.head = f.head) (hd : e.direction = f.direction) : e = f := by
    have hr : e.reverse = f.reverse := Dart.ext hh (congrArg Direction.opposite hd)
    simpa only [Dart.reverse_reverse] using congrArg Dart.reverse hr
  have hda (s : RectSide) : recoverLocalStub Q.rectangle.vertices ω (da s) = some (a s) :=
    recoverLocalStub_eq ω (a s) (hi s).1.le
  have hdb (s : RectSide) : recoverLocalStub Q.rectangle.vertices ω (db s) = some (b s) :=
    recoverLocalStub_eq ω (b s) (hj s).1.le
  have hinj : Function.Injective (fun s ↦ (db s).direction) := by
    intro s t h
    have he : db s = db t := same_dart ((hj s).2.trans (hj t).2.symm) h
    exact hb (Option.some.inj ((hdb s).symm.trans ((congrArg
      (recoverLocalStub Q.rectangle.vertices ω) he).trans (hdb t))))
  have hsurj : Function.Surjective (fun s ↦ (db s).direction) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,by decide⟩).2
  funext s
  obtain ⟨t,ht⟩ := hsurj (da s).direction
  have hh : da s = db t := same_dart ((hi s).2.trans (hj t).2.symm) ht.symm
  have he : a s = b t := Option.some.inj ((hda s).symm.trans ((congrArg
    (recoverLocalStub Q.rectangle.vertices ω) hh).trans (hdb t)))
  have hst : s = t := Q.window_unique (hWa s) (he.symm ▸ hWb t)
  simpa only [hst] using he

/-- Every pair from the centered horizontal and vertical terminal families
gives a distinct choice whose four window arms reach the common site. -/
theorem NominationSquare.centeredCrossing_pairs_card_le (Q : NominationSquare) (ω : Config)
    (cap : ℕ) (hcap : Q.longCount ω ≤ 2 * cap)
    (horizontal vertical : Finset (CutStub Q.rectangle.vertices))
    (hcross : ∀ a ∈ horizontal, ∀ b ∈ vertical, ∃ stub : RectSide → CutStub Q.rectangle.vertices,
      stub .left = a ∧ stub .bottom = b ∧ Q.centeredCrossings ω stub) :
    ∃ choices : Finset Vertex, choices ⊆ Q.choices cap ω ∧
      horizontal.card * vertical.card ≤ choices.card ∧
      ∀ x ∈ choices, ∃ stub : RectSide → CutStub Q.rectangle.vertices,
        Q.centeredCrossings ω stub ∧ ∀ s, x ∈ (stub s).readSites ω := by
  classical
  let pairs := horizontal ×ˢ vertical
  have witness (p : pairs) : ∃ (stub : RectSide → CutStub Q.rectangle.vertices) (x : Vertex),
      stub .left = p.val.1 ∧ stub .bottom = p.val.2 ∧ Q.centeredCrossings ω stub ∧
      x ∈ Q.choices cap ω ∧ ∀ s, x ∈ (stub s).readSites ω := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp p.property
    obtain ⟨stub,hL,hB,hw⟩ := hcross p.val.1 ha p.val.2 hb
    obtain ⟨x,hx,hr⟩ := Q.centeredCrossings_choice ω cap hcap stub hw
    exact ⟨stub,x,hL,hB,hw,hx,hr⟩
  choose stub hit h using witness
  have hinj : Function.Injective hit := by
    intro p q he
    have hp := (h p).2.2.1.1
    have hq := (h q).2.2.1.1
    have hr := Q.windowQuadruple_eq_of_common_site ω (hit p) hq.1
      (fun s ↦ (hp.2.2.2 s).1) (fun s ↦ (hq.2.2.2 s).1)
      (h p).2.2.2.2 (he.symm ▸ (h q).2.2.2.2)
    exact Subtype.ext (Prod.ext
      ((h p).1.symm.trans ((congrFun hr .left).trans (h q).1))
      ((h p).2.1.symm.trans ((congrFun hr .bottom).trans (h q).2.1)))
  refine ⟨pairs.attach.image hit,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact (h p).2.2.2.1
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
    exact (Finset.card_product _ _).ge
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨stub p,(h p).2.2.1,(h p).2.2.2.2⟩

end Lorentz.Exposure
