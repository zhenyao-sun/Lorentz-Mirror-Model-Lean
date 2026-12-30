module

public import Lorentz.ThreeStripRoute
public import Lorentz.GridReturnCounts

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery unitInterval

def latticeBox (xmin xmax ymin ymax : ℤ) : Finset Vertex :=
  Finset.Icc xmin xmax ×ˢ Finset.Icc ymin ymax

@[simp] theorem mem_latticeBox (v : Vertex) (xmin xmax ymin ymax : ℤ) :
    v ∈ latticeBox xmin xmax ymin ymax ↔
      xmin ≤ v.1 ∧ v.1 ≤ xmax ∧ ymin ≤ v.2 ∧ v.2 ≤ ymax := by
  simp [latticeBox, and_assoc]

/-- The discrete left leg, horizontal connector, and right leg use the
common scale `s = 16*m` and have disjoint short end windows. -/
def lowerULeft (x y m : ℤ) : Finset Vertex := latticeBox (x-89*m) (x-87*m) (y+1) (y+90*m)
def lowerUCenter (x y m : ℤ) : Finset Vertex := latticeBox (x-90*m) (x+90*m) (y+87*m) (y+89*m)
def lowerURight (x y m : ℤ) : Finset Vertex := latticeBox (x+87*m) (x+89*m) (y+1) (y+91*m)
def lowerUCut (x y m : ℤ) : Finset Vertex := (lowerULeft x y m ∪ lowerUCenter x y m) ∪ lowerURight x y m

theorem terminal_vertices_of_endpoints {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (last : Dart) (hlast : (a.trace ω).getLast? = some last) (P : Vertex → Prop)
    (hin : ∀ v ∈ inside, P v) (hstart : P a.dart.tail) (hfinish : P last.head) :
    ∀ d ∈ a.trace ω, P d.tail ∧ P d.head := by
  intro d hd
  obtain ⟨k,hk,h⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at h
  have hk' : k ≤ a.exitIndex ω := by simpa using hk
  constructor
  · by_cases hzero : k = 0
    · rw [hzero,iterate_zero_apply] at h
      rwa [← h]
    · exact hin _ (h ▸ Lorentz.Surgery.CutStub.iterate_tail_inside a ω k (Nat.pos_of_ne_zero hzero) hk')
  · by_cases hlastIndex : k = a.exitIndex ω
    · have hl : (a.trace ω)[a.exitIndex ω]'(by simp) = last := by
        rwa [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by simp), Option.some.injEq] at hlast
      rw [a.trace_getElem] at hl
      rw [← h,hlastIndex,hl]
      exact hfinish
    · exact hin _ (h ▸ a.head_before_exitIndex ω (lt_of_le_of_ne hk' hlastIndex))

/-- Actual numerical port information for the three axial strip crossings.
The port bounds fix both separated ends of each strip and its orientation. -/
structure LowerUCrossings (x y m : ℤ) (ω : Config) where
  left : CutStub (lowerULeft x y m)
  center : CutStub (lowerUCenter x y m)
  right : CutStub (lowerURight x y m)
  lEnd : Dart
  cEnd : Dart
  rEnd : Dart
  lLast : (left.trace ω).getLast? = some lEnd
  cLast : (center.trace ω).getLast? = some cEnd
  rLast : (right.trace ω).getLast? = some rEnd
  lStart : x-89*m ≤ left.dart.tail.1 ∧ left.dart.tail.1 ≤ x-87*m ∧ left.dart.tail.2 = y
  lFinish : x-89*m ≤ lEnd.head.1 ∧ lEnd.head.1 ≤ x-87*m ∧ lEnd.head.2 = y+90*m+1
  cStart : center.dart.tail.1 = x-90*m-1 ∧ y+87*m ≤ center.dart.tail.2 ∧ center.dart.tail.2 ≤ y+89*m
  cFinish : cEnd.head.1 = x+90*m+1 ∧ y+87*m ≤ cEnd.head.2 ∧ cEnd.head.2 ≤ y+89*m
  rStart : x+87*m ≤ right.dart.tail.1 ∧ right.dart.tail.1 ≤ x+89*m ∧ right.dart.tail.2 = y+91*m+1
  rFinish : x+87*m ≤ rEnd.head.1 ∧ rEnd.head.1 ≤ x+89*m ∧ rEnd.head.2 = y

theorem lowerULeftSub (x y m : ℤ) : lowerULeft x y m ⊆ lowerUCut x y m :=
  Finset.subset_union_left.trans Finset.subset_union_left
theorem lowerUCenterSub (x y m : ℤ) : lowerUCenter x y m ⊆ lowerUCut x y m :=
  Finset.subset_union_right.trans Finset.subset_union_left
theorem lowerURightSub (x y m : ℤ) : lowerURight x y m ⊆ lowerUCut x y m := Finset.subset_union_right

theorem lowerULeft_outside {x y m : ℤ} (hm : 0 < m) (v : Vertex)
    (hx : x-89*m ≤ v.1 ∧ v.1 ≤ x-87*m) (hy : v.2 = y ∨ v.2 = y+90*m+1) :
    v ∉ lowerUCut x y m := by
  simp [lowerUCut, lowerULeft, lowerUCenter, lowerURight]
  omega

theorem lowerUCenter_outside {x y m : ℤ} (_hm : 0 < m) (v : Vertex)
    (hx : v.1 = x-90*m-1 ∨ v.1 = x+90*m+1) : v ∉ lowerUCut x y m := by
  simp [lowerUCut, lowerULeft, lowerUCenter, lowerURight]
  omega

theorem lowerURight_outside {x y m : ℤ} (hm : 0 < m) (v : Vertex)
    (hx : x+87*m ≤ v.1 ∧ v.1 ≤ x+89*m) (hy : v.2 = y ∨ v.2 = y+91*m+1) :
    v ∉ lowerUCut x y m := by
  simp [lowerUCut, lowerULeft, lowerUCenter, lowerURight]
  omega

noncomputable def lowerUFrame₁ : C(Point, ℂ) :=
  ⟨fun p ↦ ⟨p.2,p.1⟩, Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : Point ↦ (p.2,p.1)) from by fun_prop)⟩

noncomputable def lowerUFrame₂ : C(Point, ℂ) :=
  ⟨fun p ↦ ⟨p.1,-p.2⟩, Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : Point ↦ (p.1,-p.2)) from by fun_prop)⟩

theorem lowerUFrame₁_injective : Function.Injective lowerUFrame₁ := by
  intro a b h
  exact Prod.ext (congrArg Complex.im h) (congrArg Complex.re h)

theorem lowerUFrame₂_injective : Function.Injective lowerUFrame₂ := by
  intro a b h
  exact Prod.ext (congrArg Complex.re h) (neg_injective (congrArg Complex.im h))

theorem dart_point_bounds (d : Dart) (t : I) (a b c e : ℤ)
    (hx : a ≤ d.tail.1 ∧ d.tail.1 ≤ b ∧ a ≤ d.head.1 ∧ d.head.1 ≤ b)
    (hy : c ≤ d.tail.2 ∧ d.tail.2 ≤ e ∧ c ≤ d.head.2 ∧ d.head.2 ≤ e) :
    (a : ℝ) ≤ (d.point t).1 ∧ (d.point t).1 ≤ b ∧ (c : ℝ) ≤ (d.point t).2 ∧ (d.point t).2 ≤ e := by
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  have h (lo hi p q : ℤ) (hp : lo ≤ p ∧ p ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) :
      (lo : ℝ) ≤ (1-(t:ℝ))*p + (t:ℝ)*q ∧ (1-(t:ℝ))*p + (t:ℝ)*q ≤ hi := by
    obtain ⟨ha,hb⟩ : (lo : ℝ) ≤ p ∧ (p : ℝ) ≤ hi := by exact_mod_cast hp
    obtain ⟨hc,hd⟩ : (lo : ℝ) ≤ q ∧ (q : ℝ) ≤ hi := by exact_mod_cast hq
    exact ⟨by nlinarith [mul_nonneg h₁ (sub_nonneg.mpr ha), mul_nonneg h₀ (sub_nonneg.mpr hc)],
      by nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hb), mul_nonneg h₀ (sub_nonneg.mpr hd)]⟩
  have hX := h a b d.tail.1 d.head.1 ⟨hx.1,hx.2.1⟩ hx.2.2
  have hY := h c e d.tail.2 d.head.2 ⟨hy.1,hy.2.1⟩ hy.2.2
  exact ⟨hX.1,hX.2,hY.1,hY.2⟩

/-- The common-cut realization of the three axial terminal crossings. -/
structure LowerUJoint {x y m : ℤ} {ω : Config} (A : LowerUCrossings x y m ω) where
  left : CutStub (lowerUCut x y m)
  center : CutStub (lowerUCut x y m)
  right : CutStub (lowerUCut x y m)
  firstDart : left.dart = A.left.dart
  centerDart : center.dart = A.center.dart
  lastDart : right.dart = A.right.dart
  joint : ThreeStripContact lowerUFrame₁ lowerUFrame₂ ω left center right
  ends : joint.thirdLast = A.rEnd ∧ joint.joint.leftLast = A.lEnd ∧ joint.joint.rightLast = A.cEnd
  inTube : ∀ d, (d ∈ left.trace ω ∨ d ∈ center.trace ω ∨ d ∈ right.trace ω) →
    supportTube (16 * (m : ℝ)) (d.point (1/2) - ((x : ℝ) + 1/2, (y : ℝ)))

/-- The fixed axial U-template has all bracketing and disjointness certificates
needed for the actual three-strip weighted switch. -/
noncomputable def LowerUCrossings.contact {x y m : ℤ} {ω : Config}
    (A : LowerUCrossings x y m ω) (hm : 0 < m) : LowerUJoint A := by
  let L := liftCutStub (lowerULeftSub x y m) A.left
    (lowerULeft_outside hm _ ⟨A.lStart.1,A.lStart.2.1⟩ (Or.inl A.lStart.2.2))
  let C := liftCutStub (lowerUCenterSub x y m) A.center (lowerUCenter_outside hm _ (Or.inl A.cStart.1))
  let R := liftCutStub (lowerURightSub x y m) A.right
    (lowerURight_outside hm _ ⟨A.rStart.1,A.rStart.2.1⟩ (Or.inr A.rStart.2.2))
  have hL : L.trace ω = A.left.trace ω := liftCutStub_trace_eq _ _ _ _ _ A.lLast
    (lowerULeft_outside hm _ ⟨A.lFinish.1,A.lFinish.2.1⟩ (Or.inr A.lFinish.2.2))
  have hC : C.trace ω = A.center.trace ω := liftCutStub_trace_eq _ _ _ _ _ A.cLast
    (lowerUCenter_outside hm _ (Or.inr A.cFinish.1))
  have hR : R.trace ω = A.right.trace ω := liftCutStub_trace_eq _ _ _ _ _ A.rLast
    (lowerURight_outside hm _ ⟨A.rFinish.1,A.rFinish.2.1⟩ (Or.inl A.rFinish.2.2))
  have hL' : (L.trace ω).getLast? = some A.lEnd := hL.symm ▸ A.lLast
  have hC' : (C.trace ω).getLast? = some A.cEnd := hC.symm ▸ A.cLast
  have hR' : (R.trace ω).getLast? = some A.rEnd := hR.symm ▸ A.rLast
  have hl (d) (hd : d ∈ L.trace ω) (t : I) :
      ((x-89*m : ℤ) : ℝ) ≤ (d.point t).1 ∧ (d.point t).1 ≤ ((x-87*m : ℤ) : ℝ) ∧
      (y : ℝ) ≤ (d.point t).2 ∧ (d.point t).2 ≤ ((y+90*m+1 : ℤ) : ℝ) := by
    let P (v : Vertex) := x-89*m ≤ v.1 ∧ v.1 ≤ x-87*m ∧ y ≤ v.2 ∧ v.2 ≤ y+90*m+1
    have hi (v) (hv : v ∈ lowerULeft x y m) : P v := by
      simp [lowerULeft] at hv
      dsimp [P]
      omega
    have hst : P A.left.dart.tail := by dsimp [P]; have h := A.lStart; omega
    have he : P A.lEnd.head := by dsimp [P]; have h := A.lFinish; omega
    obtain ⟨ha,hb⟩ := terminal_vertices_of_endpoints A.left ω A.lEnd A.lLast P hi hst he d (hL ▸ hd)
    exact dart_point_bounds d t _ _ _ _ ⟨ha.1,ha.2.1,hb.1,hb.2.1⟩ ⟨ha.2.2.1,ha.2.2.2,hb.2.2⟩
  have hc (d) (hd : d ∈ C.trace ω) (t : I) :
      ((x-90*m-1 : ℤ) : ℝ) ≤ (d.point t).1 ∧ (d.point t).1 ≤ ((x+90*m+1 : ℤ) : ℝ) ∧
      ((y+87*m : ℤ) : ℝ) ≤ (d.point t).2 ∧ (d.point t).2 ≤ ((y+89*m : ℤ) : ℝ) := by
    let P (v : Vertex) := x-90*m-1 ≤ v.1 ∧ v.1 ≤ x+90*m+1 ∧ y+87*m ≤ v.2 ∧ v.2 ≤ y+89*m
    have hi (v) (hv : v ∈ lowerUCenter x y m) : P v := by
      simp [lowerUCenter] at hv
      dsimp [P]
      omega
    have hst : P A.center.dart.tail := by dsimp [P]; have h := A.cStart; omega
    have he : P A.cEnd.head := by dsimp [P]; have h := A.cFinish; omega
    obtain ⟨ha,hb⟩ := terminal_vertices_of_endpoints A.center ω A.cEnd A.cLast P hi hst he d (hC ▸ hd)
    exact dart_point_bounds d t _ _ _ _ ⟨ha.1,ha.2.1,hb.1,hb.2.1⟩ ⟨ha.2.2.1,ha.2.2.2,hb.2.2⟩
  have hr (d) (hd : d ∈ R.trace ω) (t : I) :
      ((x+87*m : ℤ) : ℝ) ≤ (d.point t).1 ∧ (d.point t).1 ≤ ((x+89*m : ℤ) : ℝ) ∧
      (y : ℝ) ≤ (d.point t).2 ∧ (d.point t).2 ≤ ((y+91*m+1 : ℤ) : ℝ) := by
    let P (v : Vertex) := x+87*m ≤ v.1 ∧ v.1 ≤ x+89*m ∧ y ≤ v.2 ∧ v.2 ≤ y+91*m+1
    have hi (v) (hv : v ∈ lowerURight x y m) : P v := by
      simp [lowerURight] at hv
      dsimp [P]
      omega
    have hst : P A.right.dart.tail := by dsimp [P]; have h := A.rStart; omega
    have he : P A.rEnd.head := by dsimp [P]; have h := A.rFinish; omega
    obtain ⟨ha,hb⟩ := terminal_vertices_of_endpoints A.right ω A.rEnd A.rLast P hi hst he d (hR ▸ hd)
    exact dart_point_bounds d t _ _ _ _ ⟨ha.1,ha.2.1,hb.1,hb.2.1⟩ ⟨ha.2.2.1,ha.2.2.2,hb.2.2⟩
  have hBm : (0 : ℝ) < m := by exact_mod_cast hm
  have hLC : Disjoint (TraceSegment.support (L.trace ω)) (TraceSegment.support (C.trace ω)) := by
    apply terminalSupports_disjoint ω L C
    · intro h
      have hx := congrArg (fun d : CutStub (lowerUCut x y m) ↦ d.dart.tail.1) h
      change A.left.dart.tail.1 = A.center.dart.tail.1 at hx
      have ha := A.lStart.1
      rw [hx, A.cStart.1] at ha
      omega
    · intro h
      have hx := congrArg CutStub.dart h
      rw [reverseStub_dart_of_last C ω A.cEnd hC'] at hx
      have hx' : A.left.dart.tail.1 = A.cEnd.head.1 := congrArg (fun d : Dart ↦ d.tail.1) hx
      have ha := A.lStart.2.1
      rw [hx', A.cFinish.1] at ha
      omega
  have hLR : Disjoint (TraceSegment.support (L.trace ω)) (TraceSegment.support (R.trace ω)) := by
    apply terminalSupports_disjoint ω L R
    · intro h
      have hx := congrArg (fun d : CutStub (lowerUCut x y m) ↦ d.dart.tail.1) h
      change A.left.dart.tail.1 = A.right.dart.tail.1 at hx
      have ha := A.lStart.2.1
      have hb := A.rStart.1
      omega
    · intro h
      have hx := congrArg CutStub.dart h
      rw [reverseStub_dart_of_last R ω A.rEnd hR'] at hx
      have hx' : A.left.dart.tail.1 = A.rEnd.head.1 := congrArg (fun d : Dart ↦ d.tail.1) hx
      have ha := A.lStart.2.1
      have hb := A.rFinish.1
      omega
  have hCR : Disjoint (TraceSegment.support (C.trace ω)) (TraceSegment.support (R.trace ω)) := by
    apply terminalSupports_disjoint ω C R
    · intro h
      have hx := congrArg (fun d : CutStub (lowerUCut x y m) ↦ d.dart.tail.1) h
      change A.center.dart.tail.1 = A.right.dart.tail.1 at hx
      have ha := A.cStart.1
      have hb := A.rStart.1
      omega
    · intro h
      have hx := congrArg CutStub.dart h
      rw [reverseStub_dart_of_last R ω A.rEnd hR'] at hx
      have hx' : A.center.dart.tail.1 = A.rEnd.head.1 := congrArg (fun d : Dart ↦ d.tail.1) hx
      have ha := A.cStart.1
      have hb := A.rFinish.1
      omega
  let hJoint : ThreeStripContact lowerUFrame₁ lowerUFrame₂ ω L C R := by
    refine ⟨⟨A.lEnd,A.cEnd,hL',hC',?_,?_,hLC⟩,A.rEnd,hR',hLR,hCR,?_,?_⟩
    · intro d hd t
      change (A.left.dart.tail.2 : ℝ) < (d.point t).2 ∧ (d.point t).2 < (A.lEnd.head.2 : ℝ)
      have h := (hc d hd t).2.2
      push_cast at h
      rw [A.lStart.2.2, A.lFinish.2.2]
      push_cast
      constructor <;> linarith [h.1,h.2]
    · intro d hd t
      change (A.center.dart.tail.1 : ℝ) ≤ (d.point t).1 ∧ (d.point t).1 ≤ (A.cEnd.head.1 : ℝ)
      have h := hl d hd t
      push_cast at h
      rw [A.cStart.1, A.cFinish.1]
      push_cast
      exact ⟨by linarith [h.1], by linarith [h.2.1]⟩
    · intro d hd t
      change (A.left.dart.tail.1 : ℝ) < (d.point t).1 ∧ (d.point t).1 < (A.cEnd.head.1 : ℝ)
      have h := hr d hd t
      have ha : (A.left.dart.tail.1 : ℝ) ≤ (x : ℝ) - 87 * m := by exact_mod_cast A.lStart.2.1
      push_cast at h
      rw [A.cFinish.1]
      push_cast
      exact ⟨by linarith [h.1], by linarith [h.2.1]⟩
    · intro d hd t
      change -((A.right.dart.tail.2 : ℤ) : ℝ) ≤ -(d.point t).2 ∧ -(d.point t).2 ≤ -(A.rEnd.head.2 : ℝ)
      rw [A.rStart.2.2, A.rFinish.2.2]
      push_cast
      rcases hd with hd | hd
      · have h := (hl d hd t).2.2
        push_cast at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · have h := (hc d hd t).2.2
        push_cast at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩

  refine ⟨L,C,R,rfl,rfl,rfl,hJoint,⟨rfl,rfl,rfl⟩,?_⟩
  intro d hd
  let t : I := ⟨1/2, by norm_num⟩
  have hmp : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  change supportTube (16*(m:ℝ)) (d.point t - ((x:ℝ)+1/2,(y:ℝ)))
  rcases hd with hd | hd | hd
  · have hb := hl d hd t
    push_cast at hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
    apply Or.inl
    change |(d.point t).1 - ((x:ℝ)+1/2) + 11*(16*(m:ℝ))/2| ≤ 16*(m:ℝ)/4 ∧
      -(16*(m:ℝ))/4 ≤ (d.point t).2 - y ∧ (d.point t).2 - y ≤ 23*(16*(m:ℝ))/4
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · have hb := hc d hd t
    push_cast at hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
    apply Or.inr
    apply Or.inr
    change |(d.point t).1 - ((x:ℝ)+1/2)| ≤ 23*(16*(m:ℝ))/4 ∧
      |(d.point t).2 - y - 11*(16*(m:ℝ))/2| ≤ 16*(m:ℝ)/4
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · have hb := hr d hd t
    push_cast at hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
    apply Or.inr
    apply Or.inl
    change |(d.point t).1 - ((x:ℝ)+1/2) - 11*(16*(m:ℝ))/2| ≤ 16*(m:ℝ)/4 ∧
      -(16*(m:ℝ))/4 ≤ (d.point t).2 - y ∧ (d.point t).2 - y ≤ 23*(16*(m:ℝ))/4
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- A finite supporting-line cut containing all three strip windows. -/
def lowerUWindow (x y m : ℤ) : Finset Vertex :=
  latticeBox (x-90*m) (x+90*m) (y+1) (y+91*m)

theorem lowerUCut_subset_lowerUWindow {x y m : ℤ} (hm : 0 < m) :
    lowerUCut x y m ⊆ lowerUWindow x y m := by
  intro v hv
  simp [lowerUCut, lowerULeft, lowerUCenter, lowerURight, lowerUWindow] at hv ⊢
  omega

theorem lowerUWindow_above_line {x y m : ℤ} {v : Vertex} (h : v ∈ lowerUWindow x y m) :
    y < v.2 := by
  have hv := ((mem_latticeBox v _ _ _ _).mp h).2.2.1
  omega

private theorem spanTest_of_horizontal_end_separation {inside : Finset Vertex}
    (a : CutStub inside) (ω : Config) (e : Dart) (he : (a.trace ω).getLast? = some e)
    (r : ℝ) (hr : 0 ≤ r) (hx : r ≤ |(e.head.1 : ℝ) - a.dart.tail.1|) :
    LocalCounts.spanTest Set.univ r (a.trace ω) := by
  have ha : a.dart ∈ a.trace ω := List.mem_of_head? (terminal_head?_eq a ω)
  have hb : e ∈ a.trace ω := List.mem_of_getLast? he
  refine ⟨a.dart.tail.toPoint,⟨Set.mem_univ _,a.dart,ha,0,by norm_num,by simp [Dart.point]⟩,
    e.head.toPoint,⟨Set.mem_univ _,e,hb,1,by norm_num,by simp [Dart.point]⟩,?_⟩
  unfold euclideanDistance
  apply (Real.le_sqrt hr (by positivity)).mpr
  have hsq := pow_le_pow_left₀ hr hx 2
  rw [sq_abs] at hsq
  change r^2 ≤ ((a.dart.tail.1 : ℝ) - e.head.1)^2 + ((a.dart.tail.2 : ℝ) - e.head.2)^2
  nlinarith [sq_nonneg ((a.dart.tail.2 : ℝ) - e.head.2)]

/-- The two physical switches in the fixed lower U-template produce an actual
terminal in `lowerReturnStarts`, with both leftover starts available to the inverse. -/
theorem lowerU_switch {ω : Config} (near : Vertex) (m : ℕ) (hm : 0 < m)
    (A : LowerUCrossings (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ω)
    {inside : Finset Vertex}
    (hsub : lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*m) < z.2) :
    let J := A.contact (show (0 : ℤ) < m by exact_mod_cast hm)
    ∃ a ∈ inside, ∃ b ∈ inside, ∃ p₁ p₂ : Pairing,
      let out := switch (switch ω a p₁) b p₂
      (∃ ret ∈ lowerReturnStarts inside near (16*m) out, ret.dart = A.left.dart) ∧
      ω ∈ threeStripCandidates J.left J.center J.right out ∧
      LocalCounts.spanTest Set.univ (m : ℝ) (J.center.trace out) ∧
      LocalCounts.spanTest Set.univ (m : ℝ) (J.right.trace out) := by
  classical
  let s := 16*m
  let x : ℤ := supportingTangentIndex near.1 s * (s : ℤ)
  let y := lowerSupportRow near.2 s
  let J := A.contact (show (0 : ℤ) < m by exact_mod_cast hm)
  have hOrigin : lowerSupportOrigin near s = ((x : ℝ) + 1/2,(y : ℝ)) := rfl
  obtain ⟨a,ha,b,hb,p₁,p₂,hFirst,hCenter,hRight,hDarts,hInv⟩ := three_strip_route_switch
    J.left J.center J.right ω lowerUFrame₁ lowerUFrame₂ lowerUFrame₁_injective lowerUFrame₂_injective
    J.joint.joint J.joint.thirdLast J.joint.thirdEnds J.joint.firstThird J.joint.secondThird
    J.joint.horizontal J.joint.vertical
  let out := switch (switch ω a p₁) b p₂
  have hFirst' : (J.left.trace out).getLast? = some A.rEnd := by rwa [J.ends.1] at hFirst
  have htail : J.left.dart.tail ∉ inside := by
    intro h
    have h' := hline _ h
    rw [J.firstDart, A.lStart.2.2] at h'
    exact (lt_irrefl _) h'
  have hhead : A.rEnd.head ∉ inside := by
    intro h
    have h' := hline _ h
    rw [A.rFinish.2.2] at h'
    exact (lt_irrefl _) h'
  let ret := liftCutStub hsub J.left htail
  have hTrace : ret.trace out = J.left.trace out := liftCutStub_trace_eq _ _ _ _ _ hFirst' hhead
  have hCenter' : (J.center.trace out).getLast? = some A.lEnd := by rwa [J.ends.2.1] at hCenter
  have hRight' : (J.right.trace out).getLast? = some A.cEnd := by rwa [J.ends.2.2] at hRight
  have hCSpan : LocalCounts.spanTest Set.univ (m : ℝ) (J.center.trace out) := by
    apply spanTest_of_horizontal_end_separation J.center out A.lEnd hCenter' _ (Nat.cast_nonneg _)
    rw [J.centerDart, A.cStart.1]
    change (m : ℝ) ≤ |(A.lEnd.head.1 : ℝ) - ((x-90*(m:ℤ)-1 : ℤ) : ℝ)|
    have h : (x : ℝ)-89*m ≤ (A.lEnd.head.1 : ℝ) := by exact_mod_cast A.lFinish.1
    have hcast : (((x-90*(m:ℤ)-1 : ℤ) : ℝ)) = (x : ℝ)-90*m-1 := by push_cast; rfl
    rw [hcast]
    exact (show (m : ℝ) ≤ (A.lEnd.head.1 : ℝ) - ((x : ℝ) - 90 * m - 1) by linarith).trans (le_abs_self _)
  have hRSpan : LocalCounts.spanTest Set.univ (m : ℝ) (J.right.trace out) := by
    apply spanTest_of_horizontal_end_separation J.right out A.cEnd hRight' _ (Nat.cast_nonneg _)
    rw [J.lastDart, A.cFinish.1]
    change (m : ℝ) ≤ |((x+90*(m:ℤ)+1 : ℤ) : ℝ) - (A.right.dart.tail.1 : ℝ)|
    have h : (A.right.dart.tail.1 : ℝ) ≤ (x : ℝ)+89*m := by exact_mod_cast A.rStart.2.1
    have hcast : (((x+90*(m:ℤ)+1 : ℤ) : ℝ)) = (x : ℝ)+90*m+1 := by push_cast; rfl
    rw [hcast]
    exact (show (m : ℝ) ≤ (x : ℝ)+90*m+1-(A.right.dart.tail.1 : ℝ) by linarith).trans (le_abs_self _)
  refine ⟨a, hsub ha, b, hsub hb, p₁, p₂, ⟨ret, ?_, J.firstDart⟩, hInv,hCSpan,hRSpan⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ret.dart, A.rEnd, terminal_head?_eq ret out, hTrace.symm ▸ hFirst', ?_,
    A.rFinish.2.2, ?_, ?_, ?_⟩
  · change J.left.dart.tail.2 = _
    rw [J.firstDart, A.lStart.2.2]
  · change |(J.left.dart.tail.1 : ℝ) - tangentCenter near.1 s + 11*(s:ℝ)/2| ≤ (s:ℝ)/2
    rw [J.firstDart]
    change |(A.left.dart.tail.1 : ℝ) - ((x:ℝ)+1/2) + 11*(s:ℝ)/2| ≤ (s:ℝ)/2
    have h₁ : (x : ℝ)-89*m ≤ A.left.dart.tail.1 := by exact_mod_cast A.lStart.1
    have h₂ : (A.left.dart.tail.1 : ℝ) ≤ (x : ℝ)-87*m := by exact_mod_cast A.lStart.2.1
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [s]
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |(A.rEnd.head.1 : ℝ) - ((x:ℝ)+1/2) - 11*(s:ℝ)/2| ≤ (s:ℝ)/2
    have h₁ : (x : ℝ)+87*m ≤ A.rEnd.head.1 := by exact_mod_cast A.rFinish.1
    have h₂ : (A.rEnd.head.1 : ℝ) ≤ (x : ℝ)+89*m := by exact_mod_cast A.rFinish.2.1
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [s]
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro d hd
    have ht := J.inTube d (hDarts d (hTrace ▸ hd))
    change supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)
    rw [hOrigin]
    simpa only [s, x, y, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] using ht

end Lorentz.Geometry
