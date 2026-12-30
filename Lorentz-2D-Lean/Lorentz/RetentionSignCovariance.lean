module

public import Lorentz.RetentionCrossingSum

@[expose] public section

namespace Lorentz.Geometry

open Function

theorem translated_dart_head (v : Vertex) (e : Dart) :
    (e.translate v).head = e.head + v := by
  simp only [Dart.translate, Dart.head]
  abel

theorem translated_dart_reverse (v : Vertex) (e : Dart) :
    (e.translate v).reverse = e.reverse.translate v :=
  Dart.ext (translated_dart_head v e) rfl

theorem translated_dart_injective (v : Vertex) : Injective (Dart.translate v) := by
  intro e f h
  exact Dart.ext (add_right_cancel (congrArg Dart.tail h)) (by simpa [Dart.translate] using congrArg Dart.direction h)

theorem translated_dart_bond_eq_iff (v : Vertex) (e f : Dart) :
    (e.translate v).bond = (f.translate v).bond ↔ e.bond = f.bond := by
  simp only [Dart.bond_eq_iff, translated_dart_reverse,
    (translated_dart_injective v).eq_iff]

theorem EdgeWalk.translate_walk {a b : Vertex} {l : List Dart}
    (w : EdgeWalk a l b) (v : Vertex) : EdgeWalk (a+v) (l.map (Dart.translate v)) (b+v) := by
  induction w with
  | nil => exact EdgeWalk.nil _
  | @cons e _ _ _ ih => exact EdgeWalk.cons (by rwa [translated_dart_head])

/-- Translate the actual dart list, with the same bond names and order
under the lattice translation. -/
def ClosedBondTrail.translate (v : Vertex) (C : ClosedBondTrail) : ClosedBondTrail where
  base := C.base + v
  darts := C.darts.map (Dart.translate v)
  closed := C.closed.translate_walk v
  bondSimple := by
    rw [List.nodup_iff_injective_get]
    intro a b h
    apply Fin.ext
    have ha : a.val < (C.darts.map Dart.bond).length := by simpa using a.isLt
    have hb : b.val < (C.darts.map Dart.bond).length := by simpa using b.isLt
    have h' : (C.darts.map Dart.bond)[a.val] = (C.darts.map Dart.bond)[b.val] := by
      simp only [List.get_eq_getElem, List.getElem_map] at h
      simp only [List.getElem_map]
      exact (translated_dart_bond_eq_iff v _ _).mp h
    have hr := C.bondSimple
    rw [List.nodup_iff_injective_get] at hr
    have he := @hr ⟨a.val,ha⟩ ⟨b.val,hb⟩ h'
    exact congrArg (fun j : Fin (C.darts.map Dart.bond).length => j.val) he

theorem translated_leftDualFace (v : Vertex) (e : Dart) :
    leftDualFace (e.translate v) = leftDualFace e + v := by
  rcases e with ⟨⟨x,y⟩,p⟩
  rcases v with ⟨a,b⟩
  cases p <;> simp [leftDualFace, portFace, Dart.translate] <;> omega

private theorem translated_eastFaceBit (v f : Vertex) (e : Dart) :
    eastFaceBit (f+v) (e.translate v) = eastFaceBit f e := by
  have hh := translated_dart_head v e
  change (⟨e.tail+v,e.direction⟩ : Dart).head = e.head+v at hh
  simp only [eastFaceBit, rowCrossing, rowSide, Dart.translate, hh, Prod.fst_add,
    Prod.snd_add, add_lt_add_iff_right]

theorem ClosedBondTrail.index_translate (v : Vertex) (C : ClosedBondTrail) (f : Vertex) :
    (C.translate v).index (f+v) = C.index f := by
  simp only [ClosedBondTrail.index, trailFaceIndex, ClosedBondTrail.translate, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact translated_eastFaceBit v f e

def faceCheckerBit (f : Vertex) : ZMod 2 := ((f.1 + f.2 : ℤ) : ZMod 2)

noncomputable def retentionSignBit {ι : Type*} (trail : ι → ClosedBondTrail)
    (e : Dart) (cross : ZMod 2) : ZMod 2 :=
  faceCheckerBit (leftDualFace e) + cross + ∑ᶠ c, (trail c).index (leftDualFace e)

def retentionBitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem retentionBitSign_add_one (b : ZMod 2) :
    retentionBitSign (b+1) = - retentionBitSign b := by
  have h : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hn : (1 : ZMod 2) ≠ 0 := by decide
  rcases h with rfl | rfl
  · rw [zero_add]
    simp [retentionBitSign, hn]
  · rw [zmodTwo_add_self]
    simp [retentionBitSign, hn]

theorem retentionSignBit_unit_translate {ι : Type*} (trail : ι → ClosedBondTrail)
    (e : Dart) (u : Direction) (cross : ZMod 2) :
    retentionSignBit (fun c => (trail c).translate u.step) (e.translate u.step) cross =
      retentionSignBit trail e cross + 1 := by
  have hb (f : Vertex) : faceCheckerBit (f+u.step) = faceCheckerBit f + 1 := by
    rcases f with ⟨x,y⟩
    cases u <;> simp [faceCheckerBit, Direction.step, Int.cast_add, Int.cast_neg] <;>
      ring_nf
  unfold retentionSignBit
  rw [translated_leftDualFace, hb]
  simp only [ClosedBondTrail.index_translate]
  abel

theorem faceCheckerBit_reverse (e : Dart) :
    faceCheckerBit (leftDualFace e.reverse) = faceCheckerBit (leftDualFace e) + 1 := by
  rcases e with ⟨⟨x,y⟩,p⟩
  cases p <;> simp [faceCheckerBit, leftDualFace, portFace, Dart.reverse, Dart.head,
    Direction.step, Direction.opposite, Int.cast_add, Int.cast_sub, Int.cast_neg] <;> ring_nf <;>
    simp [show -(1 : ZMod 2) = 1 by decide]

/-- Reversal leaves the contour contribution unchanged at a cut whose
bond is retained. The supplied cross bit is the same symmetric count
of the two half-retentions in reverse order. -/
theorem retentionSignBit_reverse {ι : Type*} (trail : ι → ClosedBondTrail) (e : Dart)
    (cross : ZMod 2) (h : ∀ c, e.bond ∉ (trail c).bonds) :
    retentionSignBit trail e.reverse cross = retentionSignBit trail e cross + 1 := by
  have hsame (c : ι) : (trail c).index (leftDualFace e.reverse) =
      (trail c).index (leftDualFace e) := by
    have hh := (trail c).index_left_reverse e
    rw [ite_eq_right (h c)] at hh
    rw [← add_zero ((trail c).index (leftDualFace e.reverse)), ← hh, add_left_comm,
      zmodTwo_add_self, add_zero]
  unfold retentionSignBit
  rw [faceCheckerBit_reverse]
  simp only [hsame]
  abel

end Lorentz.Geometry
