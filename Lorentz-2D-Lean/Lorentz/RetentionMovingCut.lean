module

public import Lorentz.RetentionContourCover

@[expose] public section

namespace Lorentz.Geometry

open Function

/-- A transverse contact of two retained passages of the physical ray.
The original occurrence times are in increasing order. A visit at time
`i` uses the original bonds at `i-1` and `i`. -/
def RetainedCrossing (ω : Config) (root : Dart) (kept : Set ℤ) (z : ℤ × ℤ) : Prop :=
  z.1 < z.2 ∧ (orbit ω root z.1).tail = (orbit ω root z.2).tail ∧
    ω (orbit ω root z.1).tail = Pairing.straight ∧
    z.1 - 1 ∈ kept ∧ z.1 ∈ kept ∧ z.2 - 1 ∈ kept ∧ z.2 ∈ kept

noncomputable def cutCrossingBit (crosses : ℤ × ℤ → Prop) (k : ℤ) (z : ℤ × ℤ) : ZMod 2 := by
  classical
  exact if crosses z ∧ z.1 ≤ k ∧ k < z.2 then 1 else 0

noncomputable def transferredCrossingBit (crosses : ℤ × ℤ → Prop) (k : ℤ)
    (z : ℤ × ℤ) : ZMod 2 := by
  classical
  exact if crosses z ∧ (z.1 = k+1 ∨ z.2 = k+1) then 1 else 0

/-- The crossing bit changes exactly when the cut passes either
occurrence of a retained transverse contact. -/
theorem cutCrossingBit_step (crosses : ℤ × ℤ → Prop) (k : ℤ) (z : ℤ × ℤ)
    (horder : crosses z → z.1 < z.2) :
    cutCrossingBit crosses k z + cutCrossingBit crosses (k+1) z =
      transferredCrossingBit crosses k z := by
  classical
  unfold cutCrossingBit transferredCrossingBit
  by_cases h : crosses z
  · have hl := horder h
    simp only [h, true_and]
    split_ifs <;> first | decide | omega
  · simp [h]

/-- Countable version of the moving-cut contact update. It uses
finite support at the two cuts, as supplied by the shared-contact
bound for the retentions. -/
theorem cutCrossingFinsum_step (crosses : ℤ × ℤ → Prop) (k : ℤ)
    (horder : ∀ z, crosses z → z.1 < z.2)
    (ha : (support (cutCrossingBit crosses k)).Finite)
    (hb : (support (cutCrossingBit crosses (k+1))).Finite) :
    (∑ᶠ z, cutCrossingBit crosses k z) + (∑ᶠ z, cutCrossingBit crosses (k+1) z) =
      ∑ᶠ z, transferredCrossingBit crosses k z := by
  rw [← finsum_add_distrib ha hb]
  exact congrArg finsum (funext fun z => cutCrossingBit_step crosses k z (horder z))

/-- Reversing the marked cut sends the visit at old time `i` to
time `1-i`. Ordered crossing pairs must also swap ends. -/
def reverseVisitPair : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (1-z.2, 1-z.1)
  invFun z := (1-z.2, 1-z.1)
  left_inv z := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv z := Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem retainedCrossing_reverse (ω : Config) (root : Dart) (kept : Set ℤ)
    (z : ℤ × ℤ) :
    RetainedCrossing ω root.reverse {i | -i ∈ kept} (reverseVisitPair z) ↔
      RetainedCrossing ω root kept z := by
  have hvertex (i : ℤ) : (orbit ω root.reverse (1-i)).tail = (orbit ω root i).tail := by
    have hr := orbit_reverse_geometry ω root (i-1)
    rw [show -(i-1) = 1-i by omega] at hr
    rw [← hr]
    show (orbit ω root (i-1)).head = (orbit ω root i).tail
    rw [orbit_head_geometry, sub_add_cancel]
  simp only [RetainedCrossing, reverseVisitPair, Equiv.coe_fn_mk, hvertex, Set.mem_ofPred_eq]
  have h₁ : -(1-z.1-1) = z.1 := by omega
  have h₂ : -(1-z.2-1) = z.2 := by omega
  have h₃ : -(1-z.1) = z.1-1 := by omega
  have h₄ : -(1-z.2) = z.2-1 := by omega
  have hh : 1-z.2 < 1-z.1 ↔ z.1 < z.2 := by omega
  rw [h₁, h₂, h₃, h₄, hh]
  constructor <;> rintro ⟨h₁',h₂',h₃',h₄',h₅',h₆',h₇'⟩
  · exact ⟨h₁',h₂'.symm,h₂' ▸ h₃',h₇',h₆',h₅',h₄'⟩
  · exact ⟨h₁',h₂'.symm,h₂' ▸ h₃',h₇',h₆',h₅',h₄'⟩

theorem retainedCrossing_finsum_reverse (ω : Config) (root : Dart) (kept : Set ℤ) :
    (∑ᶠ z, cutCrossingBit (RetainedCrossing ω root.reverse {i | -i ∈ kept}) 0 z) =
      ∑ᶠ z, cutCrossingBit (RetainedCrossing ω root kept) 0 z := by
  calc
    _ = ∑ᶠ z, cutCrossingBit (RetainedCrossing ω root.reverse {i | -i ∈ kept}) 0
      (reverseVisitPair z) := (finsum_comp_equiv reverseVisitPair).symm
    _ = _ := ?_
  apply congrArg finsum
  funext z
  have hb : (reverseVisitPair z).1 ≤ 0 ∧ 0 < (reverseVisitPair z).2 ↔
      z.1 ≤ 0 ∧ 0 < z.2 := by
    change 1-z.2 ≤ 0 ∧ 0 < 1-z.1 ↔ _
    omega
  have hr := retainedCrossing_reverse ω root kept z
  simp only [cutCrossingBit]
  by_cases hc : RetainedCrossing ω root kept z <;>
    by_cases hs : z.1 ≤ 0 ∧ 0 < z.2 <;> simp [hr, hb, hc, hs]

theorem faceCheckerBit_successor (ω : Config) (e : Dart) :
    faceCheckerBit (leftDualFace e) + faceCheckerBit (leftDualFace (successor ω e)) =
      if (successor ω e).direction = e.direction then 1 else 0 := by
  rcases e with ⟨⟨x,y⟩,dir⟩
  change faceCheckerBit (leftDualFace ⟨(x,y),dir⟩) +
    faceCheckerBit (leftDualFace ⟨(x,y)+dir.step,(ω ((x,y)+dir.step)).mate dir.opposite⟩) =
      if (ω ((x,y)+dir.step)).mate dir.opposite = dir then 1 else 0
  generalize ω ((x,y)+dir.step) = q
  cases q <;> cases dir <;>
    simp [faceCheckerBit, leftDualFace, portFace, Direction.step,
      Direction.opposite, Pairing.mate, Int.cast_add, Int.cast_sub, Int.cast_neg] <;>
    ring_nf <;> simp [show -(1 : ZMod 2) = 1 by decide, show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide]

/-- The geometric moving-cut update. The input identifying the
transferred transverse contact with the retained spare bit is a
single visit test under common omissions. The contour ownership
condition reads exactly the physical bond at that spare port. -/
theorem retentionSignBit_successor {ι : Type*} (trail : ι → ClosedBondTrail)
    (ω : Config) (e : Dart) (crosses : ℤ × ℤ → Prop) (k : ℤ)
    (horder : ∀ z, crosses z → z.1 < z.2)
    (hcrossOld : (support (cutCrossingBit crosses k)).Finite)
    (hcrossNew : (support (cutCrossingBit crosses (k+1))).Finite)
    (he : ∀ c, e.bond ∉ (trail c).bonds)
    (hf : ∀ c, (successor ω e).bond ∉ (trail c).bonds)
    (hfinite : (support fun c => (trail c).index (leftDualFace e)).Finite)
    (retained : Bool)
    (hown : (successor ω e).direction = e.direction →
      if retained then ∀ c, (⟨(successor ω e).tail,e.direction.quarterTurn⟩ : Dart).bond ∉ (trail c).bonds
      else ∃! c, (⟨(successor ω e).tail,e.direction.quarterTurn⟩ : Dart).bond ∈ (trail c).bonds)
    (htransfer : (∑ᶠ z, transferredCrossingBit crosses k z) =
      if (successor ω e).direction = e.direction ∧ retained = true then 1 else 0) :
    retentionSignBit trail (successor ω e) (∑ᶠ z, cutCrossingBit crosses (k+1) z) =
      retentionSignBit trail e (∑ᶠ z, cutCrossingBit crosses k z) := by
  let f := successor ω e
  have hne : f.direction ≠ e.direction.opposite := (ω e.head).mate_ne _
  have hflip := finsum_contour_corrected_step trail (successor_tail ω e).symm
    hne he hf hfinite retained hown
  rw [← faceCheckerBit_successor ω e, ← htransfer,
    ← cutCrossingFinsum_step crosses k horder hcrossOld hcrossNew] at hflip
  unfold retentionSignBit
  let a := faceCheckerBit (leftDualFace e)
  let b := ∑ᶠ z, cutCrossingBit crosses k z
  let c := ∑ᶠ i, (trail i).index (leftDualFace e)
  let a' := faceCheckerBit (leftDualFace f)
  let b' := ∑ᶠ z, cutCrossingBit crosses (k+1) z
  let c' := ∑ᶠ i, (trail i).index (leftDualFace f)
  change a + a' + (c + c') = b + b' at hflip
  change a' + b' + c' = a + b + c
  have hz : (a + b + c) + (a' + b' + c') = 0 := calc
    _ = (a+a'+(c+c')) + (b+b') := by abel
    _ = 0 := by rw [hflip, zmodTwo_add_self]
  calc
    _ = (a' + b' + c') + ((a + b + c) + (a' + b' + c')) := by rw [hz, add_zero]
    _ = (a + b + c) + ((a' + b' + c') + (a' + b' + c')) := by abel
    _ = _ := by rw [zmodTwo_add_self, add_zero]

end Lorentz.Geometry
