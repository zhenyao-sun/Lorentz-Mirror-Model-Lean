module

public import Lorentz.ClosedTrailIntersection

@[expose] public section

namespace Lorentz.Geometry

open Filter

/-- For a finite family of omitted trails, the retained past intersects
the family with the sum of its indices at the same cut face. The
individual count stabilizes, and a single prefix works for the family. -/
theorem contourFamily_cut_index_eq_intersections {ι : Type*}
    (I : Finset ι) (trail : ι → ClosedBondTrail) (cut : Dart) (p : ℕ → Dart)
    (hstart : p 0 = cut.reverse) (hproper : EscapingDartWalk p)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail)
    (hne : ∀ n, (p (n+1)).direction ≠ (p n).direction.opposite)
    (hdis : ∀ c ∈ I, ∀ n, (p n).bond ∉ (trail c).bonds) :
    ∀ᶠ N in atTop,
      (∑ j ∈ Finset.range N, ∑ c ∈ I, (trail c).passageCross (p j) (p (j+1))) =
        contourFamilyIndex I trail (leftDualFace cut) := by
  have he : ∀ᶠ N in atTop, ∀ c ∈ I,
      (∑ j ∈ Finset.range N, (trail c).passageCross (p j) (p (j+1))) =
        (trail c).index (leftDualFace cut) :=
    (eventually_all_finset I).mpr fun c hc =>
      (trail c).cut_index_eventually_eq_intersections cut p hstart hproper hjoin hne (hdis c hc)
  filter_upwards [he] with N hN
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl hN

theorem contourFamily_pair_walk_step {ι : Type*} (I : Finset ι) (trail : ι → ClosedBondTrail)
    {e f : Dart} (hjoin : e.head = f.tail) (hne : f.direction ≠ e.direction.opposite)
    (he : ∀ c ∈ I, e.bond ∉ (trail c).bonds) (hf : ∀ c ∈ I, f.bond ∉ (trail c).bonds) :
    contourFamilyIndex I trail (leftDualFace e) + contourFamilyIndex I trail (leftDualFace f) =
      ∑ c ∈ I, (trail c).passageCross e f := by
  unfold contourFamilyIndex
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc =>
    (trail c).index_pair_walk_step hjoin hne (he c hc) (hf c hc)

/-- The local checkerboard flip plus all contour flips is the bit of
the retained spare bond at a straight passage. The partition condition
counts that physical bond exactly once, among closed trails and the
retained ray. A turn gives zero independently of spare ownership. -/
theorem contourFamily_corrected_step {ι : Type*} (I : Finset ι) (trail : ι → ClosedBondTrail)
    {e f : Dart} (hjoin : e.head = f.tail) (hne : f.direction ≠ e.direction.opposite)
    (he : ∀ c ∈ I, e.bond ∉ (trail c).bonds) (hf : ∀ c ∈ I, f.bond ∉ (trail c).bonds)
    (retained : Bool)
    (hpartition : f.direction = e.direction →
      (I.filter (fun c => (⟨f.tail,e.direction.quarterTurn⟩ : Dart).bond ∈ (trail c).bonds)).card +
        retained.toNat = 1) :
    (if f.direction = e.direction then (1 : ZMod 2) else 0) +
      (contourFamilyIndex I trail (leftDualFace e) + contourFamilyIndex I trail (leftDualFace f)) =
      if f.direction = e.direction ∧ retained = true then 1 else 0 := by
  rw [contourFamily_pair_walk_step I trail hjoin hne he hf]
  by_cases hstraight : f.direction = e.direction
  · let own := fun c => (⟨f.tail,e.direction.quarterTurn⟩ : Dart).bond ∈ (trail c).bonds
    have hc := hpartition hstraight
    change (I.filter own).card + retained.toNat = 1 at hc
    simp only [ClosedBondTrail.passageCross, hstraight, ite_true, true_and]
    have hsum : (∑ c ∈ I, (trail c).portBit f.tail e.direction.quarterTurn) =
        ((I.filter own).card : ZMod 2) := by
      simp only [ClosedBondTrail.portBit]
      change (∑ c ∈ I, if own c then (1 : ZMod 2) else 0) = _
      rw [← Finset.sum_filter]
      simp
    rw [hsum]
    cases retained with
    | false =>
      change (I.filter own).card + 0 = 1 at hc
      rw [Nat.add_zero] at hc
      simp [hc, zmodTwo_add_self]
    | true =>
      have hz : (I.filter own).card = 0 := by simpa [Bool.toNat] using hc
      simp [hz]
  · simp [ClosedBondTrail.passageCross, hstraight]

end Lorentz.Geometry
