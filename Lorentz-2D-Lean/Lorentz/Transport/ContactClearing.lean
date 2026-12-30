module

public import Lorentz.Transport.ContactRays

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery
open scoped Classical

/-- A large insertion clears exactly the eligible rejected nominees
whose return test can inspect the physical switch. -/
noncomputable def rejectedContactNominees {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (w : Vertex) : Finset ι :=
  open Classical in
    Finset.univ.filter fun i ↦ Eligible lifetime D.distance D.threshold mark D.start D.time i ∧
      ¬ D.active lifetime mark i ∧
      ∃ x, D.nomination i = some x ∧
        dist x.toPoint w.toPoint ≤ D.alpha * (D.threshold D.time * Real.exp (-mark i))

/-- The large insertion preserves the physical active mask and determines
at most one cleared coordinate. If one was cleared, the completed record's
unchanged potential-center clocks locate it from the recovered contact. -/
theorem largeInsertion_rejectedContactNominees_active_of_local_peers {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (w : Vertex) (p : Pairing)
    (base : Direction) (circuitHeads returnHeads : Finset Vertex)
    (center : ι → Point) (hD : D.distance = fun i j ↦ dist (center i) (center j))
    (hstart : D.start ≤ D.time) (d R : ℝ)
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ d)
    (hradius : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) + d ≤ R)
    (hseparate : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      dist (center i) w.toPoint ≤ R → 2 * R ≤ D.threshold D.time * Real.exp (-mark i))
    (hp : p ≠ D.field w)
    (hprotected : ∀ i x, D.active lifetime mark i → D.nomination i = some x →
      x ∉ circuitHeads ∩ returnHeads ∧
      Nonempty (ContactPortPrefixes D.field w (D.alpha * (D.threshold D.time * Real.exp (-mark i)))
        base circuitHeads returnHeads)) :
    let E := rejectedContactNominees D lifetime mark w
    E.card ≤ 1 ∧
    (∀ i ∈ E, insertionClearCenter D.time lifetime center w.toPoint R = some i) ∧
    ∀ i, ({D with
      field := switch D.field w p
      nomination := fun j ↦ if j ∈ E then none else D.nomination j} : ClockTest ι).active lifetime mark i ↔
        D.active lifetime mark i := by
  classical
  intro E
  have hclear (i : ι) (hi : i ∈ E) :
      insertionClearCenter D.time lifetime center w.toPoint R = some i := by
    obtain ⟨helig,_,x,hx,hw⟩ := (Finset.mem_filter.mp hi).2
    have hR : dist (center i) w.toPoint ≤ R :=
      (dist_triangle (center i) x.toPoint w.toPoint).trans
        ((add_le_add (hnear i x hx) hw).trans (by simpa only [add_comm] using hradius i helig))
    have hnonempty : (insertionNearbyPotential D.time lifetime center w.toPoint R).Nonempty := by
      refine ⟨i,?_⟩
      unfold insertionNearbyPotential
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,helig.1,hR⟩
    unfold insertionClearCenter
    rw [dite_eq_left hnonempty]
    apply congrArg some
    have hjMem := hnonempty.choose_spec
    unfold insertionNearbyPotential at hjMem
    have hj := (Finset.mem_filter.mp hjMem).2
    have hsep := hseparate i helig hR
    rw [hD] at helig
    exact insertion_nearEligible_eq center lifetime mark D.threshold hstart w.toPoint R i
      hnonempty.choose helig hj.1 hR hj.2 hsep
  refine ⟨Finset.card_le_one.mpr (fun a ha b hb ↦ Option.some.inj ((hclear a ha).symm.trans (hclear b hb))),
    hclear, fun i ↦ ?_⟩
  exact largeInsertion_active_iff_of_contactPrefixes D lifetime mark w p E base circuitHeads returnHeads hp
    (fun j hj ↦ (Finset.mem_filter.mp hj).2.2.1) hprotected (fun j x hj hn he hx ↦ by
      apply lt_of_not_ge
      intro hread
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hn,x,hx,hread⟩)) i

/-- The large insertion preserves the physical active mask and determines
at most one cleared coordinate. If one was cleared, the completed record's
unchanged potential-center clocks locate it from the recovered contact. -/
theorem largeInsertion_rejectedContactNominees_active {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (w : Vertex) (p : Pairing)
    (base : Direction) (circuitHeads returnHeads : Finset Vertex)
    (center : ι → Point) (hD : D.distance = fun i j ↦ dist (center i) (center j))
    (hstart : D.start ≤ D.time) (d R : ℝ)
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ d)
    (hradius : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) + d ≤ R)
    (hseparate : ∀ i, Eligible lifetime D.distance D.threshold mark D.start D.time i →
      2 * R ≤ D.threshold D.time * Real.exp (-mark i))
    (hp : p ≠ D.field w)
    (hprotected : ∀ i x, D.active lifetime mark i → D.nomination i = some x →
      x ∉ circuitHeads ∩ returnHeads ∧
      Nonempty (ContactPortPrefixes D.field w (D.alpha * (D.threshold D.time * Real.exp (-mark i)))
        base circuitHeads returnHeads)) :
    let E := rejectedContactNominees D lifetime mark w
    E.card ≤ 1 ∧
    (∀ i ∈ E, insertionClearCenter D.time lifetime center w.toPoint R = some i) ∧
    ∀ i, ({D with
      field := switch D.field w p
      nomination := fun j ↦ if j ∈ E then none else D.nomination j} : ClockTest ι).active lifetime mark i ↔
        D.active lifetime mark i := by
  exact largeInsertion_rejectedContactNominees_active_of_local_peers D lifetime mark w p base
    circuitHeads returnHeads center hD hstart d R hnear hradius (fun i hi _ ↦ hseparate i hi) hp hprotected

end Lorentz.Transport
