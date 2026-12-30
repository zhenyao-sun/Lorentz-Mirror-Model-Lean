module

public import Lorentz.ExposureFreshInverse
public import Lorentz.ExposureGapParity

@[expose] public section

namespace Lorentz.Exposure

open ArmCollisionSums LocalCounts

private theorem canonical_terminal_reverse_not_mem {inside : Finset Vertex} (ω : Config)
    (q : CutStub inside) (hq : q ∈ terminals inside ω) : otherEnd q ω ∉ terminals inside ω := by
  classical
  intro h
  have h₁ := (Finset.mem_filter.mp hq).2
  have h₂ := (Finset.mem_filter.mp h).2
  rw [otherEnd_otherEnd] at h₂
  exact (lt_asymm h₁) h₂

/-- The restored field and the oriented route stub determine its canonical
terminal representative. A different canonical terminal path at the
marked contact is unique, since a vertex has at most two physical paths. -/
theorem entrance_witness_from_route_contact {inside : Finset Vertex} (ω : Config)
    (route : CutStub inside) {x : Vertex} (hx : x ∈ inside)
    {q q' b b' : CutStub inside}
    (hq : q ∈ terminals inside ω) (hq' : q' ∈ terminals inside ω)
    (hb : b ∈ terminals inside ω) (hb' : b' ∈ terminals inside ω)
    (hroute : q = route ∨ q = otherEnd route ω)
    (hroute' : q' = route ∨ q' = otherEnd route ω)
    (hne : q ≠ b) (hne' : q' ≠ b')
    (hqTouch : touches x (q.trace ω)) (hbTouch : touches x (b.trace ω)) (hbTouch' : touches x (b'.trace ω)) :
    q = q' ∧ b = b' := by
  classical
  have he : q = q' := by
    rcases hroute with hu | hu <;> rcases hroute' with hv | hv
    · exact hu.trans hv.symm
    · exact (canonical_terminal_reverse_not_mem ω route (hu ▸ hq) (hv ▸ hq')).elim
    · exact (canonical_terminal_reverse_not_mem ω route (hv ▸ hq') (hu ▸ hq)).elim
    · exact hu.trans hv.symm
  subst q'
  refine ⟨rfl, ?_⟩
  by_contra hbb
  let picked : Finset (CutStub inside) := {q, b, b'}
  have hin : picked ⊆ (terminals inside ω).filter (fun a ↦ touches x (a.trace ω)) := by
    intro a ha
    simp only [picked, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hq, hqTouch⟩
    · exact Finset.mem_filter.mpr ⟨hb, hbTouch⟩
    · exact Finset.mem_filter.mpr ⟨hb', hbTouch'⟩
  have hcard : picked.card = 3 := by simp [picked, hne, hne', hbb]
  have hcap := (Finset.card_le_card hin).trans (terminals_touching_card_le_two hx ω)
  omega

/-- For the actual counted pair choices, a decoded route and marked
contact determine the original witness pair. This is the injectivity
needed after the field and nominations have been restored. -/
theorem entranceWitnessPairs_eq_of_decoded_route_contact {ι : Type*} [Fintype ι]
    (center : Vertex) (step : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (a route : CutStub (entranceTestSquare center step)) (pa : Point)
    (pb : CutStub (entranceTestSquare center step) → Point) {x : Vertex}
    (hx : x ∈ entranceTestSquare center step)
    {b b' q q' : CutStub (entranceTestSquare center step)}
    (h : (b, q) ∈ entranceWitnessPairs center step D clocks a pa pb)
    (h' : (b', q') ∈ entranceWitnessPairs center step D clocks a pa pb)
    (hroute : q = route ∨ q = otherEnd route D.field)
    (hroute' : q' = route ∨ q' = otherEnd route D.field)
    (hqt : touches x (q.trace D.field)) (hbt : touches x (b.trace D.field))
    (hbt' : touches x (b'.trace D.field)) : (b, q) = (b', q') := by
  classical
  have hcan {b q : CutStub (entranceTestSquare center step)}
      (h : (b, q) ∈ entranceWitnessPairs center step D clocks a pa pb) :
      b ∈ terminals (entranceTestSquare center step) D.field ∧
      q ∈ terminals (entranceTestSquare center step) D.field := by
    obtain ⟨b₀, hb, hq⟩ := Finset.mem_biUnion.mp h
    have he := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    change b = b₀ at he
    subst b₀
    exact ⟨(mem_markedTerminals.mp hb).1, (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1⟩
  obtain ⟨he, he'⟩ := entrance_witness_from_route_contact D.field route hx
    (hcan h).2 (hcan h').2 (hcan h).1 (hcan h').1 hroute hroute'
    (entranceWitnessPairs_route_distinct center step D clocks a pa pb h).2
    (entranceWitnessPairs_route_distinct center step D clocks a pa pb h').2 hqt hbt hbt'
  exact Prod.ext he' he

/-- The fresh record consists of two actual long leftovers. Their
opposite stubs are the original arm endpoints that the chosen gap
avoids. -/
theorem entrance_fresh_ordered_long_record {center : Vertex} {r : ℕ}
    (route leftArm rightArm : CutStub (square center r)) (ω : Config)
    (leftHit rightHit : Surgery.Arrival) (g : Fin 9) (leftRole : Bool)
    (hleft : Surgery.contactWith (Surgery.terminalSites leftArm ω) (nominationArrivals route ω) = some leftHit)
    (hright : Surgery.contactWith (Surgery.terminalSites rightArm ω) (nominationArrivals route ω) = some rightHit)
    (horder : leftHit.time < rightHit.time)
    (hlq : Disjoint (TraceSegment.support (leftArm.trace ω)) (TraceSegment.support (route.trace ω)))
    (hlr : Disjoint (TraceSegment.support (leftArm.trace ω)) (TraceSegment.support (rightArm.trace ω)))
    (hqr : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (rightArm.trace ω)))
    (hroute : crossesEntranceRoute center r g ω route)
    (hfarLeft : (1 : ℝ) / 25 ≤ |(entranceNormalize center r
      ((otherEnd leftArm ω).dart.point (1 / 2))).1 - entranceGapCoordinate g|)
    (hfarRight : (1 : ℝ) / 25 ≤ |(entranceNormalize center r
      (rightArm.dart.point (1 / 2))).1 - entranceGapCoordinate g|) :
    let record : Surgery.TwoSwitchRecord (square center r) := ⟨route, otherEnd route ω, g.val, leftRole⟩
    ∃ p₁ p₂ : Pairing, let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
      Nonempty (Surgery.TwoSwitchCertificate record ω output (Surgery.terminalSites leftArm output) none) ∧
      spanTest (PackingExits.cutSquare center r) ((r + 1 / 2 : ℝ) / 100) (record.left.trace output) ∧
      spanTest (PackingExits.cutSquare center r) ((r + 1 / 2 : ℝ) / 100) (record.right.trace output) := by
  obtain ⟨p₁, p₂, _, _, _, cert, _, hEndL, hEndR, _⟩ :=
    entrance_fresh_ordered_certificate route leftArm rightArm ω leftHit rightHit g.val leftRole
      hleft hright horder hlq hlr hqr
  let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
  have hfL : (1 : ℝ) / 25 ≤ |(entranceNormalize center r
      ((otherEnd route output).dart.point (1 / 2))).1 - entranceGapCoordinate g| := by
    change Surgery.reverseStub route output = otherEnd leftArm ω at hEndL
    rwa [show otherEnd route output = otherEnd leftArm ω from hEndL]
  have hfR : (1 : ℝ) / 25 ≤ |(entranceNormalize center r
      ((otherEnd (otherEnd route ω) output).dart.point (1 / 2))).1 - entranceGapCoordinate g| := by
    rwa [show otherEnd (otherEnd route ω) output = rightArm from hEndR]
  rcases hroute.1 with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨p₁, p₂, cert, entranceLeftover_long g true output route hL hfL,
      entranceLeftover_long g false output (otherEnd route ω) hR hfR⟩
  · exact ⟨p₁, p₂, cert, entranceLeftover_long g false output route hL hfL,
      entranceLeftover_long g true output (otherEnd route ω) hR hfR⟩

end Lorentz.Exposure
