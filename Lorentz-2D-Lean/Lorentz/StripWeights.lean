module

public import Lorentz.StripSwitch

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery
open scoped ENNReal BigOperators

/-- The trace data for a transverse crossing in an overlap strip. -/
structure TransverseStripContact {inside : Finset Vertex}
    (ω : Config) (left right : CutStub inside) where
  leftLast : Dart
  rightLast : Dart
  leftEnds : (left.trace ω).getLast? = some leftLast
  rightEnds : (right.trace ω).getLast? = some rightLast
  interior : ∀ d ∈ right.trace ω,
    (left.dart.tail.1 < d.tail.1 ∧ d.tail.1 < leftLast.head.1) ∧
    (left.dart.tail.1 < d.head.1 ∧ d.head.1 < leftLast.head.1)
  lowerStart : right.dart.tail.2 < left.dart.tail.2
  upperStart : left.dart.tail.2 ≤ rightLast.head.2
  below : ∀ d ∈ left.trace ω, right.dart.tail.2 < d.tail.2 ∧ right.dart.tail.2 < d.head.2
  above : ∀ d ∈ left.trace ω, d.tail.2 ≤ rightLast.head.2 ∧ d.head.2 ≤ rightLast.head.2
  disjoint_bonds : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))

/-- The output record keeps precisely the field after the switch and the
two entering stubs in the additionally cut graph. -/
abbrev StripRecord (inside : Finset Vertex) := Config × CutStub inside × CutStub inside

/-- The weighted field-to-field count for a switch with two labelled
terminals and an inverse read from those terminals in the output. -/
theorem strip_switch_weighted_count_of_inverse {inside sites : Finset Vertex} (hsites : inside ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (inputs : Finset (StripRecord inside))
    (leftLast rightLast : inputs → Dart)
    (hex : ∀ r : inputs, ∃ x ∈ inside, ∃ p : Pairing, p ≠ r.val.1 x ∧
      let out := switch r.val.1 x p
      (r.val.2.1.trace out).getLast? = some (rightLast r) ∧
      (r.val.2.2.trace out).getLast? = some (leftLast r) ∧
      r.val.1 ∈ oneSwitchCandidates r.val.2.1 out (terminalSites r.val.2.2 out)) :
    ∃ outputs : Finset (StripRecord inside),
      (∀ o ∈ outputs, ∃ r : inputs, o.2 = r.val.2 ∧
        (o.2.1.trace o.1).getLast? = some (rightLast r) ∧
        (o.2.2.trace o.1).getLast? = some (leftLast r)) ∧
      (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites r.1)) ≤
        2 * finiteEnergy q * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  classical
  choose site hsite pairing _ hl hr hinv using hex
  let O (r : inputs) : StripRecord inside := (switch r.val.1 (site r) (pairing r), r.val.2)
  let outputs := (Finset.univ : Finset inputs).image O
  refine ⟨outputs, ?_, ?_⟩
  · intro o ho
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ho
    exact ⟨r, rfl, hl r, hr r⟩
  · have hfiber (o : StripRecord inside) (_ : o ∈ outputs) :
        ((Finset.univ : Finset inputs).filter fun r ↦ O r = o).card ≤ 2 := by
      let preimage := oneSwitchCandidates o.2.1 o.1 (terminalSites o.2.2 o.1)
      have hmap : Set.MapsTo (fun r : inputs ↦ r.val.1)
          (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = o)) ↑preimage := by
        intro r hr'
        have he := (Finset.mem_filter.mp hr').2
        change r.val.1 ∈ oneSwitchCandidates o.2.1 o.1 (terminalSites o.2.2 o.1)
        rw [← he]
        exact hinv r
      have hi : Set.InjOn (fun r : inputs ↦ r.val.1)
          (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = o)) := by
        intro r hs t ht he
        have h₁ := (Finset.mem_filter.mp hs).2
        have h₂ := (Finset.mem_filter.mp ht).2
        apply Subtype.ext
        have hpair : (O r).2 = (O t).2 := congrArg Prod.snd (h₁.trans h₂.symm)
        exact Prod.ext he hpair
      exact (Finset.card_le_card_of_injOn _ hmap hi).trans (oneSwitchCandidates_card_le _ _ _)
    have hweight := sum_patternCylinder_le_of_bounded_preimages q hq sites
      (fun r : inputs ↦ {site r}) Finset.univ outputs O (fun r ↦ r.val.1) Prod.fst 1 2
      (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))
      (fun r _ x hx ↦ hsites (Finset.mem_singleton.mp hx ▸ hsite r))
      (fun _ _ ↦ Finset.card_singleton _ |>.le)
      (fun r _ x hx ↦ (switch_eq_of_ne _ _ _ _ (fun he ↦ hx (Finset.mem_singleton.mpr he))).symm)
      hfiber
    rw [← Finset.sum_coe_sort inputs
      (fun r : StripRecord inside ↦ iidLaw q hq (patternCylinder sites r.1))]
    simpa only [pow_one, Nat.cast_ofNat] using hweight


/-- Weight comparison for the actual one-joint geometry. The right stub
identifies the leftover and both stubs stay labelled in the inverse. -/
theorem strip_switch_weighted_count {inside sites : Finset Vertex} (hsites : inside ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (inputs : Finset (StripRecord inside))
    (contact : ∀ r : inputs, TransverseStripContact r.val.1 r.val.2.1 r.val.2.2) :
    ∃ outputs : Finset (StripRecord inside),
      (∀ o ∈ outputs, ∃ r : inputs, o.2 = r.val.2 ∧
        (o.2.1.trace o.1).getLast? = some (contact r).rightLast ∧
        (o.2.2.trace o.1).getLast? = some (contact r).leftLast) ∧
      (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites r.1)) ≤
        2 * finiteEnergy q * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  apply strip_switch_weighted_count_of_inverse hsites q hq inputs
    (fun r ↦ (contact r).leftLast) (fun r ↦ (contact r).rightLast)
  intro r
  exact strip_overlap_terminal_switch _ _ r.val.1
    (contact r).leftLast (contact r).rightLast (contact r).leftEnds (contact r).rightEnds
    (contact r).interior (contact r).lowerStart (contact r).upperStart
    (contact r).below (contact r).above (contact r).disjoint_bonds

end Lorentz.Geometry
