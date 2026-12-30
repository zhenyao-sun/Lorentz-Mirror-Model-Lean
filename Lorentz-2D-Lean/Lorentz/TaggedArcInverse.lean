module

public import Lorentz.RankedSwitchBounds
public import Lorentz.SupportingArc

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery
open scoped ENNReal BigOperators

/-- Sites read from a line towards a tag, stopping at that physical bond
before reading the pairing at its head. -/
noncomputable def sitesBeforeTag {inside : Finset Vertex}
    (s : CutStub inside) (ω : Config) (tag : Dart) : Finset Vertex :=
  ((traceBeforeTag s ω tag).map Dart.head).toFinset

/-- For the indicated two orientations, read the supporting-arc switch
from the truncated output return and leftover. -/
noncomputable def truncatedArcCandidates {inside : Finset Vertex}
    (first second : CutStub inside) (output : Config) (tagFirst tagSecond : Dart) : Finset Config := by
  classical
  exact match contactWith (sitesBeforeTag first output tagFirst)
      (indexedArrivals (traceBeforeTag second output tagSecond)) with
    | none => ∅
    | some a => (OldChoiceSet (output a.site)).image (switch output a.site)

theorem truncatedArcCandidates_card_le {inside : Finset Vertex}
    (first second : CutStub inside) (output : Config) (tagFirst tagSecond : Dart) :
    (truncatedArcCandidates first second output tagFirst tagSecond).card ≤ 2 := by
  classical
  unfold truncatedArcCandidates
  split
  · simp
  · exact Finset.card_image_le.trans (card_distinct_old_pairings _).le

/-- A line and two tagged bonds specify at most eight circuit-free inverse
choices. Both orientations at each tag are read in the output field. -/
noncomputable def taggedArcCandidatesAtLine (inside : Finset Vertex)
    (output : Config) (tagFirst tagSecond : Dart) : Finset Config := by
  classical
  exact (terminalStartsThroughTag inside output tagFirst).biUnion fun first ↦
    (terminalStartsThroughTag inside output tagSecond).biUnion fun second ↦
      truncatedArcCandidates first second output tagFirst tagSecond

theorem taggedArcCandidatesAtLine_card_le (inside : Finset Vertex)
    (output : Config) (tagFirst tagSecond : Dart) :
    (taggedArcCandidatesAtLine inside output tagFirst tagSecond).card ≤ 8 := by
  classical
  let S₁ := terminalStartsThroughTag inside output tagFirst
  let S₂ := terminalStartsThroughTag inside output tagSecond
  have h₁ : S₁.card ≤ 2 := terminalStartsThroughTag_card_le _ _ _
  have h₂ : S₂.card ≤ 2 := terminalStartsThroughTag_card_le _ _ _
  have hb (a : CutStub inside) :
      (S₂.biUnion fun b ↦ truncatedArcCandidates a b output tagFirst tagSecond).card ≤ 4 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ S₂, 2 := Finset.sum_le_sum (fun b _ ↦ truncatedArcCandidates_card_le _ b _ _ _)
      _ = S₂.card * 2 := by simp
      _ ≤ 4 := by omega
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ S₁, 4 := Finset.sum_le_sum (fun a _ ↦ hb a)
    _ = S₁.card * 4 := by simp
    _ ≤ 8 := by omega

/-- A recovered contact in the two actual output prefixes puts the old
field in the inverse list for its line and tagged ports. -/
theorem mem_taggedArcCandidatesAtLine {inside : Finset Vertex} (old : Config)
    (first second : CutStub inside) (base : Arrival) (p : Pairing) (tagFirst tagSecond : Dart)
    (hp : p ≠ old base.site)
    (hFirst : let out := switch old base.site p
      ∃ d ∈ first.trace out, d.bond = tagFirst.bond)
    (hSecond : let out := switch old base.site p
      ∃ d ∈ second.trace out, d.bond = tagSecond.bond)
    (hback : let out := switch old base.site p
      contactWith (sitesBeforeTag first out tagFirst)
        (indexedArrivals (traceBeforeTag second out tagSecond)) = some base) :
    old ∈ taggedArcCandidatesAtLine inside (switch old base.site p) tagFirst tagSecond := by
  classical
  let out := switch old base.site p
  refine Finset.mem_biUnion.mpr ⟨first, ?_, Finset.mem_biUnion.mpr ⟨second, ?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFirst⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSecond⟩
  · change old ∈ truncatedArcCandidates first second out tagFirst tagSecond
    unfold truncatedArcCandidates
    rw [hback]
    refine Finset.mem_image.mpr ⟨old base.site, ?_, switch_restore old base.site p⟩
    rw [mem_oldChoiceSet]
    change old base.site ≠ switch old base.site p base.site
    rw [switch_at]
    exact hp.symm

/-- The inverse fibers at two fixed small-square ranks. Rank tags are
recomputed in the output field. -/
noncomputable def rankedTaggedArcPreimages (cut small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ)
    (rankFirst rankSecond : ℕ) (out : Config) : Finset Config :=
  match rankedCrossingTag small smallTest cap central out rankFirst,
      rankedCrossingTag small smallTest cap central out rankSecond with
  | some tagFirst, some tagSecond => taggedArcCandidatesAtLine cut out tagFirst tagSecond
  | _, _ => ∅

theorem rankedTaggedArcPreimages_card_le (cut small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ)
    (rankFirst rankSecond : ℕ) (out : Config) :
    (rankedTaggedArcPreimages cut small smallTest cap central rankFirst rankSecond out).card ≤ 8 := by
  unfold rankedTaggedArcPreimages
  split
  · exact taggedArcCandidatesAtLine_card_le _ _ _ _
  · simp

/-- Per-pair finite-energy bound on the event with the required number
of certified contacts on a supporting line. -/
theorem ranked_arc_collision_weight {Line : Type*} [Fintype Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (rankFirst rankSecond : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (contacts : (sites → Pairing) → Finset sites)
    (line : (sites → Pairing) → sites → Line) (pairing : (sites → Pairing) → sites → Pairing)
    (hmany : ∀ f ∈ event, minimumContacts ≤ (contacts f).card)
    (houtside : ∀ f ∈ event, ∀ x ∈ contacts f, x.val ∉ small)
    (hchange : ∀ f ∈ event, ∀ x ∈ contacts f, pairing f x ≠ f x)
    (hback : ∀ f ∈ event, ∀ x ∈ contacts f, ∃ tagFirst tagSecond,
      rankedCrossingTag small smallTest cap central (Adaptive.extendFilling sites f) rankFirst = some tagFirst ∧
      rankedCrossingTag small smallTest cap central (Adaptive.extendFilling sites f) rankSecond = some tagSecond ∧
      Adaptive.extendFilling sites f ∈ taggedArcCandidatesAtLine (cut (line f x))
        (switch (Adaptive.extendFilling sites f) x.val (pairing f x)) tagFirst tagSecond) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      8 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  let preimages (L : Line) (out : Config) :=
    rankedTaggedArcPreimages (cut L) small smallTest cap central rankFirst rankSecond out
  have h := switch_weight_with_line_candidates sites preimages 8
    (fun _ _ ↦ rankedTaggedArcPreimages_card_le _ _ _ _ _ _ _ _) q hq event minimumContacts
    contacts line pairing hmany hchange (by
      intro f hf x hx
      obtain ⟨tagFirst, tagSecond, ht₁, ht₂, hinv⟩ := hback f hf x hx
      unfold preimages rankedTaggedArcPreimages
      rw [rankedCrossingTag_switch_outside small smallTest cap central rankFirst _ _ _ (houtside _ hf _ hx),
        rankedCrossingTag_switch_outside small smallTest cap central rankSecond _ _ _ (houtside _ hf _ hx),
        ht₁, ht₂]
      exact hinv)
  simpa only [Nat.cast_ofNat] using h


theorem taggedArcCandidatesAtLine_congr_bonds (inside : Finset Vertex) (out : Config)
    {a b c d : Dart} (ha : a.bond = c.bond) (hb : b.bond = d.bond) :
    taggedArcCandidatesAtLine inside out a b = taggedArcCandidatesAtLine inside out c d := by
  classical
  simp only [taggedArcCandidatesAtLine, terminalStartsThroughTag, truncatedArcCandidates,
    sitesBeforeTag, traceBeforeTag, ha, hb]

/-- Either ordering of the two protected marks can be supplied by the
arc geometry. The output records are independent of their directed orientation. -/
noncomputable def unorderedArcCandidatesAtLine (inside : Finset Vertex)
    (out : Config) (tagFirst tagSecond : Dart) : Finset Config := by
  classical
  exact taggedArcCandidatesAtLine inside out tagFirst tagSecond ∪
    taggedArcCandidatesAtLine inside out tagSecond tagFirst

theorem unorderedArcCandidatesAtLine_card_le (inside : Finset Vertex)
    (out : Config) (tagFirst tagSecond : Dart) :
    (unorderedArcCandidatesAtLine inside out tagFirst tagSecond).card ≤ 16 := by
  classical
  unfold unorderedArcCandidatesAtLine
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (taggedArcCandidatesAtLine_card_le _ _ _ _)
    (taggedArcCandidatesAtLine_card_le _ _ _ _))

/-- The per-rank collision charge for any two stable tag readers, with no
fixed orientation or order assigned to the two tags. -/
theorem arc_collision_weight_of_tagReaders {Line : Type*} [Fintype Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex) (readFirst readSecond : Config → Option Dart)
    (hstableFirst : ∀ ω x p, x ∉ small → readFirst (switch ω x p) = readFirst ω)
    (hstableSecond : ∀ ω x p, x ∉ small → readSecond (switch ω x p) = readSecond ω)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (contacts : (sites → Pairing) → Finset sites)
    (line : (sites → Pairing) → sites → Line) (pairing : (sites → Pairing) → sites → Pairing)
    (hmany : ∀ f ∈ event, minimumContacts ≤ (contacts f).card)
    (houtside : ∀ f ∈ event, ∀ x ∈ contacts f, x.val ∉ small)
    (hchange : ∀ f ∈ event, ∀ x ∈ contacts f, pairing f x ≠ f x)
    (hback : ∀ f ∈ event, ∀ x ∈ contacts f, ∃ tagFirst tagSecond,
      readFirst (Adaptive.extendFilling sites f) = some tagFirst ∧
      readSecond (Adaptive.extendFilling sites f) = some tagSecond ∧
      Adaptive.extendFilling sites f ∈ unorderedArcCandidatesAtLine (cut (line f x))
        (switch (Adaptive.extendFilling sites f) x.val (pairing f x)) tagFirst tagSecond) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      16 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let preimages (L : Line) (out : Config) :=
    match readFirst out, readSecond out with
    | some a, some b => unorderedArcCandidatesAtLine (cut L) out a b
    | _, _ => ∅
  have hcap (L : Line) (out : Config) : (preimages L out).card ≤ 16 := by
    unfold preimages
    split
    · exact unorderedArcCandidatesAtLine_card_le _ _ _ _
    · simp
  have h := switch_weight_with_line_candidates sites preimages 16 hcap q hq event minimumContacts
    contacts line pairing hmany hchange (by
      intro f hf x hx
      obtain ⟨tagFirst, tagSecond, ht₁, ht₂, hinv⟩ := hback f hf x hx
      unfold preimages
      rw [hstableFirst _ _ _ (houtside _ hf _ hx), hstableSecond _ _ _ (houtside _ hf _ hx), ht₁, ht₂]
      exact hinv)
  simpa only [Nat.cast_ofNat] using h

end Lorentz.Geometry
