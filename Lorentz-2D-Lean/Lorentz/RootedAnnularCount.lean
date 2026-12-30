module

public import Lorentz.RootedAnnularWitness

@[expose] public section

namespace Lorentz

open Geometry Surgery Function MeasureTheory
open scoped Classical ENNReal

/-- A lower bound on the actual routes in the gap selected from the
tagged field. The evidence describes the winding and margins of those
routes, before either switch is performed. -/
structure RootedAnnularRouteSupply (i : ℕ) (ω : Config) (minimum : ℕ) where
  arms : RootedAnnularArms (i+1) ω
  routes : Finset (CutStub (square 0 (2^(i+1)-1)))
  lower : minimum ≤ routes.card
  evidence : ∀ r ∈ routes, RootedAnnularRouteEvidence arms r

/-- Cylinder event determined by the accepted finite fillings. -/
def rootedFillingEvent (sites : Finset Vertex) (inputs : Finset (sites → Pairing)) : Set Config :=
  {ω | (fun x : sites => ω x) ∈ inputs}

private theorem transported_cert_arrivals {sites : Finset Vertex}
    (r : TwoSwitchRecord sites) (old : Config) {a b : Config} (h : a = b) (tag : Dart)
    (cert : TwoSwitchCertificate r old a (cycleSites a tag) (some tag)) :
    let cert' : TwoSwitchCertificate r old b (cycleSites b tag) (some tag) := h ▸ cert
    cert'.firstArrival = cert.firstArrival ∧ cert'.secondArrival = cert.secondArrival := by
  subst b
  exact ⟨rfl,rfl⟩

/-- Use actual route choices as the weighted witnesses. The finite
output filling fixes the entire switched field. Within a fixed output
the old filling and the decoder's left stub recover the forward record. -/
theorem rootedLoss_mass_of_actual_routes (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ)
    (hi : 7 ≤ i+1) (choices L : ℕ)
    (inputs : Finset ((square 0 (2^(i+1)-1)) → Pairing))
    (hOpen : ∀ x ∈ inputs, Adaptive.extendFilling _ x ∈ rootedExitEvent (i+1))
    (hCount : ∀ x ∈ inputs,
      LocalCounts.longCount (square 0 (2^(i+1)-1)) (squarePoints 0 (2^(i+1)))
        ((2 : ℝ)^(i+1) / 100) (Adaptive.extendFilling _ x) ≤ L)
    (hSupply : ∀ x ∈ inputs, Nonempty (RootedAnnularRouteSupply i (Adaptive.extendFilling _ x) choices)) :
    (choices : ℝ≥0∞) * iidLaw q hq (rootedFillingEvent _ inputs) ≤
      (((2*(L+4))^2 * (9*2) * 4 : ℕ) : ℝ≥0∞) * finiteEnergy q ^ 2 *
        iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i+1)) := by
  let sites := square 0 (2^(i+1)-1)
  let A := (↑inputs : Set (sites → Pairing))
  let old (a : A) := Adaptive.extendFilling sites a.val
  let selected (a : A) : RootedAnnularRouteSupply i (old a) choices :=
    (hSupply a.val a.property).some
  let R := Σ a : A, (↑(selected a).routes : Set (CutStub sites))
  let src (w : R) := w.1
  let data (w : R) : RootedAnnularWitness i (old (src w)) w.2.val (selected (src w)).arms.gap :=
    (rootedAnnularWitness_of_route hi (selected (src w)).arms w.2.val
      ((selected (src w)).evidence w.2.val w.2.property)
      (rootedExitEvent_antitone (by omega : i ≤ i+1) (hOpen w.1.val w.1.property))).some
  let dst (w : R) (x : sites) := (data w).output x
  let new (b : sites → Pairing) := Adaptive.extendFilling sites b
  let record (w : R) := (data w).record
  have hEqual (w : R) : new (dst w) = (data w).output := by
    funext x
    by_cases h : x ∈ sites
    · exact Adaptive.extendFilling_apply (dst w) ⟨x,h⟩
    · have hf : x ≠ (data w).cert.firstArrival.site := fun he => h (he.symm ▸ (data w).first_outer)
      have hs : x ≠ (data w).cert.secondArrival.site := fun he => h (he.symm ▸ (data w).second_outer)
      have hag := (data w).cert.agree_off_sites hf hs
      exact (by simpa [new,old,Adaptive.extendFilling,h] using hag)
  let cert (w : R) : TwoSwitchCertificate (record w) (old (src w)) (new (dst w))
      (cycleSites (new (dst w)) (⟨0,.east⟩ : Dart)) (some (⟨0,.east⟩ : Dart)) :=
    (hEqual w).symm ▸ (data w).cert
  have hFirst (w : R) : (cert w).firstArrival = (data w).cert.firstArrival :=
    (transported_cert_arrivals (record w) (old (src w)) (hEqual w).symm _ (data w).cert).1
  have hSecond (w : R) : (cert w).secondArrival = (data w).cert.secondArrival :=
    (transported_cert_arrivals (record w) (old (src w)) (hEqual w).symm _ (data w).cert).2
  have hcover : rootedFillingEvent sites inputs ⊆ ⋃ a ∈ (Finset.univ : Finset A),
      patternCylinder sites (old a) := by
    intro ω hw
    let a : A := ⟨fun x => ω x,hw⟩
    refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro x hx
    exact (Adaptive.extendFilling_apply a.val ⟨x,hx⟩).symm
  have hchoose (a : A) :
      choices ≤ ((Finset.univ : Finset R).filter fun w => src w = a).card := by
    have hl := (selected a).lower
    have hI : Function.Injective (fun r : (↑(selected a).routes : Set (CutStub sites)) =>
        (⟨a,r⟩ : R)) := by
      intro b c he
      exact Subtype.ext (congrArg (fun w : R => w.2.val) he)
    have hc := Finset.card_le_card_of_injOn
      (s := Finset.univ) (t := (Finset.univ : Finset R).filter fun w => src w = a)
      (fun r : (↑(selected a).routes : Set (CutStub sites)) => (⟨a,r⟩ : R))
      (by intro r _; simp [src]) hI.injOn
    rw [Finset.card_univ] at hc
    have hcard : Fintype.card (↑(selected a).routes : Set (CutStub sites)) = (selected a).routes.card :=
      (Fintype.card_congr (show (↑(selected a).routes : Set (CutStub sites)) ≃ ↥(selected a).routes
        from Equiv.refl _)).trans (Fintype.card_coe _)
    rw [hcard] at hc
    exact hl.trans hc
  have hinj : Injective (fun w : R => (record w,old (src w))) := by
    rintro ⟨a,r⟩ ⟨b,s⟩ h
    have hab : a = b := by
      apply Subtype.ext
      funext x
      have he := congrFun (congrArg Prod.snd h) x
      simpa [old,src] using he
    subst b
    congr 1
    apply Subtype.ext
    have hL := congrArg TwoSwitchRecord.left (congrArg Prod.fst h)
    exact ((data ⟨a,r⟩).left_eq.symm.trans hL).trans (data ⟨a,s⟩).left_eq
  have hdisjoint : Set.PairwiseDisjoint (↑((Finset.univ : Finset R).image dst))
      (fun b => patternCylinder sites (new b)) := by
    intro f _ g _ hne
    change Disjoint (patternCylinder sites (new f)) (patternCylinder sites (new g))
    rw [Set.disjoint_left]
    intro ω hf hg
    apply hne
    funext x
    have h₁ : ω x = new f x := hf x x.property
    have h₂ : ω x = new g x := hg x x.property
    simpa [new] using h₁.symm.trans h₂
  apply rootedLoss_mass_of_tagged_records q hq i (by omega) sites (fun _ h => h)
    (rootedFillingEvent sites inputs) Finset.univ Finset.univ src dst old new
    (squarePoints 0 (2^(i+1))) ((2 : ℝ)^(i+1) / 100) (Finset.range 9) L choices
    record cert hcover (fun _ _ => Finset.mem_univ _) (fun a _ => hchoose a)
    (fun a _ => rootedExitEvent_antitone (by omega : i ≤ i+1) (hOpen a.val a.property))
    (fun a _ => hCount a.val a.property) ?_ ?_ ?_ hdisjoint (fun _ _ => hinj.injOn)
  · intro w _
    rw [hFirst,hSecond]
    exact ⟨(data w).first_outer,(data w).second_outer,(data w).first_annulus,(data w).second_annulus⟩
  · intro w _
    rw [hEqual]
    exact ⟨(data w).first,(data w).rest,(data w).follows_closed,(data w).confined,(data w).contains_tag⟩
  · intro w _
    rw [hEqual]
    exact ⟨(data w).left_long,(data w).right_long,
      Finset.mem_range.mpr ((data w).gap_eq.symm ▸ (selected (src w)).arms.gap.isLt)⟩

end Lorentz
