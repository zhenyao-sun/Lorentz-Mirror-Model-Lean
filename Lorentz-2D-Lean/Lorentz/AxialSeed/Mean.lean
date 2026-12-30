module

public import Lorentz.AxialSeed.Weights
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function MeasureTheory Lorentz.LocalCounts Lorentz.Surgery
open scoped ENNReal BigOperators

theorem terminalExit_congr {inside : Finset Vertex} {ω ω' : Config}
    (h : ∀ x ∈ inside, ω x = ω' x) (a : CutStub inside) :
    terminalExit ω a = terminalExit ω' a := by
  have he := congrArg List.getLast? (a.trace_eq_of_agree h)
  rw [terminal_last, terminal_last] at he
  exact congrArg Dart.head (Option.some.inj he)

theorem axialStarts_congr {inside : Finset Vertex} (s : ℤ) {ω ω' : Config}
    (h : ∀ x ∈ inside, ω x = ω' x) :
    axialStarts (inside := inside) s ω = axialStarts s ω' := by
  unfold axialStarts
  apply Finset.filter_congr
  intro a _
  unfold axialCrossing
  rw [terminalExit_congr h]

theorem sideStarts_congr (s : ℤ) (m : ℝ) (side : Approach) {ω ω' : Config}
    (h : ∀ x ∈ steepCut s, ω x = ω' x) :
    sideStarts s m side ω = sideStarts s m side ω' := by
  unfold sideStarts
  apply Finset.filter_congr
  intro a _
  unfold sideTop
  rw [terminalExit_congr h]

theorem longCount_congr {inside : Finset Vertex} {ω ω' : Config}
    (region : Set Point) (span : ℝ) (h : ∀ x ∈ inside, ω x = ω' x) :
    longCount inside region span ω = longCount inside region span ω' := by
  have he : ∀ a : CutStub inside, a.trace ω = a.trace ω' := fun a ↦ a.trace_eq_of_agree h
  have hf :
      (Finset.univ.filter fun a : CutStub inside ↦ spanTest region span (a.trace ω)) =
      (Finset.univ.filter fun a : CutStub inside ↦ spanTest region span (a.trace ω')) := by
    apply Finset.filter_congr
    intro a _
    rw [he a]
  have hc := congrArg Finset.card hf
  change orientedWindowCount inside (spanTest region span) ω =
    orientedWindowCount inside (spanTest region span) ω' at hc
  rw [orientedLongCount_eq, orientedLongCount_eq] at hc
  omega

def steepGood (s : ℤ) (m : ℝ) (J U : ℕ) : Set Config :=
  {ω | J ≤ (sideStarts s m .left ω).card ∧
    J ≤ (sideStarts s m .right ω).card ∧ longCount (steepCut s) (steepRegion s) s ω ≤ U}

noncomputable def goodFillings (s : ℤ) (m : ℝ) (J U : ℕ) : Finset (SeedFilling s) :=
  Finset.univ.filter (fun f ↦ fill s f ∈ steepGood s m J U)

theorem steepGood_preimage (s : ℤ) (m : ℝ) (J U : ℕ) :
    (fun (ω : Config) (v : steepCut s) ↦ ω v.val) ⁻¹'
      (goodFillings s m J U : Set (SeedFilling s)) = steepGood s m J U := by
  ext ω
  have h (x : Vertex) (hx : x ∈ steepCut s) :
      fill s (fun v ↦ ω v.val) x = ω x := Adaptive.extendFilling_apply _ ⟨x,hx⟩
  change (fun v ↦ ω v.val) ∈ goodFillings s m J U ↔ ω ∈ steepGood s m J U
  simp only [goodFillings, Finset.mem_filter, Finset.mem_univ, true_and]
  change (J ≤ (sideStarts s m .left (fill s (fun v ↦ ω v.val))).card ∧ _) ↔ _
  unfold steepGood
  change (J ≤ (sideStarts s m .left (fill s (fun v ↦ ω v.val))).card ∧
      J ≤ (sideStarts s m .right (fill s (fun v ↦ ω v.val))).card ∧
      longCount (steepCut s) (steepRegion s) s (fill s (fun v ↦ ω v.val)) ≤ U) ↔
      J ≤ (sideStarts s m .left ω).card ∧ J ≤ (sideStarts s m .right ω).card ∧
      longCount (steepCut s) (steepRegion s) s ω ≤ U
  rw [sideStarts_congr s m .left h, sideStarts_congr s m .right h, longCount_congr (steepRegion s) s h]

/-- The real integral of the actual left-to-right count is computed by
the finite iid law of the field on the chosen lattice rectangle. -/
theorem axial_mean_eq_filling (q : ℝ) (hq : 0 < q ∧ q < 1) (s : ℤ) (inside : Finset Vertex) :
    (Adaptive.fillingLaw q hq inside).mean
      (fun f ↦ ((axialStarts (inside := inside) s (Adaptive.extendFilling inside f)).card : ℝ)) =
    ∫ ω, ((axialStarts (inside := inside) s ω).card : ℝ) ∂iidLaw q hq := by
  rw [Adaptive.fillingLaw_mean_eq_iid]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦ by
    change ((axialStarts (inside := inside) s
      (Adaptive.extendFilling inside (fun v ↦ ω v.val))).card : ℝ) =
      ((axialStarts (inside := inside) s ω).card : ℝ)
    rw [axialStarts_congr s (fun x hx ↦
      show Adaptive.extendFilling inside (fun v ↦ ω v.val) x = ω x from
        Adaptive.extendFilling_apply _ ⟨x,hx⟩)]

private theorem cyl_toReal (s : ℤ) (q : ℝ) (hq : 0 < q ∧ q < 1) (f : SeedFilling s) :
    (cylinderWeight s q hq f).toReal = (Adaptive.fillingLaw q hq (steepCut s)).mass f :=
  (Adaptive.fillingLaw_mass_eq_iid_cylinder q hq (steepCut s) f).symm

private theorem cyl_ne_top (s : ℤ) (q : ℝ) (hq : 0 < q ∧ q < 1) (f : SeedFilling s) :
    cylinderWeight s q hq f ≠ ⊤ :=
  measure_ne_top _ _

/-- The two measured side counts and the clipped long-count cap imply an
explicit axial mean through the physical one-switch certificate. -/
theorem steep_mean_of_switch {s : ℤ} (hs : 0 ≤ s) (m q : ℝ) (hq : 0 < q ∧ q < 1)
    (J U : ℕ)
    (switcher : ∀ {ω : Config} {a b : SeedStub s},
      sideTop s m .left ω a → sideTop s m .right ω b → Nonempty (AxialSwitch ω a b)) :
    (J : ℝ)^2 * (iidLaw q hq).real (steepGood s m J U) ≤
      4 * (finiteEnergy q).toReal * (U+2) *
        ∫ ω, ((axialStarts (inside := steepCut s) s ω).card : ℝ) ∂iidLaw q hq := by
  let E := goodFillings s m J U
  let pairs (f : SeedFilling s) :=
    (sideStarts s m .left (fill s f)).product (sideStarts s m .right (fill s f))
  let inputs := E.biUnion (fun f ↦ (pairs f).image (Prod.mk f))
  have hm (i : SeedFilling s × SeedStub s × SeedStub s) :
      i ∈ inputs ↔ i.1 ∈ E ∧ i.2 ∈ pairs i.1 := by
    change (_ ∈ E.biUnion _) ↔ _
    constructor
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp he
      subst i
      exact ⟨hf,hp⟩
    · rintro ⟨hf,hp⟩
      exact Finset.mem_biUnion.mpr ⟨i.1,hf,Finset.mem_image.mpr ⟨i.2,hp,rfl⟩⟩
  have hgood (f : SeedFilling s) (hf : f ∈ E) : fill s f ∈ steepGood s m J U :=
    (Finset.mem_filter.mp hf).2
  have cert (i : inputs) : AxialSwitch (fill s i.val.1) i.val.2.1 i.val.2.2 := by
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp ((hm i.val).mp i.property).2
    exact (switcher (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2).some
  have h := steep_pairs_weighted hs q hq U inputs cert fun i hi ↦
    (hgood _ ((hm _).mp hi).1).2.2
  have hFE : finiteEnergy q ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'
  have hfin : ((2 : ℝ≥0∞) * finiteEnergy q * (2*(U+2) : ℕ) *
      ∑ f : SeedFilling s, ((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ≥0∞) *
        cylinderWeight s q hq f) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hFE) (by finiteness))
    exact ENNReal.sum_ne_top.mpr fun f _ ↦ ENNReal.mul_ne_top (by finiteness) (cyl_ne_top s q hq f)
  have hR := ENNReal.toReal_mono hfin h
  have hA (f : SeedFilling s) :
      (((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ≥0∞) *
        cylinderWeight s q hq f) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (cyl_ne_top s q hq f)
  rw [ENNReal.toReal_sum (s := inputs) (fun i _ ↦ cyl_ne_top s q hq i.1)] at hR
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (s := (Finset.univ : Finset (SeedFilling s))) (fun f _ ↦ hA f),
    cyl_toReal] at hR
  let μ := Adaptive.fillingLaw q hq (steepCut s)
  have hsum : ∑ i ∈ inputs, μ.mass i.1 =
      ∑ f ∈ E, ((pairs f).card : ℝ) * μ.mass f := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ ((hm i).mp hi).1)
      (fun i ↦ μ.mass i.1)]
    apply Finset.sum_congr rfl
    intro f hf
    have he : inputs.filter (fun i ↦ i.1 = f) = (pairs f).image (Prod.mk f) := by
      ext ⟨g,p⟩
      simp only [Finset.mem_filter, hm, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hp⟩,rfl⟩
        exact ⟨p,hp,rfl,rfl⟩
      · rintro ⟨p',hp,rfl,rfl⟩
        exact ⟨⟨hf,hp⟩,rfl⟩
    rw [he, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    simp
  have hlower :
      (J : ℝ)^2 * (∑ f ∈ E, μ.mass f) ≤ ∑ i ∈ inputs, μ.mass i.1 := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_right _ (μ.nonneg f)
    obtain ⟨hl,hr,_⟩ := hgood f hf
    dsimp [pairs]
    rw [pow_two, Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hl) (by exact_mod_cast hr) (by positivity) (by positivity)
  have hEvent := Adaptive.fillingLaw_eventMass_eq_iid q hq (steepCut s) E
  change (∑ f ∈ E, μ.mass f) =
    (iidLaw q hq).real ((fun (ω : Config) (v : steepCut s) ↦ ω v.val) ⁻¹' (E : Set (SeedFilling s))) at hEvent
  rw [steepGood_preimage s m J U] at hEvent
  have hMean := axial_mean_eq_filling q hq s (steepCut s)
  change (∑ f : SeedFilling s, μ.mass f * ((axialStarts s (fill s f)).card : ℝ)) = _ at hMean
  rw [← hEvent, ← hMean]
  refine hlower.trans ?_
  convert hR using 1
  push_cast
  have he : (∑ f : SeedFilling s, μ.mass f * ((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ)) =
      ∑ f : SeedFilling s, ((axialStarts (inside := steepCut s) s (fill s f)).card : ℝ) *
        (Adaptive.fillingLaw q hq (steepCut s)).mass f := by
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [he]
  ring

end Lorentz.AxialSeed
