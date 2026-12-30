module

public import Lorentz.RectangleElongation.Weights
public import Lorentz.AxialSeed.Mean
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function MeasureTheory Lorentz.LocalCounts Lorentz.Surgery
open scoped ENNReal BigOperators

theorem crossingStarts_congr {whole : Finset Vertex} {left right : Set Vertex} {ω ω' : Config}
    (h : ∀ x ∈ whole, ω x = ω' x) :
    crossingStarts whole left right ω = crossingStarts whole left right ω' := by
  unfold crossingStarts
  apply Finset.filter_congr
  intro a _
  unfold FullCrossing
  rw [AxialSeed.terminalExit_congr h]

theorem crossing_mean_eq_filling (whole : Finset Vertex) (left right : Set Vertex)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (Adaptive.fillingLaw q hq whole).mean (fun f ↦
      ((crossingStarts whole left right (Adaptive.extendFilling whole f)).card : ℝ)) =
    ∫ ω, ((crossingStarts whole left right ω).card : ℝ) ∂iidLaw q hq := by
  rw [Adaptive.fillingLaw_mean_eq_iid]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦ by
    change ((crossingStarts whole left right
      (Adaptive.extendFilling whole (fun v ↦ ω v.val))).card : ℝ) =
      ((crossingStarts whole left right ω).card : ℝ)
    rw [crossingStarts_congr (fun x hx ↦
      show Adaptive.extendFilling whole (fun v ↦ ω v.val) x = ω x from
        Adaptive.extendFilling_apply _ ⟨x,hx⟩)]

private theorem weight_ne_top (whole : Finset Vertex) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (f : Filling whole) :
    fillingWeight whole q hq f ≠ ⊤ :=
  measure_ne_top _ _

private theorem weight_toReal (whole : Finset Vertex) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (f : Filling whole) :
    (fillingWeight whole q hq f).toReal = (Adaptive.fillingLaw q hq whole).mass f :=
  (Adaptive.fillingLaw_mass_eq_iid_cylinder q hq whole f).symm

/-- The actual cubic number of independent choices within each good
field yields a real iid mean lower bound after two switches. The three
inlet sets need not have independent laws. -/
theorem mean_from_rectangle_choices (whole left right : Finset Vertex)
    (hL : left ⊆ whole) (hR : right ⊆ whole) (leftPorts rightPorts : Set Vertex)
    (span q : ℝ) (hq : 0 < q ∧ q < 1) (kL kR kV U : ℕ)
    (good : Finset (Filling whole))
    (leftChoices rightChoices transverseChoices : Filling whole → Finset (CutStub whole))
    (hLeft : ∀ f ∈ good, kL ≤ (leftChoices f).card)
    (hRight : ∀ f ∈ good, kR ≤ (rightChoices f).card)
    (hTransverse : ∀ f ∈ good, kV ≤ (transverseChoices f).card)
    (hLeftPort : ∀ f ∈ good, ∀ a ∈ leftChoices f, a.dart.tail ∈ leftPorts)
    (hRightPort : ∀ f ∈ good, ∀ b ∈ rightChoices f, b.dart.tail ∈ rightPorts)
    (hCap : ∀ f ∈ good, longCount whole Set.univ span (Adaptive.extendFilling whole f) ≤ U)
    (hJoin : ∀ f ∈ good, ∀ a ∈ leftChoices f, ∀ b ∈ rightChoices f,
      ∀ v ∈ transverseChoices f,
        Nonempty (RectangleJoin hL hR (Adaptive.extendFilling whole f) v a b span)) :
    (kL : ℝ) * kR * kV * (iidLaw q hq).real
      ((fun (ω : Config) (v : whole) ↦ ω v.val) ⁻¹' (good : Set (Filling whole))) ≤
      8 * (finiteEnergy q).toReal^2 * (2*((U : ℝ)+4))^2 *
        ∫ ω, ((crossingStarts whole leftPorts rightPorts ω).card : ℝ) ∂iidLaw q hq := by
  let μ := Adaptive.fillingLaw q hq whole
  let fill := Adaptive.extendFilling whole
  let triples (f : Filling whole) :=
    (leftChoices f).product ((rightChoices f).product (transverseChoices f))
  let ins := good.biUnion (fun f ↦ (triples f).image (Prod.mk f))
  have hm (i : Triple whole) : i ∈ ins ↔ i.1 ∈ good ∧ i.2 ∈ triples i.1 := by
    change (_ ∈ good.biUnion _) ↔ _
    constructor
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      exact ⟨hf,hp⟩
    · rintro ⟨hf,hp⟩
      exact Finset.mem_biUnion.mpr ⟨i.1,hf,Finset.mem_image.mpr ⟨i.2,hp,rfl⟩⟩
  have hChoice (i : Triple whole) (hi : i ∈ ins) :
      i.1 ∈ good ∧ i.2.1 ∈ leftChoices i.1 ∧
        i.2.2.1 ∈ rightChoices i.1 ∧ i.2.2.2 ∈ transverseChoices i.1 := by
    obtain ⟨hf,hs⟩ := (hm i).mp hi
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hs
    exact ⟨hf,hl,Finset.mem_product.mp hr⟩
  have supplied (i : ins) : RectangleJoin hL hR (fill i.val.1)
      i.val.2.2.2 i.val.2.1 i.val.2.2.1 span := by
    obtain ⟨hf,ha,hb,hv⟩ := hChoice i.val i.property
    exact (hJoin _ hf _ ha _ hb _ hv).some
  have hw := rectangle_triples_weighted whole left right hL hR leftPorts rightPorts span q hq U
    ins supplied (fun i hi ↦ by
      obtain ⟨hf,ha,hb,_⟩ := hChoice i hi
      exact ⟨hLeftPort _ hf _ ha,hRightPort _ hf _ hb⟩)
    (fun i hi ↦ hCap _ (hChoice i hi).1)
  have hFE : finiteEnergy q ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'
  have hA (f : Filling whole) :
      (((crossingStarts whole leftPorts rightPorts (fill f)).card : ℝ≥0∞) *
        fillingWeight whole q hq f) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (weight_ne_top _ _ _ _)
  have hfin : (8 * finiteEnergy q ^ 2 * (((2*(U+4))^2 : ℕ) : ℝ≥0∞) *
      ∑ f : Filling whole, ((crossingStarts whole leftPorts rightPorts
        (fill f)).card : ℝ≥0∞) * fillingWeight whole q hq f) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top hFE)) (by finiteness))
    exact ENNReal.sum_ne_top.mpr fun f _ ↦ hA f
  have hReal := ENNReal.toReal_mono hfin hw
  rw [ENNReal.toReal_sum (s := ins) (fun i _ ↦ weight_ne_top whole q hq i.1)] at hReal
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (s := (Finset.univ : Finset (Filling whole))) (fun f _ ↦ hA f),
    weight_toReal,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hReal
  have hsum : ∑ i ∈ ins, μ.mass i.1 =
      ∑ f ∈ good, ((triples f).card : ℝ) * μ.mass f := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ ((hm i).mp hi).1)
      (fun i ↦ μ.mass i.1)]
    apply Finset.sum_congr rfl
    intro f hf
    have he : ins.filter (fun i ↦ i.1 = f) = (triples f).image (Prod.mk f) := by
      ext ⟨g,p⟩
      simp only [Finset.mem_filter,hm,Finset.mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hp⟩,rfl⟩
        exact ⟨p,hp,rfl,rfl⟩
      · rintro ⟨p',hp,rfl,rfl⟩
        exact ⟨⟨hf,hp⟩,rfl⟩
    rw [he,Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    simp
  have hlower :
      (kL : ℝ)*kR*kV * (∑ f ∈ good, μ.mass f) ≤ ∑ i ∈ ins, μ.mass i.1 := by
    rw [hsum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_right _ (μ.nonneg f)
    dsimp [triples]
    rw [Finset.card_product,Finset.card_product,Nat.cast_mul,Nat.cast_mul,mul_assoc]
    have h₁ : (kL : ℝ) ≤ (leftChoices f).card := by exact_mod_cast hLeft f hf
    have h₂ : (kR : ℝ) ≤ (rightChoices f).card := by exact_mod_cast hRight f hf
    have h₃ : (kV : ℝ) ≤ (transverseChoices f).card := by exact_mod_cast hTransverse f hf
    gcongr
  have hEvent := Adaptive.fillingLaw_eventMass_eq_iid q hq whole good
  have hMean := crossing_mean_eq_filling whole leftPorts rightPorts q hq
  change (∑ f ∈ good, μ.mass f) = _ at hEvent
  change (∑ f : Filling whole, μ.mass f *
    ((crossingStarts whole leftPorts rightPorts (fill f)).card : ℝ)) = _ at hMean
  rw [← hEvent, ← hMean]
  refine hlower.trans ?_
  have hComm : (∑ f : Filling whole, μ.mass f *
      ((crossingStarts whole leftPorts rightPorts (fill f)).card : ℝ)) =
      ∑ f : Filling whole, ((crossingStarts whole leftPorts rightPorts (fill f)).card : ℝ) *
        μ.mass f := by
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hComm]
  exact hReal

end Lorentz.RectangleElongation
