module

public import Lorentz.LowerUWeights
public import Lorentz.SupportProbability

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive MeasureTheory
open scoped ENNReal BigOperators

/-- The three rectangle counts use their actual short-end ports. They match
upward, left-to-right, and downward crossings of the respective cuts. -/
def lowerULeftTest (x y m : ℤ) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    (x-89*m ≤ first.tail.1 ∧ first.tail.1 ≤ x-87*m ∧ first.tail.2 = y) ∧
    (x-89*m ≤ last.head.1 ∧ last.head.1 ≤ x-87*m ∧ last.head.2 = y+90*m+1)

def lowerUCenterTest (x y m : ℤ) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    (first.tail.1 = x-90*m-1 ∧ y+87*m ≤ first.tail.2 ∧ first.tail.2 ≤ y+89*m) ∧
    (last.head.1 = x+90*m+1 ∧ y+87*m ≤ last.head.2 ∧ last.head.2 ≤ y+89*m)

def lowerURightTest (x y m : ℤ) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    (x+87*m ≤ first.tail.1 ∧ first.tail.1 ≤ x+89*m ∧ first.tail.2 = y+91*m+1) ∧
    (x+87*m ≤ last.head.1 ∧ last.head.1 ≤ x+89*m ∧ last.head.2 = y)

/-- In one field, every choice of one crossing from each rectangle is an
admissible triple for the two actual switches. -/
noncomputable def lowerUCrossingTriples (x y m : ℤ) (ω : Config) :
    Finset (CutStub (lowerULeft x y m) × CutStub (lowerUCenter x y m) × CutStub (lowerURight x y m)) := by
  classical
  exact (Finset.univ.filter fun a ↦ lowerULeftTest x y m (a.trace ω)) ×ˢ
    ((Finset.univ.filter fun b ↦ lowerUCenterTest x y m (b.trace ω)) ×ˢ
     (Finset.univ.filter fun c ↦ lowerURightTest x y m (c.trace ω)))

private theorem lowerUCrossingTriples_card (x y m : ℤ) (ω : Config) :
    (lowerUCrossingTriples x y m ω).card =
      orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω *
      (orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω *
       orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω) := by
  simp [lowerUCrossingTriples, orientedWindowCount, windowCount, terminalCount]

noncomputable def lowerUCrossings_of_mem {x y m : ℤ} {ω : Config}
    (r : lowerUCrossingTriples x y m ω) : LowerUCrossings x y m ω := by
  classical
  have h := Finset.mem_product.mp r.property
  have h₂ := Finset.mem_product.mp h.2
  have eL : lowerULeftTest x y m (r.val.1.trace ω) := (Finset.mem_filter.mp h.1).2
  have eC : lowerUCenterTest x y m (r.val.2.1.trace ω) := (Finset.mem_filter.mp h₂.1).2
  have eR : lowerURightTest x y m (r.val.2.2.trace ω) := (Finset.mem_filter.mp h₂.2).2
  have hL : ∃ last, (r.val.1.trace ω).getLast? = some last ∧
      (x-89*m ≤ r.val.1.dart.tail.1 ∧ r.val.1.dart.tail.1 ≤ x-87*m ∧ r.val.1.dart.tail.2 = y) ∧
      (x-89*m ≤ last.head.1 ∧ last.head.1 ≤ x-87*m ∧ last.head.2 = y+90*m+1) := by
    obtain ⟨first,last,hfirst,hLast,hstart,hfinish⟩ := eL
    have h := Option.some.inj (hfirst.symm.trans (terminal_head?_eq r.val.1 ω))
    exact ⟨last,hLast,h ▸ hstart,hfinish⟩
  have hC : ∃ last, (r.val.2.1.trace ω).getLast? = some last ∧
      (r.val.2.1.dart.tail.1 = x-90*m-1 ∧ y+87*m ≤ r.val.2.1.dart.tail.2 ∧ r.val.2.1.dart.tail.2 ≤ y+89*m) ∧
      (last.head.1 = x+90*m+1 ∧ y+87*m ≤ last.head.2 ∧ last.head.2 ≤ y+89*m) := by
    obtain ⟨first,last,hfirst,hLast,hstart,hfinish⟩ := eC
    have h := Option.some.inj (hfirst.symm.trans (terminal_head?_eq r.val.2.1 ω))
    exact ⟨last,hLast,h ▸ hstart,hfinish⟩
  have hR : ∃ last, (r.val.2.2.trace ω).getLast? = some last ∧
      (x+87*m ≤ r.val.2.2.dart.tail.1 ∧ r.val.2.2.dart.tail.1 ≤ x+89*m ∧ r.val.2.2.dart.tail.2 = y+91*m+1) ∧
      (x+87*m ≤ last.head.1 ∧ last.head.1 ≤ x+89*m ∧ last.head.2 = y) := by
    obtain ⟨first,last,hfirst,hLast,hstart,hfinish⟩ := eR
    have h := Option.some.inj (hfirst.symm.trans (terminal_head?_eq r.val.2.2 ω))
    exact ⟨last,hLast,h ▸ hstart,hfinish⟩
  choose lEnd lLast lStart lFinish using hL
  choose cEnd cLast cStart cFinish using hC
  choose rEnd rLast rStart rFinish using hR
  exact ⟨r.val.1,r.val.2.1,r.val.2.2,lEnd,cEnd,rEnd,lLast,cLast,rLast,lStart,lFinish,cStart,cFinish,rStart,rFinish⟩

/-- A finite good event with `k` crossings of each of the fixed axial
rectangles and a cap on long starts gives the actual U-return mean estimate. -/
theorem lowerU_mean_from_good_rectangles (near : Vertex) (m : ℕ) (hm : 0 < m)
    (inside : Finset Vertex) (q : ℝ) (hq : 0 < q ∧ q < 1) (k cap : ℕ)
    (good : Finset (inside → Pairing))
    (hsub : lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*m) < z.2)
    (hgood : ∀ f ∈ good,
      let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
      let y := lowerSupportRow near.2 (16*m)
      let ω := extendFilling inside f
      k ≤ orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω ∧
      k ≤ orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω ∧
      k ≤ orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω ∧
      longCount (lowerUCut x y m) Set.univ m ω ≤ cap) :
    (iidLaw q hq).real ((fun (ω : Config) (v : inside) ↦ ω v) ⁻¹' (good : Set (inside → Pairing))) *
      (k : ℝ)^3 ≤ 4 * (finiteEnergy q).toReal^2 * (2*((cap : ℝ)+4))^2 *
        ∫ ω, ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ∂iidLaw q hq := by
  classical
  let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
  let y := lowerSupportRow near.2 (16*m)
  let starts (f : inside → Pairing) := lowerUCrossingTriples x y m (extendFilling inside f)
  let labels := good.sigma starts
  let F (r : labels) := r.val.1
  let A (r : labels) := lowerUCrossings_of_mem (⟨r.val.2,(Finset.mem_sigma.mp r.property).2⟩ : starts (F r))
  have hi : Function.Injective (fun r : labels ↦ (F r,(A r).left,(A r).center,(A r).right)) := by
    intro a b he
    apply Subtype.ext
    have h₁ : a.val.1 = b.val.1 := congrArg Prod.fst he
    have h₂ : a.val.2 = b.val.2 := congrArg Prod.snd he
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hw := lowerU_weighted_count near m hm inside q hq labels F A hi hsub hline cap
    (fun r ↦ (hgood (F r) (Finset.mem_sigma.mp r.property).1).2.2.2)
  let mass (f : inside → Pairing) := iidLaw q hq (patternCylinder inside (extendFilling inside f))
  have hSum : ∑ r : labels, mass (F r) = ∑ f ∈ good, ((starts f).card : ℝ≥0∞) * mass f := by
    calc
      _ = ∑ r ∈ labels, mass r.1 := Finset.sum_coe_sort labels (fun r ↦ mass r.1)
      _ = _ := by
        change ∑ r ∈ good.sigma starts, mass r.1 = _
        rw [Finset.sum_sigma]
        simp only [Finset.sum_const, nsmul_eq_mul]
  change (∑ r : labels, mass (F r)) ≤ _ at hw
  rw [hSum] at hw
  have hprod (f : inside → Pairing) (hf : f ∈ good) : k^3 ≤ (starts f).card := by
    have h := hgood f hf
    change k^3 ≤ (lowerUCrossingTriples x y m (extendFilling inside f)).card
    rw [lowerUCrossingTriples_card]
    simpa [x, y, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul h.1 (Nat.mul_le_mul h.2.1 h.2.2.1)
  have hlow : ∑ f ∈ good, (k : ℝ≥0∞)^3 * mass f ≤ ∑ f ∈ good, ((starts f).card : ℝ≥0∞) * mass f :=
    Finset.sum_le_sum fun f hf ↦ mul_le_mul' (by exact_mod_cast hprod f hf) le_rfl
  have ht := hlow.trans hw
  have hmass (f : inside → Pairing) : mass f ≠ ∞ := measure_ne_top _ _
  have hcapCast : ((2 * (cap + 4) : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hbound : (4 : ℝ≥0∞) * finiteEnergy q ^ 2 * ((2 * (cap+4) : ℕ) : ℝ≥0∞)^2 *
      (∑ f, ((lowerReturnStarts inside near (16*m) (extendFilling inside f)).card : ℝ≥0∞) * mass f) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (finiteEnergy_ne_top q hq))) (ENNReal.pow_ne_top hcapCast)) ?_
    exact ENNReal.sum_ne_top.mpr (fun f _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hmass f))
  have hreal := ENNReal.toReal_mono hbound ht
  simp only [ENNReal.toReal_sum (fun f _ ↦ ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)) (hmass f)),
    ENNReal.toReal_sum (fun f _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hmass f)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat] at hreal
  have hGoodMass := fillingLaw_eventMass_eq_iid q hq inside good
  have hMean := fillingLaw_mean_eq_iid q hq inside
    (fun f ↦ ((lowerReturnStarts inside near (16*m) (extendFilling inside f)).card : ℝ))
  have hr (ω : Config) : lowerReturnStarts inside near (16*m) (extendFilling inside (fun v : inside ↦ ω v)) =
      lowerReturnStarts inside near (16*m) ω := by
    unfold lowerReturnStarts
    apply Finset.filter_congr
    intro a _
    rw [a.trace_eq_of_agree (fun v hv ↦ extendFilling_apply _ ⟨v,hv⟩)]
  simp_rw [hr] at hMean
  rw [← hGoodMass, ← hMean]
  unfold eventMass FiniteLaw.mean
  simp only [fillingLaw_mass_eq_iid_cylinder, mass] at hreal ⊢
  rw [Finset.sum_mul]
  have hc : ((cap : ℝ≥0∞) + 4).toReal = (cap : ℝ) + 4 := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (by norm_num)]
    simp
  simp only [hc] at hreal
  simpa [mul_comm, mul_left_comm, mul_assoc] using hreal

end Lorentz.Geometry
