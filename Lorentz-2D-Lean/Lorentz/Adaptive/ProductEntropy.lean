module

public import Lorentz.Adaptive.ProductInspection
public import Lorentz.Adaptive.WeightedInspection
public import Lorentz.Adaptive.BoundedRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical
open FiniteLaw

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

private def base (I : Finset ι) : StoppedSet A := (StoppedSet.fixed ∅).addSites I

omit [Fintype ι] [∀ i, Fintype (A i)] in
private theorem base_sites (I : Finset ι) (x : ∀ i, A i) : (base I).sites x = I := by
  simp [base, StoppedSet.fixed]

private noncomputable def prefixLogScore (u : ∀ i, FiniteLaw (A i))
    (p : FiniteLaw (∀ i, A i)) (I : Finset ι) (i : ι) : (∀ i, A i) → ℝ :=
  p.conditionalLogScore (base I).observe (fun x => x i) (u i)

private theorem mean_congr_on_support {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    {f g : Ω → ℝ} (h : ∀ x, 0 < p.mass x → f x = g x) :
    p.mean f = p.mean g := by
  apply Finset.sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [h x hx]

private theorem entropy_self {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) :
    p.entropy p = 0 := by simp [entropy, mean]

private theorem increment_eq_weighted (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u)) (S : StoppedSet A)
    (I : Finset ι) (i : ι) (hi : i ∉ I) (w : (S.addSites I).Observation → ℝ)
    (hw : ∀ x, w ((S.addSites I).observe x) = if i ∈ S.sites x then 0 else 1) :
    (S.addSites (insert i I)).observedEntropy p (product u) -
      (S.addSites I).observedEntropy p (product u) =
        p.weightedConditionalEntropy (S.addSites I).observe (fun x => x i) (fun _ => u i) w := by
  rw [StoppedSet.observedEntropy_addSites_insert hp, add_sub_cancel_left]
  apply mean_congr_on_support p
  intro x hx
  let T := S.addSites I
  let f (y : ∀ j, A j) := y i
  let d := T.observe x
  have hp₀ := T.observed_mass_pos hx
  have hq₀ := T.observed_mass_pos (hp hx)
  change (p.conditional T.observe f d).entropy ((product u).conditional T.observe f d) =
    w d * (p.conditional T.observe f d).entropy (u i)
  rw [hw x]
  by_cases hread : i ∈ S.sites x
  · rw [ite_eq_left hread, zero_mul]
    have hread' : i ∈ T.sites x := Finset.mem_union_left _ hread
    have he : p.conditional T.observe f d = (product u).conditional T.observe f d :=
      FiniteLaw.eq_of_mass_eq fun a => by
        rw [T.conditional_known_mass p x i hread' a hp₀,
          T.conditional_known_mass (product u) x i hread' a hq₀]
    rw [← he, entropy_self]
  · rw [ite_eq_right hread, one_mul]
    have hread' : i ∉ T.sites x := fun h => (Finset.mem_union.mp h).elim hread hi
    have he : (product u).conditional T.observe f d = u i :=
      FiniteLaw.eq_of_mass_eq fun a => T.conditional_product_mass u x i hread' a hq₀
    rw [he]

private theorem base_increment_eq_mean (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u))
    (I : Finset ι) (i : ι) (hi : i ∉ I) :
    (base (insert i I)).observedEntropy p (product u) -
      (base I).observedEntropy p (product u) =
      p.mean (prefixLogScore u p I i) := by
  have h := increment_eq_weighted u hp (StoppedSet.fixed ∅) I i hi (fun _ => 1)
    (fun _ => by simp [StoppedSet.fixed])
  change (base (insert i I)).observedEntropy p (product u) -
    (base I).observedEntropy p (product u) = _ at h
  rw [h]
  unfold weightedConditionalEntropy
  change p.mean (fun x => 1 * (p.conditional (base I).observe (fun y => y i)
    ((base I).observe x)).entropy (u i)) = _
  rw [p.mean_conditional_entropy (base I).observe (fun x => x i) (fun _ => 1) (fun _ => u i)]
  simp only [one_mul, prefixLogScore]
  rfl

private noncomputable def oneStepWeight (u : ∀ i, FiniteLaw (A i)) (p : FiniteLaw (∀ i, A i))
    (I : Finset ι) (i : ι) (x : ∀ i, A i) (j : ι) : ℝ :=
  if j = i then p.mass x * prefixLogScore u p I i x else 0

private theorem queryWeight_oneStep (u : ∀ i, FiniteLaw (A i)) (p : FiniteLaw (∀ i, A i))
    (I : Finset ι) (i : ι) (S : StoppedSet A) :
    queryWeight S (oneStepWeight u p I i) =
      p.mean (prefixLogScore u p I i) -
      p.mean (fun x => (if i ∉ S.sites x then 1 else 0) * prefixLogScore u p I i x) := by
  rw [← p.mean_sub]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ j ∈ S.sites x, if j = i then p.mass x * prefixLogScore u p I i x else 0) = _
  rw [Finset.sum_ite_eq']
  by_cases h : i ∈ S.sites x <;> simp [h]

private theorem increment_bounds (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u)) (S : StoppedSet A)
    (I : Finset ι) (i : ι) (hi : i ∉ I) :
    let F := (base (insert i I)).observedEntropy p (product u) -
      (base I).observedEntropy p (product u)
    let G := (S.addSites (insert i I)).observedEntropy p (product u) -
      (S.addSites I).observedEntropy p (product u)
    F - G ≤ queryWeight S (oneStepWeight u p I i) ∧
      queryWeight S (oneStepWeight u p I i) ≤ 5 * F + G := by
  let g := (base I : StoppedSet A).observe
  let h := (S.addSites I).observe
  let f (x : ∀ j, A j) := x i
  let z (x : ∀ j, A j) := decide (i ∉ S.sites x)
  have hg_det : (S.addSites I).Determines g := by
    intro x y hxy
    apply ((base I).observe_eq_iff x y).mpr
    change AgreeOn ((base I : StoppedSet A).sites x) x y
    rw [base_sites]
    exact ((S.sameObservation_addSites_iff I x y).mp hxy).2
  have hz_det : (S.addSites I).Determines z := by
    intro x y hxy
    have hs := S.stable ((S.sameObservation_addSites_iff I x y).mp hxy).1
    simp [z, hs]
  let gc := (S.addSites I).lift hg_det
  let zc := (S.addSites I).lift hz_det
  let w (e : (S.addSites I).Observation) : ℝ := if zc e then 1 else 0
  have hw₀ (e) : 0 ≤ w e := by unfold w; split <;> norm_num
  have hww (x : ∀ j, A j) : w (h x) = if i ∈ S.sites x then 0 else 1 := by
    simp only [w, h, zc, StoppedSet.lift_observe, z, decide_eq_true_eq]
    by_cases hread : i ∈ S.sites x <;> simp [hread]
  have hproduct : ∀ x, 0 < p.mass x → 0 < (u i).mass (f x) :=
    fun _ hx => FiniteLaw.component_mass_pos u (hp hx) i
  have hG := increment_eq_weighted u hp S I i hi w hww
  have hupper := p.mean_weightedLogScore_le g h gc (fun _ => rfl) f (u i) w hw₀
  let H (x : ∀ j, A j) := (g x, z x)
  have hcoarse := p.mean_weightedLogScore_le H h (fun e => (gc e, zc e)) (fun _ => rfl)
    f (u i) w hw₀
  have hcoarseCost :
      p.weightedConditionalEntropy H f (fun _ => u i) (fun d => if d.2 then 1 else 0) ≤
        p.weightedConditionalEntropy h f (fun _ => u i) w := by
    convert hcoarse using 1
    unfold weightedConditionalEntropy
    rw [p.mean_conditional_entropy H f (fun d => if d.2 then 1 else 0) (fun _ => u i)]
    rfl
  have hlower := p.selected_mean_logScore_lower g z f (u i) hproduct
  have hprefix :
      p.weightedConditionalEntropy g f (fun _ => u i) (fun _ => 1) =
        p.mean (prefixLogScore u p I i) := by
    unfold weightedConditionalEntropy
    rw [p.mean_conditional_entropy g f (fun _ => 1) (fun _ => u i)]
    simp only [one_mul, prefixLogScore, g, f]
    rfl
  rw [← hG] at hupper hcoarseCost
  rw [hprefix] at hlower
  have hupper' :
      p.mean (fun x => (if i ∉ S.sites x then 1 else 0) * prefixLogScore u p I i x) ≤
        (S.addSites (insert i I)).observedEntropy p (product u) -
          (S.addSites I).observedEntropy p (product u) := by
    simpa only [w, h, zc, StoppedSet.lift_observe, z, decide_eq_true_eq, g, f, prefixLogScore]
      using hupper
  have hlower' :
      -((S.addSites (insert i I)).observedEntropy p (product u) -
        (S.addSites I).observedEntropy p (product u)) - 4 * p.mean (prefixLogScore u p I i) ≤
      p.mean (fun x => (if i ∉ S.sites x then 1 else 0) * prefixLogScore u p I i x) := by
    simp only [z, decide_eq_true_eq, g, f, prefixLogScore] at hlower ⊢
    linarith only [hlower, hcoarseCost]
  dsimp only
  rw [base_increment_eq_mean u hp I i hi, queryWeight_oneStep]
  constructor <;> linarith only [hupper', hlower']

omit [Fintype ι] [∀ i, Fintype (A i)] in
private theorem addSites_empty (S : StoppedSet A) : S.addSites ∅ = S := by
  cases S
  simp [StoppedSet.addSites]

private theorem observedEntropy_full (S : StoppedSet A) (p q : FiniteLaw (∀ i, A i))
    (hS : ∀ x, S.sites x = Finset.univ) : S.observedEntropy p q = p.entropy q := by
  rw [S.observedEntropy_eq_mean]
  apply congrArg p.mean
  funext x
  have hF : S.fiber x = {x} := by
    ext y
    simp only [StoppedSet.mem_fiber, Finset.mem_singleton]
    change AgreeOn (S.sites x) x y ↔ y = x
    rw [hS x]
    exact ⟨fun h => (funext fun j => h j (Finset.mem_univ _)).symm,
      fun h => h.symm ▸ AgreeOn.refl _ x⟩
  simp [hF, eventMass]

private theorem observedEntropy_empty (S : StoppedSet A) (p q : FiniteLaw (∀ i, A i))
    (hS : ∀ x, S.sites x = ∅) : S.observedEntropy p q = 0 := by
  rw [S.observedEntropy_eq_mean]
  have hF (x : ∀ i, A i) : S.fiber x = Finset.univ := by
    ext y
    simp only [StoppedSet.mem_fiber, Finset.mem_univ, iff_true]
    change AgreeOn (S.sites x) x y
    simp [AgreeOn, hS]
  simp [hF, eventMass, FiniteLaw.sum_mass, mean]

private theorem queryWeight_add (S : StoppedSet A) (w w' : (∀ i, A i) → ι → ℝ) :
    queryWeight S (fun x i => w x i + w' x i) = queryWeight S w + queryWeight S w' := by
  simp only [queryWeight, Finset.sum_add_distrib]

private theorem exists_prefix_weights (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u)) (I : Finset ι) :
    ∃ w : (∀ i, A i) → ι → ℝ, (∀ x i, p.mass x = 0 → w x i = 0) ∧
      ∀ S : StoppedSet A,
        let F := (base I).observedEntropy p (product u)
        let G := (S.addSites I).observedEntropy p (product u) -
          S.observedEntropy p (product u)
        F - G ≤ queryWeight S w ∧ queryWeight S w ≤ 5 * F + G := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun S => ?_⟩
    have h : (base (∅ : Finset ι)).observedEntropy p (product u) = 0 :=
      observedEntropy_empty _ _ _ (base_sites ∅)
    simp [queryWeight, h, addSites_empty]
  | @insert i I hi ih =>
    obtain ⟨w, hzero, hw⟩ := ih
    refine ⟨fun x j => w x j + oneStepWeight u p I i x j, ?_, fun S => ?_⟩
    · intro x j hx
      simp [hzero x j hx, oneStepWeight, hx]
    have h := increment_bounds u hp S I i hi
    have h' := hw S
    dsimp only at h h' ⊢
    rw [queryWeight_add]
    constructor
    · linarith only [h.1, h'.1]
    · linarith only [h.2, h'.2]

/-- A single system of prefix likelihood scores satisfies the source's two-sided
comparison for every stopped observation on the finite product. -/
theorem exists_queryWeight_bounds (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u)) :
    ∃ w : (∀ i, A i) → ι → ℝ, (∀ x i, p.mass x = 0 → w x i = 0) ∧
      ∀ S : StoppedSet A,
        S.observedEntropy p (product u) ≤ queryWeight S w ∧
        queryWeight S w ≤ 6 * p.entropy (product u) := by
  obtain ⟨w, hzero, hw⟩ := exists_prefix_weights u hp (Finset.univ : Finset ι)
  refine ⟨w, hzero, fun S => ?_⟩
  have hfull : (S.addSites (Finset.univ : Finset ι)).observedEntropy p (product u) =
      p.entropy (product u) := observedEntropy_full _ _ _ (fun x => by simp)
  have hbase : (base (Finset.univ : Finset ι)).observedEntropy p (product u) =
      p.entropy (product u) := observedEntropy_full _ _ _ (base_sites _)
  have h := hw S
  dsimp only at h
  rw [hbase, hfull] at h
  have hn := S.observedEntropy_nonneg hp
  constructor <;> linarith only [h.1, h.2, hn]

variable {σ : Type*} [Fintype σ]

/-- Adaptive entropy inequality for finitely many stopped queries on a finite product.
The overlap bound is required on the support of the reference law. -/
theorem sum_observedEntropy_le_product (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u))
    (S : σ → StoppedSet A) (b : ℕ)
    (hb : ∀ x, 0 < (product u).mass x → ∀ i, multiplicity S x i ≤ b) :
    ∑ s, (S s).observedEntropy p (product u) ≤ (6 * (b : ℝ) ^ 2) * p.entropy (product u) := by
  obtain ⟨w, hzero, hw⟩ := exists_queryWeight_bounds u hp
  have hmul (x : ∀ i, A i) (i : ι) (hwi : w x i ≠ 0) : multiplicity S x i ≤ b :=
    hb x (hp (lt_of_le_of_ne (p.nonneg x) fun hx => hwi (hzero x i hx.symm))) i
  calc
    _ ≤ ∑ s, queryWeight (S s) w := Finset.sum_le_sum fun s _ => (hw (S s)).1
    _ ≤ (6 * p.entropy (product u)) * (b : ℝ) ^ 2 := by
      apply sum_queryWeight_le_on_support S w b _ hmul
      intro J
      have hT := hw (StoppedSet.biUnion J S)
      exact ⟨((StoppedSet.biUnion J S).observedEntropy_nonneg hp).trans hT.1, hT.2⟩
    _ = _ := by ring

/-- Poisson rate bound for the sum of bounded, stopped-observation variables. -/
theorem poissonRate_sum_le_product (u : ∀ i, FiniteLaw (A i))
    {p : FiniteLaw (∀ i, A i)} (hp : p.Dominated (product u))
    (S : σ → StoppedSet A) (b : ℕ)
    (hb : ∀ x, 0 < (product u).mass x → ∀ i, multiplicity S x i ≤ b)
    (X : σ → (∀ i, A i) → ℝ) (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1) :
    let z := p.mean (fun x => ∑ s, X s x)
    let M := (product u).mean (fun x => ∑ s, X s x)
    z * Real.log (z / M) - z + M ≤ (6 * (b : ℝ) ^ 2) * p.entropy (product u) := by
  have hn (r : FiniteLaw (∀ i, A i)) : 0 ≤ r.mean (fun x => ∑ s, X s x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (r.nonneg x) (Finset.sum_nonneg fun s _ => hf₀ s x)
  exact poissonRate_le_of_forall_scaled_le (hn p) (hn (product u)) fun β =>
    scaled_sum_mean_le_of_observedEntropy_le _ hp hf hf₀ hf₁
      (sum_observedEntropy_le_product u hp S b hb) β

/-- Exponential moment bound with the source's coefficient `6 * b²`. -/
theorem log_moment_sum_le_product (u : ∀ i, FiniteLaw (A i)) (S : σ → StoppedSet A)
    (b : ℕ) (hb₀ : 0 < b)
    (hb : ∀ x, 0 < (product u).mass x → ∀ i, multiplicity S x i ≤ b)
    (X : σ → (∀ i, A i) → ℝ) (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1) (t : ℝ) :
    Real.log ((product u).mean (fun x => Real.exp (t * ∑ s, X s x))) ≤
      (Real.exp ((6 * (b : ℝ) ^ 2) * t) - 1) * (product u).mean (fun x => ∑ s, X s x) /
        (6 * (b : ℝ) ^ 2) := by
  have hc : 0 < 6 * (b : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hb₀) _)
  exact log_moment_sum_le_of_observedEntropy_le hc hf hf₀ hf₁
    (fun _ hp => sum_observedEntropy_le_product u hp S b hb) t

/-- Two-sided exponential tail bounds in a common form. To bound `X ≥ a`, take
a positive exponent and threshold `t*a`; to bound `X ≤ a`, take a negative exponent. -/
theorem tail_sum_le_product (u : ∀ i, FiniteLaw (A i)) (S : σ → StoppedSet A)
    (b : ℕ) (hb₀ : 0 < b)
    (hb : ∀ x, 0 < (product u).mass x → ∀ i, multiplicity S x i ≤ b)
    (X : σ → (∀ i, A i) → ℝ) (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1) (t a : ℝ) :
    eventMass (product u).mass (Finset.univ.filter fun x => a ≤ t * ∑ s, X s x) ≤
      Real.exp ((Real.exp ((6 * (b : ℝ) ^ 2) * t) - 1) * (product u).mean (fun x => ∑ s, X s x) /
        (6 * (b : ℝ) ^ 2) - a) := by
  have hc : 0 < 6 * (b : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hb₀) _)
  exact tail_sum_le_of_observedEntropy_le hc hf hf₀ hf₁
    (fun _ hp => sum_observedEntropy_le_product u hp S b hb) t a

end Lorentz.Adaptive
