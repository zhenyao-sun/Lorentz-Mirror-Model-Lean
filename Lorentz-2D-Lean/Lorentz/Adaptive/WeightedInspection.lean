module

public import Lorentz.Adaptive.Conditional
public import Lorentz.Adaptive.Mixture
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lorentz.Adaptive.FiniteLaw

open scoped BigOperators
open Classical

variable {Ω D E B : Type*} [Fintype Ω] [Fintype D] [Fintype E] [Fintype B]

/-- The log of the realized conditional likelihood ratio against a one-site law. -/
noncomputable def conditionalLogScore (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (q : FiniteLaw B) (x : Ω) : ℝ :=
  Real.log ((p.conditional g f (g x)).mass (f x)) - Real.log (q.mass (f x))

/-- The expected conditional entropy, with an optional weight depending on the observation. -/
noncomputable def weightedConditionalEntropy (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (r : D → FiniteLaw B) (w : D → ℝ) : ℝ :=
  p.mean fun x => w (g x) * (p.conditional g f (g x)).entropy (r (g x))

theorem mean_sub (p : FiniteLaw Ω) (f g : Ω → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem weightedConditionalEntropy_nonneg (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (r : D → FiniteLaw B) (w : D → ℝ)
    (hw : ∀ d, 0 ≤ w d)
    (hr : ∀ d, 0 < (p.map g).mass d → (p.conditional g f d).Dominated (r d)) :
    0 ≤ p.weightedConditionalEntropy g f r w := by
  unfold weightedConditionalEntropy
  have hm := p.map_mean g (fun d => w d * (p.conditional g f d).entropy (r d))
  simp only [Function.comp_def] at hm
  rw [← hm]
  apply Finset.sum_nonneg
  intro d _
  rcases ((p.map g).nonneg d).eq_or_lt with hd | hd
  · simp [← hd]
  · exact mul_nonneg hd.le (mul_nonneg (hw d) (entropy_nonneg (hr d hd)))

/-- Refining an observation increases the expected conditional entropy against a fixed
reference. The weight may vary across fine observations as long as the corresponding
coarse score is averaged with the same weight. -/
theorem mean_weightedLogScore_eq_sub (p : FiniteLaw Ω) (g : Ω → D) (h : Ω → E)
    (k : E → D) (hg : ∀ x, g x = k (h x)) (f : Ω → B) (q : FiniteLaw B)
    (w : E → ℝ) :
    p.mean (fun x => w (h x) * p.conditionalLogScore g f q x) =
      p.weightedConditionalEntropy h f (fun _ => q) w -
      p.weightedConditionalEntropy h f (fun e => p.conditional g f (k e)) w := by
  unfold weightedConditionalEntropy
  rw [p.mean_conditional_entropy h f w (fun _ => q),
    p.mean_conditional_entropy h f w (fun e => p.conditional g f (k e)), ← p.mean_sub]
  apply congrArg p.mean
  funext x
  rw [conditionalLogScore, hg x]
  ring

theorem mean_weightedLogScore_le (p : FiniteLaw Ω) (g : Ω → D) (h : Ω → E)
    (k : E → D) (hg : ∀ x, g x = k (h x)) (f : Ω → B) (q : FiniteLaw B)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    p.mean (fun x => w (h x) * p.conditionalLogScore g f q x) ≤
      p.weightedConditionalEntropy h f (fun _ => q) w := by
  rw [p.mean_weightedLogScore_eq_sub g h k hg]
  exact sub_le_self _ (p.weightedConditionalEntropy_nonneg h f _ _ hw
    (p.conditional_dominated_of_refines g h k hg f))

/-- The conditional law of a coordinate is dominated by a fixed reference if every
realized sample value of that coordinate is on the reference support. -/
theorem conditional_dominated_of_support (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (q : FiniteLaw B) (hq : ∀ x, 0 < p.mass x → 0 < q.mass (f x))
    (d : D) (hd : 0 < (p.map g).mass d) :
    (p.conditional g f d).Dominated q := by
  intro b hb
  have hJ : 0 < (p.map (fun x => (g x, f x))).mass (d, b) := by
    rw [joint_mass_eq]
    exact mul_pos hd hb
  rw [map_mass] at hJ
  have hex : ∃ x ∈ Finset.univ.filter (fun x => (g x, f x) = (d, b)), 0 < p.mass x := by
    by_contra! h
    exact hJ.not_ge (Finset.sum_nonpos h)
  obtain ⟨x, hx, hpos⟩ := hex
  rw [← (Prod.mk.inj (Finset.mem_filter.mp hx).2).2]
  exact hq x hpos

/-- The mass of the selected branch of a prefix atom, as a fraction of that atom. -/
noncomputable def branchWeight (p : FiniteLaw Ω) (g : Ω → D) (z : Ω → Bool) (d : D) : ℝ :=
  (p.map (fun x => (g x, z x))).mass (d, true) / (p.map g).mass d

private theorem branch_mass_le (p : FiniteLaw Ω) (g : Ω → D) (z : Ω → Bool) (f : Ω → B)
    (d : D) (b : B) :
    (p.map (fun x => ((g x, z x), f x))).mass ((d, true), b) ≤
      (p.map (fun x => (g x, f x))).mass (d, b) := by
  simp only [map_mass, Prod.mk.injEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1.1,
      (Finset.mem_filter.mp hx).2.2⟩) fun x _ _ => p.nonneg x

theorem branchWeight_mul_conditional_le (p : FiniteLaw Ω) (g : Ω → D) (z : Ω → Bool)
    (f : Ω → B) (d : D) (b : B) :
    p.branchWeight g z d * (p.conditional (fun x => (g x, z x)) f (d, true)).mass b ≤
      (p.conditional g f d).mass b := by
  rcases ((p.map g).nonneg d).eq_or_lt with hd | hd
  · simpa [branchWeight, ← hd] using (p.conditional g f d).nonneg b
  have h := p.branch_mass_le g z f d b
  rw [p.joint_mass_eq (fun x => (g x, z x)) f, p.joint_mass_eq g f] at h
  unfold branchWeight
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  simpa only [mul_comm] using h

/-- On a selected branch, the expected prefix score is bounded below by the
negative selected cost and four times the unrestricted prefix cost. -/
theorem selected_mean_logScore_lower (p : FiniteLaw Ω) (g : Ω → D) (z : Ω → Bool)
    (f : Ω → B) (q : FiniteLaw B)
    (hq : ∀ x, 0 < p.mass x → 0 < q.mass (f x)) :
    -(p.weightedConditionalEntropy (fun x => (g x, z x)) f (fun _ => q)
      (fun d => if d.2 then 1 else 0)) -
      4 * p.weightedConditionalEntropy g f (fun _ => q) (fun _ => 1) ≤
    p.mean (fun x => (if z x then 1 else 0) * p.conditionalLogScore g f q x) := by
  let H (x : Ω) := (g x, z x)
  let weight (d : D × Bool) : ℝ := if d.2 then 1 else 0
  let R := p.conditional g f
  let P := p.conditional H f
  have h := p.mean_weightedLogScore_eq_sub g H Prod.fst (fun _ => rfl) f q weight
  change _ ≤ p.mean (fun x => weight (H x) * p.conditionalLogScore g f q x)
  rw [h]
  have hweighted (r : D × Bool → FiniteLaw B) :
      p.weightedConditionalEntropy H f r weight =
        ∑ d, (p.map H).mass (d, true) * (P (d, true)).entropy (r (d, true)) := by
    unfold weightedConditionalEntropy
    have hm := p.map_mean H (fun d => weight d * (P d).entropy (r d))
    simp only [Function.comp_def] at hm
    rw [← hm]
    simp [mean, Fintype.sum_prod_type, weight]
  have hunweighted :
      p.weightedConditionalEntropy g f (fun _ => q) (fun _ => 1) =
        ∑ d, (p.map g).mass d * (R d).entropy q := by
    unfold weightedConditionalEntropy
    have hm := p.map_mean g (fun d => (R d).entropy q)
    simp only [Function.comp_def, one_mul] at hm ⊢
    rw [← hm]
    rfl
  have hsum :
      (∑ d, (p.map H).mass (d, true) * (P (d, true)).entropy (R d)) ≤
        2 * (∑ d, (p.map H).mass (d, true) * (P (d, true)).entropy q) +
        4 * (∑ d, (p.map g).mass d * (R d).entropy q) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    have hbranch := p.joint_mass_le g z d true
    rcases ((p.map H).nonneg (d, true)).eq_or_lt with hd | hd
    · simp only [← hd, zero_mul, zero_add, mul_zero]
      rcases ((p.map g).nonneg d).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul, mul_zero]
      · exact mul_nonneg (by norm_num) (mul_nonneg hpos.le
          (entropy_nonneg (p.conditional_dominated_of_support g f q hq d hpos)))
    have hfull := hd.trans_le hbranch
    let w := p.branchWeight g z d
    have hw₀ : 0 ≤ w := div_nonneg hd.le hfull.le
    have hw₁ : w ≤ 1 := (div_le_one₀ hfull).mpr hbranch
    have hpq := p.conditional_dominated_of_support H f q hq (d, true) hd
    have hrq := p.conditional_dominated_of_support g f q hq d hfull
    have hmix := weighted_entropy_le hpq hrq hw₀ hw₁
      (p.branchWeight_mul_conditional_le g z f d)
    have hscale := mul_le_mul_of_nonneg_left hmix hfull.le
    have hfactor : (p.map g).mass d * w = (p.map H).mass (d, true) := by
      unfold w branchWeight
      field_simp
      rfl
    calc
      _ = (p.map g).mass d * (w * (P (d, true)).entropy (R d)) := by rw [← mul_assoc, hfactor]
      _ ≤ _ := hscale.trans_eq (by
        rw [mul_add]
        calc
          _ = 2 * ((p.map g).mass d * w) * (P (d, true)).entropy q +
              4 * ((p.map g).mass d * (R d).entropy q) := by ring
          _ = _ := by rw [hfactor, mul_assoc 2])
  change -(p.weightedConditionalEntropy H f (fun _ => q) weight) -
    4 * p.weightedConditionalEntropy g f (fun _ => q) (fun _ => 1) ≤
    p.weightedConditionalEntropy H f (fun _ => q) weight -
      p.weightedConditionalEntropy H f (fun e => R e.1) weight
  rw [hweighted, hweighted, hunweighted]
  linarith only [hsum]

end Lorentz.Adaptive.FiniteLaw
