import LorentzMirror.Escape.Retention.PhysicalWitnessSuperposition
import Mathlib.Algebra.Ring.GeomSum

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

theorem current_energy_sqrt_add (G : CurrentLevel) (f g : G.Edge → ℝ) :
    Real.sqrt (G.energy (fun e => f e+g e)) ≤
      Real.sqrt (G.energy f) + Real.sqrt (G.energy g) := by
  have hf : 0 ≤ G.energy f := by unfold energy; positivity
  have hg : 0 ≤ G.energy g := by unfold energy; positivity
  have hfg : 0 ≤ G.energy (fun e => f e+g e) := by unfold energy; positivity
  have hsum : G.energy (fun e => f e+g e) =
      G.energy f + 2 * (∑ e, f e*g e) + G.energy g := by
    unfold energy
    simp_rw [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  have he := Real.sq_sqrt hfg
  have hsf := Real.sq_sqrt hf
  have hsg := Real.sq_sqrt hg
  have hn1 := Real.sqrt_nonneg (G.energy f)
  have hn2 := Real.sqrt_nonneg (G.energy g)
  have hn3 := Real.sqrt_nonneg (G.energy (fun e => f e+g e))
  change (∑ e, f e*g e) ≤ Real.sqrt (G.energy f)*Real.sqrt (G.energy g) at hcs
  by_contra! h
  have hstrict := mul_pos (sub_pos.mpr h)
    (show 0 < Real.sqrt (G.energy (fun e => f e+g e)) +
      (Real.sqrt (G.energy f)+Real.sqrt (G.energy g)) by linarith)
  nlinarith only [hsum,hcs,he,hsf,hsg,hstrict]

theorem current_energy_sqrt_sum {I : Type*} (G : CurrentLevel) (S : Finset I)
    (f : I → G.Edge → ℝ) :
    Real.sqrt (G.energy (fun e => ∑ i ∈ S, f i e)) ≤ ∑ i ∈ S, Real.sqrt (G.energy (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [energy]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (current_energy_sqrt_add G (f i) (fun e => ∑ i ∈ S, f i e)).trans (add_le_add le_rfl ih)

/-- The actual level currents can overlap across scales. The geometric
norm sum still gives a squared norm of order the number of witness
leaves, with the top transfer to the artificial copy included. -/
theorem witness_current_geometric_energy (G : CurrentLevel) (height : ℕ)
    (η D : ℝ) (hη : 0 ≤ η) (hη' : 2*η < 1) (hD : 0 ≤ D)
    (heightFlow : ℕ → G.Edge → ℝ) (top : G.Edge → ℝ)
    (hheight : ∀ r < height, G.energy (heightFlow r) ≤
      2*D*(2 : ℝ)^height*(2*η)^r)
    (htop : G.energy top ≤ (2 : ℝ)^(2*height)*η^height) :
    G.energy (fun e => (∑ r ∈ Finset.range height, heightFlow r e)+top e) ≤
      (2 : ℝ)^height*(Real.sqrt (2*D)/(1-Real.sqrt (2*η))+1)^2 := by
  let s := (2 : ℝ)^height
  let a := Real.sqrt (2*D)
  let θ := Real.sqrt (2*η)
  have hs : 0 ≤ s := by positivity
  have hθ : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ' : θ < 1 := by
    unfold θ
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hη')
  have hθpow (r : ℕ) : Real.sqrt ((2*η)^r) = θ^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg (by positivity) _),ih]
  have hgeom : ∑ r ∈ Finset.range height, θ^r ≤ 1/(1-θ) := by
    apply (le_div_iff₀ (sub_pos.mpr hθ')).mpr
    have he := geom_sum_mul_of_le_one hθ'.le height
    exact he.le.trans (sub_le_self _ (pow_nonneg hθ _))
  have hsum : Real.sqrt (G.energy (fun e => ∑ r ∈ Finset.range height, heightFlow r e)) ≤
      Real.sqrt s * (a/(1-θ)) := by
    refine (current_energy_sqrt_sum G _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ Finset.range height, Real.sqrt s*a*θ^r := by
        refine Finset.sum_le_sum fun r hr => (Real.sqrt_le_sqrt (hheight r (Finset.mem_range.mp hr))).trans_eq ?_
        change Real.sqrt (2*D*s*(2*η)^r) = _
        rw [Real.sqrt_mul (mul_nonneg (by positivity) hs),Real.sqrt_mul (by positivity : 0 ≤ 2*D),
          hθpow]
        unfold a
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum,← mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa using hgeom) (by unfold a; positivity)
  have htop' : Real.sqrt (G.energy top) ≤ Real.sqrt s := by
    apply Real.sqrt_le_sqrt
    refine htop.trans ?_
    rw [two_mul,pow_add]
    change s*s*η^height ≤ s
    rw [mul_assoc,← mul_pow]
    have hpow : (2*η)^height ≤ 1 := pow_le_one₀ (by positivity) hη'.le
    simpa using mul_le_mul_of_nonneg_left hpow hs
  let J : G.Edge → ℝ := fun e => (∑ r ∈ Finset.range height, heightFlow r e)+top e
  have hJ : Real.sqrt (G.energy J) ≤ Real.sqrt s*(a/(1-θ)+1) := by
    refine (current_energy_sqrt_add G _ _).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add hsum htop'
  have hj0 : 0 ≤ G.energy J := by unfold energy; positivity
  have hj2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ 2
  rwa [Real.sq_sqrt hj0,mul_pow,Real.sq_sqrt hs] at hj2

end LorentzMirror.Retention
