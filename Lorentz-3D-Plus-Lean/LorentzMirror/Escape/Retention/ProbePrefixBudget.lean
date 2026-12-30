import LorentzMirror.Escape.Retention.AdaptiveProbeComparison
import Mathlib.Tactic.Ring

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

/-- The charge is the sum over deterministic decision times under
the original prefix law. A prefix test can be charged once by
using a time-dependent reward on the history. -/
theorem probeCharge_eq_sum_prefix (K : List A → A → ℝ) (δ : List A → ℝ) (n : ℕ) (h : List A) :
    probeCharge K δ n h = ∑ j ∈ Finset.range n, probePayoff K δ j h := by
  induction n generalizing h with
  | zero => simp [probeCharge]
  | succ n ih =>
    rw [probeCharge,Finset.sum_range_succ']
    simp_rw [ih]
    simp only [probePayoff,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact add_comm _ _

/-- A pathwise cap on safe exceptional queries gives the same bound
on the total comparison charge. Zero-mass successors are irrelevant,
and a killed probe contributes no future queries. -/
theorem probeCharge_of_path_budget
    (K : List A → A → ℝ) (δ : List A → ℝ) (charge : List A → ℕ)
    (budget : ℕ → List A → ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hK : ∀ h a, 0 ≤ K h a) (hmass : ∀ h, ∑ a, K h a ≤ 1)
    (hδ : ∀ h, δ h ≤ p*(charge h : ℝ))
    (hcurrent : ∀ n h, charge h ≤ budget (n+1) h)
    (hbudget : ∀ n h a, 0 < K h a → charge h + budget n (a::h) ≤ budget (n+1) h)
    (n : ℕ) (h : List A) :
    probeCharge K δ n h ≤ p*(budget n h : ℝ) := by
  induction n generalizing h with
  | zero => simp [probeCharge]; positivity
  | succ n ih =>
    let remaining := budget (n+1) h - charge h
    have hrem : charge h + remaining = budget (n+1) h := by
      dsimp [remaining]
      have hc := hcurrent n h
      omega
    have hrem₀ : 0 ≤ p*(remaining : ℝ) := by positivity
    have hnext (a : A) : K h a * probeCharge K δ n (a::h) ≤ K h a * (p*(remaining : ℝ)) := by
      by_cases ha : 0 < K h a
      · have hb := hbudget n h a ha
        have hle : budget n (a::h) ≤ remaining := by dsimp [remaining]; omega
        apply mul_le_mul_of_nonneg_left _ ha.le
        exact (ih _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hp)
      · simp [le_antisymm (le_of_not_gt ha) (hK h a)]
    rw [probeCharge]
    calc
      _ ≤ p*(charge h : ℝ) + ∑ a, K h a * (p*(remaining : ℝ)) :=
        add_le_add (hδ h) (Finset.sum_le_sum fun a _ => hnext a)
      _ ≤ p*(charge h : ℝ) + p*(remaining : ℝ) := by
        rw [← Finset.sum_mul]
        exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (hmass h) hrem₀)
      _ = _ := by rw [← mul_add,← Nat.cast_add,hrem]

/-- Summing all deterministic-time exceptional-prefix probabilities
with the pathwise repeatCost charge gives a single finite probe bound. -/
theorem probePayoff_le_fresh_add_prefix_cost {A : Type*} [Fintype A]
    (frozen fresh : List A → A → ℝ) (reward repeatCost unsafeCost : List A → ℝ)
    (hF : ∀ h a, 0 ≤ frozen h a) (hFmass : ∀ h, ∑ a, frozen h a ≤ 1)
    (hR : ∀ h a, 0 ≤ fresh h a) (hRmass : ∀ h, ∑ a, fresh h a ≤ 1)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ h, (∑ a, max (frozen h a-fresh h a) 0) ≤ repeatCost h+unsafeCost h)
    (charge : List A → ℕ) (budget : ℕ → List A → ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hrepeatCost : ∀ h, repeatCost h ≤ p*(charge h : ℝ))
    (hcurrent : ∀ n h, charge h ≤ budget (n+1) h)
    (hbudget : ∀ n h a, 0 < fresh h a → charge h+budget n (a::h) ≤ budget (n+1) h)
    (n : ℕ) (h : List A) :
    probePayoff frozen reward n h ≤ probePayoff fresh reward n h +
      p*(budget n h : ℝ) + ∑ j ∈ Finset.range n, probePayoff fresh unsafeCost j h := by
  have hadd (n : ℕ) (h : List A) :
      probeCharge fresh (fun h => repeatCost h+unsafeCost h) n h =
        probeCharge fresh repeatCost n h + probeCharge fresh unsafeCost n h := by
    induction n generalizing h with
    | zero => simp [probeCharge]
    | succ n ih =>
      simp only [probeCharge,ih,mul_add,Finset.sum_add_distrib]
      ring
  have h₁ := probePayoff_le_fresh_add_charge frozen fresh reward (fun h => repeatCost h+unsafeCost h)
    hF hFmass hR hr hδ n h
  rw [hadd,probeCharge_eq_sum_prefix fresh unsafeCost] at h₁
  have h₂ := probeCharge_of_path_budget fresh repeatCost charge budget p hp hR hRmass
    hrepeatCost hcurrent hbudget n h
  linarith only [h₁,h₂]

end LorentzMirror.Retention
