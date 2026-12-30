import LorentzMirror.Homogenization.CommonWalkTapeLaw
import LorentzMirror.Homogenization.ExitScoreSampling
import LorentzMirror.Homogenization.StoppedLimit

open Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

private theorem chart_terminal_persists (A : PortWalkChart d) (start : PhysicalDart d)
    (coins : ℕ → PortCoin d) {k n : ℕ} (hkn : k ≤ n) {x : State d}
    (h : A.headAt start coins k = .inr x) : A.headAt start coins n = .inr x := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [PortWalkChart.headAt,ih]; rfl

/-- A walk still on an interior vertex has zero truncated payoff. Once
a physical terminal is reached the payoff keeps that terminal's name. -/
noncomputable def chartExitPrefix (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) (M : ℕ) (coins : ℕ → PortCoin d) : ℂ :=
  Sum.elim (fun _ => 0) f (A.headAt start coins M)

/-- The graph-walk payoff, with zero assigned to a nonabsorbing walk. -/
noncomputable def chartExitPayoff (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) (coins : ℕ → PortCoin d) : ℂ :=
  if h : ∃ n x, A.headAt start coins n = .inr x then
    chartExitPrefix A start f (Nat.find h) coins else 0

theorem chartExitPrefix_eq_of_absorbed (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) (M : ℕ) (coins : ℕ → PortCoin d)
    (h : chartHeadSite (A.headAt start coins M) = none) :
    chartExitPrefix A start f M coins = chartExitPayoff A start f coins := by
  cases he : A.headAt start coins M with
  | inl x => rw [he] at h; cases h
  | inr x =>
    let hStop : ∃ n y, A.headAt start coins n = .inr y := ⟨M,x,he⟩
    have hm := Nat.find_min' hStop (show ∃ y, A.headAt start coins M = .inr y from ⟨x,he⟩)
    obtain ⟨y,hy⟩ := Nat.find_spec hStop
    have hxy : x = y := Sum.inr.inj (he.symm.trans (chart_terminal_persists A start coins hm hy))
    rw [chartExitPayoff,dite_eq_left hStop,chartExitPrefix,he,chartExitPrefix,hy,hxy]

theorem chartExitPrefix_eventually_eq (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) (coins : ℕ → PortCoin d) :
    ∀ᶠ M in atTop, chartExitPrefix A start f M coins = chartExitPayoff A start f coins := by
  by_cases h : ∃ n x, A.headAt start coins n = .inr x
  · obtain ⟨n,x,hx⟩ := h
    filter_upwards [eventually_ge_atTop n] with M hM
    apply chartExitPrefix_eq_of_absorbed
    rw [chart_terminal_persists A start coins hM hx]
    rfl
  · exact Eventually.of_forall fun M => by
      rw [chartExitPayoff,dite_eq_right h,chartExitPrefix]
      cases he : A.headAt start coins M with
      | inl x => rfl
      | inr x => exact (h ⟨M,x,he⟩).elim

theorem chartExitPrefix_norm_le (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (M : ℕ)
    (coins : ℕ → PortCoin d) :
    ‖chartExitPrefix A start f M coins‖ ≤ R := by
  unfold chartExitPrefix
  cases A.headAt start coins M with
  | inl x => simpa using hR
  | inr x => exact hf x

theorem chartExitPayoff_norm_le (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (coins : ℕ → PortCoin d) :
    ‖chartExitPayoff A start f coins‖ ≤ R := by
  unfold chartExitPayoff
  split
  · exact chartExitPrefix_norm_le A start f hR hf _ coins
  · simpa using hR

theorem measurable_chartExitPrefix (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) (M : ℕ) : Measurable (chartExitPrefix A start f M) := by
  letI : MeasurableSpace (ChoiceTape (PortCoin d) M) := ⊤
  letI : MeasurableSingletonClass (ChoiceTape (PortCoin d) M) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun coins : ℕ → PortCoin d => chronologicalCoinTape coins M) :=
    measurable_to_countable' fun z => (walkCoin_prefix_atom_measurable M z).1
  have hF : Measurable (fun z : ChoiceTape (PortCoin d) M =>
      Sum.elim (fun _ => (0 : ℂ)) f (chartTapeHead A M start z)) := measurable_of_countable _
  convert hF.comp hm using 1
  funext coins
  rw [Function.comp_apply,chartTapeHead_eq_headAt,chartExitPrefix]

theorem measurable_chartExitPayoff (A : PortWalkChart d) (start : PhysicalDart d)
    (f : State d → ℂ) : Measurable (chartExitPayoff A start f) := by
  apply measurable_of_tendsto_metrizable (f := fun M => chartExitPrefix A start f M)
    (fun M => measurable_chartExitPrefix A start f M)
  apply tendsto_pi_nhds.mpr
  intro coins
  apply tendsto_const_nhds.congr'
  filter_upwards [chartExitPrefix_eventually_eq A start f coins] with M hm
  exact hm.symm

private theorem payoffPair_abs_le (a b : ℂ) : |payoffPair a b| ≤ ‖a‖ * ‖b‖ := by
  rw [payoffPair_eq_re]
  calc
    _ ≤ ‖a * star b‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul,norm_star]

/-- Uniform bound on the actual scalar test when all bounded payoffs
and the observed test share a bound. -/
theorem exitScore_abs_le {true₁ true₂ test walk₁ walk₂ : ℂ} {R : ℝ}
    (h₁ : ‖true₁‖ ≤ R) (h₂ : ‖true₂‖ ≤ R) (hg : ‖test‖ ≤ R)
    (hu : ‖walk₁‖ ≤ R) (hv : ‖walk₂‖ ≤ R) :
    |exitScore true₁ true₂ test walk₁ walk₂| ≤ 7 * R^2 := by
  have hR := (norm_nonneg _).trans hg
  have hterm : |payoffPair (true₂-walk₂) test| ≤ (2*R)*R :=
    (payoffPair_abs_le _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (by linarith [h₂,hv])) hg (norm_nonneg _) (by positivity))
  have htest : |payoffPair test test| ≤ R*R :=
    (payoffPair_abs_le _ _).trans (mul_le_mul hg hg (norm_nonneg _) hR)
  have hcross : |payoffPair true₂ true₁| ≤ R*R :=
    (payoffPair_abs_le _ _).trans (mul_le_mul h₂ h₁ (norm_nonneg _) hR)
  have hwalk : |payoffPair walk₂ walk₁| ≤ R*R :=
    (payoffPair_abs_le _ _).trans (mul_le_mul hv hu (norm_nonneg _) hR)
  let a := 2 * payoffPair (true₂-walk₂) test
  let b := payoffPair test test
  let c := payoffPair true₂ true₁
  let e := payoffPair walk₂ walk₁
  change |a-b+c-e| ≤ _
  calc
    _ ≤ |a-b+c| + |e| := abs_sub _ _
    _ ≤ (|a-b| + |c|) + |e| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|a| + |b|) + |c|) + |e| :=
      add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ 7 * R^2 := by
      dsimp only [a,b,c,e]
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith

/-- A cutoff can change the localized scalar only when one of the actual
named walks is still live. Conditioning or averaging over other data
does not enter this pointwise bound. -/
theorem chartExitScore_cutoff_error
    (A : PortWalkChart d) (starts : Fin 2 → PhysicalDart d) (coins : Fin 2 → ℕ → PortCoin d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (true₁ true₂ test : ℂ) (h₁ : ‖true₁‖ ≤ R) (h₂ : ‖true₂‖ ≤ R) (hg : ‖test‖ ≤ R)
    (M : ℕ) :
    let P j := chartExitPrefix A (starts j) f M (coins j)
    let F j := chartExitPayoff A (starts j) f (coins j)
    |exitScore true₁ true₂ test (P 0) (P 1) - exitScore true₁ true₂ test (F 0) (F 1)| ≤
      if chartHeadSite (A.headAt (starts 0) (coins 0) M) ≠ none ∨
          chartHeadSite (A.headAt (starts 1) (coins 1) M) ≠ none then 14 * R^2 else 0 := by
  intro P F
  split
  · exact (abs_sub _ _).trans (by
      have hp := exitScore_abs_le h₁ h₂ hg
        (chartExitPrefix_norm_le A (starts 0) f hR hf M (coins 0))
        (chartExitPrefix_norm_le A (starts 1) f hR hf M (coins 1))
      have hfull := exitScore_abs_le h₁ h₂ hg
        (chartExitPayoff_norm_le A (starts 0) f hR hf (coins 0))
        (chartExitPayoff_norm_le A (starts 1) f hR hf (coins 1))
      linarith)
  · rename_i h
    push Not at h
    have h₀ : P 0 = F 0 := chartExitPrefix_eq_of_absorbed A (starts 0) f M (coins 0) h.1
    have h₁ : P 1 = F 1 := chartExitPrefix_eq_of_absorbed A (starts 1) f M (coins 1) h.2
    rw [h₀,h₁,sub_self,abs_zero]

end LorentzMirror.Homogenization
