import LorentzMirror.Homogenization.FiniteCovariance

open scoped BigOperators

namespace LorentzMirror.Homogenization

variable {Ω : Type*} [Fintype Ω]

/-- The weighted conditional payoff on one finite history fiber. An empty
or zero-mass fiber has conditional payoff zero. -/
noncomputable def posteriorMean {H : Type*} (weight : Ω → ℝ) (history : Ω → H)
    (payoff : Ω → ℂ) (h : H) : ℂ := by
  classical
  let fiber := Finset.univ.filter (fun ω => history ω = h)
  exact (∑ ω ∈ fiber, (weight ω : ℂ) * payoff ω) / ((∑ ω ∈ fiber, weight ω : ℝ) : ℂ)

/-- Every finite conditional payoff has the same weighted fiber sums as
the unobserved payoff. -/
theorem posteriorMean_centered {H : Type*} (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (history : Ω → H) (payoff : Ω → ℂ) :
    HasZeroFiberMean weight history (payoff - posteriorMean weight history payoff ∘ history) := by
  classical
  intro h
  let fiber := Finset.univ.filter (fun ω => history ω = h)
  let m : ℝ := ∑ ω ∈ fiber, weight ω
  let total : ℂ := ∑ ω ∈ fiber, (weight ω : ℂ) * payoff ω
  change ∑ ω ∈ fiber, (weight ω : ℂ) *
    (payoff ω - posteriorMean weight history payoff (history ω)) = 0
  calc
    _ = ∑ ω ∈ fiber, (weight ω : ℂ) * (payoff ω - total / (m : ℂ)) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2]
      rfl
    _ = total - (m : ℂ) * (total / (m : ℂ)) := by
      simp [total, m, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = 0 := by
      by_cases hzero : m = 0
      · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hw ω)).mp hzero
        have ht : total = 0 := Finset.sum_eq_zero fun ω hω => by simp [hz ω hω]
        simp [ht, hzero]
      · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hzero
        rw [mul_comm (m : ℂ), div_mul_cancel₀ _ hmc, sub_self]

/-- Once a payoff is determined by the history, it agrees with its
conditional mean at every sample with positive weight. -/
theorem posteriorMean_apply_of_observed {H : Type*} (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (history : Ω → H) (observed : H → ℂ)
    (ω : Ω) (hω : weight ω ≠ 0) :
    posteriorMean weight history (observed ∘ history) (history ω) = observed (history ω) := by
  classical
  let fiber := Finset.univ.filter (fun a => history a = history ω)
  let mass : ℝ := ∑ a ∈ fiber, weight a
  have hmem : ω ∈ fiber := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hmass : 0 < mass :=
    (lt_of_le_of_ne (hw ω) (Ne.symm hω)).trans_le
      (Finset.single_le_sum (fun a _ => hw a) hmem)
  have hcast : (mass : ℂ) ≠ 0 := by exact_mod_cast hmass.ne'
  change (∑ a ∈ fiber, (weight a : ℂ) * observed (history a)) / (mass : ℂ) =
    observed (history ω)
  rw [div_eq_iff hcast, mul_comm (observed (history ω))]
  calc
    _ = ∑ a ∈ fiber, (weight a : ℂ) * observed (history ω) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp [mass, Finset.sum_mul]

/-- A refinement determines the earlier history, so its centered
conditional payoff is also centered given the earlier history. -/
theorem HasZeroFiberMean.of_refinement {H K : Type*} [Fintype K]
    {weight : Ω → ℝ} {history : Ω → H} {fine : Ω → K} {delta : Ω → ℂ}
    (hzero : HasZeroFiberMean weight fine delta) (forget : K → H)
    (href : history = forget ∘ fine) :
    HasZeroFiberMean weight history delta := by
  classical
  intro h
  rw [← Finset.sum_fiberwise _ fine]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : forget k = h
  · have hf : (Finset.univ.filter (fun ω => history ω = h)).filter (fun ω => fine ω = k) =
        Finset.univ.filter (fun ω => fine ω = k) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, href, Function.comp_apply]
      exact ⟨And.right, fun he => ⟨(congrArg forget he).trans hk, he⟩⟩
    rw [hf]
    exact hzero k
  · have hf : (Finset.univ.filter (fun ω => history ω = h)).filter (fun ω => fine ω = k) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
      have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
      have he := (Finset.mem_filter.mp hω).2
      rw [href, Function.comp_apply, he] at hh
      exact hk hh
    rw [hf, Finset.sum_empty]

/-- The actual weighted posterior increments have conditional mean zero
along any deterministic refinement of the revealed history. -/
theorem posteriorMean_increment_centered {H K : Type*} [Fintype K]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (payoff : Ω → ℂ)
    (history : Ω → H) (fine : Ω → K) (forget : K → H)
    (href : history = forget ∘ fine) :
    HasZeroFiberMean weight history
      (posteriorMean weight fine payoff ∘ fine - posteriorMean weight history payoff ∘ history) := by
  classical
  have h₁ := posteriorMean_centered weight hw history payoff
  have h₂ := (posteriorMean_centered weight hw fine payoff).of_refinement forget href
  intro h
  have hz := sub_eq_zero.mpr ((h₁ h).trans (h₂ h).symm)
  rw [← Finset.sum_sub_distrib] at hz
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) hz
  simp only [Pi.sub_apply, Function.comp_apply]
  ring

/-- The finite two-source bound for conditional means computed from the
actual weighted samples. The remaining local input is the proportional
change of the two posterior means at each reveal. -/
theorem finitePair_two_source_means (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (payoffA payoffB : Ω → ℂ) (N : ℕ) (H : ℕ → Type*) [∀ j, Fintype (H j)]
    (history : ∀ j, Ω → H j) (forget : ∀ j, H (j + 1) → H j)
    (href : ∀ j, history j = forget j ∘ history (j + 1))
    (initial : H 0) (hinit : history 0 = fun _ => initial)
    (ratio : ℕ → Ω → ℝ) (hr : ∀ j < N, ∀ ω, ratio j ω ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j < N, ∀ ω,
      posteriorMean weight (history (j + 1)) payoffB (history (j + 1) ω) -
          posteriorMean weight (history j) payoffB (history j ω) =
        (-(ratio j ω : ℂ)) *
          (posteriorMean weight (history (j + 1)) payoffA (history (j + 1) ω) -
            posteriorMean weight (history j) payoffA (history j ω))) :
    let X j := posteriorMean weight (history j) payoffA ∘ history j
    let Y j := posteriorMean weight (history j) payoffB ∘ history j
    let u := posteriorMean weight (history 0) payoffA initial
    let v := posteriorMean weight (history 0) payoffB initial
    finitePair weight (Y N - fun _ => v) (Y N - fun _ => v) +
      finitePair weight payoffB (X N) ≤ (∑ ω, weight ω) * payoffPair v u := by
  let A j := posteriorMean weight (history j) payoffA
  let B j := posteriorMean weight (history j) payoffB
  let X j := A j ∘ history j
  let Y j := B j ∘ history j
  let u := A 0 initial
  let v := B 0 initial
  change finitePair weight (Y N - fun _ => v) (Y N - fun _ => v) +
    finitePair weight payoffB (X N) ≤ (∑ ω, weight ω) * payoffPair v u
  refine finitePair_two_source_posterior weight hw X Y N ratio H history A B u v payoffB
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ hr hstep
  · funext ω
    exact congrArg (posteriorMean weight (history 0) payoffA) (congrFun hinit ω)
  · funext ω
    exact congrArg (posteriorMean weight (history 0) payoffB) (congrFun hinit ω)
  · intro j _
    exact posteriorMean_increment_centered weight hw payoffA _ _ (forget j) (href j)
  · intro j _
    exact posteriorMean_increment_centered weight hw payoffB _ _ (forget j) (href j)
  · exact posteriorMean_centered weight hw _ payoffB

/-- If the first path's terminal payoff has been revealed, the last
cross term in the covariance inequality uses the two actual payoffs. -/
theorem finitePair_posterior_observed_right {H : Type*}
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (history : Ω → H)
    (payoff : Ω → ℂ) (observed : H → ℂ) :
    finitePair weight payoff (posteriorMean weight history (observed ∘ history) ∘ history) =
      finitePair weight payoff (observed ∘ history) := by
  classical
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : weight ω = 0
  · simp [hω]
  · simp only [Function.comp_apply, posteriorMean_apply_of_observed weight hw history observed ω hω]

end LorentzMirror.Homogenization
