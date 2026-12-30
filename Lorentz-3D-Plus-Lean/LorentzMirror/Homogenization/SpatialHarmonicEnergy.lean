import LorentzMirror.Homogenization.PhysicalWalkHarmonic

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

private theorem terminalFibre_sum {I T E : Type*} [Fintype I] [Fintype T] [Fintype E]
    (endpoint : E → I ⊕ T) :
    (∑ e, (endpoint e).elim (fun _ => (0 : ℝ)) (fun _ => 1)) =
      ∑ t : T, ((endpointFibre endpoint (.inr t)).card : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ endpoint
    (fun e => (endpoint e).elim (fun _ => (0 : ℝ)) (fun _ => 1)), Fintype.sum_sum_type]
  have h (v : I ⊕ T) : (∑ e ∈ endpointFibre endpoint v,
      (endpoint e).elim (fun _ => (0 : ℝ)) (fun _ => 1)) =
      ((endpointFibre endpoint v).card : ℝ) * v.elim (fun _ => 0) (fun _ => 1) := by
    have he (e : E) (he : e ∈ endpointFibre endpoint v) : endpoint e = v := by
      simpa [endpointFibre] using he
    rw [Finset.sum_congr rfl (fun e he' => congrArg
      (fun x : I ⊕ T => x.elim (fun _ => (0 : ℝ)) (fun _ => 1)) (he e he')),
      Finset.sum_const,nsmul_eq_mul]
  change (∑ x : I, ∑ e ∈ endpointFibre endpoint (.inl x), _) +
    (∑ t : T, ∑ e ∈ endpointFibre endpoint (.inr t), _) = _
  simp only [h, Sum.elim_inl, Sum.elim_inr, mul_zero, mul_one, Finset.sum_const_zero, zero_add]

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "X" => V.Interior ω K ⊕ V.Terminal

private theorem physicalTerminal_totalCard (t : V.Terminal) :
    ((endpointFibre (G).head (.inr t)).card : ℝ) + ((endpointFibre (G).tail (.inr t)).card : ℝ) = 1 := by
  have h := physicalTerminal_card V ω K s t
  by_cases ht : V.IsSource ω K O t
  · have hz : endpointFibre (G).head (.inr t) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun e he =>
        head_terminal_not_source V ω K s (e := e) (t := t) (by simpa [endpointFibre] using he) ht)
    simp [hz,ht] at h ⊢
    linarith
  · have hz : endpointFibre (G).tail (.inr t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hh : (G).tail e = .inr t := by simpa [endpointFibre] using he
      have hi := (V.tail_terminal_iff ω K O t e).mp hh
      apply ht
      rw [CutVolume.IsSource,← hi]
      exact e.property
    simpa [hz,ht] using h

/-- Zeroing terminal values costs at most one unit of energy per terminal
half when every vertex value is bounded by one in modulus. -/
theorem physical_zeroExtended_energy_charge (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    let u₀ : X → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    (∑ e, Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e))) ≤
      (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) + Fintype.card V.Terminal := by
  intro u₀
  let τ : X → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have ht : (∑ e, (τ ((G).head e) + τ ((G).tail e))) = (Fintype.card V.Terminal : ℝ) := by
    rw [Finset.sum_add_distrib, terminalFibre_sum, terminalFibre_sum, ← Finset.sum_add_distrib]
    simp only [physicalTerminal_totalCard V ω K s, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one]
  have hval (x : X) : Complex.normSq (u x) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) (hu x)
  have hpoint (e : V.Arrow ω K O) :
      Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e)) ≤
        Complex.normSq (u ((G).head e) - u ((G).tail e)) + (τ ((G).head e) + τ ((G).tail e)) := by
    cases hx : (G).head e with
    | inl x =>
      cases hy : (G).tail e with
      | inl y => simp [u₀, τ]
      | inr t => simpa only [u₀, τ, Sum.elim_inl, Sum.elim_inr, sub_zero, zero_add] using
          (hval (.inl x)).trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))
    | inr t =>
      cases hy : (G).tail e with
      | inl y => simpa only [u₀, τ, Sum.elim_inl, Sum.elim_inr, zero_sub, Complex.normSq_neg,
          add_zero] using (hval (.inl y)).trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))
      | inr a => simp [u₀, τ, Complex.normSq_nonneg, add_nonneg]
  calc
    _ ≤ ∑ e, (Complex.normSq (u ((G).head e) - u ((G).tail e)) + (τ ((G).head e) + τ ((G).tail e))) :=
      Finset.sum_le_sum fun e _ => hpoint e
    _ = (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) +
        (Fintype.card V.Terminal : ℝ) := by rw [Finset.sum_add_distrib, ht]

/-- The exact finite cut-graph energy bound for the spatial grounded
harmonic value. -/
theorem physicalHarmonicWalk_zeroExtended_energy (f : State d → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    let u := physicalHarmonicWalk V ω K s f
    let u₀ : X → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    (∑ e, Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e))) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) +
      Fintype.card V.Terminal := by
  intro u u₀
  have hnorm (x : X) : ‖u x‖ ≤ 1 := by
    dsimp only [u, physicalHarmonicWalk]
    cases x with
    | inl x => exact norm_chartWalkMean_le _ _ _ zero_le_one hf
    | inr t =>
      simp only [Sum.elim_inr]
      split
      · exact norm_chartWalkMean_le _ _ _ zero_le_one hf
      · exact hf _
  refine (physical_zeroExtended_energy_charge V ω K s u hnorm).trans (add_le_add ?_ le_rfl)
  apply physical_harmonic_energy_le_sinkCount V ω K s u
    (physicalHarmonicWalk_star_zero V ω K s f zero_le_one hf)
  intro t _
  rw [← Complex.sq_norm]
  exact pow_le_one₀ (norm_nonneg _) (hnorm (.inr t))

end LorentzMirror.Homogenization
