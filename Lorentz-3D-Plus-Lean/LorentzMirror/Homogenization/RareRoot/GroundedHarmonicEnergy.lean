import LorentzMirror.Homogenization.RareRoot.FiniteHarmonicCharge

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω C s
local notation "G" => V.directed ω C O

/-- The grounded version of the actual walk potential used for
interval comparisons. -/
noncomputable def groundedPhysicalHarmonicWalk (f : State d → ℂ) :
    V.Interior ω C ⊕ V.Terminal → ℂ :=
  Sum.elim (fun x => physicalHarmonicWalk V ω C s f (.inl x)) (fun _ => 0)

theorem norm_physicalHarmonicWalk_le_one (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (x : V.Interior ω C ⊕ V.Terminal) : ‖physicalHarmonicWalk V ω C s f x‖ ≤ 1 := by
  cases x with
  | inl x =>
    unfold physicalHarmonicWalk
    exact norm_chartWalkMean_le _ _ _ (by norm_num) hf
  | inr t =>
    unfold physicalHarmonicWalk
    change ‖(if ht : V.IsSource ω C O t then _ else f t.val.state)‖ ≤ 1
    split
    · exact norm_chartWalkMean_le _ _ _ (by norm_num) hf
    · exact hf _

/-- Every physical terminal contributes exactly one incidence to the
grounded jump energy count. -/
theorem physicalTerminal_incidence_count (t : V.Terminal) :
    (endpointFibre (G).head (.inr t)).card + (endpointFibre (G).tail (.inr t)).card = 1 := by
  have hM (p : V.Arrow ω C O → V.Interior ω C ⊕ V.Terminal) (e : V.Arrow ω C O) :
      e ∈ endpointFibre p (.inr t) ↔ p e = .inr t := by simp [endpointFibre]
  obtain ⟨hs,ht⟩ := V.terminal_source_or_sink ω C O t
  by_cases h : V.IsSource ω C O t
  · have hhead : endpointFibre (G).head (.inr t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact head_terminal_not_source V ω C s ((hM _ _).mp he) h
    have htail := Finset.card_eq_one_iff_existsUnique.mpr
      (show ∃! e, e ∈ endpointFibre (G).tail (.inr t) by
        simp only [hM]
        exact hs.mp h)
    simp [hhead,htail]
  · have htail : endpointFibre (G).tail (.inr t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have he' := (V.tail_terminal_iff ω C O t e).mp ((hM _ _).mp he)
      apply h
      rw [CutVolume.IsSource,← he']
      exact e.property
    have hhead := Finset.card_eq_one_iff_existsUnique.mpr
      (show ∃! e, e ∈ endpointFibre (G).head (.inr t) by
        simp only [hM]
        exact ht.mp h)
    simp [hhead,htail]

set_option maxHeartbeats 550000 in
/-- Grounding the terminal values in the actual bounded harmonic
potential costs at most one per terminal in addition to the true
harmonic energy. -/
theorem groundedPhysicalHarmonicWalk_energy_le (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    let u := groundedPhysicalHarmonicWalk V ω C s f
    ∑ e : V.Arrow ω C O, Complex.normSq (u ((G).head e) - u ((G).tail e)) ≤
      (3/2 : ℝ) * Fintype.card V.Terminal := by
  classical
  intro u
  let v := physicalHarmonicWalk V ω C s f
  let term : V.Interior ω C ⊕ V.Terminal → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hnorm (x : V.Interior ω C ⊕ V.Terminal) : Complex.normSq (v x) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) (norm_physicalHarmonicWalk_le_one V ω C s f hf x)
  have hpt (e : V.Arrow ω C O) :
      Complex.normSq (u ((G).head e) - u ((G).tail e)) ≤
      Complex.normSq (v ((G).head e) - v ((G).tail e)) + (term ((G).head e) + term ((G).tail e)) := by
    cases hh : (G).head e <;> cases ht : (G).tail e <;>
      simp only [u,groundedPhysicalHarmonicWalk,hh,ht,term,Sum.elim_inl,Sum.elim_inr]
    · simp [v]
    · rename_i x t
      rw [sub_zero]
      exact (hnorm (.inl x)).trans (by linarith [Complex.normSq_nonneg (v (.inl x) - v (.inr t))])
    · rename_i t x
      rw [zero_sub,Complex.normSq_neg]
      exact (hnorm (.inl x)).trans (by linarith [Complex.normSq_nonneg (v (.inr t) - v (.inl x))])
    · simp only [sub_zero,Complex.normSq_zero]
      exact add_nonneg (Complex.normSq_nonneg _) (by norm_num)
  have hsum (f : V.Arrow ω C O → V.Interior ω C ⊕ V.Terminal) :
      ∑ e, term (f e) = ∑ t : V.Terminal, ((endpointFibre f (.inr t)).card : ℝ) := by
    let filt (x : V.Interior ω C ⊕ V.Terminal) :=
      @Finset.filter _ (fun e => f e = x) (fun e => Classical.decEq _ (f e) x) Finset.univ
    have hfilter (x : V.Interior ω C ⊕ V.Terminal) : endpointFibre f x = filt x := by
      ext e
      simp [endpointFibre,filt]
    have hgroup :
        (∑ x : V.Interior ω C ⊕ V.Terminal, ∑ e ∈ endpointFibre f x, term (f e)) =
          ∑ e, term (f e) := by
      simp_rw [hfilter]
      exact @Finset.sum_fiberwise _ _ ℝ _ (Classical.decEq _) _ Finset.univ f (fun e => term (f e))
    rw [← hgroup,Fintype.sum_sum_type]
    have h₀ (x : V.Interior ω C) : (∑ e ∈ endpointFibre f (.inl x), term (f e)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have h : f e = .inl x := by simpa [endpointFibre] using he
      rw [h]
      rfl
    have h₁ (t : V.Terminal) : (∑ e ∈ endpointFibre f (.inr t), term (f e)) =
        ((endpointFibre f (.inr t)).card : ℝ) := by
      calc
        _ = ∑ e ∈ endpointFibre f (.inr t), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          have h : f e = .inr t := by simpa [endpointFibre] using he
          rw [h]
          rfl
        _ = _ := by simp
    simp only [endpointFibre] at h₀ h₁ ⊢
    simp only [h₀,h₁,Finset.sum_const_zero,zero_add]
  have hterminal : (∑ e, (term ((G).head e) + term ((G).tail e))) =
      (Fintype.card V.Terminal : ℝ) := by
    rw [Finset.sum_add_distrib,hsum,hsum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _t : V.Terminal, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        exact_mod_cast physicalTerminal_incidence_count V ω C s t
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have htrue : (∑ e, Complex.normSq (v ((G).head e) - v ((G).tail e))) ≤
      (Fintype.card V.Terminal : ℝ) / 2 := by
    rw [← finiteHarmonic_sinkCount_eq_half V ω C s]
    apply physical_harmonic_energy_le_sinkCount V ω C s v
      (physicalHarmonicWalk_star_zero V ω C s f (by norm_num) hf)
    exact fun t _ => hnorm (.inr t)
  refine (Finset.sum_le_sum fun e _ => hpt e).trans ?_
  rw [Finset.sum_add_distrib,hterminal]
  linarith

/-- The finite endpoint charging estimate in (25) for the
grounded physical harmonic walk. -/
theorem finiteDoubleSource_grounded_harmonic_charge (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    let u := groundedPhysicalHarmonicWalk V ω C s f
    finiteDoubleSourceEndpointCharge V ω C s B R H roots extra
      (fun e => Complex.normSq (u ((G).head e) - u ((G).tail e))) ≤
        (3 * H : ℝ) * Fintype.card V.Terminal := by
  intro u
  refine (finiteDoubleSource_endpoint_charge V ω C s B R H roots extra _
    (fun _ => Complex.normSq_nonneg _)).trans ?_
  calc
    _ ≤ (2 * H : ℝ) * ((3/2 : ℝ) * Fintype.card V.Terminal) :=
      mul_le_mul_of_nonneg_left (groundedPhysicalHarmonicWalk_energy_le V ω C s f hf) (by positivity)
    _ = _ := by ring

end LorentzMirror.Homogenization
