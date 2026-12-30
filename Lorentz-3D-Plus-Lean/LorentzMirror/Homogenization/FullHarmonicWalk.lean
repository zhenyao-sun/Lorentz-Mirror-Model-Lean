import LorentzMirror.Homogenization.PhysicalChartPrefixMean
import LorentzMirror.Homogenization.PhysicalHarmonicTerminal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Harmonic value at an arrived head on the actual named chart. A
cut terminal is absorbing, and an unstopped infinite path pays zero. -/
noncomputable def chartWalkMean (A : PortWalkChart d) (a : PhysicalDart d)
    (f : State d → ℂ) : ℂ :=
  ∫ coins, chartExitPayoff A a f coins ∂walkCoinLaw d

theorem chartWalkMean_tendsto_prefix (A : PortWalkChart d) (a : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    Tendsto (fun n => ∫ coins, chartExitPrefix A a f n coins ∂walkCoinLaw d)
      atTop (𝓝 (chartWalkMean A a f)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => R)
  · exact fun n => (measurable_chartExitPrefix A a f n).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ (chartExitPrefix_norm_le A a f hR hf n)
  · exact ae_of_all _ fun coins =>
      tendsto_nhds_of_eventually_eq (chartExitPrefix_eventually_eq A a f coins)

theorem norm_chartWalkMean_le (A : PortWalkChart d) (a : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ‖chartWalkMean A a f‖ ≤ R := by
  unfold chartWalkMean
  simpa using norm_integral_le_of_norm_le (integrable_const (μ := walkCoinLaw d) R)
    (ae_of_all _ (chartExitPayoff_norm_le A a f hR hf))

@[simp] theorem chartWalkMean_terminal (A : PortWalkChart d) (t : State d) (f : State d → ℂ) :
    chartWalkMean A (.inr t) f = f t := by
  have h (coins : ℕ → PortCoin d) : chartExitPayoff A (.inr t) f coins = f t :=
    (chartExitPrefix_eq_of_absorbed A (.inr t) f 0 coins rfl).symm
  simp [chartWalkMean,h]

private theorem walkCoin_integral_prefix_complex (n : ℕ) (f : ChoiceTape (PortCoin d) n → ℂ) :
    (∫ coins, f (chronologicalCoinTape coins n) ∂walkCoinLaw d) =
      (∑ z, f z) / (Fintype.card (ChoiceTape (PortCoin d) n) : ℂ) := by
  letI : MeasurableSpace (ChoiceTape (PortCoin d) n) := ⊤
  letI : MeasurableSingletonClass (ChoiceTape (PortCoin d) n) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun coins : ℕ → PortCoin d => chronologicalCoinTape coins n) :=
    measurable_to_countable' fun z => (walkCoin_prefix_atom_measurable n z).1
  have hi : Integrable (fun coins => f (chronologicalCoinTape coins n)) (walkCoinLaw d) := by
    exact (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      hm.aemeasurable).mp Integrable.of_finite
  apply Complex.ext
  · have he : (∫ coins, f (chronologicalCoinTape coins n) ∂walkCoinLaw d).re =
        ∫ coins, (f (chronologicalCoinTape coins n)).re ∂walkCoinLaw d := (integral_re hi).symm
    rw [he,walkCoin_integral_prefix n (fun z => (f z).re)]
    simp [Complex.div_natCast_re,Complex.re_sum]
  · have he : (∫ coins, f (chronologicalCoinTape coins n) ∂walkCoinLaw d).im =
        ∫ coins, (f (chronologicalCoinTape coins n)).im ∂walkCoinLaw d := (integral_im hi).symm
    rw [he,walkCoin_integral_prefix n (fun z => (f z).im)]
    simp [Complex.div_natCast_im,Complex.im_sum]

theorem chartWalkPrefix_first_step (A : PortWalkChart d) (a : PhysicalDart d)
    (f : State d → ℂ) (n : ℕ) :
    (∫ coins, chartExitPrefix A a f (n+1) coins ∂walkCoinLaw d) =
      (∑ c : PortCoin d, ∫ coins, chartExitPrefix A (A.nextHead a c) f n coins ∂walkCoinLaw d) /
        (Fintype.card (PortCoin d) : ℂ) := by
  let g : PhysicalDart d → ℂ := Sum.elim (fun _ => 0) f
  have hex (q : PhysicalDart d) (m : ℕ) :
      (∫ coins, chartExitPrefix A q f m coins ∂walkCoinLaw d) =
        ∑ z : ChoiceTape (PortCoin d) m, g (chartTapeHead A m q z) /
          (Fintype.card (ChoiceTape (PortCoin d) m) : ℂ) := by
    rw [← Finset.sum_div,← walkCoin_integral_prefix_complex]
    simp only [g,chartTapeHead_eq_headAt,chartExitPrefix]
  simp_rw [hex]
  change (∑ z : PortCoin d × ChoiceTape (PortCoin d) n,
    g (chartTapeHead A n (A.nextHead a z.1) z.2) /
      (Fintype.card (PortCoin d × ChoiceTape (PortCoin d) n) : ℂ)) = _
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm _ (Fintype.card (ChoiceTape (PortCoin d) n) : ℂ)]
  simp only [← div_div,Finset.sum_div]

/-- The full infinite-walk payoff satisfies the exact one-step equation
on the original common coin law. Almost-sure absorption is not needed
for this identity. -/
theorem chartWalkMean_first_step (A : PortWalkChart d) (a : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    chartWalkMean A a f =
      (∑ c : PortCoin d, chartWalkMean A (A.nextHead a c) f) / (Fintype.card (PortCoin d) : ℂ) := by
  have h₁ := (chartWalkMean_tendsto_prefix A a f hR hf).comp (tendsto_add_atTop_nat 1)
  have h₂ := (tendsto_finsetSum Finset.univ fun c _ =>
    chartWalkMean_tendsto_prefix A (A.nextHead a c) f hR hf).div_const
      (Fintype.card (PortCoin d) : ℂ)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (chartWalkPrefix_first_step A a f n).symm)

theorem chartWalkMean_congr_incoming (A : PortWalkChart d) (x : Site d) (p q : Port d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (h : (A.outgoing x).Nonempty) :
    chartWalkMean A (.inl (x,p)) f = chartWalkMean A (.inl (x,q)) f := by
  rw [chartWalkMean_first_step A (.inl (x,p)) f hR hf,
    chartWalkMean_first_step A (.inl (x,q)) f hR hf]
  have hc (coin : PortCoin d) :
      A.nextHead (.inl (x,p)) coin = A.nextHead (.inl (x,q)) coin := by
    have hp := Finset.card_pos.mpr h
    simp only [PortWalkChart.nextHead,selectPhysicalPort,dite_eq_left hp]
  simp only [hc]

/-- Uniform coins on a named physical star give uniform weight to
each original port, including parallel arrows. -/
theorem chartNextHead_average (A : PortWalkChart d) (x : Site d) (p : Port d)
    (payoff : PhysicalDart d → ℂ) (h : (A.outgoing x).Nonempty) :
    (∑ c : PortCoin d, payoff (A.nextHead (.inl (x,p)) c)) / (Fintype.card (PortCoin d) : ℂ) =
      (∑ q ∈ A.outgoing x, payoff (A.jumpEnd (x,q))) / ((A.outgoing x).card : ℂ) := by
  let S := A.outgoing x
  let T := {q : Port d // q ∈ S}
  have hp (c : PortCoin d) : ∃ q ∈ S, selectPhysicalPort S c = some q := by
    unfold selectPhysicalPort
    rw [dite_eq_left (Finset.card_pos.mpr h)]
    exact ⟨_, (mem_orderedPhysicalPorts S _).mp (List.get_mem _ _), rfl⟩
  let pick (c : PortCoin d) : T := ⟨(hp c).choose,(hp c).choose_spec.1⟩
  have hpick (c : PortCoin d) : selectPhysicalPort S c = some (pick c).val :=
    (hp c).choose_spec.2
  have hnext (c : PortCoin d) : A.nextHead (.inl (x,p)) c = A.jumpEnd (x,(pick c).val) := by
    unfold PortWalkChart.nextHead
    change (match selectPhysicalPort S c with | none => _ | some q => _) = _
    rw [hpick]
  let g (q : T) := payoff (A.jumpEnd (x,q.val))
  simp_rw [hnext]
  change (∑ c, g (pick c)) / _ = _
  rw [← Fintype.sum_fiberwise pick (fun c => g (pick c)), Finset.sum_div,
    ← Finset.sum_attach S, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have hg (c : {c // pick c = q}) : g (pick c.val) = g q := congrArg g c.property
  simp only [hg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hfibre : Nat.card {c // pick c = q} =
      Nat.card {c : PortCoin d // selectPhysicalPort S c = some q.val} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun c => ?_
    rw [hpick c]
    exact ⟨fun he => congrArg (fun t : T => some t.val) he,
      fun he => Subtype.ext (Option.some.inj he)⟩
  have hprob := selectPhysicalPort_probability S q.val q.property
  have hc : (Fintype.card {c // pick c = q} : ℂ) / (Fintype.card (PortCoin d) : ℂ) =
      ((S.card : ℂ))⁻¹ := by
    have hr : (Fintype.card {c // pick c = q} : ℝ) / (Fintype.card (PortCoin d) : ℝ) =
        ((S.card : ℝ))⁻¹ := by
      rwa [← Nat.card_eq_fintype_card,hfibre,Fintype.card_fin]
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_inv] using congrArg Complex.ofReal hr
  rw [mul_div_right_comm,hc,div_eq_mul_inv]
  exact mul_comm _ _

/-- On the actual outgoing star, the full walk mean is harmonic for
the uniform physical port choice, with parallel destinations counted
by their distinct original ports. -/
theorem chartWalkMean_uniform_ports (A : PortWalkChart d) (x : Site d) (p : Port d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (h : (A.outgoing x).Nonempty) :
    chartWalkMean A (.inl (x,p)) f =
      (∑ q ∈ A.outgoing x, chartWalkMean A (A.jumpEnd (x,q)) f) /
        ((A.outgoing x).card : ℂ) := by
  rw [chartWalkMean_first_step A (.inl (x,p)) f hR hf]
  exact chartNextHead_average A x p (fun a => chartWalkMean A a f) h

/-- When the actual infinite outgoing walk absorbs almost surely, any
exhaustion that stabilizes the named first-return stars has convergence
of full walk payoffs. No expected stopping-time moment is required. -/
theorem chartWalkMean_tendsto_of_stabilizes (A : PortWalkChart d) (Aₙ : ℕ → PortWalkChart d)
    (a : PhysicalDart d) (aₙ : ℕ → PhysicalDart d)
    (hstart : ∀ᶠ n in atTop, aₙ n = a)
    (hout : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x)
    (hend : ∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop,
      (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p))
    (habs : ∀ᵐ coins ∂walkCoinLaw d, ∃ M t, A.headAt a coins M = .inr t)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    Tendsto (fun n => chartWalkMean (Aₙ n) (aₙ n) f) atTop (𝓝 (chartWalkMean A a f)) := by
  unfold chartWalkMean
  apply tendsto_integral_of_dominated_convergence (fun _ => R)
  · exact fun n => (measurable_chartExitPayoff (Aₙ n) (aₙ n) f).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ (chartExitPayoff_norm_le (Aₙ n) (aₙ n) f hR hf)
  · filter_upwards [habs] with coins hab
    obtain ⟨M,t,ht⟩ := hab
    have hh : ∀ᶠ n in atTop, (Aₙ n).headAt (aₙ n) coins M = .inr t :=
      (A.headAt_eventually_eq Aₙ a aₙ coins hstart hout hend M).mono fun n hn =>
        (hn M le_rfl).trans ht
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hh] with n hn
    have hA := chartExitPrefix_eq_of_absorbed A a f M coins (by rw [ht]; rfl)
    have hAn := chartExitPrefix_eq_of_absorbed (Aₙ n) (aₙ n) f M coins (by rw [hn]; rfl)
    rw [← hA, ← hAn,chartExitPrefix,chartExitPrefix,ht,hn]

end LorentzMirror.Homogenization
