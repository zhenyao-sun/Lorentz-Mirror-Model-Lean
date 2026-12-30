import LorentzMirror.Homogenization.CurrentReversal
import LorentzMirror.Moments.Balance
import Mathlib.Analysis.Complex.Basic

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

section Finite

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E]
  (G : DirectedNetwork I T E)

noncomputable def endpointFibre (endpt : E → I ⊕ T) (x : I ⊕ T) : Finset E :=
  Finset.univ.filter (fun e => endpt e = x)

/-- The finite complex harmonic energy has only degree-imbalance
terms. An interior balance hypothesis therefore removes all interior
terms, even with loops and several arrows with identical endpoints. -/
theorem harmonic_energy_eq_endpoint (u : I ⊕ T → ℂ)
    (h : ∀ x, (∑ e ∈ endpointFibre G.tail x, (u (G.head e) - u x)) = 0) :
    (∑ e, Complex.normSq (u (G.head e) - u (G.tail e))) =
      ∑ x : I ⊕ T, ((endpointFibre G.head x).card - ((endpointFibre G.tail x).card : ℝ)) *
        Complex.normSq (u x) := by
  have star (x : I ⊕ T) :
      (∑ e ∈ endpointFibre G.tail x, Complex.normSq (u (G.head e) - u x)) =
        ∑ e ∈ endpointFibre G.tail x, (Complex.normSq (u (G.head e)) - Complex.normSq (u x)) := by
    let S := endpointFibre G.tail x
    have hre : ∑ e ∈ S, ((u (G.head e)).re - (u x).re) = 0 := by
      simpa only [Complex.re_sum, Complex.sub_re, Complex.zero_re] using congrArg Complex.re (h x)
    have him : ∑ e ∈ S, ((u (G.head e)).im - (u x).im) = 0 := by
      simpa only [Complex.im_sum, Complex.sub_im, Complex.zero_im] using congrArg Complex.im (h x)
    change (∑ e ∈ S, _) = ∑ e ∈ S, _
    calc
      _ = ∑ e ∈ S, ((Complex.normSq (u (G.head e)) - Complex.normSq (u x)) -
          (2 * (u x).re * ((u (G.head e)).re - (u x).re) +
            2 * (u x).im * ((u (G.head e)).im - (u x).im))) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hre, him]
        ring
  have htail (f : E → ℝ) : (∑ x : I ⊕ T, ∑ e ∈ endpointFibre G.tail x, f e) = ∑ e, f e :=
    Finset.sum_fiberwise _ _ _
  have hhead (f : E → ℝ) : (∑ x : I ⊕ T, ∑ e ∈ endpointFibre G.head x, f e) = ∑ e, f e :=
    Finset.sum_fiberwise _ _ _
  have group (p : E → I ⊕ T) :
      (∑ x : I ⊕ T, ∑ e ∈ endpointFibre p x, Complex.normSq (u (p e))) =
        ∑ x : I ⊕ T, ((endpointFibre p x).card : ℝ) * Complex.normSq (u x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← show (∑ _e ∈ endpointFibre p x, Complex.normSq (u x)) =
      ((endpointFibre p x).card : ℝ) * Complex.normSq (u x) by simp]
    apply Finset.sum_congr rfl
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  have hglobal :
      (∑ e, Complex.normSq (u (G.head e) - u (G.tail e))) =
        ∑ e, (Complex.normSq (u (G.head e)) - Complex.normSq (u (G.tail e))) := by
    rw [← htail (fun e => Complex.normSq (u (G.head e) - u (G.tail e))),
      ← htail (fun e => Complex.normSq (u (G.head e)) - Complex.normSq (u (G.tail e)))]
    apply Finset.sum_congr rfl
    intro x _
    have reindex (f : E → I ⊕ T → ℝ) :
        (∑ e ∈ endpointFibre G.tail x, f e (G.tail e)) =
          ∑ e ∈ endpointFibre G.tail x, f e x := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    rw [reindex (fun e v => Complex.normSq (u (G.head e) - u v)),
      reindex (fun e v => Complex.normSq (u (G.head e)) - Complex.normSq (u v))]
    exact star x
  rw [hglobal, Finset.sum_sub_distrib,
    ← hhead (fun e => Complex.normSq (u (G.head e))),
    ← htail (fun e => Complex.normSq (u (G.tail e))), group G.head, group G.tail,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => (sub_mul _ _ _).symm

end Finite

section Physical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

theorem card_endpoint_head_eq_inDegree (x : V.Interior ω K) :
    ((endpointFibre (G).head (.inl x)).card : ℝ) = (G).inDegree x := by
  let p (e : V.Arrow ω K O) := (G).head e = .inl x
  have h := Finset.sum_filter (s := Finset.univ) (p := p) (f := fun _ => (1 : ℝ))
  let F := Finset.univ.filter p
  have hF : endpointFibre (G).head (.inl x) = F := by ext e; simp [endpointFibre, F, p]
  rw [hF]
  unfold DirectedNetwork.inDegree DirectedNetwork.inFlux
  calc
    _ = ∑ _e ∈ F, (1 : ℝ) := by simp
    _ = _ := h.trans (Finset.sum_congr rfl fun e _ => by
      by_cases he : p e <;> simp only [p] at he <;> simp [p,he])

theorem card_endpoint_tail_eq_outDegree (x : V.Interior ω K) :
    ((endpointFibre (G).tail (.inl x)).card : ℝ) = (G).outDegree x := by
  let p (e : V.Arrow ω K O) := (G).tail e = .inl x
  have h := Finset.sum_filter (s := Finset.univ) (p := p) (f := fun _ => (1 : ℝ))
  let F := Finset.univ.filter p
  have hF : endpointFibre (G).tail (.inl x) = F := by ext e; simp [endpointFibre, F, p]
  rw [hF]
  unfold DirectedNetwork.outDegree DirectedNetwork.outFlux
  calc
    _ = ∑ _e ∈ F, (1 : ℝ) := by simp
    _ = _ := h.trans (Finset.sum_congr rfl fun e _ => by
      by_cases he : p e <;> simp only [p] at he <;> simp [p,he])

theorem physicalTerminal_card (t : V.Terminal) :
    ((endpointFibre (G).head (.inr t)).card : ℝ) - ((endpointFibre (G).tail (.inr t)).card : ℝ) =
      if V.IsSource ω K O t then -1 else 1 := by
  have hf (e : V.Arrow ω K O) :
      e ∈ endpointFibre (G).head (.inr t) ↔ (G).head e = .inr t := by simp [endpointFibre]
  have hg (e : V.Arrow ω K O) :
      e ∈ endpointFibre (G).tail (.inr t) ↔ (G).tail e = .inr t := by simp [endpointFibre]
  obtain ⟨hh,ht⟩ := V.terminal_source_or_sink ω K O t
  by_cases h : V.IsSource ω K O t
  · have hhead : endpointFibre (G).head (.inr t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have he' := (V.head_terminal_iff ω K O t e).mp ((hf e).mp he)
      have hb := e.property
      change (O).forward (V.terminalJump ω K t) = true at h
      simp only [he', (O).reverse_forward, h, Bool.not_true, Bool.false_eq_true] at hb
    have htail := Finset.card_eq_one_iff_existsUnique.mpr
      (show ∃! e, e ∈ endpointFibre (G).tail (.inr t) from by simpa only [hg] using hh.mp h)
    simp [h, hhead, htail]
  · have htail : endpointFibre (G).tail (.inr t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have he' := (V.tail_terminal_iff ω K O t e).mp ((hg e).mp he)
      apply h
      rw [CutVolume.IsSource, ← he']
      exact e.property
    have hhead := Finset.card_eq_one_iff_existsUnique.mpr
      (show ∃! e, e ∈ endpointFibre (G).head (.inr t) from by simpa only [hf] using ht.mp h)
    simp [h, hhead, htail]

/-- Exact finite terminal mass versus complex harmonic flux on the
physical retained cut graph. Sources have their outgoing harmonic
value, while sinks contribute their actual boundary payoff. -/
theorem physical_harmonic_energy_eq_terminalMass (u : V.Interior ω K ⊕ V.Terminal → ℂ)
    (h : ∀ x, (∑ e ∈ endpointFibre (G).tail x, (u ((G).head e) - u x)) = 0) :
    (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) =
      (∑ t : V.Terminal, if V.IsSource ω K O t then -Complex.normSq (u (.inr t))
        else Complex.normSq (u (.inr t))) := by
  rw [harmonic_energy_eq_endpoint G u h, Fintype.sum_sum_type]
  have hi (x : V.Interior ω K) :
      ((endpointFibre (G).head (.inl x)).card : ℝ) -
        ((endpointFibre (G).tail (.inl x)).card : ℝ) = 0 := by
    rw [card_endpoint_head_eq_inDegree,card_endpoint_tail_eq_outDegree,
      ← V.orientationFromSigns_balanced ω K s x, sub_self]
  simp only [hi, zero_mul, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [physicalTerminal_card V ω K s t]
  split <;> ring

/-- Unit-modulus sink payoffs give the sink-count energy bound on
the actual finite physical graph. Each terminal is counted once. -/
theorem physical_harmonic_energy_le_sinkCount (u : V.Interior ω K ⊕ V.Terminal → ℂ)
    (h : ∀ x, (∑ e ∈ endpointFibre (G).tail x, (u ((G).head e) - u x)) = 0)
    (hu : ∀ t, ¬ V.IsSource ω K O t → Complex.normSq (u (.inr t)) ≤ 1) :
    (∑ e, Complex.normSq (u ((G).head e) - u ((G).tail e))) ≤
      ∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1 := by
  rw [physical_harmonic_energy_eq_terminalMass V ω K s u h]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : V.IsSource ω K O t
  · simp [ht, Complex.normSq_nonneg]
  · simpa [ht] using hu t ht

end Physical

end LorentzMirror.Homogenization
