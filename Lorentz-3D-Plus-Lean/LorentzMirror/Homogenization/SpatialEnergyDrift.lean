import LorentzMirror.Homogenization.SpatialHarmonicEnergy

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E]

/-- Exact energy identity for a general complex potential. The correction
is the contracted outgoing drift at the actual labelled tail. -/
theorem energy_eq_endpoint_sub_drift (G : DirectedNetwork I T E) (u : I ⊕ T → ℂ) :
    (∑ e, Complex.normSq (u (G.head e) - u (G.tail e))) =
      (∑ v, ((endpointFibre G.head v).card - ((endpointFibre G.tail v).card : ℝ)) *
        Complex.normSq (u v)) -
      ∑ v, 2 * (star (u v) * ∑ e ∈ endpointFibre G.tail v, (u (G.head e) - u v)).re := by
  have hsum (p : E → I ⊕ T) :
      (∑ e, Complex.normSq (u (p e))) = ∑ v, ((endpointFibre p v).card : ℝ) * Complex.normSq (u v) := by
    rw [← Finset.sum_fiberwise Finset.univ p (fun e => Complex.normSq (u (p e)))]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ e ∈ endpointFibre p v, _) = _
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])]
    simp
  have hd :
      (∑ e, 2 * (star (u (G.tail e)) * (u (G.head e) - u (G.tail e))).re) =
        ∑ v, 2 * (star (u v) * ∑ e ∈ endpointFibre G.tail v, (u (G.head e) - u v)).re := by
    rw [← Finset.sum_fiberwise Finset.univ G.tail
      (fun e => 2 * (star (u (G.tail e)) * (u (G.head e) - u (G.tail e))).re)]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ e ∈ endpointFibre G.tail v, _) = _
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])]
    simp only [← Finset.mul_sum, ← Complex.re_sum]
  have he (e : E) :
      Complex.normSq (u (G.head e) - u (G.tail e)) =
        Complex.normSq (u (G.head e)) - Complex.normSq (u (G.tail e)) -
          2 * (star (u (G.tail e)) * (u (G.head e) - u (G.tail e))).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp only [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hsum G.head,hsum G.tail,hd,
    ← Finset.sum_sub_distrib]
  simp only [sub_mul]

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

set_option maxHeartbeats 500000 in
/-- A uniform per-outgoing-port defect changes the physical grounded
energy by at most twice the defect times the actual arrow count. -/
theorem physical_grounded_energy_le_of_drift (u : Vertex → ℂ)
    (hu : ∀ v, ‖u v‖ ≤ 1) (δ : ℝ)
    (hd : ∀ v, ‖∑ e ∈ endpointFibre (G).tail v, (u ((G).head e) - u v)‖ ≤
      δ * (endpointFibre (G).tail v).card) :
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    (∑ e, Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e))) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) +
      Fintype.card V.Terminal + 2 * δ * (Fintype.card (V.Arrow ω K O) : ℝ) := by
  intro u₀
  refine (physical_zeroExtended_energy_charge V ω K s u hu).trans ?_
  rw [energy_eq_endpoint_sub_drift]
  have hi (x : V.Interior ω K) :
      ((endpointFibre (G).head (.inl x)).card : ℝ) -
        ((endpointFibre (G).tail (.inl x)).card : ℝ) = 0 := by
    rw [card_endpoint_head_eq_inDegree,card_endpoint_tail_eq_outDegree,
      V.orientationFromSigns_balanced ω K s x, sub_self]
  have hmass :
      (∑ v : Vertex, ((endpointFibre (G).head v).card - ((endpointFibre (G).tail v).card : ℝ)) *
        Complex.normSq (u v)) ≤ ∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1 := by
    rw [Fintype.sum_sum_type]
    simp only [hi,zero_mul,Finset.sum_const_zero,zero_add,physicalTerminal_card V ω K s]
    apply Finset.sum_le_sum
    intro t _
    by_cases h : V.IsSource ω K O t
    · simp [h, Complex.normSq_nonneg]
    · simp only [h, ite_false, one_mul, ← Complex.sq_norm]
      exact pow_le_one₀ (norm_nonneg _) (hu _)
  have hcount : (∑ v : Vertex, ((endpointFibre (G).tail v).card : ℝ)) =
      Fintype.card (V.Arrow ω K O) := by
    have h := Finset.sum_fiberwise Finset.univ (G).tail (fun _ => (1 : ℝ))
    calc
      _ = ∑ v : Vertex, ∑ _e ∈ endpointFibre (G).tail v, (1 : ℝ) := by simp
      _ = ∑ _e : V.Arrow ω K O, (1 : ℝ) := by
        rw [← h]
        apply Finset.sum_congr rfl
        intro v _
        congr 1
        ext e
        simp [endpointFibre]
      _ = _ := by simp
  have hdrift :
      -(∑ v : Vertex, 2 * (star (u v) * ∑ e ∈ endpointFibre (G).tail v,
        (u ((G).head e) - u v)).re) ≤ 2 * δ * (Fintype.card (V.Arrow ω K O) : ℝ) := by
    rw [← hcount,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro v _
    let z := ∑ e ∈ endpointFibre (G).tail v, (u ((G).head e) - u v)
    have hneg : -(star (u v) * z).re ≤ ‖star (u v) * z‖ := by
      simpa using Complex.re_le_norm (-(star (u v) * z))
    have hnorm : ‖star (u v) * z‖ ≤ δ * (endpointFibre (G).tail v).card := by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu v)).trans (hd v)
    change -(2 * (star (u v) * z).re) ≤ _
    linarith only [hneg,hnorm]
  linarith only [hmass,hdrift]

end LorentzMirror.Homogenization
