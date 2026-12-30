import LorentzMirror.Homogenization.PhysicalWalkHarmonic

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- The exact weak directed flux of a harmonic function is weighted
degree imbalance. The walk value is taken at the head of each arrow,
as required by the outgoing harmonic equation. -/
theorem harmonic_weak_headFlux {I T E : Type*} [Fintype I] [Fintype T] [Fintype E]
    (G : DirectedNetwork I T E) (u φ : I ⊕ T → ℂ)
    (hu : ∀ x, ∑ e ∈ endpointFibre G.tail x, (u (G.head e) - u x) = 0) :
    (∑ e, (φ (G.head e) - φ (G.tail e)) * u (G.head e)) =
      ∑ x, ((endpointFibre G.head x).card - ((endpointFibre G.tail x).card : ℂ)) * (φ x * u x) := by
  have heads :
      (∑ e, φ (G.head e) * u (G.head e)) =
        ∑ x, (endpointFibre G.head x).card * (φ x * u x) := by
    rw [← Finset.sum_fiberwise Finset.univ G.head (fun e => φ (G.head e) * u (G.head e))]
    apply Finset.sum_congr rfl
    intro x _
    rw [← show (∑ _e ∈ endpointFibre G.head x, φ x * u x) =
        (endpointFibre G.head x).card * (φ x * u x) by simp]
    apply Finset.sum_congr rfl
    intro e he
    have he' : G.head e = x := (Finset.mem_filter.mp he).2
    rw [he']
  have tails :
      (∑ e, φ (G.tail e) * u (G.head e)) =
        ∑ x, (endpointFibre G.tail x).card * (φ x * u x) := by
    rw [← Finset.sum_fiberwise Finset.univ G.tail (fun e => φ (G.tail e) * u (G.head e))]
    apply Finset.sum_congr rfl
    intro x _
    have hs : ∑ e ∈ endpointFibre G.tail x, u (G.head e) =
        (endpointFibre G.tail x).card * u x := by
      have h := hu x
      rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at h
      exact sub_eq_zero.mp h
    have hreplace :
        (∑ e ∈ endpointFibre G.tail x, φ (G.tail e) * u (G.head e)) =
          ∑ e ∈ endpointFibre G.tail x, φ x * u (G.head e) := by
      apply Finset.sum_congr rfl
      intro e he
      have he' : G.tail e = x := (Finset.mem_filter.mp he).2
      rw [he']
    change (∑ e ∈ endpointFibre G.tail x, φ (G.tail e) * u (G.head e)) = _
    rw [hreplace, ← Finset.mul_sum, hs]
    ring
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,heads,tails,← Finset.sum_sub_distrib]

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

/-- Exact finite weak physical flux versus terminal mass for the
stopped-walk harmonic value. Arbitrary vertex tests include the
rescaled smooth tests evaluated at physical sites and terminal halves. -/
theorem physicalHarmonicWalk_weakFlux (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R) (φ : V.Interior ω K ⊕ V.Terminal → ℂ) :
    let u := physicalHarmonicWalk V ω K s f
    (∑ e, (φ ((G).head e) - φ ((G).tail e)) * u ((G).head e)) =
      ∑ t : V.Terminal, if V.IsSource ω K O t then -(φ (.inr t) * u (.inr t))
        else φ (.inr t) * f t.val.state := by
  dsimp only
  rw [harmonic_weak_headFlux G _ φ (physicalHarmonicWalk_star_zero V ω K s f hR hf),
    Fintype.sum_sum_type]
  have hi (x : V.Interior ω K) :
      ((endpointFibre (G).head (.inl x)).card : ℂ) -
        ((endpointFibre (G).tail (.inl x)).card : ℂ) = 0 := by
    have he : ((endpointFibre (G).head (.inl x)).card : ℝ) =
        ((endpointFibre (G).tail (.inl x)).card : ℝ) := by
      rw [card_endpoint_head_eq_inDegree,card_endpoint_tail_eq_outDegree,
        V.orientationFromSigns_balanced ω K s x]
    exact sub_eq_zero.mpr (by exact_mod_cast he)
  simp only [hi,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro t _
  have ht := physicalTerminal_card V ω K s t
  have hc : ((endpointFibre (G).head (.inr t)).card : ℂ) -
      ((endpointFibre (G).tail (.inr t)).card : ℂ) =
        if V.IsSource ω K O t then -1 else 1 := by
    split_ifs with hs
    · rw [ite_eq_left hs] at ht
      exact_mod_cast ht
    · rw [ite_eq_right hs] at ht
      exact_mod_cast ht
  rw [hc]
  by_cases hs : V.IsSource ω K O t <;> simp [hs,physicalHarmonicWalk]

end LorentzMirror.Homogenization
