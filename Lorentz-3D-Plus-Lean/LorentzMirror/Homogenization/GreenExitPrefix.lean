import LorentzMirror.Homogenization.InitialPhysicalWalkMean
import LorentzMirror.Moments.ExitWalk

open Filter
open scoped Topology Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

private theorem exitPrefix_sub {I T E : Type*} [Fintype E] (N : DirectedNetwork I T E)
    (f g : T → ℝ) (n : ℕ) (x : I) :
    N.exitPrefix (fun t => f t - g t) n x = N.exitPrefix f n x - N.exitPrefix g n x := by
  induction n generalizing x with
  | zero => simp [DirectedNetwork.exitPrefix]
  | succ n ih =>
    simp only [DirectedNetwork.exitPrefix, DirectedNetwork.outAverage, ← sub_div,
      DirectedNetwork.outFlux, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : N.tail e = .inl x
    · simp only [h, ite_true]
      cases hd : N.head e with
      | inl y => exact ih y
      | inr t => rfl
    · simp [h]

/-- The signed payoff of the actual uniform labelled walk tends to
the same Green payoff appearing in the physical posterior. -/
theorem labelledExitPrefix_tendsto_green {V E : Type*} [Fintype V] [Fintype E]
    (G : ArrowGraph V E) (P : G.AcyclicAssignments)
    (occupied : ∀ x, ∃ a, G.tail a = some x) (payoff : E → ℝ) (x : V) :
    Tendsto (fun n => (labelledNetwork G).exitPrefix (labelledBoundary payoff) n x)
      atTop (𝓝 (labelledGreenPayoff (G := G) payoff x)) := by
  let N := labelledNetwork G
  let f := labelledBoundary payoff
  let f₁ (t : E × Bool) := max (f t) 0
  let f₂ (t : E × Bool) := max (- f t) 0
  have hF : f = fun t => f₁ t - f₂ t := by
    funext t
    by_cases ht : 0 ≤ f t
    · simp [f₁,f₂,ht,neg_nonpos.mpr ht]
    · have hn : f t ≤ 0 := le_of_not_ge ht
      simp [f₁,f₂,hn,neg_nonneg.mpr hn]
  have hb := labelledNetwork_balanced P.val
  have hg := labelledNetwork_reachesGround P occupied
  have hs := N.reachesSink_of_balanced hb hg
  let R := ∑ t : E × Bool, |f t|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (t : E × Bool) : |f t| ≤ R :=
    Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg (f k)) (Finset.mem_univ t)
  have h₁ (t : E × Bool) : 0 ≤ f₁ t ∧ f₁ t ≤ R :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hbound t)) hR⟩
  have h₂ (t : E × Bool) : 0 ≤ f₂ t ∧ f₂ t ≤ R :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hbound t)) hR⟩
  obtain ⟨u,hu,hlim₁⟩ := N.exitPrefix_tendsto_harmonic hs hR h₁
  obtain ⟨v,hv,hlim₂⟩ := N.exitPrefix_tendsto_harmonic hs hR h₂
  have hd : N.Harmonic (DirectedNetwork.potential (fun x => u x - v x) f) := by
    intro z
    have he (e : E) :
        DirectedNetwork.potential (fun x => u x - v x) f (N.head e) =
        DirectedNetwork.potential u f₁ (N.head e) - DirectedNetwork.potential v f₂ (N.head e) := by
      cases hx : N.head e with
      | inl x => rfl
      | inr t => exact congrFun hF t
    have heq : N.outAverage (DirectedNetwork.potential (fun x => u x - v x) f) z =
        N.outAverage (DirectedNetwork.potential u f₁) z -
          N.outAverage (DirectedNetwork.potential v f₂) z := by
      unfold DirectedNetwork.outAverage DirectedNetwork.outFlux
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by
        by_cases h : N.tail e = .inl z <;> simp [h,he]
    rw [heq, hu z, hv z]
    rfl
  obtain ⟨w,_,hun⟩ := N.harmonic_existsUnique hb hg f
  have hU := (hun _ hd).trans (hun _ (labelledGreenPayoff_harmonic P occupied payoff)).symm
  have hlim := (hlim₁ x).sub (hlim₂ x)
  rw [show u x - v x = labelledGreenPayoff (G := G) payoff x from congrFun hU x] at hlim
  convert hlim using 1
  funext n
  exact (congrArg (fun g => N.exitPrefix g n x) hF).trans (exitPrefix_sub N f₁ f₂ n x)

end LorentzMirror.Homogenization
