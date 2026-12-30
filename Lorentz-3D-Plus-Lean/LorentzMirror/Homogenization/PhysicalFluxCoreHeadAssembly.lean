import LorentzMirror.Homogenization.PhysicalFluxCoreHeadLimit
import LorentzMirror.Homogenization.PhysicalFluxCellReindex

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Exact original-law core head sum. After actual head replacement,
its shared corner weight tests the full centered cell product. -/
theorem physicalFlux_actualCoreHead_tendsto
    (L M K h p : ℝ) (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hrate : ∀ l, (rates l : ℝ) = (ε l)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (j : Fin (n+3)) (H : ℕ → State (n+3) → RootedSignedSample b (n+3) → ℝ)
    (hH : ∀ l a, Measurable (H l a))
    (hcov : ∀ l q a, ∀ᵐ z ∂positiveObservedLaw b (n+3) p (rates l) rank,
      H l a (shiftPositiveObserved (B := B) q z) = H l (shiftState (cellOffset B q) a) z)
    (W S : ℕ → Finset (Site (n+3))) (ψ : Space (n+3) → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (Q V : ℝ) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hψb : ∀ x, ‖ψ x‖ ≤ Q)
    (hS : ∀ l, (ε l)^(n+3) * (S l).card ≤ V)
    (hW : ∀ l a, a.1 ∉ W l → ψ (ε l • rootedDartPosition (.inl a)) = 0)
    (hS' : ∀ l a, walkCellIndex B a.1 ∉ S l → ψ (ε l • rootedDartPosition (.inl a)) = 0)
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1)
    (K₁ : ℝ) (hK₁ : 0 ≤ K₁) :
    let μ l := rootedSignedLaw b (n+3) p (rates l)
    let f l := midpointFourierPayoff k (ε l)
    let F (l : ℕ) (a : State (n+3)) (z : RootedSignedSample b (n+3)) :=
      H l a (observePositiveSigns rank z) * rootedCoreDepartureDisplacement (B := B) L M K h rank a j z
    let Y l a := rootedFluxCoreHeadValue (B := B) L M K h rank (f l) a
    let U l := spatialAnchorValue (B := B) L M K h rank (f l) ref
    (∀ l a, Integrable (F l a) (μ l)) →
    (∀ l a, (∫ z, |F l a z| ∂μ l) ≤ K₁) →
    (∀ t : WalkCellPort (n+3) B, Tendsto (fun l => ∫⁻ z, (ENNReal.ofReal (ε l))^(n+3) *
      ∑ q ∈ S l, ENNReal.ofReal ‖(F l (walkCellState q t) z : ℂ) *
        (Y l (walkCellState q t) z-U l q z)‖ ∂μ l) atTop (𝓝 0)) →
    Tendsto (fun l => physicalFluxAnchorPairing (B := B) L M K h p rank (rates l) (ε l) k ref
      (S l) (fun q => ψ (ε l • realSite (cellOffset B q))) (Z l)
      (actualObservedCellProduct (B := B) L M K h j (H l))) atTop (𝓝 0) →
    Tendsto (fun l => ((ε l)^(n+3) : ℝ) • ∫ z, Z l z *
      ∑ a ∈ W l ×ˢ (Finset.univ : Finset (Port (n+3))), ψ (ε l • rootedDartPosition (.inl a)) *
        rootedHeadProduct (B := B) L M K h rank (f l) (H l) j (.inl a) z ∂μ l) atTop (𝓝 0) := by
  intro μ f F Y U hFi hF₁ hHead hAnchor
  let J l a := H l a ∘ observePositiveSigns rank
  let V₁ (l : ℕ) (a : State (n+3)) := ψ (ε l • rootedDartPosition (.inl a))
  let V₀ (l : ℕ) (q : Site (n+3)) := ψ (ε l • realSite (cellOffset B q))
  let P (l : ℕ) (t : WalkCellPort (n+3) B) (z : RootedSignedSample b (n+3)) :=
    Z l z * ∑ q ∈ S l, V₁ l (walkCellState q t) * (F l (walkCellState q t) z : ℂ) *
      Y l (walkCellState q t) z
  let A (l : ℕ) (t : WalkCellPort (n+3) B) (z : RootedSignedSample b (n+3)) :=
    Z l z * ∑ q ∈ S l, V₀ l q * (F l (walkCellState q t) z : ℂ) * U l q z
  have hF (l : ℕ) (a : State (n+3)) : Measurable (F l a) :=
    ((hH l a).comp (measurable_observePositiveSigns rank)).mul
      (measurable_rootedCoreDepartureDisplacement L M K h rank a j)
  have hP (t : WalkCellPort (n+3) B) : Tendsto (fun l =>
      ((ε l)^(n+3) : ℝ) • (∫ z, P l t z ∂μ l) - ((ε l)^(n+3) : ℝ) • (∫ z, A l t z ∂μ l))
        atTop (𝓝 0) := by
    have hs (q : Site (n+3)) : shiftState (cellOffset B q) (walkCellState 0 t) = walkCellState q t := by
      rw [walkCellState_shift,add_zero]
    have hh := physicalFluxCoreHead_difference_tendsto (B := B) L M K h p rank rates ε hε hlim k ref
      (walkCellState 0 t) S ψ C hψ Q V hQ hV hψb hS Z hZ hZb (fun l q => F l (walkCellState q t))
      (fun l q => hF l _) K₁ hK₁ (fun l q => hFi l _) (fun l q => hF₁ l _)
    simp_rw [hs] at hh
    exact hh (hHead t)
  have hPi (l : ℕ) (t : WalkCellPort (n+3) B) : Integrable (P l t) (μ l) := by
    apply Integrable.bdd_mul
    · apply integrable_finsetSum _
      intro q _
      have hm := measurable_rootedFluxCoreHeadValue (B := B) (b := b) L M K h rank (f l) (walkCellState q t) ref
      refine (((hFi l _).ofReal.const_mul _).mul_bdd (c := 1) hm.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_))
      dsimp only [Y,rootedFluxCoreHeadValue]
      cases rootedInfiniteArrowEnd (B := B) L M K h z (.inl (walkCellState q t)) with
      | inl a => exact norm_chartWalkMean_le _ _ _ zero_le_one (fun a => (norm_midpointFourierPayoff k (ε l) a).le)
      | inr _ => simp [chartGroundedWalkMean]
    · exact (hZ l).aestronglyMeasurable
    · exact Eventually.of_forall (hZb l)
  have hAi (l : ℕ) (t : WalkCellPort (n+3) B) : Integrable (A l t) (μ l) := by
    apply Integrable.bdd_mul
    · apply integrable_finsetSum _
      intro q _
      exact (((hFi l _).ofReal.const_mul _).mul_bdd
        (measurable_spatialAnchorValue (B := B) L M K h rank (f l) ref q).aestronglyMeasurable
        (Eventually.of_forall fun z => norm_spatialAnchorValue_le (B := B) L M K h rank (f l) ref q
          (fun a => (norm_midpointFourierPayoff k (ε l) a).le) z))
    · exact (hZ l).aestronglyMeasurable
    · exact Eventually.of_forall (hZb l)
  have hpSum (l : ℕ) :
      ((ε l)^(n+3) : ℝ) • (∫ z, Z l z * ∑ a ∈ W l ×ˢ (Finset.univ : Finset (Port (n+3))),
        V₁ l a * rootedHeadProduct (B := B) L M K h rank (f l) (H l) j (.inl a) z ∂μ l) =
        ∑ t : WalkCellPort (n+3) B, ((ε l)^(n+3) : ℝ) • (∫ z, P l t z ∂μ l) := by
    rw [← Finset.smul_sum,← integral_finsetSum _ (fun t _ => hPi l t)]
    apply congrArg (fun x : ℂ => ((ε l)^(n+3) : ℝ) • x)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp_rw [rootedHeadProduct_core_eq]
      let g (a : State (n+3)) := V₁ l a * ((F l a z : ℂ) * Y l a z)
      change Z l z * (∑ a ∈ W l ×ˢ Finset.univ, g a) = ∑ t, P l t z
      rw [fluxCoreSum_eq_cellPortSum (B := B) (W l) (S l) g
        (fun a ha => by simp [g,V₁,hW l a ha]) (fun a ha => by simp [g,V₁,hS' l a ha]),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold P
      simp only [walkCellState_shift,add_zero,g,mul_assoc]
  have haSum (l : ℕ) :
      physicalFluxAnchorPairing (B := B) L M K h p rank (rates l) (ε l) k ref
        (S l) (V₀ l) (Z l) (actualObservedCellProduct (B := B) L M K h j (H l)) =
        ∑ t : WalkCellPort (n+3) B, ((ε l)^(n+3) : ℝ) • (∫ z, A l t z ∂μ l) := by
    have hp : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
    rw [physicalFluxAnchorPairing_actualCellProduct_eq (B := B) L M K h p rank hr hb (rates l) hp
      (ε l) k ref (S l) (V₀ l) (Z l) j (H l) (J l) (hcov l) (fun _ => EventuallyEq.rfl),
      ← Finset.smul_sum,← integral_finsetSum _ (fun t _ => hAi l t)]
    apply congrArg (fun x : ℂ => ((ε l)^(n+3) : ℝ) • x)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [A,Finset.mul_sum,Complex.ofReal_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro q _
      simp only [F,J,Function.comp_apply,U,f,Complex.ofReal_mul]
      ring
  have ht := tendsto_finsetSum Finset.univ (fun t _ => hP t)
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,← hpSum,← haSum] at ht
  have h := ht.add hAnchor
  simpa only [V₀,V₁,sub_add_cancel,zero_add] using h

end LorentzMirror.Homogenization
