import LorentzMirror.Homogenization.PhysicalFluxCenteredProduct
import LorentzMirror.Homogenization.PhysicalFluxUnboundedBlock

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Original observed cell current–displacement score in the
selected two coordinate components. -/
noncomputable def actualObservedCellProduct (L M K h : ℝ) (j : Fin (n+3))
    (H : State (n+3) → RootedSignedSample b (n+3) → ℝ)
    (z : RootedSignedSample b (n+3)) : ℝ :=
  ∑ t : WalkCellPort (n+3) B, positiveObservedCoreDepartureDisplacement (B := B)
    L M K h (walkCellState 0 t) j z * H (walkCellState 0 t) z

theorem measurable_actualObservedCellProduct (L M K h : ℝ) (j : Fin (n+3))
    (H : State (n+3) → RootedSignedSample b (n+3) → ℝ) (hH : ∀ a, Measurable (H a)) :
    Measurable (actualObservedCellProduct (B := B) L M K h j H) :=
  Finset.measurable_sum _ fun t _ =>
    (measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 t) j).mul
      (hH (walkCellState 0 t))

/-- After freezing at the cell corner, the physical anchored product
sum is exactly the observed cell pairing on the original rooted law. -/
theorem physicalFluxAnchorPairing_actualCellProduct_eq
    (L M K h p : ℝ) (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hrate : 0 < (rate : ℝ)) (ε : ℝ) (k : Space (n+3)) (ref : Port (n+3))
    (S : Finset (Site (n+3))) (ψ : Site (n+3) → ℂ) (Z : RootedSignedSample b (n+3) → ℂ)
    (j : Fin (n+3)) (H J : State (n+3) → RootedSignedSample b (n+3) → ℝ)
    (hcov : ∀ q a, ∀ᵐ z ∂positiveObservedLaw b (n+3) p rate rank,
      H a (shiftPositiveObserved (B := B) q z) = H (shiftState (cellOffset B q) a) z)
    (hJ : ∀ a, H a ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b (n+3) p rate] J a) :
    physicalFluxAnchorPairing (B := B) L M K h p rank rate ε k ref S ψ Z
      (actualObservedCellProduct (B := B) L M K h j H) =
      (ε^(n+3) : ℝ) • (∫ z, Z z * ∑ q ∈ S, ψ q *
        spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z *
        ((∑ t : WalkCellPort (n+3) B,
          rootedCoreDepartureDisplacement (B := B) L M K h rank (walkCellState q t) j z *
            J (walkCellState q t) z : ℝ) : ℂ) ∂rootedSignedLaw b (n+3) p rate) := by
  let μ := rootedSignedLaw b (n+3) p rate
  let obs := observePositiveSigns (b := b) rank
  have hp := (observePositiveSigns_preserves (b := b) p rate rank).quasiMeasurePreserving
  have hD (q : Site (n+3)) := hp.ae
    (ae_positiveObservedCoreDepartureDisplacement_shift (B := B) L M K h p rate hrate rank hr hb q ref)
  have hDc : ∀ᵐ z ∂μ, ∀ q a, positiveObservedCoreDepartureDisplacement (B := B) L M K h
      a j (shiftPositiveObserved (B := B) q (obs z)) =
      rootedCoreDepartureDisplacement (B := B) L M K h rank (shiftState (cellOffset B q) a) j z := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hD q] with z hz
    intro a
    exact (hz a j).trans (positiveObservedCoreDepartureDisplacement_pullback (B := B) L M K h rank _ j z)
  have hJc : ∀ᵐ z ∂μ, ∀ q a,
      H a (shiftPositiveObserved (B := B) q (obs z)) = J (shiftState (cellOffset B q) a) z := by
    simp only [ae_all_iff]
    intro q a
    filter_upwards [hp.ae (hcov q a),hJ (shiftState (cellOffset B q) a)] with z hz hx
    exact hz.trans hx
  unfold physicalFluxAnchorPairing
  dsimp only
  apply congrArg (fun x : ℂ => ((ε^(n+3) : ℝ) • x))
  apply integral_congr_ae
  filter_upwards [hDc,hJc] with z hd hj
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun x : ℝ => ψ q * spatialAnchorValue (B := B) L M K h rank
    (midpointFourierPayoff k ε) ref q z * (x : ℂ))
  unfold actualObservedCellProduct
  apply Finset.sum_congr rfl
  intro t _
  change positiveObservedCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 t) j
      (shiftPositiveObserved (B := B) q (obs z)) *
    H (walkCellState 0 t) (shiftPositiveObserved (B := B) q (obs z)) = _
  rw [hd q (walkCellState 0 t),hj q (walkCellState 0 t),walkCellState_shift,add_zero]

/-- The signed anchor average of the actual whole-cell product
vanishes. The same current representatives are used for the
physical readout and the finite-sign approximation. -/
theorem physicalFlux_actualCellProductAnchor_tendsto
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hslope : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hi : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZb : ∀ j z, ‖Z j z‖ ≤ 1)
    (j : Fin (n+3)) (H : ℕ → State (n+3) → RootedSignedSample b (n+3) → ℝ)
    (H₀ : State (n+3) → RootedZeroSignedSample b (n+3) → ℝ)
    (hH : ∀ l a, Measurable (H l a)) (hH₀ : ∀ a, Measurable (H₀ a))
    (S : ℕ → Finset (Site (n+3))) (ψ : ℕ → Site (n+3) → ℂ)
    (Q V : ℝ) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hS : ∀ l, (ε l)^(n+3) * (S l).card ≤ V)
    (hψ : ∀ l q, q ∉ S l → ψ l q = 0)
    (hψb : ∀ l q, ‖ψ l q‖ ≤ Q)
    (R : Site (n+3) → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hψs : ∀ l v q, ‖ψ l (q-v)-ψ l q‖ ≤ R v*ε l) :
    let D₀ (t : WalkCellPort (n+3) B) (z : RootedZeroSignedSample b (n+3)) :=
      zeroCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 t) j z.1
        (zeroObservedOutgoing (B := B) L M K h (walkCellState 0 t) z)
    let D (t : WalkCellPort (n+3) B) := positiveObservedCoreDepartureDisplacement
      (B := B) (b := b) L M K h (walkCellState 0 t) j
    let ν₀ := zeroObservedLaw b (n+3) p rank
    let ν l := positiveObservedLaw b (n+3) p (rates l) rank
    ∀ (A U : ℝ≥0∞), A ≠ ∞ → U ≠ ∞ →
      (∀ t, eLpNorm (D₀ t) 2 ν₀ ≤ A) →
      (∀ (t : WalkCellPort (n+3) B), eLpNorm (H₀ (walkCellState 0 t)) 2 ν₀ ≤ U) →
      (∀ l t, eLpNorm (D t) 2 (ν l) ≤ A) →
      (∀ l (t : WalkCellPort (n+3) B), eLpNorm (H l (walkCellState 0 t)) 2 (ν l) ≤ U) →
      (∀ (ρ : ℝ), 0 < ρ → ∀ t, ∃ F G : RealDepartureCylinder b (n+3),
        eLpNorm (D₀ t - F.zeroObserved (B := B) L M K h) 2 ν₀ ≤ ENNReal.ofReal (2*ρ) ∧
        eLpNorm (H₀ (walkCellState 0 t) - G.zeroObserved (B := B) L M K h) 2 ν₀ ≤ ENNReal.ofReal (2*ρ) ∧
        ∀ᶠ l in atTop,
          eLpNorm (D t - F.positiveObserved (B := B) L M K h) 2 (ν l) ≤ ENNReal.ofReal (2*ρ) ∧
          eLpNorm (H l (walkCellState 0 t) - G.positiveObserved (B := B) L M K h)
            2 (ν l) ≤ ENNReal.ofReal (2*ρ)) →
      (∫ z, ∑ t, D₀ t z * H₀ (walkCellState 0 t) z ∂ν₀) = 0 →
      Tendsto (fun l => physicalFluxAnchorPairing (B := B) L M K h p rank (rates l)
        (ε l) k ref (S l) (ψ l) (Z l) (actualObservedCellProduct (B := B) L M K h j (H l))) atTop (𝓝 0) := by
  intro D₀ D ν₀ ν A U hA hU hD₀ hJ₀ hD hJ hApprox hMean
  have hmD₀ (t : WalkCellPort (n+3) B) : Measurable (D₀ t) :=
    (measurable_zeroCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 t) j).comp
      (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) L M K h (walkCellState 0 t)))
  have hmD (t : WalkCellPort (n+3) B) : Measurable (D t) :=
    measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h (walkCellState 0 t) j
  have hFi (l : ℕ) : Integrable (actualObservedCellProduct (B := B) L M K h j (H l)) (ν l) := by
    apply integrable_finsetSum _
    intro t _
    have h₁ : MemLp (D t) 2 (ν l) := (hD l t).trans_lt (lt_top_iff_ne_top.mpr hA)
    have h₂ : MemLp (H l (walkCellState 0 t)) 2 (ν l) := (hJ l t).trans_lt (lt_top_iff_ne_top.mpr hU)
    exact memLp_one_iff_integrable.mp (h₁.fun_mul h₂)
  refine physicalFlux_observedAnchor_tendsto_zero_of_L1 (B := B) hb L K M h p hcap hsize hslope r hr hw
    rank hi hmiss hblock rates ε hε hrate hlim k ref Z hZ hZb
    (fun l => actualObservedCellProduct (B := B) L M K h j (H l))
    (fun l => measurable_actualObservedCellProduct L M K h j (H l) (hH l)) hFi ?_
    S ψ Q V hQ hV hS hψ hψb R hR hψs
  intro η hη
  exact exists_centeredCellProductDepartureCylinder (B := B) L M K h p rank rates
    D₀ (fun t => H₀ (walkCellState 0 t)) (fun _ => D) (fun l t => H l (walkCellState 0 t))
    hmD₀ (fun t => hH₀ _) (fun _ => hmD) (fun l t => hH l _) A U hA hU
    hD₀ hJ₀ hD hJ hApprox hMean η hη

end LorentzMirror.Homogenization
