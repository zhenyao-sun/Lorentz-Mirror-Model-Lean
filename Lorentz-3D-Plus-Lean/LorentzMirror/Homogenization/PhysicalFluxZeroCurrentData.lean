import LorentzMirror.Homogenization.StationaryZeroCurrent
import LorentzMirror.Homogenization.ZeroWalkMassTransport

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- One stationary realization of the genuine zero-cut current,
with an original-law square-integrable bound uniform over all
translated physical ports and all coordinate components. -/
theorem exists_physicalFluxObservedZeroCurrentData (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ l, 0 ≤ clip l)
    (J : State d → Fin d → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : ∀ a i, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
      rootedZeroPolynomialAt (B := B) L M K h rank a i (order l) (coeff l)) - (J a i : _ → ℝ))
        2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0)) :
    ∃ H : State d → Fin d → Lp ℝ 2 (zeroObservedLaw b d p rank),
      (∀ a i, H a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] J a i) ∧
      (∀ q a i, ∀ᵐ z ∂zeroObservedLaw b d p rank,
        H a i (shiftZeroObserved (B := B) q z) = H (shiftState (cellOffset B q) a) i z) ∧
      (∀ a i, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
        observedZeroPolynomial (B := B) (b := b) L M K h a i (order l) (coeff l)) -
        (H a i : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) ∧
      ∃ U : ℝ≥0∞, U ≠ ∞ ∧
        ∀ a i, eLpNorm (H a i : _ → ℝ) 2 (zeroObservedLaw b d p rank) ≤ U := by
  obtain ⟨H,hH,hCov,hApprox⟩ := stationaryZeroCurrent_of_rooted_limit (B := B)
    L M K h rank hr p hb order coeff clip hclip J hJ
  let ν := zeroObservedLaw b d p rank
  have hm (a : State d) (i : Fin d) : Measurable (H a i : RootedZeroSignedSample b d → ℝ) :=
    (Lp.stronglyMeasurable (H a i)).measurable
  have hp (a : State d) (i : Fin d) := Lp.coeFn_compMeasurePreserving (H a i)
    (observeZeroSigns_preserves p rank hr)
  have hc (q : Site d) (a : State d) (i : Fin d) :
      ∀ᵐ z ∂ν, H a i (shiftZeroObserved (B := B) q z) = H (shiftState (cellOffset B q) a) i z := by
    have hc' := Lp.coeFn_compMeasurePreserving (H a i) (shiftZeroObserved_preserves (B := B) p q rank hr)
    rw [hCov q a i] at hc'
    exact hc'.symm
  let U := ∑ x : WalkCellPort d B × Fin d, eLpNorm (H (walkCellState 0 x.1) x.2 : _ → ℝ) 2 ν
  refine ⟨H,?_,hc,hApprox,U,?_,?_⟩
  · intro a i
    have h := hp a i
    rw [hH a i] at h
    exact h.symm
  · exact (ENNReal.sum_lt_top.mpr fun x _ => (Lp.memLp (H (walkCellState 0 x.1) x.2)).eLpNorm_lt_top).ne
  · intro a i
    let q := walkCellIndex B a.1
    let t := walkStateCellPort B a
    have he : shiftState (cellOffset B q) (walkCellState 0 t) = a := by
      rw [walkCellState_shift,add_zero,walkCellState_reconstruct]
    have h := eLpNorm_congr_ae (hc q (walkCellState 0 t) i) (p := 2)
    rw [← he]
    refine h.symm.trans_le ?_
    change eLpNorm ((H (walkCellState 0 t) i : RootedZeroSignedSample b d → ℝ) ∘
      shiftZeroObserved (B := B) q) 2 (zeroObservedLaw b d p rank) ≤ U
    rw [eLpNorm_comp_measurePreserving (hm (walkCellState 0 t) i).aestronglyMeasurable
      (shiftZeroObserved_preserves (B := B) p q rank hr)]
    let f (x : WalkCellPort d B × Fin d) := eLpNorm (H (walkCellState 0 x.1) x.2 : _ → ℝ) 2 ν
    change f (t,i) ≤ ∑ x, f x
    exact Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ (t,i))

end LorentzMirror.Homogenization
