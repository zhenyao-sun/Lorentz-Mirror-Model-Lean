import LorentzMirror.Homogenization.CurrentL2
import LorentzMirror.Moments.Balance

open scoped Matrix Matrix.Norms.Operator

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- The finite-window squared-current approximation applies with a
single order to all actual oriented cut volumes of this dimension.
The sharp physical degree bound supplies the uniform constant. -/
theorem physical_integratedHeat_current_sq (d : ℕ) {T₀ ε : ℝ}
    (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
      (s : V.PathSigns ω) (f : V.Interior ω core → ℝ),
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    let u := (integratedGroundedHeat G T₀ -
      ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n) *ᵥ f
    (∑ e, (G.gradient (DirectedNetwork.zeroExtend u) e) ^ 2) ≤
      4 * d * ε ^ 2 * ∑ x, (f x) ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := integratedGroundedHeat_current_sq (D := 2 * (d : ℝ)) (by positivity) hT hε
  refine ⟨N, ?_⟩
  intro V ω core s f
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  change (∑ e, (G.gradient (DirectedNetwork.zeroExtend
    ((integratedGroundedHeat G T₀ -
      ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n) *ᵥ f)) e) ^ 2) ≤ _
  rcases isEmpty_or_nonempty (V.Interior ω core) with he | hn
  · letI := he
    have hz (u : V.Interior ω core → ℝ) (e : V.Arrow ω core O) :
        G.gradient (DirectedNetwork.zeroExtend u) e = 0 := by
      unfold DirectedNetwork.gradient
      cases ht : G.tail e with
      | inl x => exact isEmptyElim x
      | inr t =>
        cases hh : G.head e with
        | inl x => exact isEmptyElim x
        | inr t' => simp
    simp [hz]
  · letI := hn
    have hB := V.orientationFromSigns_balanced ω core s
    have hG (x : V.Interior ω core) : G.outDegree x + G.inDegree x ≤ 2 * (d : ℝ) := by
      rw [← hB x]
      have hDx := V.orientationFromSigns_outDegree_le ω core s x
      change G.outDegree x ≤ d at hDx
      linarith
    exact (hN G hG f).trans_eq (by ring)

end LorentzMirror.Homogenization
