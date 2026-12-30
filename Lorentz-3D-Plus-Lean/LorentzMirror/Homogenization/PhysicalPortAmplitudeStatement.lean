import LorentzMirror.Homogenization.PhysicalAmplitudeAllPorts

open Filter MeasureTheory
open scoped Classical Topology

namespace LorentzMirror.Homogenization

noncomputable section

/-- The common original-law amplitudes (28) at their physical
frequencies, for all directions and clock rates. -/
def PhysicalPortAmplitudeLimit : Prop :=
    ∀ n : ℕ, ∃ D : ℝ → ℝ, ∀ᶠ p : ℝ in 𝓝[>] 0,
      let d := n+3
      let hd : 0 < d := by omega
      0 ≤ D p ∧
      ∃ (B b : ℕ) (hB : 0 < B) (hb : 1 < b)
        (L M K slope : ℝ) (rank : State d → ℕ) (boxes : ℕ → Finset (Site d)),
        letI : NeZero B := ⟨hB.ne'⟩
        letI : NeZero b := ⟨by omega⟩
        Function.Injective rank ∧ (∀ x, ∀ᶠ n in atTop, x ∈ boxes n) ∧
        ∀ (ζ : Space d) s, 0 < s → ∀ (w : Port d) (past : Bool),
          let θ := (environmentLaw d p).real (escapeEvent hd)
          let q : State d := (0,w)
          let c := (((d:ℝ)*θ / ((d:ℝ)*θ + D p*‖Real.sqrt (p/s) • ζ‖^2) : ℝ) : ℂ)
          Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
            (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) q)
            (rootedGraphReport (B := B) L M K slope rank z) - c‖
            ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0)

end
end LorentzMirror.Homogenization
