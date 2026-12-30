import LorentzMirror.Homogenization.SourceScalarWindows
import LorentzMirror.Homogenization.SourceTemperedMassiveEquation

open Filter MeasureTheory Set
open scoped Classical ENNReal ContDiff Topology unitInterval Laplacian

namespace LorentzMirror.Homogenization

/-- The scalar equation on the original source windows determines the
physical cube averages for every rate sequence and bounded multiplier. -/
theorem sourceMassiveCubeLimit {d b B : ℕ} [NeZero b] [NeZero B]
    (L M K h p mass D : ℝ) (rank : State d → ℕ)
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (hWindow : SourceMassiveWindows (B := B) (b := b) L M K h p mass rank Q)
    (hm : 0 < mass) (hD : 0 ≤ D) (hQ : ∀ k, physicalFluxSymbol Q k = D*∑ i, (k i)^2)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1)
    (hrate : ∀ j, (rate j : ℝ) = (ε j)^2) (he : Tendsto ε atTop (𝓝 0))
    (ref : Port d) (k : Space d) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j => ∫ z,
      ‖physicalAnchorTestError (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
        (ε j*B) (physicalAmplitudeTestCubeLaw d δ) (fun _ => 1) k
          ((mass : ℂ)/(mass+D*‖k‖^2 : ℝ)) z‖ ∂rootedSignedLaw b d p (rate j)) atTop (𝓝 0) := by
  refine physicalAnchorCubeTest_mean_tendsto_of_commonWavePDE (B := B) L M K h p rank rate ε
    ref k mass D hm hD ?_ δ hδ
  intro Z hZ hb s hs
  obtain ⟨r,z₀,u,hr,hub,hmean,hweak,hcompact⟩ := sourceGlobalCompactEquation_of_windows
    L M K h p mass rank Q hWindow (ε ∘ s) (fun j => hε (s j)) (fun j => hle (s j))
    (he.comp hs) k ref (fun j => Z (s j)) (fun j => hZ (s j)) (fun j => hb (s j))
  have hu : MemLp (u : Space d → ℂ) ∞ volume :=
    memLp_top_of_bound (Lp.stronglyMeasurable u).aestronglyMeasurable 1 hub
  have hcut (j : ℕ) : quadraticTerminalCutRate (ε (s j)) (hε (s j)) (hle (s j)) = rate (s j) :=
    Subtype.ext (hrate (s j)).symm
  simp only [Function.comp_apply,hcut] at hmean hweak
  refine ⟨r,z₀,u,hu,hr,hmean,?_,hweak⟩
  apply sourceTemperedMassiveEquation_of_compact mass D k z₀ (u : Space d → ℂ) hu hub
  intro φ hφ hc hbφ
  have eq := hcompact φ hφ hc hbφ
  simp_rw [sourceMatrixSecondDerivative_eq_laplacian Q D hQ φ hφ,Complex.ofReal_mul,mul_assoc,
    integral_const_mul] at eq
  simpa only [mul_assoc] using eq

end LorentzMirror.Homogenization
