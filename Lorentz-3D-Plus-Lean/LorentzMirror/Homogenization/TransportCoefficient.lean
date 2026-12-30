import LorentzMirror.Moments.Abel
import LorentzMirror.Moments.FiniteMoments

open Filter MeasureTheory Set
open scoped BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- The escape-conditioned physical-clock variance from the weak flux
coefficient `D` and escape density `theta`. -/
noncomputable def effectiveVariance (d : ℕ) (p theta D : ℝ) : ℝ :=
  2 * p * D / (d * theta)

/-- The annealed coordinate energy of the actual finite cut volume.
The two labelled ends of each physical path contribute equally. -/
noncomputable def coordinateEnergy {d : ℕ} (p : ℝ) (side : ℕ) (rate : I)
    (axis : Fin d) : ℝ :=
  let sites := cube d side
  let energy (z : FiniteSample sites) : ℝ :=
    let vol := sampleVolume sites z.2
    let field := extendSample sites z.1
    (∑ t : vol.Terminal, (p * vol.terminalDisplacement field t axis) ^ 2) / 2
  (∫ z, energy z ∂finiteLaw sites p rate) / (p * sites.card)

/-- Ordered energy limit used by the affine comparison. The inner limit is
taken at every fixed sufficiently small positive cut rate. -/
def HasOrderedEnergyLimit {d : ℕ} (p : ℝ) (B b : ℕ) (axis : Fin d) (l : ℝ) : Prop :=
  ∃ A : ℝ → ℝ,
    (∀ rate : ℝ, 0 < rate → rate ≤ p →
      Tendsto (fun n => coordinateEnergy p (B * b ^ n)
        (Set.projIcc 0 1 zero_le_one rate) axis) atTop (𝓝 (A rate))) ∧
    Tendsto A (𝓝[>] 0) (𝓝 l)

/-- Equation (17), once the fixed-rate volume law and the vanishing
finite-circuit contribution are proved, identifies the ordered limit with
the same variance measured by the single-time path moment. The input
`a n` is the scaled coordinate moment at positive time `n + 1`. -/
theorem ordered_energy_of_trace {d : ℕ} {p theta v : ℝ} {B b : ℕ} {axis : Fin d}
    {A : ℝ → ℝ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v))
    (hvol : ∀ rate : ℝ, 0 < rate → rate ≤ p →
      Tendsto (fun n => coordinateEnergy p (B * b ^ n)
        (Set.projIcc 0 1 zero_le_one rate) axis) atTop (𝓝 (A rate)))
    (herror : Tendsto (fun rate =>
      A rate - ((d : ℝ) * theta) * ∑' n : ℕ, geometricTraceWeight rate n * a n)
      (𝓝[>] 0) (𝓝 0)) :
    HasOrderedEnergyLimit p B b axis (d * theta * v) := by
  refine ⟨A, hvol, ?_⟩
  have htrace := (geometricTrace_tendsto ha).const_mul ((d : ℝ) * theta)
  simpa only [sub_add_cancel, zero_add] using herror.add htrace

end LorentzMirror.Homogenization
