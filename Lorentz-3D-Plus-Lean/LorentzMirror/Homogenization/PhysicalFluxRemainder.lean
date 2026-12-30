import LorentzMirror.Homogenization.PhysicalFluxExpansion

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

private theorem endpoint_remainder_identity (δφ α β u v u₀ v₀ : ℂ) :
    δφ * (u+v) - (α*u₀+β*v₀) =
      (δφ-(α+β)/2)*(u+v) + ((β-α)/2)*(u-v) + α*(u-u₀) + β*(v-v₀) := by
  ring

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

/-- Evaluation of the spatial derivative test against the actual
physical jump displacement, at either endpoint of the same arrow. -/
noncomputable def physicalDirectionalTest (ψ : Fin d → Vertex → ℂ)
    (e : V.Arrow ω K O) (v : Vertex) : ℂ :=
  ∑ i, ((G).gradient (V.coordinate ω K i) e : ℂ) * ψ i v

private theorem groundedCopy_diff (u : Vertex → ℂ) (v : Vertex) (h : ∀ w, ‖u w‖ ≤ 1) :
    ‖u v - Sum.elim (fun x => u (.inl x)) (fun _ => 0) v‖ ≤
      v.elim (fun _ => (0 : ℝ)) (fun _ => 1) := by
  cases v with
  | inl x => simp
  | inr x => simpa using h (.inr x)

/-- The error in the exact discrete physical flux expansion is
bounded by the trapezoidal derivative defect, the difference of
endpoint directional tests times the harmonic increment, and the
two actual terminal contributions. This is an edgewise estimate,
before testing by an arbitrary common multiplier. -/
theorem physicalHarmonicWalk_weakFlux_endpoint_error (f : State d → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (φ : Vertex → ℂ) (ψ : Fin d → Vertex → ℂ) (e : V.Arrow ω K O) :
    let u := physicalHarmonicWalk V ω K s f
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    let x := (G).tail e
    let y := (G).head e
    let α := physicalDirectionalTest V ω K s ψ e x
    let β := physicalDirectionalTest V ω K s ψ e y
    ‖(φ y - φ x) * (u y + u x) -
      (∑ i, ((G).gradient (V.coordinate ω K i) e : ℂ) *
        (ψ i y * u₀ y + ψ i x * u₀ x))‖ ≤
      2 * ‖φ y - φ x - (α+β)/2‖ + ‖(β-α)/2‖ * ‖u x-u y‖ +
        ‖α‖ * x.elim (fun _ => 0) (fun _ => 1) +
        ‖β‖ * y.elim (fun _ => 0) (fun _ => 1) := by
  intro u u₀ x y α β
  have hu : ∀ v, ‖u v‖ ≤ 1 := by
    intro v
    cases v with
    | inl t =>
      exact norm_chartWalkMean_le _ _ f (by norm_num) hf
    | inr t =>
      unfold u physicalHarmonicWalk
      simp only [Sum.elim_inr]
      split
      · exact norm_chartWalkMean_le _ _ f (by norm_num) hf
      · exact hf _
  have hαβ : (∑ i, ((G).gradient (V.coordinate ω K i) e : ℂ) *
        (ψ i y * u₀ y + ψ i x * u₀ x)) = α*u₀ x + β*u₀ y := by
    unfold α β physicalDirectionalTest
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    simp only [mul_assoc]
    exact add_comm _ _
  rw [hαβ,add_comm (u y) (u x),endpoint_remainder_identity]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,mul_comm (2 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_add_le _ _).trans (by linarith [hu x,hu y])
      · exact norm_mul_le _ _
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (groundedCopy_diff V ω K u x hu) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (groundedCopy_diff V ω K u y hu) (norm_nonneg _)

end LorentzMirror.Homogenization
