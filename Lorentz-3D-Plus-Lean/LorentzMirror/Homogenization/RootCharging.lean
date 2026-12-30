import LorentzMirror.Homogenization.MassTransport
import LorentzMirror.Foundation.Model
import Mathlib.Data.ENNReal.BigOperators

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Coordinate distance in cell units. -/
def cellWithin (R : ℕ) (x y : Site d) : Prop :=
  ∀ j, |x j - y j| ≤ (R : ℤ)

theorem cellWithin_comm {R : ℕ} {x y : Site d} :
    cellWithin R x y ↔ cellWithin R y x := by
  simp only [cellWithin, abs_sub_comm]

theorem cellWithin_triangle {R S : ℕ} {x y z : Site d}
    (hxy : cellWithin R x y) (hyz : cellWithin S y z) :
    cellWithin (R + S) x z := by
  intro j
  rw [show x j - z j = (x j - y j) + (y j - z j) by ring, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hxy j) (hyz j))

/-- Every charged root is itself a cut slot. If an endpoint has any
qualifying root within radius R, then all its qualifying roots are among
the cuts counted by that root in radius 2R. Each slot is counted once,
including when several distinct bonds have the same cell. -/
theorem charged_root_slots_card_le {Slot : Type*}
    (slots : Finset Slot) (cell : Slot → Site d) (isCut good : Slot → Prop)
    (endpoint : Site d) (R K : ℕ)
    (hCut : ∀ c ∈ slots, good c → isCut c)
    (hCap : ∀ c ∈ slots, good c → cellWithin R (cell c) endpoint →
      ((slots.filter fun s => isCut s ∧ cellWithin (R + R) (cell s) (cell c)).card ≤ K)) :
    ((slots.filter fun s => good s ∧ cellWithin R (cell s) endpoint).card ≤ K) := by
  classical
  let charge := slots.filter fun s => good s ∧ cellWithin R (cell s) endpoint
  change charge.card ≤ K
  by_cases h : charge.Nonempty
  · obtain ⟨c, hc⟩ := h
    obtain ⟨hcS, hcG, hcD⟩ := Finset.mem_filter.mp hc
    refine (Finset.card_le_card ?_).trans (hCap c hcS hcG hcD)
    intro s hs
    obtain ⟨hsS, hsG, hsD⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hsS, hCut s hsS hsG,
      cellWithin_triangle hsD (cellWithin_comm.mp hcD)⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Root charging bound for nonnegative stationary endpoint energy.
The finite cap is inserted after transporting the allocation to the
endpoint cell. -/
theorem stationary_charged_energy {Ω Γ : Type*} [MeasurableSpace Ω]
    [AddCommGroup Γ] [Countable Γ] (μ : Measure Ω) (shift : Γ → Ω → Ω)
    (hshift : ∀ z, MeasurePreserving (shift z) μ μ) (eligible : Γ → Γ → Ω → Prop)
    (energy : Γ → Ω → ℝ≥0∞) (hE : ∀ y, Measurable (energy y))
    (hM : ∀ x y, MeasurableSet {ω | eligible x y ω})
    (hCov : ∀ x y z ω, eligible x y (shift z ω) ↔ eligible (x + z) (y + z) ω)
    (hECov : ∀ y z ω, energy y (shift z ω) = energy (y + z) ω) (K : ℕ)
    (hCap : ∀ ω, ∃ C : Finset Γ, C.card ≤ K ∧ ∀ x, eligible x 0 ω → x ∈ C) :
    (∫⁻ ω, ∑' y : Γ, if eligible 0 y ω then energy y ω else 0 ∂μ) ≤
      (K : ℝ≥0∞) * ∫⁻ ω, energy 0 ω ∂μ := by
  classical
  let f (x y : Γ) (ω : Ω) := if eligible x y ω then energy y ω else 0
  have hf (x y : Γ) : Measurable (f x y) := (hE y).ite (hM x y) measurable_const
  have hcov (x y z : Γ) (ω : Ω) : f x y (shift z ω) = f (x + z) (y + z) ω := by
    simp only [f, hCov, hECov]
  change (∫⁻ ω, ∑' y, f 0 y ω ∂μ) ≤ _
  rw [root_mass_transport μ shift hshift f hf hcov, ← lintegral_const_mul _ (hE 0)]
  apply lintegral_mono
  intro ω
  obtain ⟨C, hcard, hcover⟩ := hCap ω
  change (∑' x : Γ, f x 0 ω) ≤ (K : ℝ≥0∞) * energy 0 ω
  rw [tsum_eq_sum (s := C) (fun x hx => by
    have he : ¬ eligible x 0 ω := fun h => hx (hcover x h)
    simp [f, he])]
  calc
    _ ≤ ∑ x ∈ C, energy 0 ω := Finset.sum_le_sum fun x _ => by
      dsimp [f]
      split <;> simp
    _ = (C.card : ℝ≥0∞) * energy 0 ω := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast hcard) _

end LorentzMirror.Homogenization
