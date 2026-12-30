import LorentzMirror.Homogenization.SpatialHarmonicSlots
import LorentzMirror.Homogenization.SpatialHarmonicEnergy

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "A" => physicalPortWalkChart V ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

/-- The finite physical edge gradient in precisely the labelled dart
frame of the infinite spatial slots. -/
noncomputable def finiteGroundedArrowGradient (f : State d → ℂ) (e : V.Arrow ω K O) : ℂ :=
  chartGroundedWalkMean A f (physicalArrowEnd V ω K O e) -
    chartGroundedWalkMean A f (physicalArrowName V ω K O e)

theorem finiteGroundedArrowGradient_eq (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ a, ‖f a‖ ≤ R) (e : V.Arrow ω K O) :
    let u₀ : Vertex → ℂ := Sum.elim (fun x => physicalHarmonicWalk V ω K s f (.inl x))
      (fun _ => 0)
    finiteGroundedArrowGradient V ω K s f e = u₀ ((G).head e) - u₀ ((G).tail e) := by
  intro u₀
  have hhead : chartGroundedWalkMean A f (physicalArrowEnd V ω K O e) = u₀ ((G).head e) := by
    have h := physicalArrowEnd_represents V ω K O e
    cases hh : (G).head e with
    | inl x =>
      rw [hh] at h
      obtain ⟨p,hp⟩ := h
      rw [hp]
      exact (physicalHarmonicWalk_interior V ω K s f hR hf x p).symm
    | inr t =>
      rw [hh] at h
      rw [h]
      rfl
  have htail : chartGroundedWalkMean A f (physicalArrowName V ω K O e) = u₀ ((G).tail e) := by
    cases hh : (G).tail e with
    | inl x =>
      obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω K O e x).mp hh
      rw [hp]
      exact (physicalHarmonicWalk_interior V ω K s f hR hf x p).symm
    | inr t =>
      have he := (V.tail_terminal_iff ω K O t e).mp hh
      change chartGroundedWalkMean A f (finiteDartName V e.val.val.val) = 0
      rw [he]
      rfl
  exact congrArg₂ (· - ·) hhead htail

/-- The physical labelled slots present in the finite retained network. -/
noncomputable def finiteGroundedArrowSlots : Finset (PhysicalDart d) :=
  Finset.univ.map ⟨physicalArrowName V ω K O,physicalArrowName_injective V ω K O⟩

/-- Each actual tail label determines at most one arrow. An absent label
contributes zero to the spatial slot norm. -/
noncomputable def finiteGroundedSlotGradient (f : State d → ℂ) (a : PhysicalDart d) : ℂ :=
  if h : ∃ e : V.Arrow ω K O, physicalArrowName V ω K O e = a then
    finiteGroundedArrowGradient V ω K s f h.choose
  else 0

theorem finiteGroundedSlotGradient_at_arrow (f : State d → ℂ) (e : V.Arrow ω K O) :
    finiteGroundedSlotGradient V ω K s f (physicalArrowName V ω K O e) =
      finiteGroundedArrowGradient V ω K s f e := by
  let H : ∃ e' : V.Arrow ω K O, physicalArrowName V ω K O e' = physicalArrowName V ω K O e :=
    ⟨e,rfl⟩
  unfold finiteGroundedSlotGradient
  rw [dite_eq_left H, physicalArrowName_injective V ω K O H.choose_spec]

/-- The energy bound over actual named slots, including genuine cut source
halves, is exactly the finite physical energy bound. -/
theorem finiteGroundedSlotGradient_energy_le (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    (∑ a ∈ finiteGroundedArrowSlots V ω K s, Complex.normSq (finiteGroundedSlotGradient V ω K s f a)) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) + Fintype.card V.Terminal := by
  unfold finiteGroundedArrowSlots
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk,finiteGroundedSlotGradient_at_arrow,
    finiteGroundedArrowGradient_eq V ω K s f zero_le_one hf]
  exact physicalHarmonicWalk_zeroExtended_energy V ω K s f hf

end LorentzMirror.Homogenization
