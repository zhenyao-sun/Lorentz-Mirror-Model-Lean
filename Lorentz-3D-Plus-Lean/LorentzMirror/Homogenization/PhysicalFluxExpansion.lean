import LorentzMirror.Homogenization.PhysicalWeakWalkFlux
import LorentzMirror.Homogenization.PhysicalResolventCurrent

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

private theorem finitePhysicalCurrent_pair_real (i : Fin d) (test : V.Interior ω K → ℝ) :
    (∑ e, finitePhysicalCoordinateCurrent V ω K s i e *
        (G).gradient (DirectedNetwork.zeroExtend test) e) =
      ∑ e, (G).gradient (V.coordinate ω K i) e *
        (DirectedNetwork.zeroExtend test ((G).head e) +
         DirectedNetwork.zeroExtend test ((G).tail e)) := by
  rw [finitePhysicalCoordinateCurrent_weak V ω K s i]
  simp_rw [finiteNamedCoordinateForce_eq_coordinateCurrentForce V ω K s i,
    coordinateCurrentForce, mul_comm (_ + _) (test _), mul_add, Finset.sum_add_distrib,
    (G).sum_mul_inFlux, (G).sum_mul_outFlux]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The finite physical current pairs with a complex supported test
by the sum of its two weighted displacement incidences. -/
theorem finitePhysicalCurrent_pair (i : Fin d) (test : V.Interior ω K → ℂ) :
    let t : Vertex → ℂ := Sum.elim test (fun _ => 0)
    (∑ e, (finitePhysicalCoordinateCurrent V ω K s i e : ℂ) *
        (t ((G).head e) - t ((G).tail e))) =
      ∑ e, ((G).gradient (V.coordinate ω K i) e : ℂ) *
        (t ((G).head e) + t ((G).tail e)) := by
  dsimp only
  let t : Vertex → ℂ := Sum.elim test (fun _ => 0)
  have hre (x : Vertex) : (t x).re = DirectedNetwork.zeroExtend (fun y => (test y).re) x := by
    cases x <;> rfl
  have him (x : Vertex) : (t x).im = DirectedNetwork.zeroExtend (fun y => (test y).im) x := by
    cases x <;> rfl
  change (∑ e, (finitePhysicalCoordinateCurrent V ω K s i e : ℂ) *
        (t ((G).head e) - t ((G).tail e))) =
      ∑ e, ((G).gradient (V.coordinate ω K i) e : ℂ) *
        (t ((G).head e) + t ((G).tail e))
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.sub_re,Complex.add_re,hre,DirectedNetwork.gradient] using
      finitePhysicalCurrent_pair_real V ω K s i (fun y => (test y).re)
  · simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,Complex.sub_im,Complex.add_im,him,DirectedNetwork.gradient] using
      finitePhysicalCurrent_pair_real V ω K s i (fun y => (test y).im)

/-- Exact discrete expansion of the harmonic terminal mass into the
head flux, current terms and the endpoint Taylor remainder to be
estimated. The interior copy of the harmonic value is grounded at
all terminals in the coordinate-current terms. -/
theorem physicalHarmonicWalk_weakFlux_expansion (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ a, ‖f a‖ ≤ R)
    (φ : Vertex → ℂ) (ψ : Fin d → Vertex → ℂ) :
    let u := physicalHarmonicWalk V ω K s f
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    let r := fun e =>
      (φ ((G).head e) - φ ((G).tail e)) * (u ((G).head e) + u ((G).tail e)) -
        ∑ i, ((G).gradient (V.coordinate ω K i) e : ℂ) *
          (ψ i ((G).head e) * u₀ ((G).head e) + ψ i ((G).tail e) * u₀ ((G).tail e))
    2 * (∑ t : V.Terminal, if V.IsSource ω K O t then -(φ (.inr t) * u (.inr t))
        else φ (.inr t) * f t.val.state) =
      ∑ e, (
        (φ ((G).head e) - φ ((G).tail e)) * (u ((G).head e) - u ((G).tail e)) +
        (∑ i, (finitePhysicalCoordinateCurrent V ω K s i e : ℂ) *
          (ψ i ((G).tail e) * (u₀ ((G).head e) - u₀ ((G).tail e)) +
            u₀ ((G).head e) * (ψ i ((G).head e) - ψ i ((G).tail e)))) + r e) := by
  intro u u₀ r
  let D i e := ψ i ((G).head e) * u₀ ((G).head e) - ψ i ((G).tail e) * u₀ ((G).tail e)
  let A i e := ((G).gradient (V.coordinate ω K i) e : ℂ) *
    (ψ i ((G).head e) * u₀ ((G).head e) + ψ i ((G).tail e) * u₀ ((G).tail e))
  have hD i e : ψ i ((G).tail e) * (u₀ ((G).head e) - u₀ ((G).tail e)) +
      u₀ ((G).head e) * (ψ i ((G).head e) - ψ i ((G).tail e)) = D i e := by
    unfold D
    ring
  have hp i :
      (∑ e, (finitePhysicalCoordinateCurrent V ω K s i e : ℂ) * D i e) = ∑ e, A i e := by
    let t (x : V.Interior ω K) := ψ i (.inl x) * u (.inl x)
    have ht (x : Vertex) : Sum.elim t (fun _ => 0) x = ψ i x * u₀ x := by
      cases x <;> simp [t,u₀]
    have h := finitePhysicalCurrent_pair V ω K s i t
    dsimp only at h
    simp only [ht] at h
    exact h
  have hs :
      (∑ e, ∑ i, (finitePhysicalCoordinateCurrent V ω K s i e : ℂ) * D i e) =
        ∑ e, ∑ i, A i e := by
    rw [Finset.sum_comm]
    simp only [hp]
    rw [Finset.sum_comm]
  have hflux := physicalHarmonicWalk_weakFlux V ω K s f hR hf φ
  change (∑ e, (φ ((G).head e) - φ ((G).tail e)) * u ((G).head e)) = _ at hflux
  rw [← hflux,Finset.mul_sum]
  simp only [hD,Finset.sum_add_distrib,hs]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change _ = _ + (∑ i, A i e) + r e
  change _ = _ + (∑ i, A i e) +
    ((φ ((G).head e) - φ ((G).tail e)) * (u ((G).head e) + u ((G).tail e)) - (∑ i, A i e))
  ring

end LorentzMirror.Homogenization
