import LorentzMirror.Affine.UnsignedCovariance
import LorentzMirror.Affine.UnsignedEnergy

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O O' : V.Orientation ω core)

local notation "G" => V.directed ω core O
local notation "G'" => V.directed ω core O'
local notation "R" => arrowEquiv V ω core O O'

/-- The physical incidence charge from both endpoints is an unsigned
row, even for a loop, a terminal jump or a projected mean potential. -/
theorem incidenceCharge_changeArrow
    (P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (e : V.Arrow ω core O) (x : V.Interior ω core) :
    incidenceCharge G' P (R e) x = incidenceCharge G P e x := by
  change incidenceCharge G' P (changeArrow V ω core O O' e) x = _
  by_cases h : O'.forward e.val = true
  · simp [incidenceCharge, changeArrow, h, Moments.CutVolume.directed]
  · simp only [incidenceCharge,changeArrow,dite_eq_right h,Moments.CutVolume.directed,
      V.reverseJump_reverseJump]
    exact add_comm _ _

theorem loadedCharge_changeArrow
    (P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (a : V.Arrow ω core O → ℝ) :
    loadedCharge (incidenceCharge G' P) (a ∘ (R).symm) = loadedCharge (incidenceCharge G P) a := by
  funext x
  unfold loadedCharge
  symm
  apply Finset.sum_equiv R
  · simp
  · intro e _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,incidenceCharge_changeArrow]

/-- The number of physical incidences at a vertex is fixed before
orientation. The two darts of each loop are counted separately. -/
theorem totalDegree_eq_of_orientation (x : V.Interior ω core) :
    (G).outDegree x + (G).inDegree x = (G').outDegree x + (G').inDegree x := by
  unfold outDegree inDegree outFlux inFlux
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_equiv R
  · simp
  · intro e _
    by_cases h : O'.forward e.val = true <;>
      simp only [arrowEquiv,Equiv.coe_fn_mk,changeArrow,h,dite_true,dite_false,
        Moments.CutVolume.directed,V.reverseJump_reverseJump] <;>
      by_cases ha : V.activeTail ω core e.val = .inl x <;>
      by_cases hb : V.activeTail ω core (V.reverseJump ω core e.val) = .inl x <;>
      simp [ha,hb]

/-- Transport the full grounded dual test to the common physical
reference arrows with exactly the same value. -/
theorem dualIncidence_changeArrow
    (P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (a : V.Arrow ω core O → ℝ) :
    dualEnergy G' (V.reachesGround ω core O')
        (loadedCharge (incidenceCharge G' P) (a ∘ (R).symm)) =
      dualEnergy G (V.reachesGround ω core O) (loadedCharge (incidenceCharge G P) a) := by
  rw [loadedCharge_changeArrow]
  exact dualEnergy_eq_of_orientation V ω core O' O _

/-- The signed load on a common jump label is the coefficient to
transport to the oriented report. Its squared coefficient mass is
exactly the unsigned squared mass. -/
theorem signed_weights_changeArrow_sq
    (w : V.Arrow ω core O → ℝ) (coins : V.PathCoins ω) :
    (∑ e' : V.Arrow ω core O',
      ((fun e : V.Arrow ω core O => w e * incidenceSign V ω core e.val coins) ((R).symm e'))^2) =
      ∑ e : V.Arrow ω core O, (w e)^2 := by
  symm
  apply Finset.sum_equiv R
  · simp
  · intro e _
    rw [Equiv.symm_apply_apply,mul_pow]
    unfold incidenceSign Moments.CutVolume.realSign
    split <;> ring

/-- The projected-mean Gram estimate can accept split tests written
on changing physical orientations. Reindexing and grounding are
exact before taking the expectation. -/
theorem covariance_of_reoriented_split {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (orient : Ω → V.Orientation ω core) (sign : Ω → V.Arrow ω core O → ℝ)
    (hsign : ∀ a e, (sign a e)^2 = 1)
    (P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (A D B : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) (hsmall : 8 * B ≤ 1/2)
    (hdegree : ∀ x, (G).outDegree x + (G).inDegree x ≤ D)
    (hdev : ∀ t, ∑ x, (t x - P t x)^2 ≤ A * (G).energy t)
    (hmean : ∀ t x, (P t x)^2 ≤ B * (G).energy t)
    (hfirst : ∀ w : V.Arrow ω core O → ℝ,
      (∫ a, (∑ e, w e * sign a e)^2 ∂μ) ≤
        (∑ e, (w e)^2) + ∫ a,
          dualEnergy (V.directed ω core (orient a)) (V.reachesGround ω core (orient a))
            (loadedCharge (incidenceCharge (V.directed ω core (orient a)) LinearMap.id)
              ((fun e => w e * sign a e) ∘ (arrowEquiv V ω core O (orient a)).symm)) ∂μ) :
    ∀ w : V.Arrow ω core O → ℝ,
      (∫ a, (∑ e, w e * sign a e)^2 ∂μ) ≤ 2 * (1 + 4 * D * A) * ∑ e, (w e)^2 := by
  apply unsigned_covariance_of_projected_split G μ (V.reachesGround ω core O)
    sign hsign P A D B hA hD hB hsmall hdegree hdev hmean
  intro w
  have h := hfirst w
  simp_rw [dualIncidence_changeArrow V ω core O] at h
  exact h

end LorentzMirror.Affine.CutVolume
