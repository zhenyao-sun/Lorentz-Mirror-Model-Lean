import LorentzMirror.Affine.PhysicalPosteriorPathMass
import LorentzMirror.Affine.SignedFlux

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments Retention

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- The sign of the actual orientation of a specified jump incidence. -/
noncomputable def incidenceSign (j : V.Jump ω core) (c : V.PathCoins ω) : ℝ :=
  Moments.CutVolume.realSign ((V.orientationFromSigns ω core (V.signsOfCoins ω c)).forward j)

theorem incidenceSign_mean_zero (j : V.Jump ω core) :
    (∫ c, incidenceSign V ω core j c ∂V.pathCoinLaw ω) = 0 := by
  simp only [incidenceSign, signedDirection_factor, integral_const_mul,
    V.coinSign_mean_zero, mul_zero]

/-- Exact conditional covariance on actual incidences, including the same
incidence twice and the two incidences of one loop. -/
theorem incidenceSign_covariance (j k : V.Jump ω core) :
    (∫ c, incidenceSign V ω core j c * incidenceSign V ω core k c ∂V.pathCoinLaw ω) =
      if fullPathLabel V ω core j = fullPathLabel V ω core k then
        referenceSign V ω core j * referenceSign V ω core k else 0 := by
  simp only [incidenceSign, signedDirection_factor, mul_mul_mul_comm,
    integral_const_mul, V.coinSign_orthogonal, mul_ite, mul_one, mul_zero]

/-- Weighted lists of physical observations can repeat either endpoint or
an entire incidence. Their signed products keep all ordered pairs. -/
theorem incidenceSign_bilinear {A C : Type*} [Fintype A] [Fintype C]
    (j : A → V.Jump ω core) (k : C → V.Jump ω core) (a : A → ℝ) (b : C → ℝ) :
    (∫ c, (∑ i, a i * incidenceSign V ω core (j i) c) *
        (∑ l, b l * incidenceSign V ω core (k l) c) ∂V.pathCoinLaw ω) =
      ∑ i, ∑ l, if fullPathLabel V ω core (j i) = fullPathLabel V ω core (k l) then
        (a i * referenceSign V ω core (j i)) * (b l * referenceSign V ω core (k l)) else 0 := by
  let g (i : A) (l : C) (c : V.PathCoins ω) :=
    (a i * b l) * (incidenceSign V ω core (j i) c * incidenceSign V ω core (k l) c)
  have hg (i : A) (l : C) : Integrable (g i l) (V.pathCoinLaw ω) :=
    (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  have h (c : V.PathCoins ω) :
      (∑ i, a i * incidenceSign V ω core (j i) c) *
        (∑ l, b l * incidenceSign V ω core (k l) c) = ∑ i, ∑ l, g i l c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _
  simp only [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hg i l))]
  simp_rw [integral_finsetSum _ (fun l _ => hg _ l), g, integral_const_mul, incidenceSign_covariance]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  split <;> ring

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Moments.CutVolume

open Retention
open Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore

/-- On a realized physical field the exact sign covariance transports to
the same-sink matrix of the supported assignment. Reference factors are
kept in the weights, so signed coefficients may cancel on each path. -/
theorem integral_sq_incidenceSign_eq_supported_mass
    (P : (B).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (B).Realizes ω P.val) (a : (C).Label → ℝ) :
    let W := V.exposure_feasible ω s core flags hblank
    let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W
      ((B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
    let w := fun e => a e * referenceSign V ω core ((J) e).val
    (∫ c, (∑ e, a e * incidenceSign V ω core ((J) e).val c)^2 ∂V.pathCoinLaw ω) =
      ∑ z, ((C).graph.supportGraph.terminalPathMass Q.val Q.property id w z)^2 := by
  let W := V.exposure_feasible ω s core flags hblank
  let Q := (B).supportedCompletionsEquiv flags (V.exposureKnown ω core) W
    ((B).compressedCompletionsEquiv flags (V.exposureKnown ω core) W P)
  let G := (C).graph.supportGraph
  let w := fun e => a e * referenceSign V ω core ((J) e).val
  change _ = ∑ z, (G.terminalPathMass Q.val Q.property id w z)^2
  simp only [pow_two] at ⊢
  simp_rw [← pow_two (G.terminalPathMass Q.val Q.property id w _)]
  rw [incidenceSign_bilinear, G.sum_terminalPathMass_sq Q.val Q.property id w]
  simp only [Fintype.sum_prod_type, id_eq]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  have h : fullPathLabel V ω core ((J) e).val = fullPathLabel V ω core ((J) f).val ↔
      G.terminalOf Q.val Q.property e = G.terminalOf Q.val Q.property f :=
    V.exposure_pathLabel_eq_iff_support_terminalOf_eq ω s core flags hblank hcore P hP e f
  by_cases he : fullPathLabel V ω core ((J) e).val = fullPathLabel V ω core ((J) f).val
  · simp [he,h.mp he,w]
  · simp [he,h.not.mp he]

end LorentzMirror.Moments.CutVolume
