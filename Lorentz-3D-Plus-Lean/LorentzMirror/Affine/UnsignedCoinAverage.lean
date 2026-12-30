import LorentzMirror.Affine.FairPhysicalRealization
import LorentzMirror.Affine.PhysicalCovariance
import LorentzMirror.Escape.Retention.FairExposureAverage
import LorentzMirror.Escape.Retention.FairExposureAverage

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Moments.CutVolume

open Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

private theorem pathSigns_ext {s t : V.PathSigns ω} (h : s.forward = t.forward) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- Either sign representation can be recovered from the other at the
same actual cut configuration. -/
theorem pathSignsOfHalfSigns_physicalHalfSigns (s : V.PathSigns ω) :
    V.pathSignsOfHalfSigns ω (V.physicalHalfSigns ω s) = s := by
  apply pathSigns_ext V ω
  funext e
  let t := (V.terminalPathEquiv ω).symm e
  change Bool.not (s.forward (V.pathEntry ω (V.activeHalfDart ω
    (ActiveHalf.terminalHalf ω V.sites V.cuts (V.retentionTerminalEquiv t))))) = s.forward e
  rw [V.terminalHalf_pathEntry,s.opposite_forward,Bool.not_not]
  change s.forward (V.terminalPathEquiv ω t) = _
  rw [Equiv.apply_symm_apply]

/-- Fair representative coins parametrize the actual orientations
bijectively. Reversal negates each sign. -/
noncomputable def pathCoinsEquivSigns : V.PathCoins ω ≃ V.PathSigns ω where
  toFun := V.signsOfCoins ω
  invFun s := fun e => s.forward e.val
  left_inv c := by
    funext e
    simp [signsOfCoins,e.property]
  right_inv s := by
    apply pathSigns_ext V ω
    funext e
    by_cases he : V.IsRepresentative ω e
    · simp [signsOfCoins,he]
    · simp [signsOfCoins,he,s.opposite_forward]

/-- Exact reindexing from independent fair coins to decorations in the
finite physical fair-profile measure. -/
noncomputable def pathCoinsEquivHalfSigns : V.PathCoins ω ≃ HalfSigns ω V.sites V.cuts :=
  (pathCoinsEquivSigns V ω).trans
    ⟨V.physicalHalfSigns ω,V.pathSignsOfHalfSigns ω,
      pathSignsOfHalfSigns_physicalHalfSigns V ω,V.physicalHalfSigns_pathSignsOfHalfSigns ω⟩

theorem pathCoinLaw_singleton (c : V.PathCoins ω) :
    V.pathCoinLaw ω {c} = (Fintype.card (V.PathCoins ω) : ℝ≥0∞)⁻¹ := by
  rw [pathCoinLaw,Measure.pi_singleton]
  have h (b : Bool) :
      Ber(true,false,(⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)) {b} =
        (2 : ℝ≥0∞)⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1
    cases b <;> norm_num [bernoulliMeasure_apply,unitInterval.toNNReal,unitInterval.symm]
    all_goals exact ENNReal.coe_toReal _
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.inv_pow]

/-- Conditional integration over signs given a fixed matching is exactly
the uniform sum over half-sign decorations in the physical profile law. -/
theorem integral_pathCoins_eq_uniform_halfSigns (f : HalfSigns ω V.sites V.cuts → ℝ) :
    (∫ c, f (pathCoinsEquivHalfSigns V ω c) ∂V.pathCoinLaw ω) =
      (∑ s, f s) / Fintype.card (HalfSigns ω V.sites V.cuts) := by
  have hi : Integrable (fun c => f (pathCoinsEquivHalfSigns V ω c)) (V.pathCoinLaw ω) :=
    (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  rw [integral_fintype hi]
  simp only [measureReal_def,pathCoinLaw_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul]
  rw [← Finset.mul_sum,Fintype.card_congr (pathCoinsEquivHalfSigns V ω),
    Equiv.sum_comp (pathCoinsEquivHalfSigns V ω) f,div_eq_inv_mul]

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Affine.CutVolume

open Moments
open Retention

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Averaging the signed linear observation over the whole-path coins
can be done by first grouping the realized signed contributions by
path. Repeated incidences give the same coin even if their endpoints
or labels coincide. -/
theorem integral_incidenceSign_sq_eq_realized_pathMass {E : Type*} [Fintype E]
    (j : E → V.Jump ω core) (w : E → ℝ) (c : V.PathCoins ω) :
    (∫ b, (∑ e, w e * incidenceSign V ω core (j e) b)^2 ∂V.pathCoinLaw ω) =
      ∑ q : V.PathRepresentative ω,
        (∑ e, if fullPathLabel V ω core (j e) = q then w e * incidenceSign V ω core (j e) c else 0)^2 := by
  let label (e : E) := fullPathLabel V ω core (j e)
  let ref (e : E) := w e * referenceSign V ω core (j e)
  have hmean : (∫ b, (∑ e, w e * incidenceSign V ω core (j e) b)^2 ∂V.pathCoinLaw ω) =
      ∑ q : V.PathRepresentative ω, (∑ e, if label e = q then ref e else 0)^2 := by
    simpa only [incidenceSign,signedDirection_factor,label,ref,mul_assoc] using
      integral_sq_grouped_flux V ω label ref
  rw [hmean]
  apply Finset.sum_congr rfl
  intro q _
  have he : (∑ e, if label e = q then w e * incidenceSign V ω core (j e) c else 0) =
      (∑ e, if label e = q then ref e else 0) * V.coinSign ω q c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : label e = q
    · have hl : fullPathLabel V ω core (j e) = q := h
      simp only [h,ite_true,incidenceSign,signedDirection_factor,← mul_assoc,ref,hl]
    · simp [h]
  change _ = (∑ e, if label e = q then w e * incidenceSign V ω core (j e) c else 0)^2
  have hs : (V.coinSign ω q c)^2 = 1 := by
    unfold Moments.CutVolume.coinSign Moments.CutVolume.realSign
    cases c q <;> norm_num
  rw [he,mul_pow,hs,mul_one]

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Moments.CutVolume

open Retention

variable {d : ℕ} (V : CutVolume d)

/-- Disintegrate the actual finite fair physical measure over the marked
field, retaining the exact physical path-coin law in each fibre. -/
theorem integral_fairProfile_eq_marked_coin (p : ℝ) (cost : FairProfile V.sites V.cuts → ℝ) :
    (∫ a, cost a ∂fairProfileLaw V.sites V.cuts p) =
      ∑ w : MarkedProfile V.sites d,
        (markedProfileLaw V.sites d p).real {w} *
          ∫ c, cost ⟨w,pathCoinsEquivHalfSigns V (profileEnvironment V.sites w) c⟩
            ∂V.pathCoinLaw (profileEnvironment V.sites w) := by
  have hi : Integrable cost (fairProfileLaw V.sites V.cuts p) :=
    (SimpleFunc.ofFinite cost).integrable_of_isFiniteMeasure
  have ha (a : FairProfile V.sites V.cuts) :
      fairProfileLaw V.sites V.cuts p {a} = fairProfileAtom V.sites V.cuts p a := by
    rw [fairProfileLaw,Measure.sum_smul_dirac_singleton]
  rw [integral_fintype hi]
  simp only [measureReal_def,ha,fairProfileAtom,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_pathCoins_eq_uniform_halfSigns V (profileEnvironment V.sites w)
    (fun s => cost ⟨w,s⟩),div_eq_inv_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Affine.CutVolume

open Moments Retention

variable {d : ℕ} (V : Moments.CutVolume d) (core : Finset (Site d)) {E : Type*} [Fintype E]

/-- The signed square and grouped whole-path square have the same
expectation under the actual fair-profile law. Any weight depending
only on the unsigned matching field can be inserted, including the
indicator of a fixed unsigned exposure. -/
theorem fairProfile_signed_average_eq_pathMass (p : ℝ)
    (j : ∀ w : MarkedProfile V.sites d, E → V.Jump (profileEnvironment V.sites w) core)
    (wgt : MarkedProfile V.sites d → E → ℝ) (unsigned : MarkedProfile V.sites d → ℝ) :
    let signed (a : FairProfile V.sites V.cuts) (e : E) :=
      let ω := profileEnvironment V.sites a.1
      let s := V.pathSignsOfHalfSigns ω a.2
      Moments.CutVolume.realSign ((V.orientationFromSigns ω core s).forward (j a.1 e))
    (∫ a : FairProfile V.sites V.cuts, unsigned a.1 * (∑ e, wgt a.1 e * signed a e)^2
      ∂fairProfileLaw V.sites V.cuts p) =
      ∫ a : FairProfile V.sites V.cuts, unsigned a.1 *
        ∑ q : V.PathRepresentative (profileEnvironment V.sites a.1),
          (∑ e, if fullPathLabel V (profileEnvironment V.sites a.1) core (j a.1 e) = q
             then wgt a.1 e * signed a e else 0)^2 ∂fairProfileLaw V.sites V.cuts p := by
  let signed (a : FairProfile V.sites V.cuts) (e : E) :=
    let ω := profileEnvironment V.sites a.1
    let s := V.pathSignsOfHalfSigns ω a.2
    Moments.CutVolume.realSign ((V.orientationFromSigns ω core s).forward (j a.1 e))
  let f (a : FairProfile V.sites V.cuts) := unsigned a.1 * (∑ e, wgt a.1 e * signed a e)^2
  let g (a : FairProfile V.sites V.cuts) := unsigned a.1 *
    ∑ q : V.PathRepresentative (profileEnvironment V.sites a.1),
      (∑ e, if fullPathLabel V (profileEnvironment V.sites a.1) core (j a.1 e) = q
          then wgt a.1 e * signed a e else 0)^2
  change (∫ a, f a ∂_) = ∫ a, g a ∂_
  rw [V.integral_fairProfile_eq_marked_coin p f,V.integral_fairProfile_eq_marked_coin p g]
  apply Finset.sum_congr rfl
  intro w _
  let ω := profileEnvironment V.sites w
  let S := V.pathCoinsEquivHalfSigns ω
  have he (c : V.PathCoins ω) (e : E) : signed ⟨w,S c⟩ e = incidenceSign V ω core (j w e) c := by
    unfold signed incidenceSign
    dsimp only [S,Moments.CutVolume.pathCoinsEquivHalfSigns,Moments.CutVolume.pathCoinsEquivSigns,
      Equiv.trans_apply,Equiv.coe_fn_mk]
    rw [V.pathSignsOfHalfSigns_physicalHalfSigns]
  have hp (c : V.PathCoins ω) :
      g ⟨w,S c⟩ = unsigned w * (∫ b, (∑ e, wgt w e * incidenceSign V ω core (j w e) b)^2
        ∂V.pathCoinLaw ω) := by
    unfold g
    simp_rw [he]
    rw [integral_incidenceSign_sq_eq_realized_pathMass V ω core (j w) (wgt w) c]
  change _ * (∫ c, f ⟨w,S c⟩ ∂V.pathCoinLaw ω) = _ * (∫ c, g ⟨w,S c⟩ ∂V.pathCoinLaw ω)
  simp_rw [hp,f,he,integral_const,integral_const_mul,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

end LorentzMirror.Affine.CutVolume
