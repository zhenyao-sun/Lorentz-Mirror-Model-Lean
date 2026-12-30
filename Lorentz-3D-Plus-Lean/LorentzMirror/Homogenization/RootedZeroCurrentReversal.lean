import LorentzMirror.Homogenization.RootedZeroCurrentDivergence
import LorentzMirror.Homogenization.FairSignTransport

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Complementing the original orbit bits reverses the entire uncut
orientation while keeping the geometry, marks and hierarchy fixed. -/
def reverseZeroSigns (z : RootedZeroSignedSample b d) : RootedZeroSignedSample b d :=
  (z.1,fun q => !z.2 q)

theorem reverseZeroSigns_preserves (p : ℝ) :
    MeasurePreserving (reverseZeroSigns (b := b) (d := d))
      (rootedZeroSignedLaw b d p) (rootedZeroSignedLaw b d p) := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hflip : MeasurePreserving (fun bits : State d → Bool => fun q => !bits q)
      (commonSignLaw d) (commonSignLaw d) :=
    commonSignLaw_reindex_flip_preserves (Equiv.refl _) (fun _ => true)
  exact (MeasurePreserving.id μ).prod hflip

private theorem zeroPathForward_flip (rank : State d → ℕ) (ω : Environment d)
    (bits : State d → Bool) (a : State d) :
    zeroPathForward rank (fun q => !bits q) ω a = !zeroPathForward rank bits ω a := by
  unfold zeroPathForward
  split <;> rfl

private theorem zeroOperator_neg (ω : Environment d) (K : Set (Site d)) (u : Site d → ℝ) :
    zeroCurrentOperator ω K (-u) = -zeroCurrentOperator ω K u := by
  funext x
  simp only [zeroCurrentOperator,Pi.neg_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases h : zeroCurrentEndpoint ω K (x,q) with
  | none => simp
  | some endp =>
    cases endp <;> simp [rootedGroundedPotential,sub_eq_add_neg,add_comm]

private theorem zeroForce_flip (ω : Environment d) (K : Set (Site d))
    (sgn : State d → Bool) (i : Fin d) :
    zeroCurrentForce ω K (fun q => !sgn q) i = -zeroCurrentForce ω K sgn i := by
  funext x
  simp only [zeroCurrentForce,Pi.neg_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases h : zeroCurrentEndpoint ω K (x,q) with
  | none => simp
  | some endp => cases hs : sgn (x,q) <;> simp [hs]

private theorem zeroPotential_flip (ω : Environment d) (K : Set (Site d))
    (sgn : State d → Bool) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    zeroPolynomialPotential ω K (fun q => !sgn q) i N coeff =
      -zeroPolynomialPotential ω K sgn i N coeff := by
  let A := zeroCurrentOperator ω K
  have hp (k : ℕ) (v : Site d → ℝ) : ((A^[k]) (-v)) = -((A^[k]) v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact zeroOperator_neg ω K _
  funext x
  simp only [zeroPolynomialPotential,zeroForce_flip,Pi.neg_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change coeff k * ((A^[k]) (-zeroCurrentForce ω K sgn i)) x = _
  rw [hp]
  simp only [Pi.neg_apply,mul_neg]
  rfl

theorem rootedZeroPolynomialAt_reverse (L M K : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (z : RootedZeroSignedSample b d) :
    rootedZeroPolynomialAt (B := B) L M K slope rank a i N coeff (reverseZeroSigns z) =
      -rootedZeroPolynomialAt (B := B) L M K slope rank a i N coeff z := by
  let ω : Environment d := fun x => (z.1.2 x).2
  let core := zeroSampleCore (B := B) L M K slope z.1
  let sgn := zeroPathForward rank z.2 ω
  have hs : zeroPathForward rank (fun q => !z.2 q) ω = fun q => !sgn q :=
    funext fun q => zeroPathForward_flip rank ω z.2 q
  change zeroPolynomialCurrent ω core (zeroPathForward rank (fun q => !z.2 q) ω) a i N coeff =
    -zeroPolynomialCurrent ω core sgn a i N coeff
  rw [hs]
  unfold zeroPolynomialCurrent
  rw [zeroPotential_flip]
  split
  · rename_i ha
    cases h : zeroCurrentEndpoint ω core a with
    | none => simp
    | some endp => cases endp <;> simp [rootedGroundedPotential,sub_eq_add_neg,add_comm]
  · simp

/-- Reversal is odd for every actual uncut current obtained by the
square-integrable physical window approximation. -/
theorem rootedZeroCurrent_reverse_ae (L M K : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ) (a : State d) (i : Fin d)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
        rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)) -
          (J : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0)) :
    ∀ᵐ z ∂rootedZeroSignedLaw b d p, J (reverseZeroSigns z) = -J z := by
  let ν := rootedZeroSignedLaw b d p
  let rev := reverseZeroSigns (b := b) (d := d)
  let F j := clipIncidenceCurrent (clip j) ∘
    rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank a i (order j) (coeff j)
  have hF j : Measurable (F j) := (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
    (measurable_rootedZeroPolynomialAt (B := B) L M K slope rank hr a i (order j) (coeff j))
  have hrev j (z : RootedZeroSignedSample b d) : F j (rev z) = -F j z := by
    simp only [F,rev,Function.comp_apply,rootedZeroPolynomialAt_reverse]
    exact clipIncidenceCurrent_neg (hclip j) _
  let E j := F j - (J : _ → ℝ)
  have hE j : AEStronglyMeasurable (E j) ν := (hF j).aestronglyMeasurable.sub (Lp.aestronglyMeasurable J)
  have hpair j : eLpNorm ((J : _ → ℝ) ∘ rev + (J : _ → ℝ)) 2 ν ≤
      eLpNorm (E j) 2 ν + eLpNorm (E j) 2 ν := by
    have heq : (J : _ → ℝ) ∘ rev + (J : _ → ℝ) = -(E j ∘ rev + E j) := by
      funext z
      simp only [E,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Function.comp_apply,hrev]
      ring
    rw [heq,eLpNorm_neg]
    exact (eLpNorm_add_le (by norm_num)).trans_eq (congrArg (· + eLpNorm (E j) 2 ν)
      (eLpNorm_comp_measurePreserving (hE j) (reverseZeroSigns_preserves p)))
  have heq0 : eLpNorm ((J : _ → ℝ) ∘ rev + (J : _ → ℝ)) 2 ν = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (show Tendsto (fun j => eLpNorm (E j) 2 ν + eLpNorm (E j) 2 ν)
        atTop (𝓝 0) by simpa only [add_zero] using hJ.add hJ)
    exact Eventually.of_forall hpair
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp heq0] with z hz
  have hs : J (rev z) + J z = 0 := hz
  exact eq_neg_of_add_eq_zero_left hs

/-- Uncut current has zero annealed pairing with every observable
of the original un-oriented geometry. The pairing applies in
particular to truncated displacement tests. -/
theorem rootedZeroCurrent_mul_geometry_integral_eq_zero
    (p : ℝ) (J : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : ∀ᵐ z ∂rootedZeroSignedLaw b d p, J (reverseZeroSigns z) = -J z)
    (g : RootedZeroCutSample b d → ℝ) (hg : Measurable g) :
    (∫ z, J z * g z.1 ∂rootedZeroSignedLaw b d p) = 0 := by
  let ν := rootedZeroSignedLaw b d p
  let H (z : RootedZeroSignedSample b d) := J z * g z.1
  have hm : AEStronglyMeasurable H ν := (Lp.aestronglyMeasurable J).mul
    (hg.comp measurable_fst).aestronglyMeasurable
  have hp := reverseZeroSigns_preserves (b := b) (d := d) p
  have he : (∫ z, H (reverseZeroSigns z) ∂ν) = ∫ z, H z ∂ν := by
    have hmap : ν.map (reverseZeroSigns (b := b) (d := d)) = ν := hp.map_eq
    calc
      _ = ∫ z, H z ∂ν.map reverseZeroSigns :=
        (integral_map hp.measurable.aemeasurable (hmap.symm ▸ hm)).symm
      _ = _ := by rw [hmap]
  have hneg : (∫ z, H (reverseZeroSigns z) ∂ν) = -(∫ z, H z ∂ν) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hJ] with z hz
    change J (reverseZeroSigns z) * g z.1 = -(J z * g z.1)
    rw [hz,neg_mul]
  change (∫ z, H z ∂ν) = 0
  linarith [he.symm.trans hneg]

end LorentzMirror.Homogenization
