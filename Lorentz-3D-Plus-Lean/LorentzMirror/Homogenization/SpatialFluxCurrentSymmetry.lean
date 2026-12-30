import LorentzMirror.Homogenization.SpatialFluxPortTransport
import LorentzMirror.Homogenization.StationaryZeroCurrent
import LorentzMirror.Homogenization.RootedZeroCurrentReversal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem observeZeroSigns_flip (rank : State d → ℕ) (z : RootedZeroSignedSample b d) :
    observeZeroSigns rank (reverseZeroSigns z) = reverseZeroSigns (observeZeroSigns rank z) := by
  apply Prod.ext
  · rfl
  · ext a
    change zeroPathForward rank (fun q => !z.2 q) (fun y => (z.1.2 y).2) a =
    !zeroPathForward rank z.2 (fun y => (z.1.2 y).2) a
    unfold zeroPathForward
    split <;> rfl

/-- The exact stationary law of realized directions is invariant
under reversing every physical arrow. -/
theorem reverseZeroObserved_preserves (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) :
    MeasurePreserving (reverseZeroSigns (b := b) (d := d))
      (zeroObservedLaw b d p rank) (zeroObservedLaw b d p rank) := by
  have hobs := observeZeroSigns_preserves (b := b) p rank hr
  have hflip := reverseZeroSigns_preserves (b := b) (d := d) p
  refine ⟨hflip.measurable,?_⟩
  rw [← hobs.map_eq,Measure.map_map hflip.measurable hobs.measurable,
    show reverseZeroSigns ∘ observeZeroSigns rank = observeZeroSigns rank ∘ reverseZeroSigns from
      funext fun z => (observeZeroSigns_flip rank z).symm,
    ← Measure.map_map hobs.measurable hflip.measurable,hflip.map_eq]

private theorem observedPolynomial_reciprocal (L M K slope : ℝ)
    (a t : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (z : RootedZeroSignedSample b d)
    (hj : zeroOrientedJoin (B := B) L M K slope a t z)
    (hk : zeroIncoming (B := B) L M K slope t z ∧
      observedZeroEndpoint (B := B) L M K slope t z = some (.inl a)) :
    observedZeroPolynomial (B := B) (b := b) L M K slope t i N coeff z =
      -observedZeroPolynomial (B := B) (b := b) L M K slope a i N coeff z := by
  let ω : Environment d := fun y => (z.1.2 y).2
  let core := zeroSampleCore (B := B) L M K slope z.1
  have ha : a.2 ∈ zeroCurrentPorts ω core a.1 := hj.1.1
  have ht : t.2 ∈ zeroCurrentPorts ω core t.1 := hk.1.1
  have ha' : zeroCurrentEndpoint ω core a = some (.inl t) := hj.2
  have ht' : zeroCurrentEndpoint ω core t = some (.inl a) := hk.2
  change zeroPolynomialCurrent ω core z.2 t i N coeff =
    -zeroPolynomialCurrent ω core z.2 a i N coeff
  simp only [zeroPolynomialCurrent,ha,ht,ite_true,ha',ht',Option.map_some,
    Option.getD_some,rootedGroundedPotential,Sum.elim_inl,neg_sub]

/-- The actual window limit current is antisymmetric between the
two reciprocal port labels of each physical jump. -/
theorem ae_observedZeroCurrent_reciprocal (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (i : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (hclip : ∀ n, 0 ≤ clip n)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : ∀ a, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)) -
      (J a : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t z → J t z = -J a z := by
  let μ := zeroObservedLaw b d p rank
  let F (a : State d) (n : ℕ) := clipIncidenceCurrent (clip n) ∘
    observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)
  have hμ (a : State d) : TendstoInMeasure μ (F a) atTop (J a) := by
    exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (hJ a)
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun t => ?_
  rcases (hμ a).exists_seq_tendsto_ae with ⟨r,hr',ha⟩
  have hsub : TendstoInMeasure μ (fun n => F t (r n)) atTop (J t) := by
    intro ε hε
    exact ((hμ t) ε hε).comp hr'.tendsto_atTop
  rcases hsub.exists_seq_tendsto_ae with ⟨s,hs,ht⟩
  filter_upwards [ha,ht,ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss]
    with z haz htz hback
  intro hj
  have ht' : Tendsto (fun n => F t (r (s n)) z) atTop (𝓝 (J t z)) := htz
  have ha' : Tendsto (fun n => -F a (r (s n)) z) atTop (𝓝 (-J a z)) :=
    (haz.comp hs.tendsto_atTop).neg
  refine tendsto_nhds_unique ht' (ha'.congr fun n => ?_)
  have h := observedPolynomial_reciprocal (B := B) L M K slope a t i
    (order (r (s n))) (coeff (r (s n))) z hj ((hback a t).mp hj)
  simp only [F,Function.comp_apply,h,clipIncidenceCurrent_neg (hclip _)]

/-- A physical current obtained from the actual common polynomial
windows is odd in its fixed incidence frame under global reversal. -/
theorem ae_observedZeroCurrent_flip (L M K : ℕ) (slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ)
    (clip : ℕ → ℝ) (hclip : ∀ n, 0 ≤ clip n)
    (J : Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)) -
      (J : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, J (reverseZeroSigns z) = -J z := by
  let obs := observeZeroSigns (b := b) rank
  let ν := zeroObservedLaw b d p rank
  let μ := rootedZeroSignedLaw b d p
  have hm := observeZeroSigns_preserves (b := b) p rank hr
  let W := Lp.compMeasurePreserving obs hm J
  have he := Lp.coeFn_compMeasurePreserving J hm
  have hw : Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      rootedZeroPolynomialAt (B := B) L M K slope rank a i (order n) (coeff n)) -
      (W : _ → ℝ)) 2 μ) atTop (𝓝 0) := by
    refine hJ.congr fun n => ?_
    let F := clipIncidenceCurrent (clip n) ∘ observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)
    have hF : Measurable F := (lipschitz_clipIncidenceCurrent (clip n)).continuous.measurable.comp
      (measurable_observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n))
    rw [← eLpNorm_comp_measurePreserving (hF.aestronglyMeasurable.sub (Lp.aestronglyMeasurable J)) hm]
    apply eLpNorm_congr_ae
    exact Filter.EventuallyEq.rfl.sub he.symm
  have hF : MeasurableSet {z | J (reverseZeroSigns z) = -J z} :=
    measurableSet_eq_fun ((Lp.stronglyMeasurable J).measurable.comp
      (reverseZeroObserved_preserves p rank hr).measurable) (Lp.stronglyMeasurable J).measurable.neg
  change ∀ᵐ z ∂μ.map obs, J (reverseZeroSigns z) = -J z
  apply (ae_map_iff hm.measurable.aemeasurable hF).mpr
  filter_upwards [rootedZeroCurrent_reverse_ae (B := B) L M K slope rank hr p a i order coeff clip hclip W hw,he,
    (reverseZeroSigns_preserves (b := b) (d := d) p).quasiMeasurePreserving.ae he] with z hz h₁ h₂
  change W z = J (obs z) at h₁
  change W (reverseZeroSigns z) = J (obs (reverseZeroSigns z)) at h₂
  change J (reverseZeroSigns (obs z)) = -J (obs z)
  rw [← observeZeroSigns_flip,← h₂,← h₁]
  exact hz

end LorentzMirror.Homogenization
