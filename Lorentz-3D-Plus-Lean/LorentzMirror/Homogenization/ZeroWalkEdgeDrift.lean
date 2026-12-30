import LorentzMirror.Homogenization.ZeroWalkCurrentMartingale
import LorentzMirror.Homogenization.ZeroWalkPathReversal

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

theorem ae_zeroObservedCurrent_covar (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : ∀ q a, Lp.compMeasurePreserving (shiftZeroObserved (B := B) q)
      (shiftZeroObserved_preserves p q rank hr) (J a) = J (shiftState (cellOffset B q) a)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ (q : Site d) (a : State d),
      J a (shiftZeroObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z := by
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro a
  have h := Lp.coeFn_compMeasurePreserving (J a) (shiftZeroObserved_preserves (B := B) p q rank hr)
  rw [hJ q a] at h
  exact h.symm

/-- On an actual forward arrow, the oppositely sampled corrected
increments sum to its true coordinate displacement. The reverse
choice is made at the recentered head with its genuine incoming port. -/
theorem ae_zeroWalk_corrected_edge_sum (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (i : Fin d) (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hCov : ∀ q a, Lp.compMeasurePreserving (shiftZeroObserved (B := B) q)
      (shiftZeroObserved_preserves p q rank hr) (J a) = J (shiftState (cellOffset B q) a))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (hJ : ∀ a, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J a : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ (t : WalkCellPort d B) (e : State d),
      zeroOrientedJoin (B := B) L M K slope (walkCellState 0 t) e z →
      (zeroWalkCorrectedChoice (B := B) L M K slope i true (fun a z => J a z) (z,t.1) (some t.2) +
        zeroWalkCorrectedChoice (B := B) L M K slope i false (fun a z => J a z)
          (shiftZeroObserved (B := B) (walkCellIndex B e.1) z,walkWithinCell B e.1) (some e.2)) =
      (e.1 i : ℝ) - ((walkCellState 0 t).1 i : ℝ) := by
  have hreverse := ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss
  have hshifted : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q : Site d, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t (shiftZeroObserved (B := B) q z) ↔
      zeroIncoming (B := B) L M K slope t (shiftZeroObserved (B := B) q z) ∧
        observedZeroEndpoint (B := B) L M K slope t (shiftZeroObserved (B := B) q z) = some (.inl a) :=
    ae_all_iff.mpr fun q => (shiftZeroObserved_preserves (B := B) p q rank hr).quasiMeasurePreserving.ae hreverse
  have hreciprocal := ae_all_iff.mpr fun a : State d => ae_all_iff.mpr fun t : State d =>
    ae_zeroObservedCurrent_reciprocal (B := B) L M K slope p rank a t i order coeff clip hclip J hJ
  filter_upwards [ae_zeroOrientedJoin_cellTranslate (B := B) L M K slope p rank hr hb,hshifted,hreverse,
    ae_zeroObservedCurrent_covar p rank hr J hCov,hreciprocal] with z hshift hshifted hrev hcov hrec
  intro t e hjoin
  let a := walkCellState 0 t
  let r := walkCellIndex B e.1
  let u := walkStateCellPort B e
  let za := shiftZeroObserved (B := B) r z
  let a' := walkCellState (-r) t
  let e' := walkCellState 0 u
  have ha' : shiftState (cellOffset B r) a' = a := by
    simp [a,a',walkCellState_shift]
  have he' : shiftState (cellOffset B r) e' = e := by
    simp [e',r,u,walkCellState_shift]
  have hlocal : zeroOrientedJoin (B := B) L M K slope a' e' za := by
    apply (hshift r a' e').mpr
    rwa [ha',he']
  have hback := (hshifted r a' e').mp hlocal
  have hin := (hrev a e).mp hjoin
  have hcurrent : J e' za = -J a z := by
    rw [show J e' za = J e z from (hcov r e').trans (congrArg (fun x => J x z) he')]
    have h := hrec a e ⟨hjoin.1.1,hin.1.1,hjoin.2,hin.2⟩
    linarith
  have hforwardDisp :
      zeroWalkChoiceDisplacement (B := B) L M K slope i (z,t.1) (some t.2) =
        (e.1 i : ℝ) - (a.1 i : ℝ) := by
    have ha := hjoin.1.1
    have he := hjoin.2
    change a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) a.1 at ha
    change observedZeroEndpoint (B := B) L M K slope a z = some (.inl e) at he
    change (if a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) a.1 then
        ((observedZeroEndpoint L M K slope a z).map
          (fun q => rootedDartPosition q i - realSite a.1 i)).getD 0 else 0) = _
    simp [ha,he,rootedDartPosition,realSite]
  have hbackDisp :
      zeroWalkChoiceDisplacement (B := B) L M K slope i (za,u.1) (some u.2) =
        (a'.1 i : ℝ) - (e'.1 i : ℝ) := by
    have hae := hback.1.1
    have hr := hback.2
    change (if e'.2 ∈ zeroCurrentPorts (fun y => (za.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope za.1) e'.1 then
        ((observedZeroEndpoint L M K slope e' za).map
          (fun q => rootedDartPosition q i - realSite e'.1 i)).getD 0 else 0) = _
    change observedZeroEndpoint L M K slope e' za = some (.inl a') at hr
    change e'.2 ∈ zeroCurrentPorts (fun y => (za.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope za.1) e'.1 at hae
    simp [hae,hr,rootedDartPosition,realSite]
  have htranslate : (a'.1 i : ℝ) - (e'.1 i : ℝ) = (a.1 i : ℝ) - (e.1 i : ℝ) := by
    have haa : (a.1 i : ℝ) = (cellOffset B r i : ℝ) + (a'.1 i : ℝ) := by
      exact_mod_cast (congrArg (fun s : State d => s.1 i) ha').symm
    have hee : (e.1 i : ℝ) = (cellOffset B r i : ℝ) + (e'.1 i : ℝ) := by
      exact_mod_cast (congrArg (fun s : State d => s.1 i) he').symm
    linarith
  change zeroWalkCorrectedChoice L M K slope i true (fun a z => J a z) (z,t.1) (some t.2) +
    zeroWalkCorrectedChoice L M K slope i false (fun a z => J a z) (za,u.1) (some u.2) =
      (e.1 i : ℝ) - (a.1 i : ℝ)
  unfold zeroWalkCorrectedChoice
  simp only [ite_true,Bool.false_eq_true,ite_false,hforwardDisp,hbackDisp,htranslate,zeroWalkChoiceCurrent]
  change (((e.1 i : ℝ) - (a.1 i : ℝ)) + J a z) / 2 +
    (-((a.1 i : ℝ) - (e.1 i : ℝ)) + J e' za) / 2 = _
  rw [hcurrent]
  ring

/-- Strong convergence of the physical incidence approximants
keeps the limiting current supported on the actual retained star. -/
theorem ae_zeroObservedCurrent_vanishes_off_star (L M K slope : ℝ)
    (p : ℝ) (rank : State d → ℕ) (a : State d) (i : Fin d)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0)) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank,
      a.2 ∉ observedZeroStar (B := B) L M K slope a.1 z → J z = 0 := by
  let μ := zeroObservedLaw b d p rank
  let E := {z : RootedZeroSignedSample b d | a.2 ∉ observedZeroStar (B := B) L M K slope a.1 z}
  have hE : MeasurableSet E :=
    (measurableSet_zeroStarMem (B := B) (b := b) L M K slope a).compl
  change ∀ᵐ z ∂μ, z ∈ E → _
  rw [← ae_restrict_iff' hE]
  let F j := clipIncidenceCurrent (clip j) ∘
    observedZeroPolynomial (B := B) (b := b) L M K slope a i (order j) (coeff j)
  have hF j : F j =ᵐ[μ.restrict E] 0 := by
    filter_upwards [ae_restrict_mem hE] with z hz
    change a.2 ∉ zeroCurrentPorts (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) a.1 at hz
    simp only [F,Function.comp_apply,observedZeroPolynomial,rootedZeroReadWindow,zeroNamedWindow,
      Bool.false_eq_true,ite_false,zeroPolynomialCurrent,hz]
    unfold clipIncidenceCurrent
    simp [hclip j,neg_nonpos.mpr (hclip j)]
  have hle j : eLpNorm ((J : _ → ℝ)) 2 (μ.restrict E) ≤ eLpNorm (F j - (J : _ → ℝ)) 2 μ := by
    have heq : (J : _ → ℝ) =ᵐ[μ.restrict E] -(F j - (J : _ → ℝ)) := by
      filter_upwards [hF j] with z hz
      simp [hz]
    rw [eLpNorm_congr_ae heq,eLpNorm_neg]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hz : eLpNorm ((J : _ → ℝ)) 2 (μ.restrict E) = 0 :=
    le_antisymm (ge_of_tendsto hJ (Eventually.of_forall hle)) zero_le
  exact (eLpNorm_eq_zero_iff (by norm_num)).mp hz

/-- The actual corrected outgoing and incoming drift means are
opposites on the stationary observed uncut law. -/
theorem ae_zeroWalk_corrected_drift_cancel (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (i : Fin d) (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (hJ : ∀ a, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      observedZeroPolynomial (B := B) L M K slope a i (order j) (coeff j)) - (J a : _ → ℝ))
        2 (zeroObservedLaw b d p rank)) atTop (𝓝 0))
    (hdiv : ∀ a : State d, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      -(∑ q : Port d, J (a.1,q) z) =
        rootedZeroReadWindow (B := B) L M K slope Prod.snd true a i 1 (fun _ => 1) z) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : WalkCellPort d B,
      zeroWalkPortMean L M K slope true (zeroWalkCorrectedChoice (B := B) L M K slope i true
        (fun a z => J a z)) (z,t.1) =
      -zeroWalkPortMean L M K slope false (zeroWalkCorrectedChoice (B := B) L M K slope i false
        (fun a z => J a z)) (z,t.1) := by
  have hzero := ae_all_iff.mpr fun a : State d =>
    ae_zeroObservedCurrent_vanishes_off_star (B := B) L M K slope p rank a i
      order coeff clip hclip (J a) (hJ a)
  filter_upwards [hzero,ae_all_iff.mpr hdiv,
    ae_zeroObservedStar_balance (B := B) L M K slope rank hr p] with z hz hd hb
  intro t
  rw [zeroWalkCorrectedChoice_mean L M K slope i true,
    zeroWalkCorrectedChoice_mean L M K slope i false]
  exact observedZeroMeans_cancel L M K slope (walkCellState 0 t) i (fun a => J a z) z
    (hd (walkCellState 0 t)) (fun q => hz (walkCellSite B 0 t.1,q)) (hb (walkCellSite B 0 t.1))

end LorentzMirror.Homogenization
