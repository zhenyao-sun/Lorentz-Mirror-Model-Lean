import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.NamedRouteCellTranslation
import LorentzMirror.Homogenization.ZeroCurrentTranslation
import LorentzMirror.Homogenization.RootedCurrentConvergence

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem positiveObserved_geometry_preserves (p : ℝ) (rate : I) (rank : State d → ℕ) :
    MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (positiveObservedLaw b d p rate rank) ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  refine ⟨measurable_fst,?_⟩
  rw [positiveObservedLaw,Measure.map_map measurable_fst (measurable_observePositiveSigns rank)]
  exact (measurePreserving_fst (μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
    (ν := commonSignLaw d)).map_eq

/-- The retained core of the positive physical graph commutes with
translation by a whole lattice cell on the actual observed law. -/
theorem ae_rootedInfiniteCore_shiftPositiveObserved
    (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      rootedInfiniteCore (B := B) L M K h (shiftPositiveObserved (B := B) q z) =
        (cellOffset B q + ·) ⁻¹' rootedInfiniteCore (B := B) L M K h z := by
  have hgeom := (positiveObserved_geometry_preserves (b := b) p rate rank).quasiMeasurePreserving
  have h₀ := hgeom.ae (ae_positiveSampleCore_eq (B := B) L M K h p rate hb hpos)
  have hsh := (shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb q rank hr).quasiMeasurePreserving
  filter_upwards [h₀,hsh.ae h₀,
    hgeom.ae (ae_positiveSampleCore_translate (B := B) L M K h p rate hb)] with z h₀ h₁ ht
  ext y
  change y ∈ rootedInfiniteCore (B := B) L M K h (shiftPositiveObserved (B := B) q z) ↔
    cellOffset B q + y ∈ rootedInfiniteCore (B := B) L M K h z
  change positiveSampleCore (B := B) L M K h z.1 = rootedInfiniteCore (B := B) L M K h z at h₀
  change positiveSampleCore (B := B) L M K h (shiftPositiveGeometry (B := B) q z.1) =
    rootedInfiniteCore (B := B) L M K h (shiftPositiveObserved (B := B) q z) at h₁
  rw [← h₀,← h₁]
  exact ht q y

/-- Translation of the actual full observed report includes the
active label, hidden pairing and physical bond cut flag. -/
theorem ae_positiveObservedReport_shift (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedReport (B := B) L M K h (shiftPositiveObserved (B := B) q z) =
        positiveObservedReport (B := B) L M K h z ∘ shiftState (cellOffset B q) := by
  filter_upwards [ae_rootedInfiniteCore_shiftPositiveObserved (B := B)
    L M K h p rate hpos rank hr hb q] with z hcore
  funext a
  let x := cellOffset B q
  let C := rootedInfiniteCore (B := B) L M K h z
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  have ha := active_shift_infiniteKept ω cut x a
  unfold positiveObservedReport rootedGraphAt
  dsimp only
  rw [hcore]
  change (cut (shiftBond x (physicalBond a)), sampleMark z.1 (x+a.1),
      decide (Active (translate x ω) (infiniteKept (cut ∘ shiftBond x)) a),
      z.2 (shiftState x a), infiniteGridKnown (translate x ω) ((x+·) ⁻¹' C) a) =
    (cut (physicalBond (shiftState x a)), sampleMark z.1 (shiftState x a).1,
      decide (Active ω (infiniteKept cut) (shiftState x a)),
      z.2 (shiftState x a), infiniteGridKnown ω C (shiftState x a))
  have hk : infiniteGridKnown (translate x ω) ((x+·) ⁻¹' C) a =
      infiniteGridKnown ω C (shiftState x a) := rfl
  have hd : decide (Active (translate x ω) (infiniteKept (cut ∘ shiftBond x)) a) =
      decide (Active ω (infiniteKept cut) (shiftState x a)) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using ha)
  rw [hk,← physicalBond_shiftState,hd]
  rfl

theorem positiveObserved_currentEndpoint_eq (L M K h : ℝ) (z : RootedSignedSample b d)
    (p : Port d) (a : PhysicalDart d) :
    reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z) a =
      (namedReturn (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K h z) a).map
        Prod.snd := by
  let g := positiveObservedReport (B := B) L M K h z
  let f := rootedGraphReport (B := B) L M K h (fun _ => 0) z
  have hc : reportedCore g = reportedCore f := rfl
  have hm : reportedMatching g = reportedMatching f := rfl
  have hcut : reportedCuts g = reportedCuts f := rfl
  unfold reportedCurrentEndpoint
  change (namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g) a).map Prod.snd = _
  rw [hc,hm,hcut,namedReturn_eq_report L M K h (fun _ => 0) z p a]

/-- The physical endpoint chart commutes with translation for all
actual incidences, including incoming jumps and cut halves. -/
theorem ae_positiveObserved_currentEndpoint_shift (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) (ref : Port d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ a : PhysicalDart d,
      reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z)
        (shiftDart (cellOffset B q) a) =
      (reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h
        (shiftPositiveObserved (B := B) q z)) a).map (shiftDart (cellOffset B q)) := by
  filter_upwards [ae_rootedInfiniteCore_shiftPositiveObserved (B := B)
    L M K h p rate hpos rank hr hb q] with z hc
  intro a
  rw [positiveObserved_currentEndpoint_eq (B := B) L M K h z ref _,
    positiveObserved_currentEndpoint_eq (B := B) L M K h (shiftPositiveObserved (B := B) q z) ref a,hc]
  let x := cellOffset B q
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let C := rootedInfiniteCore (B := B) L M K h z
  change (namedReturn ω cut C (shiftDart x a)).map Prod.snd =
    ((namedReturn (translate x ω) (cut ∘ shiftBond x) ((x+·) ⁻¹' C) a).map Prod.snd).map (shiftDart x)
  rw [namedReturn_cellTranslate ω cut C x a]
  simp only [Option.map_map]
  rfl

private theorem reportedActiveCorePorts_shift (g : RootedGraphReport d) (x y : Site d) :
    reportedActiveCorePorts (g ∘ shiftState x) y = reportedActiveCorePorts g (x+y) := by
  ext p
  simp [reportedActiveCorePorts,reportedCore,shiftState]

/-- Exact whole-cell covariance of the actual clipped-current
polynomial before the resolvent limit. -/
theorem ae_positiveObservedPolynomial_shift (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) (a : State d)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedPolynomial (B := B) L M K h a i N coeff (shiftPositiveObserved (B := B) q z) =
      positiveObservedPolynomial (B := B) L M K h (shiftState (cellOffset B q) a) i N coeff z := by
  filter_upwards [ae_positiveObservedReport_shift (B := B) L M K h p rate hpos rank hr hb q,
    ae_positiveObserved_currentEndpoint_shift (B := B) L M K h p rate hpos rank hr hb q a.2] with z hg he
  let x := cellOffset B q
  let g := positiveObservedReport (B := B) L M K h z
  let g' := positiveObservedReport (B := B) L M K h (shiftPositiveObserved (B := B) q z)
  let s (a : State d) := (g a).2.2.2.1
  let s' (a : State d) := (g' a).2.2.2.1
  let t (u : Site d → ℝ) (y : Site d) := u (x+y)
  have hg' : g' = g ∘ shiftState x := hg
  have hs (a : State d) : s' a = s (shiftState x a) := by rw [show s' a = (g' a).2.2.2.1 from rfl,hg']; rfl
  have hports (y : Site d) : reportedActiveCorePorts g' y = reportedActiveCorePorts g (x+y) := by
    rw [hg']
    exact reportedActiveCorePorts_shift g x y
  have hend (a : PhysicalDart d) :
      reportedCurrentEndpoint g (shiftDart x a) = (reportedCurrentEndpoint g' a).map (shiftDart x) := he a
  have hop : Function.Semiconj t (reportedGroundedOperator g) (reportedGroundedOperator g') := by
    intro u
    funext y
    change (∑ p ∈ reportedActiveCorePorts g (x+y), ((reportedCurrentEndpoint g (.inl (x+y,p))).map
      (fun e => u (x+y) - rootedGroundedPotential u e)).getD 0) =
      ∑ p ∈ reportedActiveCorePorts g' y, ((reportedCurrentEndpoint g' (.inl (y,p))).map
        (fun e => u (x+y) - rootedGroundedPotential (t u) e)).getD 0
    rw [hports]
    apply Finset.sum_congr rfl
    intro p _
    rw [show reportedCurrentEndpoint g (.inl (x+y,p)) = _ from hend (.inl (y,p))]
    cases h : reportedCurrentEndpoint g' (.inl (y,p)) <;>
      simp [groundedPotential_shiftDart,t]
  have hF : reportedCoordinateForce g' s' i = t (reportedCoordinateForce g s i) := by
    funext y
    unfold reportedCoordinateForce t
    rw [hports]
    apply Finset.sum_congr rfl
    intro p _
    rw [hs,show reportedCurrentEndpoint g (.inl (x+y,p)) = _ from hend (.inl (y,p))]
    cases h : reportedCurrentEndpoint g' (.inl (y,p)) with
    | none => simp
    | some v =>
      have hd : rootedDartPosition (shiftDart x v) i - realSite (x+y) i =
          rootedDartPosition v i - realSite y i := by
        rw [coordinate_shiftDart,realSite_add]
        simp
      simp only [Option.map_some,Option.getD_some,hd]
      rfl
  have hP : reportedPolynomialPotential g' s' i N coeff = t (reportedPolynomialPotential g s i N coeff) := by
    funext y
    unfold reportedPolynomialPotential t
    rw [hF]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun u : Site d → ℝ => coeff k * u y)
      ((hop.iterate_right k (reportedCoordinateForce g s i)).symm)
  change (if a.2 ∈ reportedActiveCorePorts g' a.1 then
      ((reportedCurrentEndpoint g' (.inl a)).map (reportedPolynomialCurrent g' s' i N coeff (.inl a))).getD 0 else 0) =
      if a.2 ∈ reportedActiveCorePorts g (x+a.1) then
        ((reportedCurrentEndpoint g (.inl (shiftState x a))).map
          (reportedPolynomialCurrent g s i N coeff (.inl (shiftState x a)))).getD 0 else 0
  rw [hports,show reportedCurrentEndpoint g (.inl (shiftState x a)) = _ from hend (.inl a)]
  split
  · cases h : reportedCurrentEndpoint g' (.inl a) <;>
      simp [reportedPolynomialCurrent,hP,groundedPotential_shiftDart,t,shiftDart]
  · rfl

set_option maxHeartbeats 550000 in
/-- The actual rooted positive-rate resolvent current has a
whole-cell stationary realization on its positive observed law.
The representative is obtained by the true common-sign pullback
and the existing physical polynomial approximation. -/
theorem stationaryPositiveCurrent_of_rooted_limit (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (clip : ℕ → ℝ) (hclip : ∀ n, 0 ≤ clip n)
    (J : State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ a i, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (N n) (c n)) - (J a i : _ → ℝ))
        2 (rootedSignedLaw b d p rate)) atTop (𝓝 0)) :
    ∃ H : State d → Fin d → Lp ℝ 2 (positiveObservedLaw b d p rate rank),
      (∀ a i, Lp.compMeasurePreserving (observePositiveSigns rank)
        (observePositiveSigns_preserves p rate rank) (H a i) = J a i) ∧
      (∀ q a i, Lp.compMeasurePreserving (shiftPositiveObserved (B := B) q)
        (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr) (H a i) =
          H (shiftState (cellOffset B q) a) i) ∧
      ∀ a i, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
        positiveObservedPolynomial (B := B) L M K h a i (N n) (c n)) - (H a i : _ → ℝ))
          2 (positiveObservedLaw b d p rate rank)) atTop (𝓝 0) := by
  let ν := positiveObservedLaw b d p rate rank
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let obs := observePositiveSigns (b := b) rank
  have hobs : MeasurePreserving obs μ ν := observePositiveSigns_preserves p rate rank
  let _ : IsProbabilityMeasure ν := ⟨by
    rw [← hobs.map_eq,Measure.map_apply hobs.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let pull : Lp ℝ 2 ν →+ Lp ℝ 2 μ := Lp.compMeasurePreserving obs hobs
  have hIso : Isometry pull := Lp.isometry_compMeasurePreserving hobs
  let F (n : ℕ) (a : State d) (i : Fin d) := clipIncidenceCurrent (clip n) ∘
    positiveObservedPolynomial (B := B) (b := b) L M K h a i (N n) (c n)
  have hF (n : ℕ) (a : State d) (i : Fin d) : MemLp (F n a i) 2 ν := by
    apply MemLp.of_bound ((lipschitz_clipIncidenceCurrent (clip n)).continuous.measurable.comp
      (measurable_positiveObservedPolynomial (B := B) L M K h a i (N n) (c n))).aestronglyMeasurable
      (clip n)
    exact Eventually.of_forall fun z => by
      simpa only [F,Function.comp_apply,Real.norm_eq_abs] using abs_clipIncidenceCurrent_le (hclip n)
        (positiveObservedPolynomial (B := B) L M K h a i (N n) (c n) z)
  let P n a i : Lp ℝ 2 ν := (hF n a i).toLp _
  have hp (n : ℕ) (a : State d) (i : Fin d) :
      (pull (P n a i) : _ → ℝ) =ᵐ[μ] (F n a i) ∘ obs :=
    (Lp.coeFn_compMeasurePreserving (P n a i) hobs).trans
      (hobs.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (hF n a i)))
  have hlim a i : Tendsto (fun n => pull (P n a i)) atTop (𝓝 (J a i)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine (hJ a i).congr fun n => ?_
    have he : (F n a i) ∘ obs =
        clipIncidenceCurrent (clip n) ∘ rootedInfinitePolynomialAt (B := B)
          L M K h rank a i (N n) (c n) := by
      funext z
      simp [F,obs,positiveObservedPolynomial,rootedInfinitePolynomialAt,positiveObservedReport_pullback]
    rw [← he]
    exact (eLpNorm_congr_ae ((hp n a i).sub Filter.EventuallyEq.rfl)).symm
  have hC a i : CauchySeq (fun n => P n a i) := by
    apply hIso.isUniformInducing.cauchy_map_iff.mp
    rw [Filter.map_map]
    exact (hlim a i).cauchySeq
  choose H hH using fun a i => cauchySeq_tendsto_of_complete (hC a i)
  refine ⟨H,fun a i => tendsto_nhds_unique (hIso.continuous.continuousAt.tendsto.comp (hH a i)) (hlim a i),?_,?_⟩
  swap
  · intro a i
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hH a i)).congr fun n => ?_
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hF n a i)).sub Filter.EventuallyEq.rfl)
  intro q a i
  let sh := shiftPositiveObserved (B := B) (b := b) q
  have hsh := shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb q rank hr
  let T : Lp ℝ 2 ν →+ Lp ℝ 2 ν := Lp.compMeasurePreserving sh hsh
  have hiso : Isometry T := Lp.isometry_compMeasurePreserving hsh
  have hP (n : ℕ) : T (P n a i) = P n (shiftState (cellOffset B q) a) i := by
    apply Lp.ext
    have hcov := ae_positiveObservedPolynomial_shift (B := B) L M K h p rate hpos rank hr hb q a i
      (N n) (c n)
    filter_upwards [Lp.coeFn_compMeasurePreserving (P n a i) hsh,
      hsh.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (hF n a i)),
      MemLp.coeFn_toLp (hF n (shiftState (cellOffset B q) a) i),hcov] with z hz h1 h2 hc
    exact hz.trans (h1.trans ((congrArg (clipIncidenceCurrent (clip n)) hc).trans h2.symm))
  exact tendsto_nhds_unique (hiso.continuous.continuousAt.tendsto.comp (hH a i))
    ((hH (shiftState (cellOffset B q) a) i).congr fun n => (hP n).symm)

end LorentzMirror.Homogenization
