import LorentzMirror.Homogenization.SpatialActualNormalizedSlope
import LorentzMirror.Homogenization.SpatialDepartureAECovariance
import LorentzMirror.Homogenization.SpatialCycleCommonField
import LorentzMirror.Homogenization.SpatialVacancyAE

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1000000 in
/-- A single physical subsequence and multiplier give the scalar
limit and covariant harmonic gradient. The actual anchor potential
identifies (31) for every direction and interior spatial test on this
window. Additional countable physical tests may be included for flux
on the same subsequence. -/
theorem exists_commonActualSlope {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h ρ)
    (extra : Set (Set (RootedZeroSignedSample b (n+3)))) (hextra : extra.Countable)
    (hextra' : extra ⊆ observedSignCylinders)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVfin : volume V ≠ ⊤)
    (k : Space (n+3)) (ref : Port (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let τ := (volume : Measure (Space (n+3))).restrict V
    let μ₀ := zeroObservedLaw b (n+3) p rank
    let μ := τ.prod μ₀
    ∃ (E : ℕ → Set (RootedZeroSignedSample b (n+3))) (S : ℕ → Finset (State (n+3)))
      (D : ∀ j, DeparturePartition b (n+3) (S j) (Fin j → Bool))
      (r m : ℕ → ℕ) (u : Lp ℂ 2 τ) (w : PhysicalDart (n+3) → Lp ℂ 2 μ) (z₀ : ℂ),
      let U j := spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b (n+3) p (rates (r j)))
        (midpointFourierPayoff k (ε (r j))) ref (ε (r j)*B) (Z (r j))
      let W a j := normalizedDepartureSlotField (B := B) (D (m j)) L M K h rank p
        (rates (r j)) (ε (r j)) k a (Z (r j))
      let F (v : Space (n+3) × RootedZeroSignedSample b (n+3)) :=
        commonPhysicalPotential (B := B) L M K h ref v.2 (fun a => w (.inl a) v)
      extra ⊆ Set.range E ∧
      (∀ j (z : RootedZeroSignedSample b (n+3)) (l : Fin j),
        (D j).zero (B := B) L M K h z l = decide (zeroDepartureView (B := B) L M K h z ∈ E l)) ∧
      (∀ j (z : RootedSignedSample b (n+3)) (l : Fin j),
        (D j).positive (B := B) L M K h z l =
          decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l)) ∧
      StrictMono r ∧ StrictMono m ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun j => ∫ z, Z (r j) z ∂rootedSignedLaw b (n+3) p (rates (r j))) atTop (𝓝 z₀) ∧
      Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n))) atTop (𝓝 0) ∧
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun j => ∫ v, star (W a j v) * g v ∂μ) atTop (𝓝 (inner ℂ (w a) g))) ∧
      (∀ g : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (U j x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) ∧
      (∀ᵐ v ∂μ, (∀ y : AmbientCell (n+3) B, (∑ a : Port (n+3), w (.inl (walkCellState 0 (y,a))) v) = 0) ∧
        (∀ q a, w (shiftDart (cellOffset B q) a) v = w a (v.1,shiftZeroObserved (B := B) q v.2)) ∧
        (∀ a, zeroObservedOutgoing (B := B) L M K h a v.2 = false → w (.inl a) v = 0) ∧
        (∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
          observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) → w (.inl s) v = F v t.1 - F v s.1)) ∧
      ∀ (i : Fin (n+3)) (ψ Dψ : Space (n+3) → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
        (Mψ MD : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (hDψ : Measurable Dψ) (hDψb : ∀ x, ‖Dψ x‖ ≤ MD)
        (hderiv : ∀ x, HasDerivAt (fun t : ℝ => ψ (x - t • realSite (Port.displacement (i,true)))) (Dψ x) 0)
        (hs : ∀ x ∉ V, ψ x = 0)
        (hss : ∀ j x, x ∉ V → ψ (x - (ε (r j) * (B : ℝ)) • realSite (Port.displacement (i,true))) = 0),
        let Δ v := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
          F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
        Integrable Δ μ ∧ (∫ v, ψ v.1 * star (Δ v / (B : ℂ)) ∂μ) = ∫ x, Dψ x * star (u x) ∂τ := by
  intro τ μ₀ μ
  have hb' : 1 < b := by omega
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVfin
  let Cy := Set.range (namedArrowCylinder (B := B) (b := b) (d := n+3) L M K h)
  let An := cappedAnchorWordCylinders (B := B) (b := b) (d := n+3) L M K h
  let J := (extra ∪ Cy) ∪ An
  have hJ : J.Countable := (hextra.union (namedArrowCylinder_range_countable (B := B) L M K h)).union (cappedAnchorWordCylinders_countable (B := B) L M K h)
  have hJ' : J ⊆ observedSignCylinders := union_subset
    (union_subset hextra' (namedArrowCylinder_range_subset (B := B) L M K h))
    (cappedAnchorWordCylinders_subset (B := B) L M K h)
  obtain ⟨T,hTc,hJT,hTsub,hTpi,hTuniv,hTgen,hTshift⟩ :=
    exists_shiftPiSystem_observedSignCylinders (B := B) J hJ hJ'
  obtain ⟨E,S,D,_,_,hTE,hzero,hflag,hplus,_⟩ :=
    exists_refiningDeparturePartitions_including (B := B) T hTc hTsub
  have hEcy : Cy ⊆ Set.range E := (Set.subset_union_right.trans Set.subset_union_left).trans (hJT.trans hTE)
  have hEan : An ⊆ Set.range E := Set.subset_union_right.trans (hJT.trans hTE)
  have hEx : extra ⊆ Set.range E := (Set.subset_union_left.trans Set.subset_union_left).trans (hJT.trans hTE)
  have hlim' : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlim.pow 2
  obtain ⟨r,m,w,u,z₀,hr',hm,hu,hz₀,hZlim,hnull,henergy,hw,hU⟩ :=
    normalizedDepartureFamilyAndAnchor_common_subsequence_withEnergy (B := B)
      D L M K h rank hr hb' p hmiss rates ε hε hrate hlim' τ k id ref Z hZ hZb
  have hcz := commonDeparture_ae_cycle_and_baseStar (B := B) L M K h E S D hEcy
    (fun j => hzero j L M K h) (fun j => hplus j L M K h) rank hr hb' p hmiss rates ε hε hrate hlim
    hlim' r m hr' hm τ ref k Z hZ hZb w hw
  have hcov := commonDeparture_ae_covariance (B := B) L M K h E S D (fun j => hzero j L M K h)
    (fun j => hplus j L M K h) T hTE hTgen hTpi hTuniv hTshift rank hr hb' p
    rates ε hε hrate hlim r m hr' hm hnull V hV hVfin k Z hZ hZb w hw
  have hvac : ∀ᵐ v ∂μ, ∀ a, zeroObservedOutgoing (B := B) L M K h a v.2 = false → w (.inl a) v = 0 := by
    apply ae_all_iff.mpr
    intro a
    obtain ⟨j,hj⟩ := hflag a
    let flag (n : ℕ) (v : Fin (m n) → Bool) := if hn : j < m n then v ⟨j,hn⟩ else false
    refine commonDeparture_ae_vacant_eq_zero (B := B) D L M K h rank hr hb' p
      rates ε hε hrate r m τ a k Z hZ hZb flag ?_ (w (.inl a)) (hw (.inl a))
    filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop j)] with l hl
    constructor
    · intro z
      simp only [flag,dif_pos hl,hplus,hj,mem_setOf_eq,Bool.decide_eq_true]
    · intro z
      simp only [flag,dif_pos hl,hzero,hj,zeroDepartureView,mem_setOf_eq,Bool.decide_eq_true]
  refine ⟨E,S,D,r,m,u,w,z₀,hEx,fun j => hzero j L M K h,fun j => hplus j L M K h,
    hr',hm,hu,hz₀,hZlim,hnull,hw,hU,?_,?_⟩
  · filter_upwards [hcz,hcov,hvac] with v hv hcov hvac
    exact ⟨hv.1,hcov,hvac,commonPhysicalPotential_incidence (B := B) L M K h ref v.2 (fun a => w (.inl a) v) hv.2⟩
  · intro i ψ Dψ C hψ Mψ MD hψb hDψ hDψb hderiv hs hss
    exact (spatial_actualNormalizedAnchorSlope (B := B) hb L K M h p hcap hsize hpos rank hr hmiss
      ρ hρ witness E S D hEan hflag (fun j => hzero j L M K h) (fun j => hplus j L M K h)
      rates ε hε hrate hlim r m hr' hm hnull V hV hVfin k ref i Z hZ hZb ψ Dψ hψ Mψ MD hψb hDψ hDψb
      hderiv hs hss u w hU hw henergy (hcz.mono fun _ hv => hv.2)).2

end LorentzMirror.Homogenization
