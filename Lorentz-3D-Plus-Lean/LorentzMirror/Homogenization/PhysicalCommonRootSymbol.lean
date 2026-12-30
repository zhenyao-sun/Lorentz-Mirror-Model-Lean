import LorentzMirror.Homogenization.PhysicalAnchorWaveSymmetry
import LorentzMirror.Homogenization.PhysicalCommonWaveShape
import LorentzMirror.Homogenization.CommonAmplitudeAlgebra

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]

noncomputable def physicalRootWaveMean (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (ref : Port (n+3)) (rate : I) (ε : ℝ) (k : PhysicalSlope (n+3)) : ℂ :=
  ∫ z, spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff (WithLp.toLp 2 k) ε) ref 0 z
    ∂rootedSignedLaw b (n+3) p rate

theorem norm_physicalRootWaveMean_le (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (ref : Port (n+3)) (rate : I) (ε : ℝ) (k : PhysicalSlope (n+3)) :
    ‖physicalRootWaveMean (B := B) (b := b) L M K h p rank ref rate ε k‖ ≤ 1 := by
  let : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure (rootedSignedLaw b (n+3) p rate) := by
    unfold rootedSignedLaw markedCutSampleLaw
    infer_instance
  unfold physicalRootWaveMean
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · exact norm_spatialAnchorValue_le (B := B) L M K h rank _ ref 0
      (fun t => (norm_midpointFourierPayoff _ _ t).le) z
  · simp only [probReal_univ,mul_one]

private theorem signedWaveVector_swap_unit {d : ℕ} (i j : Fin d) :
    WithLp.ofLp (signedWaveVector (Equiv.swap i j) (fun _ => false)
      (WithLp.toLp 2 (physicalSlopeUnit i))) = physicalSlopeUnit j := by
  funext l
  change physicalSlopeUnit i (Equiv.swap i j l) = physicalSlopeUnit j l
  have he : Equiv.swap i j l = i ↔ l = j := by
    rw [Equiv.apply_eq_iff_eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]
  by_cases hl : l = j
  · simp [physicalSlopeUnit,Pi.single_apply,hl,he]
  · simp [physicalSlopeUnit,Pi.single_apply,hl,he,eq_comm]

private theorem signedWaveVector_flip_pair {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    WithLp.ofLp (signedWaveVector (Equiv.refl (Fin d)) (fun l => decide (l = j))
      (WithLp.toLp 2 (physicalSlopeUnit i + physicalSlopeUnit j))) =
      physicalSlopeUnit i - physicalSlopeUnit j := by
  funext l
  change (if decide (l=j) then -(physicalSlopeUnit i l+physicalSlopeUnit j l)
    else physicalSlopeUnit i l+physicalSlopeUnit j l) = physicalSlopeUnit i l-physicalSlopeUnit j l
  by_cases hl : l = j
  · subst l
    simp [physicalSlopeUnit,Pi.single_eq_of_ne,hij.symm]
  · simp [physicalSlopeUnit,Pi.single_eq_of_ne,hl]

/-- A scalar equation for each actual ordinary root cluster determines
both the nonnegative isotropic symbol and the root amplitude. -/
theorem physicalCommonRootSymbol_of_clusterEquation
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B)
    (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m:ℝ) = (ε m)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (ref : Port (n+3))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3)) (mass : ℝ) (hmass : 0 < mass)
    (hEquation : ∀ k ≠ 0, ∀ (s : ℕ → ℕ) (c : ℂ), StrictMono s →
      Tendsto (fun j => physicalRootWaveMean (B := B) (b := b) L M K h p rank ref
        (rate (s j)) (ε (s j)) k) atTop (𝓝 c) →
      (((mass + physicalFluxSymbol Q k : ℝ) : ℂ) * c = mass)) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ k, physicalFluxSymbol Q k = D * ∑ i, (k i)^2) ∧
      ∀ k ≠ 0, Tendsto (fun j => physicalRootWaveMean (B := B) (b := b) L M K h p rank ref
        (rate j) (ε j) k) atTop (𝓝 ((mass : ℂ)/(mass + D * ∑ i, (k i)^2 : ℝ))) := by
  let U (k : PhysicalSlope (n+3)) j :=
    physicalRootWaveMean (B := B) (b := b) L M K h p rank ref (rate j) (ε j) k
  have hU (k : PhysicalSlope (n+3)) (j : ℕ) : U k j ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    exact norm_physicalRootWaveMean_le (B := B) L M K h p rank ref (rate j) (ε j) k
  have hCluster (k : PhysicalSlope (n+3)) : ∃ (s : ℕ → ℕ) (c : ℂ), StrictMono s ∧ c ∈ Metric.closedBall (0 : ℂ) 1 ∧
      Tendsto (fun j => U k (s j)) atTop (𝓝 c) := by
    obtain ⟨c,hc,s,hs,hl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (hU k)
    exact ⟨s,c,hs,hc,hl⟩
  have hEq' (k : PhysicalSlope (n+3)) (hk : k ≠ 0) (s : ℕ → ℕ) (c : ℂ)
      (hs : StrictMono s) (hc : Tendsto (fun j => U k (s j)) atTop (𝓝 c)) :
      c ≠ 0 ∧ ((mass + physicalFluxSymbol Q k : ℝ) : ℂ)*c = mass := by
    have he := hEquation k hk s c hs hc
    refine ⟨fun hz => hmass.ne' ?_, he⟩
    rw [hz,mul_zero] at he
    exact_mod_cast he.symm
  have hsym (k : PhysicalSlope (n+3)) (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool) :
      Tendsto (fun j => U k j - U (WithLp.ofLp (signedWaveVector e flip (WithLp.toLp 2 k))) j)
        atTop (𝓝 0) := by
    simpa only [U,physicalRootWaveMean,WithLp.toLp_ofLp] using
      spatialRootMean_signedWave_sub_tendsto_zero (B := B) hb L K M h p hcap hsize hpos rate ε hε
        hrate hlim (WithLp.toLp 2 k) e flip rank hrank ref r hr hw
  have hsymSymbol (k : PhysicalSlope (n+3)) (hk : k ≠ 0) (e : Equiv.Perm (Fin (n+3)))
      (flip : Fin (n+3) → Bool)
      (hk' : WithLp.ofLp (signedWaveVector e flip (WithLp.toLp 2 k)) ≠ 0) :
      physicalFluxSymbol Q k =
        physicalFluxSymbol Q (WithLp.ofLp (signedWaveVector e flip (WithLp.toLp 2 k))) := by
    let k' := WithLp.ofLp (signedWaveVector e flip (WithLp.toLp 2 k))
    obtain ⟨s,c,hs,_,hc⟩ := hCluster k
    have hc' : Tendsto (fun j => U k' (s j)) atTop (𝓝 c) := by
      have hzero := (hsym k e flip).comp hs.tendsto_atTop
      have hd := hc.sub hzero
      simpa only [Function.comp_def,sub_sub_cancel,sub_zero,k'] using hd
    obtain ⟨hn,he⟩ := hEq' k hk s c hs hc
    obtain ⟨_,he'⟩ := hEq' k' hk' s c hs hc'
    have hsame : ((mass + physicalFluxSymbol Q k : ℝ) : ℂ) =
        ((mass + physicalFluxSymbol Q k' : ℝ) : ℂ) :=
      mul_right_cancel₀ hn (he.trans he'.symm)
    exact add_left_cancel (by exact_mod_cast hsame)
  have hunit (i : Fin (n+3)) : physicalSlopeUnit i ≠ 0 := by
    intro h
    have hx := congrFun h i
    simp [physicalSlopeUnit] at hx
  have hplus (i j : Fin (n+3)) (hij : i ≠ j) : physicalSlopeUnit i + physicalSlopeUnit j ≠ 0 := by
    intro h
    have hx := congrFun h i
    simp [physicalSlopeUnit,Pi.single_eq_of_ne,hij] at hx
  have hminus (i j : Fin (n+3)) (hij : i ≠ j) : physicalSlopeUnit i - physicalSlopeUnit j ≠ 0 := by
    intro h
    have hx := congrFun h i
    simp [physicalSlopeUnit,Pi.single_eq_of_ne,hij] at hx
  let i₀ : Fin (n+3) := 0
  let D := physicalFluxSymbol Q (physicalSlopeUnit i₀)
  have hdiag (i : Fin (n+3)) : physicalFluxSymbol Q (physicalSlopeUnit i) = D := by
    have hh := hsymSymbol (physicalSlopeUnit i) (hunit i) (Equiv.swap i i₀) (fun _ => false)
    rw [signedWaveVector_swap_unit] at hh
    exact hh (hunit i₀)
  have hflip (i j : Fin (n+3)) (hij : i ≠ j) :
      physicalFluxSymbol Q (physicalSlopeUnit i + physicalSlopeUnit j) =
        physicalFluxSymbol Q (physicalSlopeUnit i - physicalSlopeUnit j) := by
    have hh := hsymSymbol (physicalSlopeUnit i + physicalSlopeUnit j) (hplus i j hij)
      (Equiv.refl _) (fun l => decide (l = j))
    rw [signedWaveVector_flip_pair i j hij] at hh
    exact hh (hminus i j hij)
  have hsymbol := physicalFluxSymbol_eq_scalar Q i₀ hdiag hflip
  choose s c hs hc hlimc using hCluster
  have hD : 0 ≤ D := by
    apply (physicalScalarAmplitude i₀ mass D hmass c (fun k _ => ?_) (fun k hk => ?_)).1
    · simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hc k
    · rw [← hsymbol k]
      exact (hEq' k hk (s k) (c k) (hs k) (hlimc k)).2
  refine ⟨D,hD,hsymbol,?_⟩
  intro k hk
  let a := (mass : ℂ)/(mass+D*∑ i, (k i)^2 : ℝ)
  have hevery (s : ℕ → ℕ) (z : ℂ) (hs : StrictMono s)
      (hl : Tendsto (fun j => U k (s j)) atTop (𝓝 z)) : z = a := by
    have he := (hEq' k hk s z hs hl).2
    rw [hsymbol k] at he
    apply (eq_div_iff (show ((mass+D*∑ i, (k i)^2 : ℝ) : ℂ) ≠ 0 from by
      exact_mod_cast (show 0 < mass+D*∑ i, (k i)^2 by positivity).ne')).mpr
    rwa [mul_comm]
  change Tendsto (U k) atTop (𝓝 a)
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  by_contra hbad
  have hf : ∃ᶠ j in atTop, δ ≤ dist (U k j) a := by
    push_neg at hbad
    exact frequently_atTop.mpr hbad
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨w,hw,htw⟩ := strictMono_subseq_of_tendsto_atTop ht
  obtain ⟨z,_,v,hv,hz⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun j => hU k ((t ∘ w) j))
  have hz' : z = a := hevery ((t ∘ w) ∘ v) z (htw.comp hv) hz
  have hcontr : δ ≤ dist z a :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hz.dist tendsto_const_nhds)
      (Eventually.of_forall fun j => hbad (w (v j)))
  rw [hz',dist_self] at hcontr
  exact hδ.not_ge hcontr

/-- The tested zero-multiplier-free wave identities need only be
proved at cluster points of the actual ordinary root means. One shared
stationary gradient space then determines a single physical scalar for
all nonzero modes, independent of the selected subsequence. -/
theorem physicalCommonRootSymbol_of_clusterTests
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B)
    (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m:ℝ) = (ε m)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (ref : Port (n+3))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (slope flux : H →ₗ[ℝ] PhysicalSlope (n+3)) (hinj : Function.Injective slope)
    (mass : ℝ) (hmass : 0 < mass)
    (hTest : ∀ k ≠ 0, ∀ (s : ℕ → ℕ) (c : ℂ), StrictMono s →
      Tendsto (fun j => physicalRootWaveMean (B := B) (b := b) L M K h p rank ref
        (rate (s j)) (ε (s j)) k) atTop (𝓝 c) →
      ∃ u v : H, slope u = c.re • k ∧ slope v = c.im • k ∧
        (mass : ℂ)*c + ∑ i, (k i : ℂ)*((flux u i : ℂ) + Complex.I*(flux v i : ℂ)) = mass) :
    ∃ (Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3)) (D : ℝ),
      (∀ w, Q (slope w) = flux w) ∧ 0 ≤ D ∧
      (∀ k, physicalFluxSymbol Q k = D * ∑ i, (k i)^2) ∧
      ∀ k ≠ 0, Tendsto (fun j => physicalRootWaveMean (B := B) (b := b) L M K h p rank ref
        (rate j) (ε j) k) atTop (𝓝 ((mass : ℂ)/(mass + D * ∑ i, (k i)^2 : ℝ))) := by
  let U (k : PhysicalSlope (n+3)) j :=
    physicalRootWaveMean (B := B) (b := b) L M K h p rank ref (rate j) (ε j) k
  have hU (k : PhysicalSlope (n+3)) (j : ℕ) : U k j ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    exact norm_physicalRootWaveMean_le (B := B) L M K h p rank ref (rate j) (ε j) k
  have hCluster (k : PhysicalSlope (n+3)) : ∃ (s : ℕ → ℕ) (c : ℂ), StrictMono s ∧ c ∈ Metric.closedBall (0 : ℂ) 1 ∧
      Tendsto (fun j => U k (s j)) atTop (𝓝 c) := by
    obtain ⟨c,hc,s,hs,hl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (hU k)
    exact ⟨s,c,hs,hc,hl⟩
  obtain ⟨Q,hQ,hEq⟩ := commonSlopeFlux_of_testedWaves slope flux hinj mass hmass (by
    intro k hk
    obtain ⟨s,c,hs,_,hc⟩ := hCluster k
    obtain ⟨u,v,hu,hv,he⟩ := hTest k hk s c hs hc
    exact ⟨c,u,v,hu,hv,he⟩)
  have hEq' (k : PhysicalSlope (n+3)) (hk : k ≠ 0) (s : ℕ → ℕ) (c : ℂ)
      (hs : StrictMono s) (hc : Tendsto (fun j => U k (s j)) atTop (𝓝 c)) :
      c ≠ 0 ∧ ((mass + physicalFluxSymbol Q k : ℝ) : ℂ)*c = mass := by
    obtain ⟨u,v,hu,hv,he⟩ := hTest k hk s c hs hc
    obtain ⟨hn,hd,hc'⟩ := hEq k hk c u v hu hv he
    refine ⟨hn,?_⟩
    rw [hc',mul_div_cancel₀ _ (by exact_mod_cast hd)]
  obtain ⟨D,hD,hSymbol,hWave⟩ := physicalCommonRootSymbol_of_clusterEquation hb L K M h p
    hcap hsize hpos rate ε hε hrate hlim rank hrank ref r hr hw Q mass hmass
      (fun k hk s c hs hc => (hEq' k hk s c hs hc).2)
  exact ⟨Q,D,hQ,hD,hSymbol,hWave⟩

end LorentzMirror.Homogenization
