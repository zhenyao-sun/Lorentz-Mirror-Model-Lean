import LorentzMirror.Homogenization.SpatialDepartureWeakCovariance
import LorentzMirror.Homogenization.SpatialWeakDepartureFactor
import LorentzMirror.Homogenization.SpatialShiftPiSystem

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 900000 in
/-- The translated tested identities determine the actual common
field almost surely. Factoring through the departure readout removes
hidden sign bits before using the generating rectangle tests. -/
theorem commonDeparture_ae_covariance
    (L M K h : ℝ) (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
    (D : ∀ j, DeparturePartition b d (S j) (Fin j → Bool))
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l = decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (T : Set (Set (RootedZeroSignedSample b d))) (hT : T ⊆ Set.range E)
    (hTgen : MeasurableSpace.generateFrom T = (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)))
    (hTpi : IsPiSystem T) (hTuniv : univ ∈ T)
    (hTshift : ∀ q C, C ∈ T → shiftZeroObserved (B := B) q ⁻¹' C ∈ T)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n))) atTop (𝓝 0))
    (V : Set (Space d)) (hV : MeasurableSet V) (hfin : volume V ≠ ⊤)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let τ := (volume : Measure (Space d)).restrict V
    let μ₀ := zeroObservedLaw b d p rank
    let μ := τ.prod μ₀
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ w : PhysicalDart d → Lp ℂ 2 μ,
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂μ)
        atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ᵐ v ∂μ, ∀ (q : Site d) (a : PhysicalDart d),
        w (shiftDart (cellOffset B q) a) v =
          w a (v.1,shiftZeroObserved (B := B) q v.2) := by
  intro τ μ₀ μ W w hw
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hfin
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  let Ω := Space d × RootedZeroSignedSample b d
  let view := zeroDepartureView (B := B) (b := b) (d := d) L M K h
  let Q (v : Ω) : Ω := (v.1,view v.2)
  let ν := τ.prod (zeroDepartureViewLaw (B := B) (b := b) L M K h p rank)
  have hQ : MeasurePreserving Q μ ν :=
    (MeasurePreserving.id τ).prod (zeroDepartureView_preserves (B := B) L M K h p rank)
  let _ : IsFiniteMeasure ν := by rw [← hQ.map_eq]; infer_instance
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro a
  let s := shiftDart (cellOffset B q) a
  let R (v : Ω) : Ω := (v.1,shiftZeroObserved (B := B) q v.2)
  let R' (v : Ω) : Ω := (v.1,shiftZeroObserved (B := B) q v.2)
  have hR : MeasurePreserving R μ μ :=
    (MeasurePreserving.id τ).prod (shiftZeroObserved_preserves (B := B) p q rank hr)
  have hQR : ∀ᵐ v ∂μ, Q (R v) = R' (Q v) := by
    have ht : QuasiMeasurePreserving (Prod.snd : Ω → RootedZeroSignedSample b d) μ μ₀ :=
      Measure.quasiMeasurePreserving_snd
    filter_upwards [ht.ae (ae_zeroDepartureView_shift (B := B) L M K h p rank hr hb)] with v hv
    exact Prod.ext rfl (hv q)
  have hR' : MeasurePreserving R' ν ν := by
    refine ⟨hR.measurable,?_⟩
    calc
      _ = Measure.map (R' ∘ Q) μ := by rw [← hQ.map_eq,Measure.map_map hR.measurable hQ.measurable]
      _ = Measure.map (Q ∘ R) μ := Measure.map_congr (EventuallyEq.symm hQR)
      _ = ν := (hQ.comp hR).map_eq
  obtain ⟨u,hu⟩ := commonDepartureField_factors (B := B) D L M K h p rank hr hb rates ε hε hrate r m τ k a
    Z hZ hZb (w a) (hw a)
  obtain ⟨u',hu'⟩ := commonDepartureField_factors (B := B) D L M K h p rank hr hb rates ε hε hrate r m τ k s
    Z hZ hZb (w s) (hw s)
  have hrect (X : Set (Space d)) (C : Set (RootedZeroSignedSample b d))
      (hX : MeasurableSet X) (hC : C ∈ T) :
      (∫ v in X ×ˢ C, star (u' v) ∂ν) = ∫ v in X ×ˢ C, star (u (R' v)) ∂ν := by
    have hCm : MeasurableSet C := Eq.mp
      (congrArg (fun m => @MeasurableSet (RootedZeroSignedSample b d) m C) hTgen)
      (MeasurableSpace.measurableSet_generateFrom hC)
    let E₀ := shiftZeroObserved (B := B) (-q) ⁻¹' C
    have hEn : shiftZeroObserved (B := B) q ⁻¹' E₀ = C := by
      ext v
      change shiftZeroObserved (B := B) (-q) (shiftZeroObserved (B := B) q v) ∈ C ↔ _
      simp [shiftZeroObserved_add]
    obtain ⟨l,hl⟩ := hT (hTshift (-q) C hC)
    obtain ⟨l',hl'⟩ := hT hC
    let j := max l l' + 1
    let j₁ : Fin j := ⟨l,Nat.lt_succ_of_le (le_max_left _ _)⟩
    let j₂ : Fin j := ⟨l',Nat.lt_succ_of_le (le_max_right _ _)⟩
    let c (u : Fin j → Bool) : ℂ := if u j₁ then 1 else 0
    let c' (u : Fin j → Bool) : ℂ := if u j₂ then 1 else 0
    let ψ : Space d → ℂ := (X ∩ V).indicator (fun _ => 1)
    have hψ : Measurable ψ := measurable_const.indicator (hX.inter hV)
    have hψb (x : Space d) : ‖ψ x‖ ≤ 1 := by by_cases hx : x ∈ X ∩ V <;> simp [ψ,hx]
    have hψ0 (x : Space d) (hx : x ∉ V) : ψ x = 0 :=
      indicator_of_notMem (fun h => hx h.2) _
    let forget (l : ℕ) (hl : j ≤ l) (u : Fin l → Bool) : Fin j → Bool := fun k => u (Fin.castLE hl k)
    have hp (l : ℕ) (hl : j ≤ l) z : forget l hl ((D l).positive (B := B) L M K h z) =
        (D j).positive (B := B) L M K h z := by funext u; simp [forget,hplus]
    have hz (l : ℕ) (hl : j ≤ l) z : forget l hl ((D l).zero (B := B) L M K h z) =
        (D j).zero (B := B) L M K h z := by funext u; simp [forget,hzero]
    have hc (z : RootedSignedSample b d) : c ((D j).positive (B := B) L M K h z) =
        if (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E₀ then 1 else 0 := by
      change (if (D j).positive (B := B) L M K h z j₁ then 1 else 0) = _
      rw [hplus,show E j₁ = E₀ from hl]
      simp
    have hc' (z : RootedSignedSample b d) : c' ((D j).positive (B := B) L M K h z) =
        if shiftZeroObserved (B := B) q
          (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E₀ then 1 else 0 := by
      change (if (D j).positive (B := B) L M K h z j₂ then 1 else 0) = _
      rw [hplus,show E j₂ = C from hl']
      simp [← Set.mem_preimage, hEn]
    have htest := spatialDepartureWeakCovariance_tested (B := B) D j forget L M K h hp hz rank hr hb p
      rates ε hε hrate hlim r m hr' hm hnull V hV hfin k a q Z hZ hZb E₀ c c' 1 zero_le_one
      (fun u => by unfold c; split <;> simp) (fun u => by unfold c'; split <;> simp) hc hc'
      ψ hψ 1 hψb hψ0 w hw
    let A₀ (v : Ω) := star (w a v) * (ψ v.1 * star (c ((D j).zero (B := B) L M K h v.2)))
    let A₁ (v : Ω) := star (w s v) * (ψ v.1 * star (c' ((D j).zero (B := B) L M K h v.2)))
    have hA₀ : AEStronglyMeasurable A₀ μ :=
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
        (((hψ.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp
          ((measurable_of_finite c).comp (((D j).measurable_zero (B := B) L M K h).comp measurable_snd)))).aestronglyMeasurable)
    have htrans : (∫ v, A₁ v ∂μ) = ∫ v, A₀ (R v) ∂μ := by
      change (∫ v, A₀ v ∂μ) = ∫ v, A₁ v ∂μ at htest
      rw [← htest,← integral_map hR.measurable.aemeasurable (hR.map_eq.symm ▸ hA₀),hR.map_eq]
    have hVae : ∀ᵐ v ∂ν, v.1 ∈ V :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hV)
    let H (v : Ω) := (X ×ˢ C).indicator (fun v => star (u (R' v))) v
    let H' (v : Ω) := (X ×ˢ C).indicator (fun v => star (u' v)) v
    have hH : AEStronglyMeasurable H ν :=
      ((continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).comp_quasiMeasurePreserving
        hR'.quasiMeasurePreserving).indicator (hX.prod hCm)
    have hH' : AEStronglyMeasurable H' ν :=
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).indicator (hX.prod hCm)
    have h₀ : (∫ v, H v ∂ν) = ∫ v, A₀ (R v) ∂μ := by
      rw [← hQ.map_eq,integral_map hQ.measurable.aemeasurable (hQ.map_eq.symm ▸ hH)]
      apply integral_congr_ae
      filter_upwards [hR.quasiMeasurePreserving.ae hu,hQR,hQ.quasiMeasurePreserving.ae hVae] with v hU hQR hv
      change w a (R v) = u (Q (R v)) at hU
      change v.1 ∈ V at hv
      have hmem : view (R v).2 ∈ E₀ ↔ view v.2 ∈ C := by
        have hp := congrArg Prod.snd hQR
        change view (R v).2 = shiftZeroObserved (B := B) q (view v.2) at hp
        rw [hp,← Set.mem_preimage,hEn]
      have hψv : ψ (R v).1 = if v.1 ∈ X then 1 else 0 := by
        change ψ v.1 = _
        simp [ψ,Set.indicator,hv]
      unfold H A₀
      rw [hU,hQR,hψv]
      change _ = star (u (R' (Q v))) * ((if v.1 ∈ X then 1 else 0) *
        star (if (D j).zero (B := B) L M K h (R v).2 j₁ then 1 else 0))
      rw [hzero,show E j₁ = E₀ from hl]
      simp only [view] at hmem
      by_cases hx : v.1 ∈ X <;> by_cases hc : zeroDepartureView (B := B) L M K h v.2 ∈ C <;>
        simp [Q,Set.indicator,Set.mem_prod,hx,hc,hmem,view]
    have h₁ : (∫ v, H' v ∂ν) = ∫ v, A₁ v ∂μ := by
      rw [← hQ.map_eq,integral_map hQ.measurable.aemeasurable (hQ.map_eq.symm ▸ hH')]
      apply integral_congr_ae
      filter_upwards [hu',hQ.quasiMeasurePreserving.ae hVae] with v hU hv
      change w s v = u' (Q v) at hU
      change v.1 ∈ V at hv
      unfold H' A₁
      rw [hU]
      change _ = star (u' (Q v)) * (ψ v.1 * star (if (D j).zero (B := B) L M K h v.2 j₂ then 1 else 0))
      rw [hzero,show E j₂ = C from hl']
      by_cases hx : v.1 ∈ X <;> by_cases hc : zeroDepartureView (B := B) L M K h v.2 ∈ C <;>
        simp [Q,ψ,Set.indicator,Set.mem_prod,hx,hc,hv,view]
    rw [← integral_indicator (hX.prod hCm),← integral_indicator (hX.prod hCm)]
    exact h₁.trans (htrans.trans h₀.symm)
  have huI : Integrable (fun v => star (u' v)) ν :=
    ⟨continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _),by
      simpa only [hasFiniteIntegral_iff_norm,norm_star] using
        ((Lp.memLp u').integrable (by norm_num)).hasFiniteIntegral⟩
  have hui : Integrable (fun v => star (u (R' v))) ν := by
    have hi : Integrable (fun v => star (u v)) ν :=
      ⟨continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _),by
        simpa only [hasFiniteIntegral_iff_norm,norm_star] using
          ((Lp.memLp u).integrable (by norm_num)).hasFiniteIntegral⟩
    exact hR'.integrable_comp_of_integrable hi
  have hEq := MeasureTheory.Integrable.ae_eq_of_rectangle_tests ν T hTgen hTpi hTuniv _ _ huI hui hrect
  filter_upwards [hu',hR.quasiMeasurePreserving.ae hu,hQR,hQ.quasiMeasurePreserving.ae hEq] with v hv hu hqr hEq
  change w s v = u' (Q v) at hv
  change w a (R v) = u (Q (R v)) at hu
  change w s v = w a (R v)
  rw [hv,hu,hqr]
  exact star_injective hEq

/-- The base-cell harmonic identity transports to every actual
vertex of the common covariant field on the same signed law. -/
theorem commonDeparture_ae_allCellStars (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (τ : Measure (Space d)) [IsFiniteMeasure τ] :
    let μ₀ := zeroObservedLaw b d p rank
    let μ := τ.prod μ₀
    ∀ w : PhysicalDart d → Lp ℂ 2 μ,
      (∀ᵐ v ∂μ, ∀ y : AmbientCell d B, (∑ a : Port d, w (.inl (walkCellState 0 (y,a))) v) = 0) →
      (∀ᵐ v ∂μ, ∀ (q : Site d) (a : PhysicalDart d),
        w (shiftDart (cellOffset B q) a) v = w a (v.1,shiftZeroObserved (B := B) q v.2)) →
      ∀ᵐ v ∂μ, ∀ (q : Site d) (y : AmbientCell d B), (∑ a : Port d, w (.inl (walkCellState q (y,a))) v) = 0 := by
  intro μ₀ μ w hs hc
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  apply ae_all_iff.mpr
  intro q
  have hp := (MeasurePreserving.id τ).prod
    (shiftZeroObserved_preserves (B := B) (b := b) p q rank hr)
  filter_upwards [hp.quasiMeasurePreserving.ae hs,hc] with v hv hc
  intro y
  calc
    _ = ∑ a : Port d, w (.inl (walkCellState 0 (y,a))) (v.1,shiftZeroObserved (B := B) q v.2) := by
      apply Finset.sum_congr rfl
      intro a _
      have hh := hc q (.inl (walkCellState 0 (y,a)))
      change w (.inl (shiftState (cellOffset B q) (walkCellState 0 (y,a)))) v = _ at hh
      rwa [walkCellState_shift,add_zero] at hh
    _ = 0 := hv y

end LorentzMirror.Homogenization
