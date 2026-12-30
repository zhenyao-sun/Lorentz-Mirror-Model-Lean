import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoadMoment
import LorentzMirror.Moments.MarkedSampling

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {B b n : ℕ} [NeZero B] [NeZero b]

theorem markedEnvironmentLaw_ae_blank_straight (d : ℕ) (p : ℝ) :
    ∀ᵐ z ∂markedEnvironmentLaw d p, ∀ x,
      (z x).1 = false → (z x).2 = Matching.straight d := by
  apply ae_all_iff.mpr
  intro x
  let sites : Finset (Site d) := {x}
  let a : sites := ⟨x,Finset.mem_singleton_self _⟩
  have hmap : (markedEnvironmentLaw d p).map sites.restrict = markedBoxLaw sites p :=
    markedEnvironmentLaw_map_profile p sites
  have hm : Measurable (sites.restrict : (Site d → Bool × Matching d) → _) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmeas : MeasurableSet {z : sites → Bool × Matching d |
      (z a).1 = false → (z a).2 = Matching.straight d} :=
    by
      have hf : Measurable (fun z : sites → Bool × Matching d => (z a).1) :=
        measurable_fst.comp (measurable_pi_apply a)
      have hg : Measurable (fun z : sites → Bool × Matching d => (z a).2) :=
        measurable_snd.comp (measurable_pi_apply a)
      rw [show {z : sites → Bool × Matching d | (z a).1 = false → (z a).2 = Matching.straight d} =
        ((fun z => (z a).1) ⁻¹' {false})ᶜ ∪ (fun z => (z a).2) ⁻¹' {Matching.straight d} by
          ext z
          simp [imp_iff_not_or]]
      exact (hf (measurableSet_singleton false)).compl.union (hg (measurableSet_singleton _))
  have h := (markedBoxLaw_ae_blank_straight sites p).mono (fun z hz => hz a)
  rw [← hmap] at h
  exact (ae_map_iff hm.aemeasurable hmeas).mp h

/-- Every neighboring link has an actual selected physical route,
simultaneously under the original geometry law. -/
theorem ae_selectOriginalAnchorRoute (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ),
      FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ z ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p),
      ∀ (q : Site (n+3)) (i : Fin (n+3)), ∃ word,
        selectOriginalAnchorRoute (B := B) L M K h z q i = some word := by
  let μ := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by
    unfold markedEnvironmentLaw
    infer_instance
  have hb₁ : 1 < b := by omega
  have hEx : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂μ,
      ∀ x, ∀ᶠ j in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) j :=
    measurePreserving_fst.quasiMeasurePreserving.ae ((digitRootBox_exhausts_ae (B := B) (d := n+3)
      hb₁ (NeZero.pos B)))
  have hSt : ∀ᵐ z : AnchorGeometrySample b (n+3) ∂μ,
      ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight (n+3) :=
    measurePreserving_snd.quasiMeasurePreserving.ae (markedEnvironmentLaw_ae_blank_straight (n+3) p)
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro i
  let bad (j : ℕ) := originalAnchorHeightBad (B := B) (b := b) L M K h q j ∪
    originalAnchorHeightBad (B := B) (b := b) L M K h (q + Port.displacement (i,true)) j
  have hbnd (j : ℕ) : μ (bad j) ≤ 8*r^(2^j : ℕ) := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (originalAnchorHeightBad_le hb₁ L K M h p q j r hr w)
      (originalAnchorHeightBad_le hb₁ L K M h p _ j r hr w)).trans ?_
    rw [← add_mul]
    norm_num
  have hlimit : Tendsto (fun j : ℕ => 8*r^(2^j : ℕ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => 2^j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.lt_two_pow_self.le) tendsto_id
    have hp := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (hr.trans_lt (by norm_num))).comp hpow
    simpa using ENNReal.Tendsto.const_mul hp (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))
  have hzero : μ (⋂ j, bad j) = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlimit fun j =>
      (measure_mono (iInter_subset bad j)).trans (hbnd j)
  have hG : ∀ᵐ z ∂μ, z ∉ ⋂ j, bad j := by
    rw [ae_iff]
    rw [show {z | ¬ z ∉ ⋂ j, bad j} = ⋂ j, bad j by
      ext z
      simp]
    exact hzero
  filter_upwards [hEx,hSt,hG] with z hex hst hz
  obtain ⟨j,hj⟩ := not_forall.mp (fun he => hz (mem_iInter.mpr he))
  exact selectOriginalAnchorRoute_exists_at_height hb L M K h hcap hsize hpos z q i j hex hst hj

/-- The same simultaneous selection holds under the actual
escaping-root geometry marginal. -/
theorem originalRoutePalm_ae_selectOriginalAnchorRoute
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ),
      FullBoxWitnessBound anchor B b top p L K M h r) (root : State (n+3)) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root,
      ∀ (q : Site (n+3)) (i : Fin (n+3)), ∃ word,
        selectOriginalAnchorRoute (B := B) L M K h z q i = some word := by
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (ae_selectOriginalAnchorRoute hb L K M h p hcap hsize hpos r hr w)

end LorentzMirror.Homogenization
