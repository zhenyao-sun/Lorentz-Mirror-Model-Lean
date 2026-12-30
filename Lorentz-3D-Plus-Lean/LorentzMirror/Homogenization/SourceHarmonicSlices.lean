import LorentzMirror.Homogenization.SourceHarmonicFluxSpace
import LorentzMirror.Homogenization.SourceMeasurableGradientPotential

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

/-- Almost every spatial slice of the actual extracted field belongs,
coordinatewise over the reals, to the same stationary harmonic space.
The replacement of the gauge preserves the exact tested anchor slope. -/
theorem ae_sourceHarmonicSlices (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (witness : ∀ (a : Site (n+3)) j, FullBoxWitnessBound a B b j p L K M h ρ)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (τ : Measure (Space (n+3))) [IsFiniteMeasure τ]
    (w : State (n+3) → Lp ℂ 2 (τ.prod (zeroObservedLaw b (n+3) p rank)))
    (F : (Space (n+3) × RootedZeroSignedSample b (n+3)) → Site (n+3) → ℂ)
    (hF : ∀ᵐ v ∂τ.prod (zeroObservedLaw b (n+3) p rank),
      (∀ y : AmbientCell (n+3) B, (∑ q : Port (n+3), w (walkCellState 0 (y,q)) v) = 0) ∧
      (∀ q a, w (shiftState (cellOffset B q) a) v = w a (v.1,shiftZeroObserved (B := B) q v.2)) ∧
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a v.2 → w a v = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t v.2 → w a v = F v t.1-F v a.1))
    (hΔ : ∀ i : Fin (n+3), Integrable (fun v =>
      F v (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit i) v.2) -
      F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2))
      (τ.prod (zeroObservedLaw b (n+3) p rank))) :
    ∀ᵐ x ∂τ, ∀ (c : ℂ →L[ℝ] ℝ),
      ∃ P : sourceHarmonicIncidences (B := B) (b := b) L M K h p rank,
        (∀ z a, P.val.2 z a = c (w a (x,z))) ∧
        ∀ i, sourceHarmonicSlope L M K h p rank P i =
          zeroObservedAnchorSlope (B := B) L M K h p rank (fun z t => c (F (x,z) t)) i := by
  let μ := zeroObservedLaw b (n+3) p rank
  let _ : IsFiniteMeasure (zeroObservedLaw b (n+3) p rank) := by
    unfold zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  have hS (a : State (n+3)) : ∀ᵐ x ∂τ, MemLp (fun z => w a (x,z)) 2 μ := by
    have hI := (memLp_two_iff_integrable_sq_norm (Lp.memLp (w a)).aestronglyMeasurable).mp (Lp.memLp (w a))
    exact hI.prod_right_ae.mono fun x hx =>
      (memLp_two_iff_integrable_sq_norm ((Lp.stronglyMeasurable (w a)).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  have hD : ∀ᵐ x ∂τ, ∀ i : Fin (n+3), Integrable (fun z =>
      F (x,z) (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit i) z) -
      F (x,z) (zeroObservedAnchorSite (B := B) L M K h 0 z)) μ :=
    ae_all_iff.mpr (fun i => (hΔ i).prod_right_ae)
  have hA : ∀ᵐ z ∂μ, ∀ q, zeroObservedAnchorSite (B := B) L M K h q z ∈
      zeroSampleCore (B := B) L M K h z.1 := by
    have hGeom := zeroObservedLaw_geometry_preserves (b := b) p rank hr
    have hEx := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b (n+3))
      (ν := markedEnvironmentLaw (n+3) p)).ae (digitRootBox_exhausts_ae (B := B) (by omega) (NeZero.pos B))
    have ht := ae_all_iff.mpr (fun q => ae_zeroObservedAnchorSite_core (B := B) hb L K M h p
      hsize hpos rank hr q ρ hρ witness)
    filter_upwards [ht,hGeom.quasiMeasurePreserving.ae hEx] with z hz he
    intro q
    rw [zeroSampleCore_eq_of_exhaustion L M K h z.1 he]
    exact hz q
  filter_upwards [Measure.ae_ae_of_ae_prod hF,ae_all_iff.mpr hS,hD] with x hx hx₂ hDx
  intro c
  have hmw (a : State (n+3)) : Measurable (fun z => w a (x,z)) :=
    (Lp.stronglyMeasurable (w a)).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨G,hGm,hGc,hG⟩ := exists_sourceMeasurableGradientPotential (B := B) hb L K M h p
    hcap hsize hpos ρ hρ witness rank hr hmiss (fun z a => w a (x,z)) hmw
    (hx.mono fun _ hz => hz.2.1) (fun z => F (x,z)) (hx.mono fun _ hz => hz.2.2.2)
  let G' z t := c (G z t)
  let w' z a := c (w a (x,z))
  have hGc' q z u v : G' z (cellOffset B q+v)-G' z (cellOffset B q+u) =
      G' (shiftZeroObserved (B := B) q z) v-G' (shiftZeroObserved (B := B) q z) u := by
    simpa only [G',map_sub] using congrArg c (hGc q z u v)
  have hD' (i : Fin (n+3)) : zeroObservedAnchorIncrement (B := B) L M K h G' (anchorCellUnit i) =ᵐ[μ]
      fun z => c (F (x,z) (zeroObservedAnchorSite (B := B) L M K h (anchorCellUnit i) z) -
        F (x,z) (zeroObservedAnchorSite (B := B) L M K h 0 z)) := by
    filter_upwards [hG,hA] with z hz hzA
    simpa only [zeroObservedAnchorIncrement,G',map_sub] using congrArg c (hz _ _ (hzA 0) (hzA _))
  have hGi := zeroObservedAnchorIncrement_integrable_of_units (B := B) L M K h p rank hr G' hGc'
    (fun i => (c.integrable_comp (hDx i)).congr (hD' i).symm)
  have hW : ∀ᵐ z ∂μ,
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z → w' z a = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → w' z a = G' z t.1-G' z a.1) ∧
      ∀ y : AmbientCell (n+3) B, (∑ q : Port (n+3), w' z (walkCellState 0 (y,q))) = 0 := by
    filter_upwards [hx,hG,ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p (by omega : 1 < b)
      hmiss] with z hz hzG hzE
    refine ⟨fun a ha => by simp only [w',hz.2.2.1 a ha,map_zero],?_,?_⟩
    · intro a t ht
      obtain ⟨t',ht',he',_,_⟩ := hzE a ht.1.1
      have he : t' = t := Sum.inl.inj (Option.some.inj (he'.symm.trans ht.2))
      subst t'
      have haCore := (Finset.mem_filter.mp ht.1.1).2.1
      have htCore := (Finset.mem_filter.mp ht').2.1
      simpa only [w',G',map_sub] using congrArg c ((hz.2.2.2 _ _ ht).trans (hzG _ _ haCore htCore).symm)
    · intro y
      simpa only [w',map_sum,map_zero] using congrArg c (hz.1 y)
  let P : sourceHarmonicIncidences (B := B) (b := b) L M K h p rank :=
    ⟨(G',w'),fun a => c.continuous.measurable.comp (hGm a),hGc',hGi,
      fun a => c.continuous.measurable.comp (hmw a),fun a => c.comp_memLp' (hx₂ a),
      hx.mono (fun z hz q a => congrArg c (hz.2.1 q a)),hW⟩
  refine ⟨P,fun _ _ => rfl,?_⟩
  intro i
  unfold sourceHarmonicSlope zeroObservedAnchorSlope
  change (∫ z, zeroObservedAnchorIncrement (B := B) L M K h G' (anchorCellUnit i) z ∂μ) / B = _
  rw [integral_congr_ae (hD' i)]
  simp only [zeroObservedAnchorIncrement,map_sub]
  rfl

end LorentzMirror.Homogenization
