import LorentzMirror.Homogenization.RareRoot.RootedProjection

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b : ℕ} [NeZero b]

/-- Under the original signed law, forcing the two outward signs
multiplies every escaping marked-geometry observation by one quarter.
The observation can depend on the entire marked hierarchy. -/
theorem rootedEscapingDoubleSource_marked_mass (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (F : Set (RootedGridSample b d)) (hF : MeasurableSet F) :
    rootedSignedLaw b d p rate
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank ∩ Prod.fst ⁻¹' F) =
    ((2 : ℝ≥0∞)⁻¹)^2 *
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
        ({z | Nonreturning (sampleMatching z) a ∧ sampleCut z (physicalBond a) = true} ∩ F) := by
  let μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  let ν := commonSignLaw d
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let π (z : RootedGridSample b d) : CutSampleSpace d := (sampleMatching z,sampleCut z)
  let D : Set (RootedSignedSample b d) :=
    rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank ∩ Prod.fst ⁻¹' F
  let S := π ⁻¹' escapingCutRoot a ∩ F
  let q := ((2:ℝ≥0∞)⁻¹)^2
  have hp : MeasurePreserving π μ (cutSampleLaw d p rate) := by
    have h := rootedDoubleSourceProjection_preserves (d := d) (b := b) p rate
    have hf : Measurable π := measurable_sampleMatching.prodMk measurable_sampleCut
    refine ⟨hf,?_⟩
    have hL : MeasurePreserving (fun z : RootedSignedSample b d => π z.1)
        (rootedSignedLaw b d p rate) (cutSampleLaw d p rate) :=
      measurePreserving_fst.comp h
    have he := hL.map_eq
    change Measure.map (π ∘ Prod.fst) (μ.prod ν) = cutSampleLaw d p rate at he
    rw [← Measure.map_map hf measurable_fst,measurePreserving_fst.map_eq] at he
    exact he
  have hD : MeasurableSet D :=
    ((rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
      (measurableSet_escapingDoubleSource a rank)).inter (measurable_fst hF)
  have hS : MeasurableSet S := (hp.measurable (measurableSet_escapingCutRoot a)).inter hF
  have hsec : (fun z : CutSampleSpace d =>
      ν (Prod.mk z ⁻¹' escapingDoubleSource a rank)) =ᵐ[cutSampleLaw d p rate]
        (escapingCutRoot a).indicator (fun _ => q) := by
    have hme : MeasurableSet {z : CutSampleSpace d |
        ν (Prod.mk z ⁻¹' escapingDoubleSource a rank) =
          (escapingCutRoot a).indicator (fun _ => q) z} :=
      measurableSet_eq_fun (measurable_measure_prodMk_left (measurableSet_escapingDoubleSource a rank))
        (measurable_const.indicator (measurableSet_escapingCutRoot a))
    change ∀ᵐ z ∂(environmentLaw d p).prod (latticeCutLaw d rate),
        ν (Prod.mk z ⁻¹' escapingDoubleSource a rank) =
          (escapingCutRoot a).indicator (fun _ => q) z
    refine (Measure.ae_prod_iff_ae_ae hme).mpr (ae_of_all _ fun ω => ?_)
    filter_upwards [separatedRoot_twoOutgoing_signLaw_ae ω a rate hr rank] with cut hc
    let z : CutSampleSpace d := (ω,cut)
    change ν (Prod.mk z ⁻¹' escapingDoubleSource a rank) =
      (escapingCutRoot a).indicator (fun _ => q) z
    by_cases hz : z ∈ escapingCutRoot a
    · have hsep := hz
      rw [← escaping_separatedRoot_eq] at hsep
      obtain ⟨n,m,c,e,hc₁,hc₂,hquarter⟩ := hc hsep.1
      have he : Prod.mk z ⁻¹' escapingDoubleSource a rank =
          {bits | sharedPathForward rank bits (reverseState a) c = true ∧
            sharedPathForward rank bits a e = true} := by
        ext bits
        change ((cut ∈ separatedCutRoot ω a ∧ ∃ n' m' c' e',
          terminalReadout ω (infiniteKept cut) a = some (n',c') ∧
          terminalReadout ω (infiniteKept cut) (reverseState a) = some (m',e') ∧
          sharedPathForward rank bits (reverseState a) c' = true ∧
          sharedPathForward rank bits a e' = true) ∧ Nonreturning ω a) ↔ _
        constructor
        · rintro ⟨⟨_,n',m',c',e',h₁,h₂,hl,hr⟩,_⟩
          have hl' : c' = c := congrArg Prod.snd (Option.some.inj (h₁.symm.trans hc₁))
          have hr' : e' = e := congrArg Prod.snd (Option.some.inj (h₂.symm.trans hc₂))
          exact ⟨hl' ▸ hl,hr' ▸ hr⟩
        · rintro ⟨hl,hr⟩
          exact ⟨⟨hsep.1,n,m,c,e,hc₁,hc₂,hl,hr⟩,hz.1⟩
      rw [he,indicator_of_mem hz]
      exact hquarter
    · have he : Prod.mk z ⁻¹' escapingDoubleSource a rank = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro bits hb
        have hh : (z, bits) ∈ escapingDoubleSource a rank := hb
        exact hz ⟨hh.2,hh.1.1.1⟩
      rw [he,measure_empty,indicator_of_notMem hz]
  have he : (fun z => ν (Prod.mk z ⁻¹' D)) =ᵐ[μ] S.indicator (fun _ => q) := by
    filter_upwards [hp.quasiMeasurePreserving.ae hsec] with z hz
    by_cases hzf : z ∈ F
    · have he : Prod.mk z ⁻¹' D = Prod.mk (π z) ⁻¹' escapingDoubleSource a rank := by
        ext bits
        change (((π z,bits) ∈ escapingDoubleSource a rank) ∧ z ∈ F) ↔ _
        simp [hzf]
      rw [he,hz]
      by_cases h : π z ∈ escapingCutRoot a
      · rw [indicator_of_mem h,indicator_of_mem (show z ∈ S from ⟨h,hzf⟩)]
      · rw [indicator_of_notMem h,indicator_of_notMem (fun hz : z ∈ S => h hz.1)]
    · have he : Prod.mk z ⁻¹' D = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hzf h.2
      rw [he,measure_empty,indicator_of_notMem (fun hz : z ∈ S => hzf hz.2)]
  change (μ.prod ν) D = q * μ S
  rw [Measure.prod_apply hD,lintegral_congr_ae he,lintegral_indicator hS,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- Exact conditional law of the digits and marked environment after
the planted cut and the two forced source signs. The only bias on
this field is conditioning the actual frozen matching on escape. -/
theorem rootedEscapingDoubleSource_marked_cond (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (F : Set ((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d))) (hF : MeasurableSet F) :
    cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank)
      {s | (s.1.1,s.1.2.1) ∈ F} =
      cond ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        {z | Nonreturning (fun y => (z.2 y).2) a} F := by
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let L := latticeCutLaw d rate
  let μ := γ.prod ν
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let P : RootedGridSample b d → _ := fun z => (z.1,z.2.1)
  let A : Set ((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) :=
    {z | Nonreturning (fun y => (z.2 y).2) a}
  let T : Set (PhysicalBond d → Bool) := {cut | cut (physicalBond a) = true}
  let D := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource a rank
  let q := ((2:ℝ≥0∞)⁻¹)^2
  have hA : MeasurableSet A :=
    ((measurable_pi_iff.mpr fun y => measurable_snd.comp
      ((measurable_pi_apply y).comp measurable_snd)) :
      Measurable fun z : (Fin d × ℕ → Fin b) × (Site d → Bool × Matching d) => fun y => (z.2 y).2)
      (measurableSet_nonreturning a)
  have hP : Measurable P := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hD : MeasurableSet D :=
    (rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
      (measurableSet_escapingDoubleSource a rank)
  have hgeom (Q : Set ((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)))
      (hQ : MeasurableSet Q) :
      (γ.prod (markedCutSampleLaw d p rate))
        ({z : RootedGridSample b d | Nonreturning (sampleMatching z) a ∧
          sampleCut z (physicalBond a) = true} ∩ P ⁻¹' Q) =
      μ (A ∩ Q) * L T := by
    let f := (MeasurableEquiv.prodAssoc :
      ((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) × (PhysicalBond d → Bool) ≃ᵐ
        RootedGridSample b d)
    have hf : MeasurePreserving f (μ.prod L) (γ.prod (markedCutSampleLaw d p rate)) :=
      measurePreserving_prodAssoc γ ν L
    have hE :
        MeasurableSet ({z : RootedGridSample b d |
          Nonreturning (sampleMatching z) a ∧ sampleCut z (physicalBond a) = true} ∩ P ⁻¹' Q) :=
      ((measurable_sampleMatching (measurableSet_nonreturning a)).inter
        (((measurable_pi_apply (physicalBond a)).comp measurable_sampleCut)
          (measurableSet_singleton true))).inter (hP hQ)
    rw [← hf.measure_preimage hE.nullMeasurableSet]
    have he : f ⁻¹' ({z : RootedGridSample b d |
        Nonreturning (sampleMatching z) a ∧ sampleCut z (physicalBond a) = true} ∩ P ⁻¹' Q) =
        (A ∩ Q) ×ˢ T := by
      ext z
      change ((z.1 ∈ A ∧ z.2 ∈ T) ∧ z.1 ∈ Q) ↔ (z.1 ∈ A ∧ z.1 ∈ Q) ∧ z.2 ∈ T
      tauto
    rw [he,Measure.prod_prod]
  have hnormal : rootedSignedLaw b d p rate D = q * (μ A * L T) := by
    have he := rootedEscapingDoubleSource_marked_mass (b := b) p rate hr a rank
      (P ⁻¹' univ) (hP MeasurableSet.univ)
    rw [hgeom univ MeasurableSet.univ,inter_univ] at he
    simpa [D,q] using he
  have hθ : μ A = environmentLaw d p {ω | Nonreturning ω a} := by
    have hproj : MeasurePreserving (fun η : Site d → Bool × Matching d => fun y => (η y).2)
        ν (environmentLaw d p) :=
      ⟨measurable_pi_iff.mpr fun y => measurable_snd.comp (measurable_pi_apply y),
        markedEnvironmentLaw_map_matching d p⟩
    exact (hproj.comp (measurePreserving_snd (μ := γ))).measure_preimage
      (measurableSet_nonreturning a).nullMeasurableSet
  have hL : L T ≠ 0 := by
    rw [show L T = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  have hq : q ≠ 0 := by norm_num [q]
  change (rootedSignedLaw b d p rate)[Prod.fst ⁻¹' (P ⁻¹' F) | D] = μ[F | A]
  rw [cond_apply hD,hnormal,rootedEscapingDoubleSource_marked_mass p rate hr a rank _ (hP hF),
    hgeom F hF,cond_apply hA]
  change (q * (μ A * L T))⁻¹ * (q * (μ (A ∩ F) * L T)) = _
  rw [ENNReal.mul_inv (Or.inr (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))
    (Or.inr (mul_ne_zero (by rwa [hθ]) hL)),
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hL)]
  calc
    _ = (q⁻¹*q) * ((L T)⁻¹ * L T) * ((μ A)⁻¹ * μ (A ∩ F)) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hq (by simp [q]),
        ENNReal.inv_mul_cancel hL (measure_ne_top _ _),one_mul,one_mul]

/-- Uniform physical bias bound for any marked comparison-route
observation, including events of the actual digit hierarchy. -/
theorem rootedEscapingDoubleSource_marked_le (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (F : Set ((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d))) (hF : MeasurableSet F) :
    cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank)
      {s | (s.1.1,s.1.2.1) ∈ F} ≤
      (environmentLaw d p {ω | Nonreturning ω a})⁻¹ *
        ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) F := by
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let project (z : (Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) : Environment d :=
    fun y => (z.2 y).2
  let A : Set (Environment d) := {ω | Nonreturning ω a}
  have hproj : MeasurePreserving project (γ.prod ν) (environmentLaw d p) := by
    have hm : MeasurePreserving (fun η : Site d → Bool × Matching d => fun y => (η y).2)
        ν (environmentLaw d p) :=
      ⟨measurable_pi_iff.mpr fun y => measurable_snd.comp (measurable_pi_apply y),
        markedEnvironmentLaw_map_matching d p⟩
    exact hm.comp measurePreserving_snd
  have hA := measurableSet_nonreturning a
  rw [rootedEscapingDoubleSource_marked_cond p rate hr a rank hp F hF]
  change (γ.prod ν)[F | project ⁻¹' A] ≤ (environmentLaw d p A)⁻¹ * (γ.prod ν) F
  rw [cond_apply (hproj.measurable hA),hproj.measure_preimage hA.nullMeasurableSet]
  exact mul_le_mul' le_rfl (measure_mono inter_subset_right)

end LorentzMirror.Homogenization
