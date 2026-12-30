import LorentzMirror.Homogenization.SeparatedRootSigns
import LorentzMirror.Homogenization.RootContamination

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

abbrev DoubleSourceSample (d : ℕ) := CutSampleSpace d × (State d → Bool)

noncomputable def doubleSourceSampleLaw (d : ℕ) (p : ℝ) (rate : I) :
    Measure (DoubleSourceSample d) :=
  (cutSampleLaw d p rate).prod (commonSignLaw d)

/-- The two distinct pieces at the forced cut are both oriented away
from their root terminals, using the actual shared signs. -/
def doubleSourceEvent (a : State d) (rank : State d → ℕ) : Set (DoubleSourceSample d) :=
  {z | (z.1.2,z.2) ∈ separatedRootTwoOutgoing z.1.1 a rank}

theorem measurableSet_doubleSourceEvent (a : State d) (rank : State d → ℕ) :
    MeasurableSet (doubleSourceEvent a rank) := by
  letI : MeasurableSpace (Option (ℕ × State d)) := ⊤
  letI : DiscreteMeasurableSpace (Option (ℕ × State d)) := ⟨fun _ => trivial⟩
  have hs (x y : State d) : Measurable (fun z : DoubleSourceSample d =>
      sharedPathForward rank z.2 x y) := by
    by_cases h : rank x < rank y
    · simp only [sharedPathForward,if_pos h]
      exact (measurable_pi_apply x).comp measurable_snd
    · simp only [sharedPathForward,if_neg h]
      exact (measurable_of_countable Bool.not).comp ((measurable_pi_apply y).comp measurable_snd)
  have he : doubleSourceEvent a rank =
      Prod.fst ⁻¹' separatedRootEvent a ∩
        ⋃ n : ℕ, ⋃ m : ℕ, ⋃ b : State d, ⋃ c : State d,
          Prod.fst ⁻¹' {z | terminalReadout z.1 (infiniteKept z.2) a = some (n,b)} ∩
          Prod.fst ⁻¹' {z | terminalReadout z.1 (infiniteKept z.2) (reverseState a) = some (m,c)} ∩
          {z | sharedPathForward rank z.2 (reverseState a) b = true} ∩
          {z | sharedPathForward rank z.2 a c = true} := by
    ext z
    simp only [doubleSourceEvent,separatedRootTwoOutgoing,separatedRootEvent,mem_ofPred_eq,
      mem_preimage,mem_inter_iff,mem_iUnion]
    tauto
  rw [he]
  exact (measurable_fst (measurableSet_separatedRootEvent a)).inter
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun b =>
      MeasurableSet.iUnion fun c =>
        (((measurable_fst ((measurable_infiniteTerminalReadout a) (measurableSet_singleton _))).inter
          (measurable_fst ((measurable_infiniteTerminalReadout (reverseState a))
            (measurableSet_singleton _)))).inter
          (hs (reverseState a) b (measurableSet_singleton true))).inter
          (hs a c (measurableSet_singleton true)))

/-- Integrating the two forced signs gives a factor of one quarter
for every measurable observation of the original matching and cuts. -/
theorem doubleSourceEvent_geometry_mass (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ) (E : Set (CutSampleSpace d)) (hE : MeasurableSet E) :
    doubleSourceSampleLaw d p rate (doubleSourceEvent a rank ∩ Prod.fst ⁻¹' E) =
      ((2:ℝ≥0∞)⁻¹)^2 * cutSampleLaw d p rate (separatedRootEvent a ∩ E) := by
  let μ := cutSampleLaw d p rate
  let ν := commonSignLaw d
  letI : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let S := separatedRootEvent a ∩ E
  let D := doubleSourceEvent a rank ∩ Prod.fst ⁻¹' E
  let q := ((2:ℝ≥0∞)⁻¹)^2
  have hS : MeasurableSet S := (measurableSet_separatedRootEvent a).inter hE
  have hD : MeasurableSet D := (measurableSet_doubleSourceEvent a rank).inter (measurable_fst hE)
  have he : (fun z => ν (Prod.mk z ⁻¹' D)) =ᵐ[μ] S.indicator (fun _ => q) := by
    have hme : MeasurableSet {z | ν (Prod.mk z ⁻¹' D) = S.indicator (fun _ => q) z} :=
      measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hD) (measurable_const.indicator hS)
    change ∀ᵐ z ∂(environmentLaw d p).prod (latticeCutLaw d rate),
      ν (Prod.mk z ⁻¹' D) = S.indicator (fun _ => q) z
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply ae_of_all
    intro ω
    filter_upwards [separatedRoot_twoOutgoing_signLaw_ae ω a rate hpos rank] with cut hcut
    let z : CutSampleSpace d := (ω,cut)
    change ν (Prod.mk z ⁻¹' D) = S.indicator (fun _ => q) z
    by_cases hs : z ∈ S
    · obtain ⟨n,m,b,c,hb,hc,hm⟩ := hcut hs.1
      have hsection : Prod.mk z ⁻¹' D =
          {bits | sharedPathForward rank bits (reverseState a) b = true ∧
            sharedPathForward rank bits a c = true} := by
        ext bits
        change ((cut ∈ separatedCutRoot ω a ∧ ∃ n' m' b' c',
          terminalReadout ω (infiniteKept cut) a = some (n',b') ∧
          terminalReadout ω (infiniteKept cut) (reverseState a) = some (m',c') ∧
          sharedPathForward rank bits (reverseState a) b' = true ∧
          sharedPathForward rank bits a c' = true) ∧ z ∈ E) ↔ _
        constructor
        · rintro ⟨⟨_,n',m',b',c',hb',hc',hbSign,hcSign⟩,_⟩
          have hbb : b' = b := congrArg Prod.snd (Option.some.inj (hb'.symm.trans hb))
          have hcc : c' = c := congrArg Prod.snd (Option.some.inj (hc'.symm.trans hc))
          exact ⟨hbb ▸ hbSign,hcc ▸ hcSign⟩
        · rintro ⟨hbSign,hcSign⟩
          exact ⟨⟨hs.1,n,m,b,c,hb,hc,hbSign,hcSign⟩,hs.2⟩
      rw [hsection,indicator_of_mem hs]
      exact hm
    · have hsection : Prod.mk z ⁻¹' D = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨h.1.1,h.2⟩
      rw [hsection,measure_empty,indicator_of_notMem hs]
  change (μ.prod ν) D = q * μ S
  rw [Measure.prod_apply hD,lintegral_congr_ae he,lintegral_indicator hS,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem doubleSourceEvent_mass_real (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ) :
    (doubleSourceSampleLaw d p rate).real (doubleSourceEvent a rank) =
      (rate : ℝ) / 4 * ((environmentLaw d p).real {ω | Nonreturning ω a} +
        ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) := by
  have h := doubleSourceEvent_geometry_mass p rate hpos a rank univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at h
  rw [Measure.real,h,ENNReal.toReal_mul]
  change ((((2:ℝ≥0∞)⁻¹)^2).toReal) * (cutSampleLaw d p rate).real (separatedRootEvent a) = _
  rw [separatedRoot_real]
  norm_num [ENNReal.toReal_pow,ENNReal.toReal_inv]
  ring

/-- The annealed returning-circuit fraction is unchanged by the
two forced orientations. This is the actual error term in (23). -/
theorem doubleSourceEvent_cond_returning (p : ℝ) (a : State d) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a}) :
    ((doubleSourceSampleLaw d p rate)[{z | ¬ Nonreturning z.1.1 a} |
      doubleSourceEvent a rank]).toReal =
      let rho := ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
      rho / ((environmentLaw d p).real {ω | Nonreturning ω a} + rho) := by
  let A : Set (CutSampleSpace d) := {z | ¬ Nonreturning z.1 a}
  let q := ((2:ℝ≥0∞)⁻¹)^2
  have hA : MeasurableSet A := measurable_fst (measurableSet_nonreturning a).compl
  have hm := doubleSourceEvent_geometry_mass p rate hpos a rank univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at hm
  have hs : cutSampleLaw d p rate (separatedRootEvent a) ≠ 0 := by
    have hn : cutSampleLaw d p rate (escapingCutRoot a) ≠ 0 := by
      rw [escapingCutRoot_weight]
      exact mul_ne_zero (fun h => by simp [Measure.real,h] at hθ) (ENNReal.ofReal_pos.mpr hpos).ne'
    exact ne_of_gt ((pos_iff_ne_zero.mpr hn).trans_le
      (measure_mono (by rw [← escaping_separatedRoot_eq]; exact inter_subset_left)))
  have hq : q ≠ 0 := by norm_num [q]
  change ((doubleSourceSampleLaw d p rate)[Prod.fst ⁻¹' A |
    doubleSourceEvent a rank]).toReal = _
  rw [← separatedRoot_cond_returning p a rate hpos,cond_apply (measurableSet_doubleSourceEvent a rank),
    cond_apply (measurableSet_separatedRootEvent a),hm,
    doubleSourceEvent_geometry_mass p rate hpos a rank A hA]
  congr 1
  change (q * cutSampleLaw d p rate (separatedRootEvent a))⁻¹ *
    (q * cutSampleLaw d p rate (separatedRootEvent a ∩ A)) = _
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hs)]
  calc
    _ = (q⁻¹*q) * ((cutSampleLaw d p rate (separatedRootEvent a))⁻¹ *
        cutSampleLaw d p rate (separatedRootEvent a ∩ A)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hq (by simp [q]),one_mul]

/-- Under escape and the two outward signs, a cylinder off the
forced bond keeps exactly its original independent cut weight. -/
theorem doubleSourceEvent_escaping_pattern_mass (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (a : State d) (rank : State d → ℕ)
    (F : Set (Environment d)) (hF : MeasurableSet F)
    (U C : Finset (PhysicalBond d)) (hUC : Disjoint U C)
    (hU : physicalBond a ∉ U) (hC : physicalBond a ∉ C) :
    doubleSourceSampleLaw d p rate
        (doubleSourceEvent a rank ∩ Prod.fst ⁻¹'
          ((F ∩ {ω | Nonreturning ω a}) ×ˢ
            {cut | (∀ b ∈ U, cut b = false) ∧ (∀ b ∈ C, cut b = true)})) =
      ((2:ℝ≥0∞)⁻¹)^2 * (environmentLaw d p) (F ∩ {ω | Nonreturning ω a}) *
        ENNReal.ofReal (rate : ℝ) *
        (ENNReal.ofReal (1-(rate : ℝ)))^U.card * (ENNReal.ofReal (rate : ℝ))^C.card := by
  classical
  let A : Set (Environment d) := {ω | Nonreturning ω a}
  let K (T : Finset (PhysicalBond d)) : Set (PhysicalBond d → Bool) :=
    {cut | (∀ b ∈ U, cut b = false) ∧ (∀ b ∈ T, cut b = true)}
  have hA : MeasurableSet A := measurableSet_nonreturning a
  have hK (T : Finset (PhysicalBond d)) : MeasurableSet (K T) := by
    rw [show K T = ((⋂ b ∈ U, {cut : PhysicalBond d → Bool | cut b = false}) ∩
      (⋂ b ∈ T, {cut : PhysicalBond d → Bool | cut b = true})) by ext cut; simp [K]]
    exact (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply b : Measurable fun cut : PhysicalBond d → Bool => cut b)
        (measurableSet_singleton false)).inter
      (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply b : Measurable fun cut : PhysicalBond d → Bool => cut b)
          (measurableSet_singleton true))
  change doubleSourceSampleLaw d p rate (doubleSourceEvent a rank ∩
      Prod.fst ⁻¹' ((F ∩ A) ×ˢ K C)) = _
  rw [doubleSourceEvent_geometry_mass p rate hpos a rank _ ((hF.inter hA).prod (hK C))]
  have he : separatedRootEvent a ∩ ((F ∩ A) ×ˢ K C) =
      (F ∩ A) ×ˢ K (insert (physicalBond a) C) := by
    ext z
    constructor
    · rintro ⟨hz,⟨hfa,hk⟩⟩
      exact ⟨hfa,hk.1,fun b hb => (Finset.mem_insert.mp hb).elim
        (fun h => h.symm ▸ hz.1) (hk.2 b)⟩
    · rintro ⟨hfa,hu,hc⟩
      have hr : z ∈ escapingCutRoot a :=
        ⟨hfa.2,hc _ (Finset.mem_insert_self _ _)⟩
      rw [← escaping_separatedRoot_eq] at hr
      exact ⟨hr.1,hfa,hu,fun b hb => hc b (Finset.mem_insert_of_mem hb)⟩
  have hd : Disjoint U (insert (physicalBond a) C) :=
    Finset.disjoint_insert_right.mpr ⟨hU,hUC⟩
  rw [he,cutSampleLaw,Measure.prod_prod,show latticeCutLaw d rate (K (insert (physicalBond a) C)) =
    _ from cut_pattern_weight rate U _ hd,Finset.card_insert_of_notMem hC,pow_succ (ENNReal.ofReal (rate : ℝ)) C.card]
  ac_rfl

/-- At positive rate both physical half-readouts exist almost surely
at every fixed cut. -/
theorem cutSample_has_readouts_ae (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) :
    ∀ᵐ z ∂cutSampleLaw d p rate, z.2 (physicalBond a) = true →
      ∃ (n m : ℕ) (c e : State d),
        terminalReadout z.1 (infiniteKept z.2) a = some (n,c) ∧
        terminalReadout z.1 (infiniteKept z.2) (reverseState a) = some (m,e) := by
  letI : MeasurableSpace (Option (ℕ × State d)) := ⊤
  letI : DiscreteMeasurableSpace (Option (ℕ × State d)) := ⟨fun _ => trivial⟩
  let E : Set (CutSampleSpace d) := {z | z.2 (physicalBond a) = true →
    ∃ (n m : ℕ) (c e : State d), terminalReadout z.1 (infiniteKept z.2) a = some (n,c) ∧
      terminalReadout z.1 (infiniteKept z.2) (reverseState a) = some (m,e)}
  have hE : MeasurableSet E := by
    rw [show E = {z : CutSampleSpace d | z.2 (physicalBond a) = true}ᶜ ∪
        (⋃ n : ℕ, ⋃ m : ℕ, ⋃ c : State d, ⋃ e : State d,
          {z | terminalReadout z.1 (infiniteKept z.2) a = some (n,c)} ∩
          {z | terminalReadout z.1 (infiniteKept z.2) (reverseState a) = some (m,e)}) by
      ext z
      simp [E,imp_iff_not_or]]
    exact (((measurable_pi_apply (physicalBond a)).comp measurable_snd)
      (measurableSet_singleton true)).compl.union
      (MeasurableSet.iUnion fun (n : ℕ) => MeasurableSet.iUnion fun (m : ℕ) =>
        MeasurableSet.iUnion fun (c : State d) => MeasurableSet.iUnion fun (e : State d) =>
          ((measurable_infiniteTerminalReadout a) (measurableSet_singleton (some (n,c)))).inter
          ((measurable_infiniteTerminalReadout (reverseState a)) (measurableSet_singleton (some (m,e)))))
  have h : ∀ᵐ z ∂cutSampleLaw d p rate, z ∈ E := by
    change ∀ᵐ z ∂(environmentLaw d p).prod (latticeCutLaw d rate), z ∈ E
    refine (Measure.ae_prod_iff_ae_ae hE).mpr (ae_of_all _ fun ω => ?_)
    filter_upwards [all_cut_terminals_have_traversal_ae ω rate hr] with cut hc
    intro ha
    obtain ⟨n,hn⟩ := hc a ha
    obtain ⟨m,hm⟩ := hc (reverseState a) (by rwa [physicalBond_reverseState])
    exact ⟨n,m,_,_,terminalReadout_eq_some_iff.mpr ⟨hn,rfl⟩,
      terminalReadout_eq_some_iff.mpr ⟨hm,rfl⟩⟩
  exact h

theorem doubleSource_has_readouts_ae (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (a : State d) :
    ∀ᵐ z ∂doubleSourceSampleLaw d p rate, z.1.2 (physicalBond a) = true →
      ∃ (n m : ℕ) (c e : State d),
        terminalReadout z.1.1 (infiniteKept z.1.2) a = some (n,c) ∧
        terminalReadout z.1.1 (infiniteKept z.1.2) (reverseState a) = some (m,e) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact measurePreserving_fst.quasiMeasurePreserving.ae (cutSample_has_readouts_ae p rate hr a)

end LorentzMirror.Homogenization
