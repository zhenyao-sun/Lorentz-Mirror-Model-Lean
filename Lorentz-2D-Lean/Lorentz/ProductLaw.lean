module

public import Lorentz.Model
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Lorentz

open MeasureTheory ProbabilityTheory
open scoped ENNReal

instance : MeasurableSpace Pairing := ⊤
instance : MeasurableSingletonClass Pairing := ⟨fun _ ↦ trivial⟩
instance : MeasurableSpace Dart := ⊤
instance : MeasurableSingletonClass Dart := ⟨fun _ ↦ trivial⟩

noncomputable def pairingWeight (q : ℝ) : Pairing → ℝ≥0∞
  | .straight => ENNReal.ofReal (1 - q)
  | .turnEN | .turnES => ENNReal.ofReal (q / 2)

theorem pairing_sum (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∑ p, pairingWeight q p = 1 := by
  have h : (Finset.univ : Finset Pairing) = {.straight, .turnEN, .turnES} := by
    ext p
    cases p <;> simp
  have hs : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
  have ht : 0 ≤ q / 2 := div_nonneg hq.1.le (by norm_num)
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, pairingWeight]
  rw [← ENNReal.ofReal_add ht ht, ← ENNReal.ofReal_add hs (add_nonneg ht ht)]
  convert ENNReal.ofReal_one using 2
  ring

noncomputable def pairingLaw (q : ℝ) (hq : 0 < q ∧ q < 1) : Measure Pairing :=
  (PMF.ofFintype (pairingWeight q) (pairing_sum q hq)).toMeasure

instance pairingLaw_probability (q : ℝ) (hq : 0 < q ∧ q < 1) :
    IsProbabilityMeasure (pairingLaw q hq) := by
  unfold pairingLaw
  infer_instance

@[simp] theorem pairingLaw_singleton (q : ℝ) (hq : 0 < q ∧ q < 1) (p : Pairing) :
    pairingLaw q hq {p} = pairingWeight q p := by
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)

/-- One independent pairing at each vertex, sampled once for the whole trajectory. -/
noncomputable def iidLaw (q : ℝ) (hq : 0 < q ∧ q < 1) : Measure Config :=
  Measure.infinitePi (fun _ : Vertex ↦ pairingLaw q hq)

instance iidLaw_probability (q : ℝ) (hq : 0 < q ∧ q < 1) :
    IsProbabilityMeasure (iidLaw q hq) := by
  unfold iidLaw
  infer_instance

theorem iidLaw_eval (q : ℝ) (hq : 0 < q ∧ q < 1) (x : Vertex) :
    (iidLaw q hq).map (fun ω ↦ ω x) = pairingLaw q hq :=
  Measure.infinitePi_map_eval _ x

theorem iidLaw_independent (q : ℝ) (hq : 0 < q ∧ q < 1) :
    iIndepFun (fun (x : Vertex) (ω : Config) ↦ ω x) (iidLaw q hq) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- A prescribed finite pattern, with no restrictions elsewhere. -/
def patternCylinder (sites : Finset Vertex) (pattern : Config) : Set Config :=
  Set.pi (↑sites : Set Vertex) (fun x ↦ {pattern x})

theorem measurableSet_patternCylinder (sites : Finset Vertex) (pattern : Config) :
    MeasurableSet (patternCylinder sites pattern) :=
  MeasurableSet.pi sites.countable_toSet (fun _ _ ↦ measurableSet_singleton _)

theorem iidLaw_patternCylinder (q : ℝ) (hq : 0 < q ∧ q < 1)
    (sites : Finset Vertex) (pattern : Config) :
    iidLaw q hq (patternCylinder sites pattern) = ∏ x ∈ sites, pairingWeight q (pattern x) := by
  rw [iidLaw, patternCylinder, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp

theorem measurable_successor_apply (e : Dart) : Measurable fun ω : Config ↦ successor ω e :=
  (measurable_of_finite (fun p : Pairing ↦ (⟨e.head, p.mate e.direction.opposite⟩ : Dart))).comp
    (measurable_pi_apply e.head)

theorem measurable_forwardOrbit (e : Dart) (n : ℕ) :
    Measurable fun ω : Config ↦ (successor ω)^[n] e := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      rw [show (fun ω : Config ↦ (successor ω)^[n + 1] e) =
          (fun ω : Config ↦ successor ω ((successor ω)^[n] e)) by
        funext ω
        exact Function.iterate_succ_apply' _ _ _]
      intro s hs
      rw [show (fun ω : Config ↦ successor ω ((successor ω)^[n] e)) ⁻¹' s =
          ⋃ d : Dart, (fun ω : Config ↦ (successor ω)^[n] e) ⁻¹' {d} ∩
            (fun ω : Config ↦ successor ω d) ⁻¹' s by
        ext ω
        simp [and_comm]]
      exact MeasurableSet.iUnion fun d ↦
        (ih (measurableSet_singleton d)).inter (measurable_successor_apply d hs)

theorem measurableSet_periodic (e : Dart) : MeasurableSet {ω | Periodic ω e} := by
  have h : {ω | Periodic ω e} = ⋃ n : ℕ, {ω | (successor ω)^[n + 1] e = e} := by
    ext ω
    simp only [Periodic, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn, he⟩
      exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
    · rintro ⟨n, he⟩
      exact ⟨n + 1, Nat.succ_pos n, he⟩
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ measurable_forwardOrbit e (n + 1) (measurableSet_singleton e)

theorem measurableSet_allCircuits : MeasurableSet {ω | AllCircuits ω} := by
  rw [show {ω | AllCircuits ω} = ⋂ e : Dart, {ω | Periodic ω e} by
    ext ω
    simp [AllCircuits]]
  exact MeasurableSet.iInter measurableSet_periodic

/-- Rootwise almost sure return, under a single law, implies simultaneous return. -/
theorem ae_allCircuits_of_ae_periodic (μ : Measure Config)
    (h : ∀ e : Dart, ∀ᵐ ω ∂μ, Periodic ω e) : ∀ᵐ ω ∂μ, AllCircuits ω :=
  ae_all_iff.mpr h

theorem pairingWeight_pos (q : ℝ) (hq : 0 < q ∧ q < 1) (p : Pairing) :
    0 < pairingWeight q p := by
  cases p <;> simp only [pairingWeight, ENNReal.ofReal_pos]
  · exact sub_pos.mpr hq.2
  · exact half_pos hq.1
  · exact half_pos hq.1

theorem pairingWeight_le_one (q : ℝ) (hq : 0 < q ∧ q < 1) (p : Pairing) :
    pairingWeight q p ≤ 1 := by
  rw [← pairingLaw_singleton q hq]
  exact measure_mono (Set.subset_univ _) |>.trans_eq measure_univ

/-- For the source convention `p = 3 min (1-q) (q/2)`, this is `3/p`. -/
noncomputable def finiteEnergy (q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (min (1 - q) (q / 2)))⁻¹

theorem pairingWeight_le_finiteEnergy_mul (q : ℝ) (hq : 0 < q ∧ q < 1)
    (old new : Pairing) :
    pairingWeight q old ≤ finiteEnergy q * pairingWeight q new := by
  have hmin : 0 < min (1 - q) (q / 2) := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
  have hle : ENNReal.ofReal (min (1 - q) (q / 2)) ≤ pairingWeight q new := by
    cases new
    · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc
    pairingWeight q old ≤ 1 := pairingWeight_le_one q hq old
    _ = finiteEnergy q * ENNReal.ofReal (min (1 - q) (q / 2)) :=
      (ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hmin)) ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by gcongr

/-- Compare two finite fillings using any set covering all changed sites. -/
theorem patternCylinder_le_finiteEnergy (q : ℝ) (hq : 0 < q ∧ q < 1)
    (sites changes : Finset Vertex) (old new : Config)
    (h : ∀ x ∉ changes, old x = new x) (hsub : changes ⊆ sites) :
    iidLaw q hq (patternCylinder sites old) ≤
      finiteEnergy q ^ changes.card * iidLaw q hq (patternCylinder sites new) := by
  rw [iidLaw_patternCylinder, iidLaw_patternCylinder]
  calc
    (∏ x ∈ sites, pairingWeight q (old x)) ≤
        ∏ x ∈ sites, (if x ∈ changes then finiteEnergy q else 1) * pairingWeight q (new x) := by
      apply Finset.prod_le_prod
      intro x _
      by_cases hx : x ∈ changes
      · simpa [hx] using pairingWeight_le_finiteEnergy_mul q hq (old x) (new x)
      · simp [hx, h x hx]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub,
        Finset.prod_const]

/-- Conditioning on the exterior leaves the finite filling under its product law. -/
theorem iidLaw_indep_inside_outside (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Set Vertex) :
    (fun ω : Config ↦ sites.domRestrict ω) ⟂ᵢ[iidLaw q hq]
      (fun ω : Config ↦ sitesᶜ.domRestrict ω) :=
  (iidLaw_independent q hq).indepFun_set sites sitesᶜ disjoint_compl_right
    (fun x ↦ measurable_pi_apply x)

theorem iidLaw_reindex (q : ℝ) (hq : 0 < q ∧ q < 1) (e : Vertex ≃ Vertex) :
    (iidLaw q hq).map (fun ω x ↦ ω (e x)) = iidLaw q hq := by
  have he := Measure.infinitePi_map_piCongrLeft (X := fun _ : Vertex ↦ Pairing)
    (fun _ ↦ pairingLaw q hq) e.symm
  unfold iidLaw
  convert he using 2
  funext ω x
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ Pairing) ω (e x)
  simpa using h.symm

theorem iidLaw_translate (q : ℝ) (hq : 0 < q ∧ q < 1) (v : Vertex) :
    (iidLaw q hq).map (translateConfig v) = iidLaw q hq :=
  iidLaw_reindex q hq (Equiv.addRight v)

theorem pairingLaw_swapTurns (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (pairingLaw q hq).map Pairing.swapTurns = pairingLaw q hq := by
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : (Pairing.swapTurns : Pairing → Pairing) ⁻¹' {p} = {Pairing.swapTurns.symm p} := by
    ext a
    simp [Equiv.eq_symm_apply]
  rw [he, pairingLaw_singleton, pairingLaw_singleton]
  cases p <;> rfl

theorem iidLaw_rotate (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (iidLaw q hq).map rotateConfig = iidLaw q hq := by
  let reindex (ω : Config) : Config := fun x ↦ ω (rotateVertex.symm x)
  let swap (ω : Config) : Config := fun x ↦ Pairing.swapTurns (ω x)
  change (iidLaw q hq).map (swap ∘ reindex) = iidLaw q hq
  have hindex : Measurable reindex := .of_eval fun x ↦ measurable_pi_apply (rotateVertex.symm x)
  have hswap : Measurable swap := .of_eval fun x ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply x)
  rw [← Measure.map_map hswap hindex, iidLaw_reindex q hq rotateVertex.symm]
  change (Measure.infinitePi (fun _ : Vertex ↦ pairingLaw q hq)).map swap = _
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_finite Pairing.swapTurns)]
  simp [pairingLaw_swapTurns, iidLaw]

/-- The exact fixed-parameter localization target. -/
def Localization (q : ℝ) (hq : 0 < q ∧ q < 1) : Prop :=
  ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω

theorem ae_periodic_rotate (q : ℝ) (hq : 0 < q ∧ q < 1) (d : Dart)
    (h : ∀ᵐ ω ∂iidLaw q hq, Periodic ω d) :
    ∀ᵐ ω ∂iidLaw q hq, Periodic ω d.rotate := by
  have hm : Measurable rotateConfig := .of_eval fun x ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm x))
  have ht : ∀ᵐ ω ∂(iidLaw q hq).map rotateConfig, Periodic ω d.rotate := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_periodic d.rotate)).mpr
    filter_upwards [h] with ω hω
    obtain ⟨n, hn, hr⟩ := hω
    exact ⟨n, hn, (rotate_successor ω).iterate_right n d |>.symm.trans (congrArg Dart.rotate hr)⟩
  rwa [iidLaw_rotate] at ht

theorem ae_periodic_translate (q : ℝ) (hq : 0 < q ∧ q < 1) (d : Dart) (v : Vertex)
    (h : ∀ᵐ ω ∂iidLaw q hq, Periodic ω d) :
    ∀ᵐ ω ∂iidLaw q hq, Periodic ω (d.translate v) := by
  have hm : Measurable (translateConfig v) := .of_eval fun x ↦ measurable_pi_apply (x + v)
  rw [← iidLaw_translate q hq v] at h
  have h' := (ae_map_iff hm.aemeasurable (measurableSet_periodic d)).mp h
  filter_upwards [h'] with ω hω
  obtain ⟨n, hn, hr⟩ := hω
  exact ⟨n, hn, (translate_successor v ω).iterate_right n d |>.symm.trans
    (congrArg (Dart.translate v) hr)⟩

theorem localization_of_ae_originEast (q : ℝ) (hq : 0 < q ∧ q < 1)
    (h : ∀ᵐ ω ∂iidLaw q hq, Periodic ω ⟨0, .east⟩) : Localization q hq := by
  have hn : ∀ᵐ ω ∂iidLaw q hq, Periodic ω ⟨0, .north⟩ :=
    ae_periodic_rotate q hq ⟨0, .east⟩ h
  have hw : ∀ᵐ ω ∂iidLaw q hq, Periodic ω ⟨0, .west⟩ :=
    ae_periodic_rotate q hq ⟨0, .north⟩ hn
  have hs : ∀ᵐ ω ∂iidLaw q hq, Periodic ω ⟨0, .south⟩ :=
    ae_periodic_rotate q hq ⟨0, .west⟩ hw
  apply ae_allCircuits_of_ae_periodic (iidLaw q hq)
  rintro ⟨x, dir⟩
  have hdir : ∀ᵐ ω ∂iidLaw q hq, Periodic ω ⟨0, dir⟩ := by
    cases dir
    · exact h
    · exact hn
    · exact hw
    · exact hs
  simpa [Dart.translate] using ae_periodic_translate q hq ⟨0, dir⟩ x hdir

end Lorentz
