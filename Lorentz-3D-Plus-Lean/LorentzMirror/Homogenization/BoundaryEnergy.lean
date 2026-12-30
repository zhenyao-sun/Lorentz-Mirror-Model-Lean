import LorentzMirror.Homogenization.SpatialEnergy

open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Requiring the physical cut flag at the root retains all interior
terminals. An artificial outer terminal is retained with probability rate. -/
noncomputable def cutBoxCoordinateAt (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) (z : CutSampleSpace d) : ℝ :=
  if z.2 (physicalBond (x, v)) = true then boxCoordinateAt i V x v z else 0

theorem measurable_cutBoxCoordinateAt (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) : Measurable (cutBoxCoordinateAt i V x v) :=
  (measurable_boxCoordinateAt i V x v).ite
    (((measurable_pi_apply (physicalBond (x, v))).comp measurable_snd : Measurable
        (fun z : CutSampleSpace d => z.2 (physicalBond (x, v))))
      (measurableSet_singleton true)) measurable_const

theorem boxCoordinateAt_eq_cut_of_internal (i : Fin d) (V : Finset (Site d)) (x : Site d)
    (v : Port d) (h : physicalBond (x, v) ∈ internalBonds V) (z : CutSampleSpace d) :
    boxCoordinateAt i V x v z = cutBoxCoordinateAt i V x v z := by
  unfold cutBoxCoordinateAt
  split_ifs with hc
  · rfl
  · have hs := (physicalBond_mem_internalBonds V (x, v)).mp h
    have hk : physicalBond (reverseState (x, v)) ∈ keptBonds V (cutSet z.2) := by
      rw [physicalBond_reverseState]
      exact physicalBond_mem_keptBonds.mpr ⟨hc, hs.1, hs.2⟩
    unfold boxCoordinateAt
    dsimp only
    rcases he : terminalReadout z.1 (keptBonds V (cutSet z.2)) (reverseState (x, v)) with
      _ | ⟨n, b⟩
    · rfl
    · exact False.elim ((terminalReadout_eq_some_iff.mp he).1.entry hk)

/-- A specific exterior flag is independent of the entire finite sample,
including the frozen matchings. -/
theorem restrictCutSample_external_map (V : Finset (Site d)) (p : ℝ) (rate : I)
    (b : PhysicalBond d) (hb : b ∉ internalBonds V) :
    (cutSampleLaw d p rate).map (fun z => (restrictCutSample V z, z.2 b)) =
      (finiteLaw V p rate).prod (bernoulliMeasure true false rate) := by
  classical
  let C := internalBonds V
  let ν := latticeCutLaw d rate
  let R (c : PhysicalBond d → Bool) := C.restrict c
  let B (c : PhysicalBond d → Bool) := c b
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hB : Measurable B := measurable_pi_apply b
  have hi : iIndepFun (fun b (c : PhysicalBond d → Bool) => c b) ν :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)
  have ha := hi.indepFun_finset C {b} (Finset.disjoint_singleton_right.mpr hb)
    (fun b => measurable_pi_apply b)
  have hp : IndepFun R B ν := by
    exact ha.comp measurable_id
      (measurable_pi_apply ⟨b, Finset.mem_singleton_self b⟩)
  have hP : ν.map (fun c => (R c, B c)) = (cutLaw V rate).prod (bernoulliMeasure true false rate) := by
    rw [hp.map_prod_eq_prod_map_map hR.aemeasurable hB.aemeasurable]
    congr 1
    · exact Measure.infinitePi_map_restrict _
    · exact Measure.infinitePi_map_eval _ b
  let U : CutSampleSpace d → FrozenSample V × CutSample V × Bool :=
    Prod.map V.restrict (fun c => (R c, B c))
  have hU : Measurable U := (by fun_prop : Measurable V.restrict).prodMap (hR.prodMk hB)
  let A : FrozenSample V × CutSample V × Bool ≃ᵐ FiniteSample V × Bool :=
    MeasurableEquiv.prodAssoc.symm
  have he : (fun z => (restrictCutSample V z, z.2 b)) = A ∘ U := rfl
  rw [he, ← Measure.map_map A.measurable hU]
  have hRestr : (cutSampleLaw d p rate).map U =
      (Measure.pi (fun _ : V => siteLaw d p)).prod
        ((cutLaw V rate).prod (bernoulliMeasure true false rate)) := by
    unfold U cutSampleLaw
    rw [← Measure.map_prod_map _ _ (by fun_prop) (hR.prodMk hB),
      environmentLaw_map_restrict, hP]
  rw [hRestr]
  exact (measurePreserving_prodAssoc (Measure.pi (fun _ : V => siteLaw d p))
    (cutLaw V rate) (bernoulliMeasure true false rate)).symm.map_eq

/-- The artificial boundary contribution can be bounded by the genuinely
cut contribution divided by the fixed positive cut rate. -/
theorem cutBoxCoordinateAt_integral_external (p : ℝ) (rate : I) (i : Fin d)
    (V : Finset (Site d)) {x : Site d} (hx : x ∈ V) (v : Port d)
    (h : physicalBond (x, v) ∉ internalBonds V) :
    (∫ z, cutBoxCoordinateAt i V x v z ∂cutSampleLaw d p rate) =
      (rate : ℝ) * ∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate := by
  let b := physicalBond (x, v)
  let B : Bool → ℝ := ({true} : Set Bool).indicator (fun _ => 1)
  let F : FiniteSample V → ℝ := finiteCoordinateAt i V x v
  have hB : ∫ x, B x ∂bernoulliMeasure true false rate = (rate : ℝ) := by
    rw [show B = ({true} : Set Bool).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator (measurableSet_singleton _), setIntegral_const]
    have htrue : bernoulliMeasure true false rate {true} = ENNReal.ofReal (rate : ℝ) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem rate (measurableSet_singleton true)
        (by simp) (by decide)]
      exact ENNReal.ofReal_coe_nnreal.symm
    simp [measureReal_def, htrue, ENNReal.toReal_ofReal rate.property.1]
  have hm : Measurable (fun z : CutSampleSpace d => (restrictCutSample V z, z.2 b)) :=
    (measurable_restrictCutSample V).prodMk ((measurable_pi_apply b).comp measurable_snd)
  have hF : ∫ z, F z ∂finiteLaw V p rate =
      ∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate := by
    rw [← restrictCutSample_map, integral_map (measurable_restrictCutSample V).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
    simp_rw [F, finiteCoordinateAt_restrict i V hx v]
  rw [← hF, ← hB, mul_comm, ← integral_prod_mul, ← restrictCutSample_external_map V p rate b h,
    integral_map hm.aemeasurable (measurable_of_countable (fun z : FiniteSample V × Bool =>
      F z.1 * B z.2)).aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [F, finiteCoordinateAt_restrict i V hx v, cutBoxCoordinateAt, B, b, indicator_apply,
    mem_singleton_iff]
  split <;> simp_all

end LorentzMirror.Homogenization
