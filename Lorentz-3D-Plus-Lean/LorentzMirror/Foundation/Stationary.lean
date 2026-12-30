import LorentzMirror.Foundation.Law

open MeasureTheory Set
open scoped ENNReal

namespace LorentzMirror

/-- Translation bringing the site x to the origin. -/
def translate (x : Site d) (ω : Environment d) : Environment d :=
  fun y => ω (x + y)

theorem measurable_translate (x : Site d) : Measurable (translate (d := d) x) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem translate_preserves (p : ℝ) (x : Site d) :
    MeasurePreserving (translate (d := d) x) (environmentLaw d p) (environmentLaw d p) := by
  refine ⟨measurable_translate x, ?_⟩
  let e : Site d ≃ Site d :=
    ⟨fun y => x + y, fun y => y - x, fun y => by simp [add_comm x y],
      fun y => by simp [add_comm x (y - x)]⟩
  have hf : translate x = (MeasurableEquiv.piCongrLeft (fun _ : Site d => Matching d)
      e.symm : Environment d ≃ᵐ Environment d) := by
    funext ω y
    symm
    change (MeasurableEquiv.piCongrLeft (fun _ : Site d => Matching d) e.symm) ω y = ω (e y)
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => Matching d) ω (e y))
  rw [hf]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site d => siteLaw d p) e.symm

noncomputable def uniformPort (d : ℕ) : Measure (Port d) :=
  Measure.uniformOfFinset Finset.univ

theorem uniformPort_isProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformPort d) := by
  let : Nonempty (Port d) := ⟨Port.first hd⟩
  constructor
  classical
  rw [uniformPort, Measure.uniformOfFinset_apply]
  simp only [mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero (α := Port d))
    (ENNReal.natCast_ne_top _)

theorem uniformPort_map_equiv (e : Port d ≃ Port d) :
    (uniformPort d).map e = uniformPort d := by
  classical
  refine Measure.ext_of_singleton fun v => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : e ⁻¹' {v} = {e.symm v} := by
    ext w
    simp [Equiv.eq_symm_apply]
  rw [he]
  simp [uniformPort]

/-- The environment viewed from the current directed state. -/
abbrev CenteredState (d : ℕ) := Environment d × Port d

noncomputable def stationaryLaw (d : ℕ) (p : ℝ) : Measure (CenteredState d) :=
  (environmentLaw d p).prod (uniformPort d)

def centeredStep (z : CenteredState d) : CenteredState d :=
  let ω' := translate z.2.displacement z.1
  (ω', ω' 0 z.2.opposite)

/-- Inverse centered update, recovering the old direction at the new origin. -/
def centeredPrevious (z : CenteredState d) : CenteredState d :=
  let v := (z.1 0 z.2).opposite
  (translate (-v.displacement) z.1, v)

@[simp] theorem translate_zero (ω : Environment d) : translate 0 ω = ω := by
  funext y
  simp [translate]

theorem translate_translate (x y : Site d) (ω : Environment d) :
    translate x (translate y ω) = translate (y + x) ω := by
  funext z
  simp [translate, add_assoc]

@[simp] theorem centeredPrevious_step (z : CenteredState d) :
    centeredPrevious (centeredStep z) = z := by
  rcases z with ⟨ω, v⟩
  simp [centeredStep, centeredPrevious, translate_translate]

@[simp] theorem centeredStep_previous (z : CenteredState d) :
    centeredStep (centeredPrevious z) = z := by
  rcases z with ⟨ω, v⟩
  simp [centeredStep, centeredPrevious, translate_translate]

def centeredStepEquiv (d : ℕ) : CenteredState d ≃ CenteredState d where
  toFun := centeredStep
  invFun := centeredPrevious
  left_inv := centeredPrevious_step
  right_inv := centeredStep_previous

theorem measurable_centeredPrevious (d : ℕ) : Measurable (centeredPrevious (d := d)) := by
  have hdir : Measurable (fun z : CenteredState d => (z.1 0 z.2).opposite) := by
    apply measurable_from_prod_countable_left
    intro v
    exact (measurable_of_countable (fun m : Matching d => (m v).opposite)).comp
      (measurable_pi_apply 0)
  have hmove : Measurable (fun z : CenteredState d => translate (-z.2.displacement) z.1) :=
    measurable_from_prod_countable_left fun v => measurable_translate (-v.displacement)
  exact (hmove.comp (measurable_fst.prodMk hdir)).prodMk hdir

def centeredEscape (d : ℕ) : Set (CenteredState d) :=
  {z | Nonreturning z.1 (0, z.2)}

theorem measurableSet_centeredEscape (d : ℕ) : MeasurableSet (centeredEscape d) := by
  have he : centeredEscape d =
      ⋃ v : Port d, {ω | Nonreturning ω (0, v)} ×ˢ {v} := by
    ext z
    simp [centeredEscape]
  rw [he]
  exact MeasurableSet.iUnion fun _ => (measurableSet_nonreturning _).prod
    (measurableSet_singleton _)

theorem centeredStep_preserves (p : ℝ) (hd : 0 < d) :
    MeasurePreserving (centeredStep (d := d)) (stationaryLaw d p) (stationaryLaw d p) := by
  let := uniformPort_isProbability hd
  let move (z : Port d × Environment d) := (z.1, translate z.1.displacement z.2)
  let scatter (z : CenteredState d) := (z.1, z.1 0 z.2.opposite)
  have moveP : MeasurePreserving move
      ((uniformPort d).prod (environmentLaw d p)) ((uniformPort d).prod (environmentLaw d p)) := by
    exact (MeasurePreserving.id (uniformPort d)).skew_product
      (g := fun v ω => translate v.displacement ω)
      (measurable_from_prod_countable_right fun v => measurable_translate v.displacement)
      (ae_of_all _ fun v => (translate_preserves p v.displacement).map_eq)
  have scatterP : MeasurePreserving scatter (stationaryLaw d p) (stationaryLaw d p) := by
    unfold stationaryLaw
    refine (MeasurePreserving.id (environmentLaw d p)).skew_product
      (g := fun (ω : Environment d) (v : Port d) => ω 0 v.opposite) ?_ ?_
    · apply measurable_from_prod_countable_left
      intro v
      exact (measurable_of_countable (fun m : Matching d => m v.opposite)).comp
        (measurable_pi_apply 0)
    · apply ae_of_all
      intro ω
      let e : Port d ≃ Port d :=
        ⟨fun v => ω 0 v.opposite, fun v => (ω 0 v).opposite,
          fun v => by simp, fun v => by simp⟩
      exact uniformPort_map_equiv e
  exact scatterP.comp (Measure.measurePreserving_swap.comp (moveP.comp Measure.measurePreserving_swap))

/-- Translate both a trajectory and its starting state into the original coordinates. -/
def shiftState (x : Site d) (s : State d) : State d := (x + s.1, s.2)

theorem shiftState_injective (x : Site d) : Function.Injective (shiftState x) := by
  rintro ⟨y, v⟩ ⟨z, w⟩ h
  simpa [shiftState] using h

theorem step_shiftState (ω : Environment d) (x : Site d) (s : State d) :
    shiftState x (step (translate x ω) s) = step ω (shiftState x s) := by
  simp [shiftState, step, translate, add_assoc]

theorem stateAt_shiftState (ω : Environment d) (x : Site d) (s : State d) (n : ℕ) :
    shiftState x (stateAt (translate x ω) s n) = stateAt ω (shiftState x s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stateAt_succ, stateAt_succ, step_shiftState, ih]

theorem nonreturning_translate_iff (ω : Environment d) (x : Site d) (s : State d) :
    Nonreturning (translate x ω) s ↔ Nonreturning ω (shiftState x s) := by
  have he (n : ℕ) :
      stateAt (translate x ω) s n = s ↔ stateAt ω (shiftState x s) n = shiftState x s := by
    rw [← stateAt_shiftState]
    exact (shiftState_injective x).eq_iff.symm
  constructor
  · intro h n hn hr
    exact h n hn ((he n).2 hr)
  · intro h n hn hr
    exact h n hn ((he n).1 hr)

theorem centeredStep_preimage_escape (d : ℕ) :
    centeredStep ⁻¹' centeredEscape d = centeredEscape d := by
  ext ⟨ω, v⟩
  change Nonreturning (translate v.displacement ω)
    (0, (translate v.displacement ω) 0 v.opposite) ↔ Nonreturning ω (0, v)
  rw [nonreturning_translate_iff]
  simpa [translate, shiftState, step] using nonreturning_step_iff ω (0, v)

noncomputable def stationaryEscapeLaw (d : ℕ) (p : ℝ) : Measure (CenteredState d) :=
  ProbabilityTheory.cond (stationaryLaw d p) (centeredEscape d)

theorem centeredStep_preserves_escape (p : ℝ) (hd : 0 < d) :
    MeasurePreserving (centeredStep (d := d)) (stationaryEscapeLaw d p)
      (stationaryEscapeLaw d p) := by
  have h := centeredStep_preserves p hd
  have hA := measurableSet_centeredEscape d
  refine ⟨h.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply h.measurable hs, stationaryEscapeLaw,
    ProbabilityTheory.cond_apply' (h.measurable hs), ProbabilityTheory.cond_apply' hs]
  have hpre : centeredEscape d ∩ centeredStep ⁻¹' s =
      centeredStep ⁻¹' (centeredEscape d ∩ s) := by
    rw [preimage_inter, centeredStep_preimage_escape]
  rw [hpre, h.measure_preimage (hA.inter hs).nullMeasurableSet]

theorem centeredPrevious_preserves_escape (p : ℝ) (hd : 0 < d) :
    MeasurePreserving (centeredPrevious (d := d)) (stationaryEscapeLaw d p)
      (stationaryEscapeLaw d p) := by
  have h := centeredStep_preserves_escape p hd
  refine ⟨measurable_centeredPrevious d, ?_⟩
  calc
    _ = ((stationaryEscapeLaw d p).map centeredStep).map centeredPrevious := by rw [h.map_eq]
    _ = (stationaryEscapeLaw d p).map (centeredPrevious ∘ centeredStep) :=
      Measure.map_map (measurable_centeredPrevious d) h.measurable
    _ = stationaryEscapeLaw d p := by simp [Function.comp_def]

end LorentzMirror
