import LorentzMirror.Foundation.Stationary

open MeasureTheory Set
open scoped ENNReal

namespace LorentzMirror

/-- A lattice automorphism compatible with the labelled ports. -/
structure LatticeSymmetry (d : ℕ) where
  site : Site d ≃+ Site d
  port : Port d ≃ Port d
  opposite : ∀ v, port v.opposite = (port v).opposite
  displacement : ∀ v, site v.displacement = (port v).displacement

namespace LatticeSymmetry

variable (g : LatticeSymmetry d)

/-- Relabel a matching by conjugation. -/
def matching (m : Matching d) : Matching d :=
  ⟨fun w => g.port (m (g.port.symm w)), by
    constructor
    · intro w
      simp
    · intro w h
      have he : m (g.port.symm w) = g.port.symm w := by
        apply g.port.injective
        simpa using h
      exact m.apply_ne _ he⟩

theorem matching_apply_port (m : Matching d) (v : Port d) :
    g.matching m (g.port v) = g.port (m v) := by
  change g.port (m (g.port.symm (g.port v))) = _
  rw [Equiv.symm_apply_apply]

theorem matching_straight : g.matching (Matching.straight d) = Matching.straight d := by
  apply Subtype.ext
  funext w
  obtain ⟨v, rfl⟩ := g.port.surjective w
  exact (g.matching_apply_port _ _).trans (g.opposite _)

def matchingEquiv : Matching d ≃ Matching d where
  toFun := g.matching
  invFun m := ⟨fun v => g.port.symm (m (g.port v)), by
    constructor
    · intro v
      simp
    · intro v h
      have he : m (g.port v) = g.port v := by
        apply g.port.symm.injective
        simpa using h
      exact m.apply_ne _ he⟩
  left_inv m := by
    apply Subtype.ext
    funext v
    change g.port.symm (g.matching m (g.port v)) = m v
    simp [matching_apply_port]
  right_inv m := by
    apply Subtype.ext
    funext v
    change g.port (g.port.symm (m (g.port (g.port.symm v)))) = m v
    simp

theorem uniformMatching_preserves :
    MeasurePreserving g.matching (uniformMatching d) (uniformMatching d) := by
  classical
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun m => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : g.matching ⁻¹' {m} = {g.matchingEquiv.symm m} := by
    ext v
    exact g.matchingEquiv.eq_symm_apply.symm
  rw [he]
  simp [uniformMatching]

theorem siteLaw_preserves (p : ℝ) : MeasurePreserving g.matching (siteLaw d p) (siteLaw d p) := by
  have hm : Measurable g.matching := measurable_of_countable _
  refine ⟨hm, ?_⟩
  rw [siteLaw, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, matching_straight,
    g.uniformMatching_preserves.map_eq]

def relabel (ω : Environment d) : Environment d :=
  fun x => g.matching (ω (g.site.symm x))

def moveState (s : State d) : State d := (g.site s.1, g.port s.2)

theorem step_moveState (ω : Environment d) (s : State d) :
    step (g.relabel ω) (g.moveState s) = g.moveState (step ω s) := by
  rcases s with ⟨x, v⟩
  change (g.site x + (g.port v).displacement,
    g.matching (ω (g.site.symm (g.site x + (g.port v).displacement))) ((g.port v).opposite)) =
      (g.site (x + v.displacement), g.port (ω (x + v.displacement) v.opposite))
  rw [← g.displacement, ← map_add, AddEquiv.symm_apply_apply, ← g.opposite, matching_apply_port]

theorem stateAt_moveState (ω : Environment d) (s : State d) (n : ℕ) :
    stateAt (g.relabel ω) (g.moveState s) n = g.moveState (stateAt ω s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stateAt_succ, ih, step_moveState]

theorem relabel_preserves (p : ℝ) :
    MeasurePreserving g.relabel (environmentLaw d p) (environmentLaw d p) := by
  let perm := MeasurableEquiv.piCongrLeft (fun _ : Site d => Matching d) g.site.toEquiv
  have hp : MeasurePreserving perm (environmentLaw d p) (environmentLaw d p) :=
    ⟨perm.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : Site d => siteLaw d p) g.site.toEquiv⟩
  have hm : Measurable (fun ω : Environment d => fun x => g.matching (ω x)) :=
    measurable_pi_iff.2 fun x => g.uniformMatching_preserves.measurable.comp (measurable_pi_apply x)
  have hmap : (environmentLaw d p).map (fun ω : Environment d => fun x => g.matching (ω x)) =
      environmentLaw d p := by
    unfold environmentLaw
    rw [Measure.infinitePi_map_pi (fun _ : Site d => siteLaw d p)
      (fun _ => g.uniformMatching_preserves.measurable)]
    simp only [(g.siteLaw_preserves p).map_eq]
  have he : g.relabel = (fun (ω : Environment d) x => g.matching (ω x)) ∘ perm := by
    funext ω x
    have hx := MeasurableEquiv.piCongrLeft_apply_apply g.site.toEquiv
      (β := fun _ => Matching d) ω (g.site.symm x)
    simpa [relabel, perm] using congrArg g.matching hx.symm
  rw [he]
  exact (MeasurePreserving.mk hm hmap).comp hp

theorem moveState_injective : Function.Injective g.moveState := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  exact Prod.ext (g.site.injective (congrArg Prod.fst h))
    (g.port.injective (congrArg Prod.snd h))

theorem nonreturning_relabel_iff (ω : Environment d) (s : State d) :
    Nonreturning (g.relabel ω) (g.moveState s) ↔ Nonreturning ω s := by
  have he (n : ℕ) : stateAt (g.relabel ω) (g.moveState s) n = g.moveState s ↔
      stateAt ω s n = s := by
    rw [stateAt_moveState]
    exact g.moveState_injective.eq_iff
  constructor
  · intro h n hn hr
    exact h n hn ((he n).2 hr)
  · intro h n hn hr
    exact h n hn ((he n).1 hr)

theorem nonreturning_mass_eq (p : ℝ) (v : Port d) :
    environmentLaw d p {ω | Nonreturning ω (0, g.port v)} =
      environmentLaw d p {ω | Nonreturning ω (0, v)} := by
  have he : g.relabel ⁻¹' {ω | Nonreturning ω (0, g.port v)} =
      {ω | Nonreturning ω (0, v)} := by
    ext ω
    simpa [moveState] using g.nonreturning_relabel_iff ω (0, v)
  rw [← he, (g.relabel_preserves p).measure_preimage
    (measurableSet_nonreturning (0, g.port v)).nullMeasurableSet]

/-- Permute the lattice axes and the corresponding port labels. -/
def permuteAxes (e : Fin d ≃ Fin d) : LatticeSymmetry d where
  site :=
    { toFun := fun x i => x (e.symm i)
      invFun := fun x i => x (e i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp
      map_add' := fun _ _ => rfl }
  port := e.prodCongr (Equiv.refl Bool)
  opposite := fun _ => rfl
  displacement := by
    rintro ⟨i, b⟩
    funext j
    change Port.displacement (i, b) (e.symm j) = Port.displacement (e i, b) j
    simp [Port.displacement, Equiv.eq_symm_apply, eq_comm]

/-- Negate every lattice coordinate and reverse every port. -/
def invertAxes (d : ℕ) : LatticeSymmetry d where
  site :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add }
  port := ⟨Port.opposite, Port.opposite, Port.opposite_opposite, Port.opposite_opposite⟩
  opposite := fun _ => rfl
  displacement := fun v => (Port.displacement_opposite v).symm

/-- Equal escape masses for any signed coordinate start. -/
theorem nonreturning_mass_direction_independent (p : ℝ) (v w : Port d) :
    environmentLaw d p {ω | Nonreturning ω (0, v)} =
      environmentLaw d p {ω | Nonreturning ω (0, w)} := by
  classical
  rcases v with ⟨i, b⟩
  rcases w with ⟨j, c⟩
  have h := (permuteAxes (Equiv.swap i j)).nonreturning_mass_eq p (i, b)
  have ha : (permuteAxes (Equiv.swap i j)).port (i, b) = (j, b) := by
    change (Equiv.swap i j i, b) = (j, b)
    rw [Equiv.swap_apply_left]
  rw [ha] at h
  rw [← h]
  cases b <;> cases c
  · rfl
  · exact ((invertAxes d).nonreturning_mass_eq p (j, false)).symm
  · exact ((invertAxes d).nonreturning_mass_eq p (j, true)).symm
  · rfl

end LatticeSymmetry

end LorentzMirror
