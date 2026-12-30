import LorentzMirror.Escape.Coefficient.Marks
import LorentzMirror.Escape.Coefficient.RegularCircuit

open MeasureTheory
namespace LorentzMirror.Escape.Coefficient

private theorem port_eq_of_axis_eq {a b : Port d} (h : a.1 = b.1)
    (hne : b ≠ a.opposite) : b = a := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  change i = j at h
  subst j
  cases x <;> cases y <;> simp_all [Port.opposite]

/-- Within a constant-axis run the signed direction cannot reverse. -/
theorem step_direction_of_same_axis (ω : Environment d) (s : State d)
    (h : s.2.1 = (step ω s).2.1) : (step ω s).2 = s.2 :=
  port_eq_of_axis_eq h (Matching.apply_ne (ω (s.1 + s.2.displacement)) s.2.opposite)

theorem stateAt_direction_of_same_axis (ω : Environment d) (s : State d) (j : ℕ)
    (h : (stateAt ω s j).2.1 = (stateAt ω s (j + 1)).2.1) :
    (stateAt ω s (j + 1)).2 = (stateAt ω s j).2 := by
  rw [stateAt_succ] at h ⊢
  exact step_direction_of_same_axis ω _ h

/-- An unmarked site follows the straight rule when the latent state is in
the support of the marked law. -/
def ValidMarks (η : MarkedEnvironment d) : Prop :=
  ∀ x, (η x).1 = false → (η x).2 = Matching.straight d

theorem validMarks_ae (d : ℕ) (p : ℝ) :
    ∀ᵐ η ∂markedEnvironmentLaw d p, ValidMarks η := by
  classical
  have hbad : MeasurableSet {m : MarkedSite d | m.1 = false ∧ m.2 ≠ Matching.straight d} :=
    (measurable_fst (measurableSet_singleton _)).inter
      ((measurable_snd (measurableSet_singleton _)).compl)
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  have hnull :
      markedSiteLaw d p {m : MarkedSite d | m.1 = false ∧ m.2 ≠ Matching.straight d} = 0 := by
    rw [markedSiteLaw, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' _ hbad,
      MeasureTheory.Measure.map_apply hm hbad]
    simp
  have hpoint (x : Site d) :
      ∀ᵐ η ∂markedEnvironmentLaw d p, (η x).1 = false → (η x).2 = Matching.straight d := by
    rw [MeasureTheory.ae_iff]
    have he : {η : MarkedEnvironment d | ¬((η x).1 = false → (η x).2 = Matching.straight d)} =
        (fun η : MarkedEnvironment d => η x) ⁻¹' {m | m.1 = false ∧ m.2 ≠ Matching.straight d} := by
      ext η
      simp
    rw [he, ← MeasureTheory.Measure.map_apply (measurable_pi_apply x) hbad,
      markedEnvironmentLaw, MeasureTheory.Measure.infinitePi_map_eval]
    exact hnull
  exact MeasureTheory.ae_all_iff.mpr hpoint

theorem turn_at_marked_site {η : MarkedEnvironment d} (hη : ValidMarks η) (s : State d)
    (h : (step (matchingField η) s).2.1 ≠ s.2.1) :
    (η ((step (matchingField η) s).1)).1 = true := by
  cases hf : (η ((step (matchingField η) s).1)).1
  · have hs := hη _ hf
    apply False.elim
    apply h
    change ((η (s.1 + s.2.displacement)).2 s.2.opposite).1 = s.2.1
    change (η (s.1 + s.2.displacement)).2 = Matching.straight d at hs
    rw [hs]
    change (s.2.opposite.opposite).1 = s.2.1
    rw [Port.opposite_opposite]
  · rfl

theorem stateAt_add_eq (ω : Environment d) (s : State d) (a b : ℕ) :
    stateAt ω s (a + b) = stateAt ω (stateAt ω s b) a :=
  Function.iterate_add_apply _ _ _ _

/-- A finite trace that has not yet returned has distinct directed states.
The endpoint time `N` is excluded, so the statement applies before the first
closing decision too. -/
theorem stateAt_inj_before_return (ω : Environment d) (s : State d) (N : ℕ)
    (h : ∀ j, 0 < j → j < N → stateAt ω s j ≠ s) :
    Set.InjOn (stateAt ω s) (Finset.range N : Set ℕ) := by
  have hlt (i j : ℕ) (hj : j < N) (hij : i < j) : stateAt ω s i ≠ stateAt ω s j := by
    intro he
    have heq : j = i + (j - i) := by omega
    rw [heq, stateAt_add_eq] at he
    have hi : Function.Injective ((step ω)^[i]) :=
      (stepEquiv ω).injective.iterate _
    exact h (j - i) (by omega) (by omega) ((hi he).symm)
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with h₁ | h₁ | h₁
  · exact False.elim ((hlt i j hj' h₁) he)
  · exact h₁
  · exact False.elim ((hlt j i hi' h₁) he.symm)

/-- Every site accounts for at most (2d) of the distinct directed states
before return. This gives the marked-visit bound from a distinct-mark cap. -/
theorem count_visits_before_return (ω : Environment d) (s : State d) (N : ℕ)
    (h : ∀ j, 0 < j → j < N → stateAt ω s j ≠ s) (V : Finset (Site d)) :
    ((Finset.range N).filter (fun j => (stateAt ω s j).1 ∈ V)).card ≤
      2 * d * V.card := by
  classical
  have he := Finset.card_le_card_of_injOn (stateAt ω s)
    (s := (Finset.range N).filter (fun j => (stateAt ω s j).1 ∈ V))
    (t := V.product (Finset.univ : Finset (Port d))) ?_ ?_
  · simpa [Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm] using he
  · intro j hj
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩
  · exact (stateAt_inj_before_return ω s N h).mono (Finset.filter_subset _ _)

theorem constant_axis_position (ω : Environment d) (s : State d) (j L : ℕ)
    (h : ∀ k ≤ L, (stateAt ω s (j + k)).2.1 = (stateAt ω s j).2.1) :
    (stateAt ω s (j + L)).1 = (stateAt ω s j).1 +
      L • (stateAt ω s j).2.displacement := by
  have hv (k : ℕ) (hk : k ≤ L) : (stateAt ω s (j + k)).2 = (stateAt ω s j).2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,
        stateAt_direction_of_same_axis ω s (j + k) (by rw [Nat.add_assoc, h k (by omega), h _ hk])]
      exact ih (by omega)
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, stateAt_succ, succ_nsmul]
    change (stateAt ω s (j + L)).1 + (stateAt ω s (j + L)).2.displacement =
      (stateAt ω s j).1 + (L • (stateAt ω s j).2.displacement + (stateAt ω s j).2.displacement)
    rw [hv L (by omega), ih (fun k hk => h k (by omega)) (fun k hk => hv k (by omega)), add_assoc]

/-- A positive return must take a step on an axis different from the initial
axis. Even though a matching can be encountered more than once, a reversal
along the same axis is impossible. -/
theorem exists_transverse_step_of_return (ω : Environment d) (s : State d) {N : ℕ}
    (hN : 0 < N) (hret : stateAt ω s N = s) :
    ∃ j < N, (stateAt ω s j).2.1 ≠ s.2.1 := by
  by_contra! h
  have ha (k : ℕ) (hk : k ≤ N) : (stateAt ω s k).2.1 = s.2.1 := by
    rcases lt_or_eq_of_le hk with he | he
    · exact h k he
    · rw [he, hret]
  have hpos := constant_axis_position ω s 0 N (by simpa using ha)
  simp only [zero_add, stateAt_zero, hret] at hpos
  have hz : N • s.2.displacement = 0 := by
    have he : s.1 + (0 : Site d) = s.1 + N • s.2.displacement := by simpa using hpos
    exact (add_left_cancel he).symm
  have hj := congrFun hz s.2.1
  change (N : ℤ) * s.2.displacement s.2.1 = 0 at hj
  rw [Port.displacement, ite_eq_left rfl] at hj
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  exact (mul_eq_zero.mp hj).elim hn (by split <;> decide)

end LorentzMirror.Escape.Coefficient
