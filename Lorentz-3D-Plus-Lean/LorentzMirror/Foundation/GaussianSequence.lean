import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Finset Preorder

namespace LorentzMirror

section Sequence

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- A real or standard Borel sequence restricted to the indices zero through n. -/
abbrev Prefix (E : Type*) (n : ℕ) := Iic n → E

/-- Add one coordinate at the end of a finite sequence. -/
def appendCoordinate (n : ℕ) (x : Prefix E n × E) : Prefix E (n + 1) :=
  fun i => if h : i.1 ≤ n then x.1 ⟨i.1, mem_Iic.2 h⟩ else x.2

theorem measurable_appendCoordinate (n : ℕ) : Measurable (appendCoordinate (E := E) n) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i.1 ≤ n
  · simpa [appendCoordinate, hi, Function.comp_def] using (measurable_pi_apply (⟨i.1, mem_Iic.2 hi⟩ : Iic n)).comp
      (measurable_fst : Measurable (Prod.fst : Prefix E n × E → Prefix E n))
  · simpa [appendCoordinate, hi, Function.comp_def] using
      (measurable_snd : Measurable (Prod.snd : Prefix E n × E → E))

theorem appendCoordinate_split (n : ℕ) (x : Prefix E (n + 1)) :
    appendCoordinate n (frestrictLe₂ (π := fun _ => E) n.le_succ x, x ⟨n + 1, mem_Iic.2 le_rfl⟩) = x := by
  funext i
  by_cases hi : i.1 ≤ n
  · simp [appendCoordinate, hi, frestrictLe₂_apply]
  · have hni : i.1 = n + 1 := by
      have := mem_Iic.1 i.property
      omega
    simp only [appendCoordinate, dif_neg hi]
    congr 1
    exact Subtype.ext hni.symm

/-- Each conditional transition is built from the specified finite law. -/
noncomputable def prefixKernel (P : ∀ n, Measure (Prefix E n)) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ) :
    Kernel (Prefix E n) E :=
  condDistrib (fun x => x ⟨n + 1, mem_Iic.2 le_rfl⟩) (frestrictLe₂ (π := fun _ => E) n.le_succ) (P (n + 1))

instance (P : ∀ n, Measure (Prefix E n)) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ) :
    IsMarkovKernel (prefixKernel P n) := by
  unfold prefixKernel
  infer_instance

/-- Countable extension obtained by disintegrating each finite prefix measure. -/
noncomputable def prefixExtension (P : ∀ n, Measure (Prefix E n))
    [∀ n, IsProbabilityMeasure (P n)] : Measure (ℕ → E) :=
  trajMeasure ((P 0).map (fun x => x ⟨0, mem_Iic.2 le_rfl⟩)) (prefixKernel P)

instance (P : ∀ n, Measure (Prefix E n)) [∀ n, IsProbabilityMeasure (P n)] :
    IsProbabilityMeasure (prefixExtension P) := by
  let : IsProbabilityMeasure ((P 0).map (fun x => x ⟨0, mem_Iic.2 le_rfl⟩)) :=
    ⟨by rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  unfold prefixExtension
  infer_instance

/-- The extension has the prescribed prefix laws when successive restrictions agree. -/
theorem prefixExtension_map (P : ∀ n, Measure (Prefix E n))
    [∀ n, IsProbabilityMeasure (P n)]
    (consistent : ∀ n, (P (n + 1)).map (frestrictLe₂ (π := fun _ => E) n.le_succ) = P n) (n : ℕ) :
    (prefixExtension P).map (frestrictLe n) = P n := by
  induction n with
  | zero =>
    unfold prefixExtension trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), traj_map_frestrictLe, partialTraj_self]
    rw [Measure.id_comp]
    let f : Prefix E 0 → E := fun x => x ⟨0, mem_Iic.2 le_rfl⟩
    let e : E ≃ᵐ Prefix E 0 := (MeasurableEquiv.piUnique (fun _ : Iic 0 => E)).symm
    change ((P 0).map f).map e = P 0
    rw [Measure.map_map e.measurable (measurable_pi_apply _)]
    have he : e ∘ f = id := by
      funext x i
      have hi : i = ⟨0, mem_Iic.2 le_rfl⟩ := by
        apply Subtype.ext
        exact Nat.eq_zero_of_le_zero (mem_Iic.1 i.property)
      subst i
      rfl
    rw [he, Measure.map_id]
  | succ n ih =>
    let split (x : Prefix E (n + 1)) :=
      (frestrictLe₂ (π := fun _ => E) n.le_succ x, x ⟨n + 1, mem_Iic.2 le_rfl⟩)
    have hs : Measurable split :=
      (measurable_frestrictLe₂ (X := fun _ => E) n.le_succ).prodMk (measurable_pi_apply _)
    have he : (P (n + 1)).map split = P n ⊗ₘ prefixKernel P n := by
      rw [← consistent n]
      exact (compProd_map_condDistrib (measurable_frestrictLe₂ (X := fun _ => E) n.le_succ).aemeasurable
        (measurable_pi_apply _).aemeasurable).symm
    have hstream : (prefixExtension P).map (fun x => (frestrictLe n x, x (n + 1))) =
        P n ⊗ₘ prefixKernel P n := by
      rw [← ih]
      exact map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    have hf : appendCoordinate n ∘ (fun x : ℕ → E => (frestrictLe n x, x (n + 1))) =
        frestrictLe (n + 1) := by
      funext x
      exact appendCoordinate_split n (frestrictLe (n + 1) x)
    rw [← hf, ← Measure.map_map (measurable_appendCoordinate n) (by fun_prop), hstream, ← he,
      Measure.map_map (measurable_appendCoordinate n) hs]
    have hid : appendCoordinate n ∘ split = id := funext (appendCoordinate_split n)
    rw [hid, Measure.map_id]

end Sequence

end LorentzMirror
