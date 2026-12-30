import LorentzMirror.Affine.DecoratedTreeTape

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine

variable {A S T : Type*} [Fintype S] [Fintype T] [MeasurableSpace A]

/-- An occupied slot uses its unique stage coordinate. Each vacant
slot uses its own coordinate of an independent field. -/
noncomputable def paddedIndex (e : S ↪ T) (t : T) : S ⊕ T :=
  if h : ∃ s, e s = t then .inl h.choose else .inr t

theorem paddedIndex_at (e : S ↪ T) (s : S) : paddedIndex e (e s) = .inl s := by
  let h : ∃ y, e y = e s := ⟨s,rfl⟩
  rw [paddedIndex, dite_eq_left h, e.injective h.choose_spec]

theorem paddedIndex_injective (e : S ↪ T) : Function.Injective (paddedIndex e) := by
  intro t u h
  unfold paddedIndex at h
  split at h <;> split at h
  · rename_i ht hu
    exact ht.choose_spec.symm.trans ((congrArg e (Sum.inl.inj h)).trans hu.choose_spec)
  · cases h
  · cases h
  · exact Sum.inr.inj h

noncomputable def padStageField (e : S ↪ T) (z : (S → A) × (T → A)) (t : T) : A :=
  Sum.elim z.1 z.2 (paddedIndex e t)

theorem padStageField_at (e : S ↪ T) (z : (S → A) × (T → A)) (s : S) :
    padStageField e z (e s) = z.1 s := by
  simp [padStageField, paddedIndex_at]

/-- Padding preserves the exact product law across all filled and
vacant slots. In particular, two missing branches never reuse a draw. -/
theorem padStageField_measurePreserving (ν : Measure A) [IsProbabilityMeasure ν] (e : S ↪ T) :
    MeasurePreserving (padStageField (A := A) e)
      ((Measure.pi fun _ : S => ν).prod (Measure.pi fun _ : T => ν))
      (Measure.pi fun _ : T => ν) := by
  let M := MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ T => A)
  have hM := measurePreserving_sumPiEquivProdPi_symm (fun _ : S ⊕ T => ν)
  let restrict (f : S ⊕ T → A) (t : T) := f (paddedIndex e t)
  have hr : Measurable restrict :=
    measurable_pi_iff.2 fun t => measurable_pi_apply (paddedIndex e t)
  have h : MeasurePreserving restrict (Measure.pi fun _ : S ⊕ T => ν)
      (Measure.pi fun _ : T => ν) :=
    ⟨hr, by rw [← Measure.infinitePi_eq_pi]; exact iid_restrict_map ν _ (paddedIndex_injective e)⟩
  exact h.comp hM

section Trees

variable {d n : ℕ} {M W : Type*} [Fintype M] [Fintype W]

/-- Pad a single decorated window by assigning distinct geometric
waiting coordinates and matching seeds before decoding the tree. -/
noncomputable def paddedDecoratedTree (seedSlot : M ↪ DecoratedSeedSlot d n)
    (waitSlot : W ↪ DecoratedWaitSlot d n) (draw : (M → PortSeed d) × (W → ℕ))
    (unused : DecoratedTape d n) : IdealDecoratedTree d n :=
  decodeDecoratedTape n
    (padStageField seedSlot (draw.1, unused.1), padStageField waitSlot (draw.2, unused.2))

theorem paddedDecoratedTree_measurePreserving (p : I)
    (seedSlot : M ↪ DecoratedSeedSlot d n) (waitSlot : W ↪ DecoratedWaitSlot d n) :
    MeasurePreserving (fun z : ((M → PortSeed d) × (W → ℕ)) × DecoratedTape d n =>
        paddedDecoratedTree seedSlot waitSlot z.1 z.2)
      (((Measure.pi fun _ : M => portSeedLaw d).prod (Measure.pi fun _ : W => geometricMeasure p)).prod
        (decoratedTapeLaw d p n)) (idealDecoratedLaw d p n) := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  let a := Measure.pi fun _ : M => portSeedLaw d
  let b := Measure.pi fun _ : W => geometricMeasure p
  let c := Measure.pi fun _ : DecoratedSeedSlot d n => portSeedLaw d
  let e := Measure.pi fun _ : DecoratedWaitSlot d n => geometricMeasure p
  have hmid := (measurePreserving_prodAssoc c b e).comp
    (((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id e)).comp
      ((measurePreserving_prodAssoc b c e).symm))
  have hswap := ((measurePreserving_prodAssoc a c (b.prod e)).symm).comp
    (((MeasurePreserving.id a).prod hmid).comp (measurePreserving_prodAssoc a b (c.prod e)))
  exact (decodeDecoratedTape_measurePreserving p n).comp
    (((padStageField_measurePreserving (portSeedLaw d) seedSlot).prod
      (padStageField_measurePreserving (geometricMeasure p) waitSlot)).comp hswap)

end Trees

end LorentzMirror.Affine
