import LorentzMirror.Homogenization.CommonSignLaw
import LorentzMirror.Homogenization.RootedScoreSample

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

private theorem map_boolUniform_flip (flip : Bool) :
    (uniformOn (Set.univ : Set Bool)).map (fun b => if flip then !b else b) =
      uniformOn (Set.univ : Set Bool) := by
  cases flip
  · simp
  · apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
    have h : (fun x : Bool => if true then !x else x) ⁻¹' {b} = {!b} := by
      ext x
      cases b <;> cases x <;> simp
    rw [h]
    simp only [uniformOn_univ,Measure.count_singleton]

/-- Reindexing the independent fair terminal bits and complementing any
specified coordinates preserves their full product law. -/
theorem commonSignLaw_reindex_flip_preserves (e : State d ≃ State d) (flip : State d → Bool) :
    MeasurePreserving (fun bits : State d → Bool => fun a =>
      if flip a then !(bits (e a)) else bits (e a)) (commonSignLaw d) (commonSignLaw d) := by
  let μ := uniformOn (Set.univ : Set Bool)
  let σ (a : State d) (b : Bool) := if flip a then !b else b
  let R (bits : State d → Bool) := bits ∘ e
  let F (bits : State d → Bool) := fun a => σ a (bits a)
  have hR : MeasurePreserving R (commonSignLaw d) (commonSignLaw d) := by
    refine ⟨measurable_pi_iff.mpr fun a => measurable_pi_apply (e a),?_⟩
    have he : R = (MeasurableEquiv.piCongrLeft (fun _ : State d => Bool) e.symm :
        (State d → Bool) ≃ᵐ (State d → Bool)) := by
      funext bits a
      symm
      change (MeasurableEquiv.piCongrLeft (fun _ : State d => Bool) e.symm) bits a = bits (e a)
      have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => Bool) bits (e a)
      rw [Equiv.symm_apply_apply] at h
      exact h
    rw [he]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : State d => μ) e.symm
  have hF : MeasurePreserving F (commonSignLaw d) (commonSignLaw d) := by
    have hσ (a : State d) : Measurable (σ a) := measurable_of_countable _
    refine ⟨measurable_pi_iff.mpr fun a => (hσ a).comp (measurable_pi_apply a),?_⟩
    unfold commonSignLaw
    rw [Measure.infinitePi_map_pi _ hσ]
    exact congrArg Measure.infinitePi (funext fun a => map_boolUniform_flip (flip a))
  exact hF.comp hR

noncomputable instance finitePathSigns (V : CutVolume d) (ω : Environment d) :
    Fintype (V.PathSigns ω) :=
  Fintype.ofInjective (fun s => s.forward) (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)

instance pathSignsMeasurableSpace (V : CutVolume d) (ω : Environment d) :
    MeasurableSpace (V.PathSigns ω) := ⊤

instance pathSignsMeasurableSingleton (V : CutVolume d) (ω : Environment d) :
    MeasurableSingletonClass (V.PathSigns ω) := ⟨fun _ => trivial⟩

/-- The finite law of the full path orientation is uniform. This
form does not depend on how the physical terminal rank selects one
member of each reversely oriented pair. -/
theorem sharedPhysicalPathSigns_map_uniform (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    (commonSignLaw d).map (sharedPhysicalPathSigns V ω rank hr) =
      uniformOn (Set.univ : Set (V.PathSigns ω)) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let F := sharedPhysicalPathSigns V ω rank hr
  have hF : Measurable F :=
    measurable_to_countable' fun s => measurableSet_sharedPhysicalPathSigns V ω rank hr s
  let μ := (commonSignLaw d).map F
  let c := ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card (commonPathRep V ω rank)
  have hAtom (s : V.PathSigns ω) : μ {s} = c := by
    rw [Measure.map_apply hF (measurableSet_singleton s)]
    exact sharedPhysicalPathSigns_atom V ω rank hr s
  have hsum := sum_measure_preimage_singleton (μ := commonSignLaw d)
    (Finset.univ : Finset (V.PathSigns ω)) (f := F) (fun s _ => hF (measurableSet_singleton s))
  have htotal : (Fintype.card (V.PathSigns ω) : ℝ≥0∞) * c = 1 := by
    have hPreAtom (s : V.PathSigns ω) : commonSignLaw d (F ⁻¹' {s}) = c := by
      rw [← Measure.map_apply hF (measurableSet_singleton s)]
      exact hAtom s
    simpa only [hPreAtom,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.coe_univ,
      Set.preimage_univ,measure_univ] using hsum
  apply Measure.ext_of_singleton
  intro s
  let N : ℝ≥0∞ := Fintype.card (V.PathSigns ω)
  have hN : N ≠ 0 := by
    let _ : Nonempty (V.PathSigns ω) := ⟨F (fun _ => false)⟩
    change (↑(Fintype.card (V.PathSigns ω)) : ℝ≥0∞) ≠ 0
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V.PathSigns ω)).ne'
  rw [hAtom,uniformOn_univ,Measure.count_singleton,one_div]
  change c = N⁻¹
  calc
    c = N⁻¹ * (N * c) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _),one_mul]
    _ = _ := by rw [htotal,mul_one]

private theorem pathSigns_ext {V : CutVolume d} {ω : Environment d} {s t : V.PathSigns ω}
    (h : s.forward = t.forward) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- A bijection of finite oriented terminal paths preserving reversal
transports complete physical sign outcomes. -/
def pathSignsTransport {V U : CutVolume d} {ω η : Environment d}
    (J : V.Jump ω ∅ ≃ U.Jump η ∅)
    (hJ : Function.Semiconj J (V.reverseJump ω ∅) (U.reverseJump η ∅)) :
    V.PathSigns ω ≃ U.PathSigns η where
  toFun s :=
    { forward := s.forward ∘ J.symm
      opposite_forward := fun e => by
        have he : J.symm (U.reverseJump η ∅ e) = V.reverseJump ω ∅ (J.symm e) := by
          apply J.injective
          rw [Equiv.apply_symm_apply,hJ,Equiv.apply_symm_apply]
        change s.forward (J.symm (U.reverseJump η ∅ e)) = !s.forward (J.symm e)
        rw [he,s.opposite_forward] }
  invFun s :=
    { forward := s.forward ∘ J
      opposite_forward := fun e => by
        change s.forward (J (V.reverseJump ω ∅ e)) = !s.forward (J e)
        rw [hJ,s.opposite_forward] }
  left_inv s := by
    apply pathSigns_ext
    funext e
    exact congrArg s.forward (J.symm_apply_apply e)
  right_inv s := by
    apply pathSigns_ext
    funext e
    exact congrArg s.forward (J.apply_symm_apply e)

/-- The law of fair physical signs is invariant under the actual path
bijection, even when the terminal rank changes its representative.
This equality concerns full sign outcomes, jointly over all paths. -/
theorem commonSignLaw_pathSignsTransport {V U : CutVolume d} {ω η : Environment d}
    (J : V.Jump ω ∅ ≃ U.Jump η ∅)
    (hJ : Function.Semiconj J (V.reverseJump ω ∅) (U.reverseJump η ∅))
    (r r' : State d → ℕ) (hr : Function.Injective r) (hr' : Function.Injective r') :
    (commonSignLaw d).map (pathSignsTransport J hJ ∘ sharedPhysicalPathSigns V ω r hr) =
      (commonSignLaw d).map (sharedPhysicalPathSigns U η r' hr') := by
  let E := pathSignsTransport J hJ
  let S := sharedPhysicalPathSigns V ω r hr
  have hS : Measurable S :=
    measurable_to_countable' fun s => measurableSet_sharedPhysicalPathSigns V ω r hr s
  have hE : Measurable E := measurable_of_countable _
  change (commonSignLaw d).map (E ∘ S) = _
  rw [← Measure.map_map hE hS,sharedPhysicalPathSigns_map_uniform,sharedPhysicalPathSigns_map_uniform]
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.map_apply hE (measurableSet_singleton s)]
  rw [show E ⁻¹' {s} = {E.symm s} by ext; simp [Equiv.eq_symm_apply]]
  simp only [uniformOn_univ,Measure.count_singleton,Fintype.card_congr E]

/-- The sign transport holds after adjoining both original independent
walk tapes. Neither tape is reindexed or shared with the other. -/
theorem jointWalkTapes_pathSignsTransport {V U : CutVolume d} {ω η : Environment d}
    (J : V.Jump ω ∅ ≃ U.Jump η ∅)
    (hJ : Function.Semiconj J (V.reverseJump ω ∅) (U.reverseJump η ∅))
    (r r' : State d → ℕ) (hr : Function.Injective r) (hr' : Function.Injective r') :
    (scoreCoinLaw d).map (Prod.map (pathSignsTransport J hJ ∘ sharedPhysicalPathSigns V ω r hr) id) =
      (scoreCoinLaw d).map (Prod.map (sharedPhysicalPathSigns U η r' hr') id) := by
  have hS (W : CutVolume d) (θ : Environment d) (key : State d → ℕ)
      (hk : Function.Injective key) : Measurable (sharedPhysicalPathSigns W θ key hk) :=
    measurable_to_countable' fun s => measurableSet_sharedPhysicalPathSigns W θ key hk s
  unfold scoreCoinLaw
  rw [← Measure.map_prod_map _ _ ((measurable_of_countable (pathSignsTransport J hJ)).comp
      (hS V ω r hr)) measurable_id,← Measure.map_prod_map _ _ (hS U η r' hr') measurable_id,
    commonSignLaw_pathSignsTransport J hJ r r' hr hr']

end LorentzMirror.Homogenization
