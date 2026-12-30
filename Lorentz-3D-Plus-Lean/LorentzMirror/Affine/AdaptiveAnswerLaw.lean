import LorentzMirror.Affine.JointWindowLaw
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators unitInterval

namespace LorentzMirror.Affine.Adaptive

variable {S : Type*} [DecidableEq S] (query : Query S)

private theorem answer_prefix_report (n : ℕ) (b : Fin n → Bool) :
    (fun z : S ⊕ ℕ → Bool => fun i : Fin n => answer query z i.val) ⁻¹' {b} =
      report query (List.ofFn b) := by
  ext z
  rw [Set.mem_preimage,Set.mem_singleton_iff]
  change _ = _ ↔ history query z (List.ofFn b).length = List.ofFn b
  simp only [List.length_ofFn]
  constructor
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [history_get query z (by simpa using hi),List.getElem_ofFn]
      exact congrFun h ⟨i,by simpa using hi⟩
  · intro h
    funext i
    rw [← history_get query z i.isLt]
    exact (List.getElem_of_eq h _).trans (List.getElem_ofFn _)

theorem measurable_answer_prefix (n : ℕ) :
    Measurable (fun z : S ⊕ ℕ → Bool => fun i : Fin n => answer query z i.val) := by
  apply measurable_to_countable'
  intro b
  rw [answer_prefix_report]
  exact report_measurable query _

theorem answer_prefix_law (n : ℕ) (p : I) :
    (Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true,false,p))).map
      (fun z (i : Fin n) => answer query z i.val) = Measure.pi (fun _ : Fin n => Ber(true,false,p)) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_answer_prefix query n) (measurableSet_singleton b),
    answer_prefix_report,history_probability,Measure.pi_singleton,List.map_ofFn,Fin.prod_ofFn]
  rfl

theorem measurable_answer_stream :
    Measurable (answer query) := by
  apply measurable_pi_iff.2
  intro n
  exact (measurable_pi_apply (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))).comp
    (measurable_answer_prefix query (n+1))

/-- The full ideal answer tape, including all adaptive and fictitious
queries, is i.i.d. The finite-prefix law determines every finite
subcollection of its answers. -/
theorem adaptive_answer_tape_law (p : I) :
    (Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true,false,p))).map (answer query) =
      Measure.infinitePi (fun _ : ℕ => Ber(true,false,p)) := by
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => Ber(true,false,p))).unique
  intro s
  let n := s.sup id + 1
  let pick (i : s) : Fin n :=
    ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hinj : Function.Injective pick := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have hrest : Measurable (s.restrict : (ℕ → Bool) → _) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hproj : Measurable (fun b : Fin n → Bool => fun i : s => b (pick i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (pick i)
  have hp : (Measure.pi (fun _ : Fin n => Ber(true,false,p))).map
      (fun b i => b (pick i)) = Measure.pi (fun _ : s => Ber(true,false,p)) := by
    have h := iid_restrict_map (Ber(true,false,p)) pick hinj
    rw [Measure.infinitePi_eq_pi] at h
    exact h
  rw [Measure.map_map hrest (measurable_answer_stream query)]
  change (Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true,false,p))).map ((fun b : Fin n → Bool => fun i : s => b (pick i)) ∘
    (fun z (i : Fin n) => answer query z i.val)) = _
  rw [← Measure.map_map hproj (measurable_answer_prefix query n),answer_prefix_law,hp]

end LorentzMirror.Affine.Adaptive
