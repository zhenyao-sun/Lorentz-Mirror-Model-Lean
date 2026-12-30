import LorentzMirror.Escape.Retention.ProbePriorRecord
import LorentzMirror.Escape.Retention.PlaneFreshWords

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory BigOperators

variable {d : ℕ} {ι : Type*}

/-- A physical fixed-exterior probe observes these prescribed
departures. The word ends immediately after its last observed
departure, so the last move may kill. -/
def frozenProbeWordEvent (L : ExteriorLinks ι d) (physical : ι → Site d) :
    List (Port d) → Option (ι × Port d) → Set (Environment d)
  | [], _ => Set.univ
  | _::_, none => ∅
  | b::w, some a =>
      {ω | ω (physical a.1) a.2 = b} ∩ frozenProbeWordEvent L physical w (L.move (a.1,b))

/-- Frozen conditional word weight at a prescribed exterior,
evaluating the true local posterior after each observed departure. -/
noncomputable def frozenProbeWordWeight (L : ExteriorLinks ι d) (physical : ι → Site d) (p : ℝ)
    (known : Finset (Site d)) (record : known → Matching d) :
    List (Port d) → List (ProbeAnswer d) → Option (ι × Port d) → ℝ
  | [], _, _ => 1
  | _::_, _, none => 0
  | b::w, answers, some a =>
      let μ := (environmentLaw d p)[|probePriorEvent known record answers]
      probeDepartureVector (μ.map (fun ω : Environment d => ω (physical a.1))) a.2 b *
        frozenProbeWordWeight L physical p known record w (((physical a.1,a.2),b)::answers) (L.move (a.1,b))

/-- The actual frozen word kernel gives the original joint mass of
every finite physical word and prior record. Surviving and killed
last departures both retain their original probability. -/
theorem frozenProbeWordWeight_joint_mass (L : ExteriorLinks ι d) (physical : ι → Site d) (p : ℝ)
    (known : Finset (Site d)) (record : known → Matching d)
    (w : List (Port d)) (answers : List (ProbeAnswer d)) (start : Option (ι × Port d)) :
    ((environmentLaw d p) (probePriorEvent known record answers)).toReal *
      frozenProbeWordWeight L physical p known record w answers start =
      ((environmentLaw d p) (probePriorEvent known record answers ∩
        frozenProbeWordEvent L physical w start)).toReal := by
  induction w generalizing answers start with
  | nil => simp [frozenProbeWordWeight,frozenProbeWordEvent]
  | cons b w ih =>
      cases start with
      | none => simp [frozenProbeWordWeight,frozenProbeWordEvent]
      | some a =>
          simp only [frozenProbeWordWeight,frozenProbeWordEvent,← mul_assoc]
          rw [probePriorEvent_extend_mass p known record answers (physical a.1) a.2 b,ih]
          congr 2
          ext ω
          simp only [probePriorEvent,probeHistoryEvent,Set.mem_inter_iff,Set.mem_setOf_eq,List.forall_mem_cons]
          tauto

/-- A finite physical transcript returns the prescribed word if
and only if the corresponding exact word event occurs. -/
theorem frozenProbeWordEvent_eq_transcript_prefix (L : ExteriorLinks (Site d) d)
    (w : List (Port d)) (start : Option (State d)) (ω : Environment d) :
    ω ∈ frozenProbeWordEvent L id w start ↔
      (probeTranscript L ω (fun _ _ => false) w.length [] start).map Prod.snd = w := by
  have aux (past : List (ProbeAnswer d)) :
      ω ∈ frozenProbeWordEvent L id w start ↔
        (probeTranscript L ω (fun _ _ => false) w.length past start).map Prod.snd = w := by
    induction w generalizing start past with
    | nil => simp [frozenProbeWordEvent,probeTranscript]
    | cons b w ih =>
        cases start with
        | none => simp [frozenProbeWordEvent,probeTranscript]
        | some a =>
            simp only [frozenProbeWordEvent,Set.mem_inter_iff,Set.mem_setOf_eq,
              List.length_cons,probeTranscript,Bool.false_eq_true,ite_false,List.map_cons,
              List.cons.injEq,id_eq]
            constructor
            · rintro ⟨h,hw⟩
              refine ⟨h,?_⟩
              rw [h]
              exact (ih _ _).mp hw
            · rintro ⟨h,hw⟩
              refine ⟨h,?_⟩
              rw [h] at hw
              exact (ih _ _).mpr hw
  exact aux []

end LorentzMirror.Retention
