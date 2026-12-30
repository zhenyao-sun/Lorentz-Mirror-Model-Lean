import LorentzMirror.Escape.Coefficient.Trace
import LorentzMirror.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LorentzMirror.Escape.Coefficient

/-- The cutoff used in the mathematical short-circuit estimate. -/
noncomputable def cutoff (p : ℝ) : ℕ := ⌈(Real.log (1 / p)) ^ 2 / p⌉₊

def shortReturnEvent (hd : 0 < d) (N : ℕ) : Set (Environment d) :=
  {ω | ∃ j ≤ N, j ∈ returnTimes ω (root hd)}

theorem measurableSet_shortReturnEvent (hd : 0 < d) (N : ℕ) :
    MeasurableSet (shortReturnEvent hd N) := by
  have he : shortReturnEvent hd N = ⋃ j : ℕ, ⋃ _ : j ≤ N, ⋃ _ : 0 < j,
      (fun ω : Environment d => stateAt ω (root hd) j) ⁻¹' {root hd} := by
    ext ω
    simp [shortReturnEvent, returnTimes, and_left_comm, and_comm]
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (measurable_stateAt _ _)
      (measurableSet_singleton _)

theorem shortReturnEvent_subset (hd : 0 < d) (N : ℕ) :
    shortReturnEvent hd N ⊆ (escapeEvent hd)ᶜ := by
  rintro ω ⟨j, _, hj, hr⟩ h
  exact h j hj hr

noncomputable def shortReturnProbability (hd : 0 < d) (p : ℝ) : ℝ :=
  (environmentLaw d p (shortReturnEvent hd (cutoff p))).toReal

/-- A finite word specifies velocities up to and including the final outgoing
velocity, which is needed to test return of the full directed state. -/
def wordVelocity {N : ℕ} (v : Fin (N + 1) → Port d) (j : ℕ) : Port d :=
  v ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem wordVelocity_eq {N : ℕ} (v : Fin (N + 1) → Port d) {j : ℕ} (hj : j ≤ N) :
    wordVelocity v j = v ⟨j, Nat.lt_succ_of_le hj⟩ := by simp [wordVelocity, min_eq_left hj]

def wordTrace {N : ℕ} (v : Fin (N + 1) → Port d) (j : ℕ) : State d :=
  (∑ i ∈ Finset.range j, (wordVelocity v i).displacement, wordVelocity v j)

theorem wordTrace_step {N : ℕ} (v : Fin (N + 1) → Port d) (j : ℕ) :
    (wordTrace v (j + 1)).1 = (wordTrace v j).1 + (wordTrace v j).2.displacement :=
  Finset.sum_range_succ _ _

def FirstReturnWord (hd : 0 < d) {N : ℕ} (v : Fin (N + 1) → Port d) : Prop :=
  wordTrace v 0 = root hd ∧ wordTrace v N = root hd ∧
    ∀ j, 0 < j → j < N → wordTrace v j ≠ root hd

theorem disjoint_wordTrace {N : ℕ} {hd : 0 < d} {v w : Fin (N + 1) → Port d}
    (hv : wordTrace v 0 = root hd) (hw : wordTrace w 0 = root hd) (hn : v ≠ w) :
    Disjoint (traceEvent (wordTrace v) N) (traceEvent (wordTrace w) N) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  apply disjoint_traceEvent (hv.trans hw.symm) (Nat.le_of_lt_succ j.isLt)
  intro he
  apply hj
  simpa only [wordTrace, wordVelocity_eq _ (Nat.le_of_lt_succ j.isLt)] using congrArg Prod.snd he

theorem wordTrace_tracks {N : ℕ} (ω : Environment d) (hd : 0 < d) {j : ℕ} (hj : j ≤ N) :
    wordTrace (fun i : Fin (N + 1) => velocity ω hd i) j = stateAt ω (root hd) j := by
  induction j with
  | zero => simp [wordTrace, wordVelocity_eq, velocity, root]
  | succ j ih =>
    apply Prod.ext
    · rw [wordTrace_step, ih (Nat.le_of_succ_le hj), stateAt_succ]
      rfl
    · rw [show (wordTrace (fun i : Fin (N + 1) => velocity ω hd i) (j + 1)).2 =
          wordVelocity (fun i : Fin (N + 1) => velocity ω hd i) (j + 1) by rfl,
        wordVelocity_eq _ hj]
      rfl

def ExactReturnEvent (hd : 0 < d) (N : ℕ) : Set (Environment d) :=
  {ω | stateAt ω (root hd) N = root hd ∧
    ∀ j, 0 < j → j < N → stateAt ω (root hd) j ≠ root hd}

theorem exactReturnEvent_eq_words (hd : 0 < d) (N : ℕ) :
    ExactReturnEvent hd N =
      ⋃ v : {v : Fin (N + 1) → Port d // FirstReturnWord hd v}, traceEvent (wordTrace v.val) N := by
  ext ω
  constructor
  · intro h
    let v : Fin (N + 1) → Port d := fun j => velocity ω hd j
    have hv : FirstReturnWord hd v := by
      refine ⟨?_, ?_, fun j hj hN => ?_⟩
      · rw [wordTrace_tracks ω hd (Nat.zero_le N), stateAt_zero]
      · rw [wordTrace_tracks ω hd le_rfl]
        exact h.1
      · rw [wordTrace_tracks ω hd hN.le]
        exact h.2 j hj hN
    refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ?_⟩
    intro j hj
    rw [hv.1]
    exact (wordTrace_tracks ω hd hj).symm
  · intro h
    obtain ⟨⟨v, hv⟩, hω⟩ := Set.mem_iUnion.mp h
    change ω ∈ traceEvent (wordTrace v) N at hω
    have htrack (j : ℕ) (hj : j ≤ N) :
        stateAt ω (root hd) j = wordTrace v j := hv.1 ▸ hω j hj
    exact ⟨(htrack _ le_rfl).trans hv.2.1, fun j hj hN =>
      fun he => hv.2.2 j hj hN ((htrack j hN.le).symm.trans he)⟩

theorem traceEvent_measurable {s : ℕ → State d} {N : ℕ} :
    MeasurableSet (traceEvent s N) := by
  have he : traceEvent s N =
      ⋂ j : ℕ, ⋂ _ : j ≤ N, (fun ω : Environment d => stateAt ω (s 0) j) ⁻¹' {s j} := by
    ext ω
    simp [traceEvent]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurable_stateAt _ j) (measurableSet_singleton _)

/-- Exact finite enumeration of first directed returns at a positive time,
with no restriction yet on the shapes of the contributing words. -/
theorem exactReturnEvent_measure (hd : 0 < d) (p : ℝ) (N : ℕ) :
    environmentLaw d p (ExactReturnEvent hd N) =
      ∑' v : {v : Fin (N + 1) → Port d // FirstReturnWord hd v},
        ∏ x ∈ arrivalSites (wordTrace v.val) N,
          siteLaw d p (localConnections (wordTrace v.val) N x) := by
  classical
  rw [exactReturnEvent_eq_words hd, measure_iUnion ?_ (fun _ => traceEvent_measurable)]
  · congr with v
    exact traceEvent_measure p _ N (fun j _ => wordTrace_step v.val j)
  · intro v w h
    exact disjoint_wordTrace v.property.1 w.property.1 fun he => h (Subtype.ext he)

end LorentzMirror.Escape.Coefficient
