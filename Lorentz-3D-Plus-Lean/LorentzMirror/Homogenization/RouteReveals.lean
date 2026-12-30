import LorentzMirror.Homogenization.RevealHistory
import Mathlib.Data.Fintype.Vector

open scoped Classical
open MeasureTheory ProbabilityTheory

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention Function

/-- Arrow label at a given step in an assignment trace, padded by absence
after the terminal arrow has been reached. -/
def traceLabel {E : Type*} (next : E → Option E) (source : E) : ℕ → Option E
  | 0 => some source
  | n + 1 => (traceLabel next source n).bind next

theorem traceLabel_succ_of_next {E : Type*} {next : E → Option E}
    {a b : E} (h : next a = some b) (n : ℕ) :
    traceLabel next a (n + 1) = traceLabel next b n := by
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg (fun p => p.bind next) ih

theorem traceLabel_eq_iterate {E : Type*} (next : E → Option E) (source : E) (n : ℕ) :
    traceLabel next source n = (fun a : Option E => a.bind next)^[n] (some source) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', traceLabel, ih]

theorem traceLabel_none_of_le {E : Type*} {next : E → Option E} {a : E} {n m : ℕ}
    (h : traceLabel next a n = none) (hle : n ≤ m) : traceLabel next a m = none := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => simp [traceLabel, ih]

/-- The observed sequence of departures, recorded in original labels
and padded after the end of the actual route. -/
def tracePrefix {E : Type*} (next : E → Option E) (source : E) :
    ℕ → List (Option E)
  | 0 => []
  | n + 1 => (tracePrefix next source n).concat (traceLabel next source (n + 1))

@[simp] theorem tracePrefix_length {E : Type*} (next : E → Option E)
    (source : E) (n : ℕ) : (tracePrefix next source n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tracePrefix, ih]

theorem tracePrefix_take {E : Type*} (next : E → Option E) (source : E)
    {n m : ℕ} (hle : n ≤ m) :
    (tracePrefix next source m).take n = tracePrefix next source n := by
  induction m, hle using Nat.le_induction with
  | base => simp [tracePrefix_length]
  | succ m hm ih =>
    rw [tracePrefix, List.concat_eq_append, List.take_append_of_le_length, ih]
    exact (tracePrefix_length next source m).symm ▸ hm

/-- A route that has stopped has only absence markers at later queries. -/
theorem tracePrefix_eq_of_stopped {E : Type*} {next next' : E → Option E}
    (source : E) {n m : ℕ} (hle : n ≤ m)
    (he : tracePrefix next source n = tracePrefix next' source n)
    (h : traceLabel next source (n + 1) = none)
    (h' : traceLabel next' source (n + 1) = none) :
    tracePrefix next source m = tracePrefix next' source m := by
  induction m, hle using Nat.le_induction with
  | base => exact he
  | succ m hm ih =>
    simp only [tracePrefix, ih, traceLabel_none_of_le h (Nat.succ_le_succ hm),
      traceLabel_none_of_le h' (Nat.succ_le_succ hm)]

/-- The trace history lives in a finite observation type for each
finite depth, regardless of whether the first route has already ended. -/
def traceHistory {E : Type*} (next : E → Option E) (source : E) (n : ℕ) :
    List.Vector (Option E) n :=
  ⟨tracePrefix next source n, tracePrefix_length next source n⟩

def forgetTraceHistory {E : Type*} {n m : ℕ} (hle : n ≤ m)
    (v : List.Vector (Option E) m) : List.Vector (Option E) n :=
  ⟨v.val.take n, by simp [List.length_take, v.property, Nat.min_eq_left hle]⟩

theorem forgetTraceHistory_traceHistory {E : Type*} (next : E → Option E) (source : E)
    {n m : ℕ} (hle : n ≤ m) :
    forgetTraceHistory hle (traceHistory next source m) = traceHistory next source n :=
  Subtype.ext (tracePrefix_take next source hle)

namespace RevealHistory

universe u v

variable {V : Type u} {E F : Type v} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {G : ArrowGraph V E} {H : ArrowGraph V F}

private theorem projection_advance_next (s : H.Arrival) (e : H.Departure)
    (hs : H.tail s.val = none) (he : H.tail e.val = H.head s.val)
    (P : H.AcyclicAssignments) (hp : P.val.pair s = e)
    (a : {a : F // a ≠ s.val}) :
    let J := H.advanceGraph s.val e.val
    let Q := H.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
    (Q.val.next J a).map Subtype.val = P.val.next H a.val := by
  dsimp only
  change (((H.advanceAssignmentEquiv s e hs he) ⟨P.val,hp⟩).next
    (H.advanceGraph s.val e.val) a).map Subtype.val = _
  rw [H.advanceAssignment_next s e hs he]
  cases h : P.val.next H a.val with
  | none => rfl
  | some b =>
    have hb : b ≠ s.val := by
      intro hbs
      rw [hbs, ArrowGraph.DirectedAssignment.next] at h
      split at h
      · contradiction
      · exact (P.val.pair _).property (by rw [Option.some.inj h, hs])
    rw [keepArrow_some hb]
    rfl

/-- Deletion of a used source does not alter subsequent steps of any
surviving trajectory when read in the previous arrow labels. -/
theorem projection_advance_traceLabel (s : H.Arrival) (e : H.Departure)
    (hs : H.tail s.val = none) (he : H.tail e.val = H.head s.val)
    (P : H.AcyclicAssignments) (hp : P.val.pair s = e)
    (a : {a : F // a ≠ s.val}) (n : ℕ) :
    let J := H.advanceGraph s.val e.val
    let Q := H.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
    (traceLabel (Q.val.next J) a n).map Subtype.val =
      traceLabel (P.val.next H) a.val n := by
  let J := H.advanceGraph s.val e.val
  let Q := H.advanceAcyclicEquiv s e hs he ⟨P.val, hp, P.property⟩
  let new := Q.val.next J
  let old := P.val.next H
  change (traceLabel new a n).map Subtype.val = traceLabel old a.val n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [traceLabel, traceLabel, ← ih]
    cases hh : traceLabel new a n with
    | none => rfl
    | some b => exact projection_advance_next s e hs he P hp b

/-- Number of real departure queries made so far. Padding after a
terminal arrival never adds a query. -/
noncomputable def queryCount (r : RevealHistory G H) : ℕ := by
  induction r with
  | nil => exact 0
  | step _ _ _ _ _ n => exact n + 1

/-- The current arrow if all recorded queries follow one given entrance.
An observation off that route gives no current arrow. -/
noncomputable def firstCurrent (r : RevealHistory G H) : E → Option F := by
  induction r with
  | nil => exact some
  | step pre s e hs _ prior =>
    exact fun a => if prior a = some s.val then some ⟨e.val, fun h => e.property (h ▸ hs)⟩ else none

/-- The residual first-route trajectory is exactly the original
trajectory shifted by the number of completed queries. -/
theorem Replays.traceLabel_along {r : RevealHistory G H} {P Q} (h : r.Replays P Q)
    {source : E} {a : F} (path : r.firstCurrent source = some a) (n : ℕ) :
    (traceLabel (Q.val.next H) a n).map r.labelEmbedding =
      traceLabel (P.val.next G) source (r.queryCount + n) := by
  induction h generalizing n with
  | nil P =>
    change some source = some a at path
    cases Option.some.inj path
    change (traceLabel (P.val.next G) source n).map id = traceLabel (P.val.next G) source (0 + n)
    simp
  | @step _ _ J pre P Q s e hs he hist hp ih =>
    let e' : {a // a ≠ s.val} := ⟨e.val, fun h => e.property (h ▸ hs)⟩
    change (if pre.firstCurrent source = some s.val then some e' else none) = some a at path
    split at path
    · rename_i hpre
      obtain rfl := Option.some.inj path
      have hproj := projection_advance_traceLabel s e hs he Q hp e' n
      have hnext : Q.val.next J s.val = some e.val := by
        unfold ArrowGraph.DirectedAssignment.next
        split
        · rename_i h
          exact (s.property h).elim
        · exact congrArg (fun a : J.Departure => some a.val) hp
      change (traceLabel _ e' n).map (pre.labelEmbedding ∘ Subtype.val) =
        traceLabel (P.val.next G) source (pre.queryCount + 1 + n)
      rw [← Option.map_map, hproj, ← traceLabel_succ_of_next hnext, ih hpre (n + 1)]
      congr 1
      omega
    · contradiction

/-- Once the first route is replayed, a terminal reached from its
current source is the original first terminal. -/
theorem Replays.endsAt_first {r : RevealHistory G H} {P Q} (h : r.Replays P Q)
    {source : E} {a b : F} (path : r.firstCurrent source = some a)
    (hEnd : EndsAt (Q.val.next H) a b) :
    EndsAt (P.val.next G) source (r.labelEmbedding b) := by
  induction h with
  | nil P =>
    change some source = some a at path
    cases Option.some.inj path
    exact hEnd
  | @step _ _ J pre P Q s e hs he hist hp ih =>
    let e' : {a // a ≠ s.val} := ⟨e.val, fun h => e.property (h ▸ hs)⟩
    change (if pre.firstCurrent source = some s.val then some e' else none) = some a at path
    split at path
    · rename_i hpre
      obtain rfl := Option.some.inj path
      have hnext : Q.val.next J s.val = some e.val := by
        unfold ArrowGraph.DirectedAssignment.next
        split
        · rename_i h
          exact (s.property h).elim
        · exact congrArg (fun a : J.Departure => some a.val) hp
      exact ih hpre (.step hnext ((advance_endsAt_iff s e hs he Q hp e' b).mp hEnd))
    · contradiction

/-- Realize every nonempty part of the actual first trajectory by a
recorded reveal history. Its current label is always a residual source. -/
theorem exists_replay_of_traceLabel (P : G.AcyclicAssignments)
    (source : E) (hs : G.tail source = none) (n : ℕ)
    (h : traceLabel (P.val.next G) source n ≠ none) :
    ∃ (F : Type v) (inst : DecidableEq F) (H : ArrowGraph V F)
      (r : @RevealHistory V _ E _ G F inst H) (Q : H.AcyclicAssignments) (a : F),
      r.Replays P Q ∧ r.queryCount = n ∧ r.firstCurrent source = some a ∧ H.tail a = none := by
  induction n with
  | zero =>
    exact ⟨E, inferInstance, G, .nil, P, source, .nil P, rfl, rfl, hs⟩
  | succ n ih =>
    have hn : traceLabel (P.val.next G) source n ≠ none := fun he => h (by simp [traceLabel, he])
    obtain ⟨F, inst, H, r, Q, a, hQ, hCount, hCurrent, hSource⟩ := ih hn
    let : DecidableEq F := inst
    have hActive : H.head a ≠ none := by
      intro hHead
      have htrace := hQ.traceLabel_along hCurrent 1
      rw [hCount] at htrace
      have hNext : Q.val.next H a = none := by simp [ArrowGraph.DirectedAssignment.next, hHead]
      have hnone : traceLabel (Q.val.next H) a 1 = none := hNext
      rw [hnone, Option.map_none] at htrace
      exact h htrace.symm
    let a₀ : H.Arrival := ⟨a,hActive⟩
    let e := Q.val.pair a₀
    let same := Q.val.atVertex a₀
    let next := H.advanceGraph a e.val
    let r' := r.step a₀ e hSource same
    let Q' := H.advanceAcyclicEquiv a₀ e hSource same ⟨Q.val, rfl, Q.property⟩
    let a' : {b : F // b ≠ a} := ⟨e.val, fun he => e.property (he ▸ hSource)⟩
    have hCount' : r'.queryCount = n + 1 := congrArg (· + 1) hCount
    have hCurrent' : r'.firstCurrent source = some a' := by
      change (if r.firstCurrent source = some a then some a' else none) = some a'
      simp [hCurrent]
    exact ⟨_, inferInstance, next, r', Q', a',
      .step r P Q a₀ e hSource same hQ rfl, hCount', hCurrent',
      by simp [next, ArrowGraph.advanceGraph, a']⟩

/-- The list of departures already queried, projected into the labels
used by the original physical sample. -/
noncomputable def recordedPrefix (r : RevealHistory G H) : List (Option E) := by
  induction r with
  | nil => exact []
  | step pre _ e _ _ observed =>
    exact observed.concat (some (pre.labelEmbedding e.val))

/-- A concrete prefix fiber is precisely the image of the acyclic
assignments of its residual graph. No additional observations are made by
the typed replay representation. -/
theorem exists_replays_iff_tracePrefix (r : RevealHistory G H) (P : G.AcyclicAssignments)
    (source : E) (path : r.firstCurrent source ≠ none) :
    (∃ Q, r.Replays P Q) ↔
      tracePrefix (P.val.next G) source r.queryCount = r.recordedPrefix := by
  induction r with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨P, .nil P⟩⟩
  | @step _ _ J pre s e hs he ih =>
    let eq := J.advanceAcyclicEquiv s e hs he
    have hpre : pre.firstCurrent source = some s.val := by
      by_contra h
      apply path
      change (if pre.firstCurrent source = some s.val then _ else none) = none
      simp [h]
    have pPre : pre.firstCurrent source ≠ none := by simp [hpre]
    have hNext (Q : J.AcyclicAssignments) (hQ : pre.Replays P Q) :
        (Q.val.next J s.val).map pre.labelEmbedding =
          traceLabel (P.val.next G) source (pre.queryCount + 1) :=
      hQ.traceLabel_along hpre 1
    change (∃ Q, (pre.step s e hs he).Replays P Q) ↔
      ((tracePrefix (P.val.next G) source pre.queryCount).concat
        (traceLabel (P.val.next G) source (pre.queryCount + 1))) =
        pre.recordedPrefix.concat (some (pre.labelEmbedding e.val))
    rw [List.concat_inj, ← ih pPre]
    constructor
    · rintro ⟨Q, hQ⟩
      let R := eq.symm Q
      let A : J.AcyclicAssignments := ⟨R.val,R.property.2⟩
      have hP : pre.restore A = P := by
        change (pre.step s e hs he).restore Q = P
        exact restore_eq_of_replays hQ
      have hReplay : pre.Replays P A := (pre.replays_iff_restore P A).mpr hP
      refine ⟨⟨A,hReplay⟩, (hNext A hReplay).symm.trans ?_⟩
      have hn : A.val.next J s.val = some e.val := by
        unfold ArrowGraph.DirectedAssignment.next
        split
        · rename_i h
          exact (s.property h).elim
        · exact congrArg (fun a : J.Departure => some a.val) R.property.1
      rw [hn]
      rfl
    · rintro ⟨⟨Q,hQ⟩, hTail⟩
      have hMapped := (hNext Q hQ).trans hTail
      have hn : Q.val.next J s.val = some e.val :=
        Option.map_injective pre.labelEmbedding.injective hMapped
      have hp : Q.val.pair s = e := by
        unfold ArrowGraph.DirectedAssignment.next at hn
        split at hn
        · contradiction
        · exact Subtype.ext (Option.some.inj hn)
      exact ⟨eq ⟨Q.val,hp,Q.property⟩, .step pre P Q s e hs he hQ hp⟩

omit [DecidableEq V] [DecidableEq E] in
/-- A different original source cannot be reached at any time on the
first trajectory. -/
theorem traceLabel_ne_other_source (P : G.AcyclicAssignments)
    (source other : E) (hne : source ≠ other) (ht : G.tail other = none) (n : ℕ) :
    traceLabel (P.val.next G) source n ≠ some other := by
  cases n with
  | zero => exact fun h => hne (Option.some.inj h)
  | succ n =>
    rw [traceLabel]
    cases traceLabel (P.val.next G) source n with
    | none => simp
    | some a =>
      change P.val.next G a ≠ some other
      unfold ArrowGraph.DirectedAssignment.next
      split
      · simp
      · intro h
        exact (P.val.pair _).property (by rw [Option.some.inj h, ht])

/-- Revealing the first route never deletes a distinct source; its
physical label remains a source in every residual graph. -/
theorem other_source_survives (r : RevealHistory G H) (P : G.AcyclicAssignments)
    (source other : E) (hne : source ≠ other) (ht : G.tail other = none)
    (path : r.firstCurrent source ≠ none) (hReplay : ∃ Q, r.Replays P Q) :
    ∃ b : F, r.labelEmbedding b = other ∧ H.tail b = none := by
  induction r with
  | nil => exact ⟨other,rfl,ht⟩
  | @step _ _ J pre s e hs he ih =>
    have hpre : pre.firstCurrent source = some s.val := by
      by_contra h
      apply path
      change (if pre.firstCurrent source = some s.val then _ else none) = none
      simp [h]
    obtain ⟨Q, hQ⟩ := hReplay
    let restore := (J.advanceAcyclicEquiv s e hs he).symm Q
    let A : J.AcyclicAssignments := ⟨restore.val,restore.property.2⟩
    have hP : pre.restore A = P := by
      change (pre.step s e hs he).restore Q = P
      exact restore_eq_of_replays hQ
    have hA : pre.Replays P A := (pre.replays_iff_restore P A).mpr hP
    obtain ⟨b, hb, hbSource⟩ := ih (by simp [hpre]) ⟨A,hA⟩
    have hTrace := hA.traceLabel_along hpre 0
    change some (pre.labelEmbedding s.val) = traceLabel (P.val.next G) source (pre.queryCount + 0)
      at hTrace
    have hbne : b ≠ s.val := by
      intro heq
      rw [← heq, hb] at hTrace
      exact traceLabel_ne_other_source P source other hne ht _ hTrace.symm
    let kept : {b : _ // b ≠ s.val} := ⟨b,hbne⟩
    refine ⟨kept, hb, ?_⟩
    simp [ArrowGraph.advanceGraph, kept, hbSource]

omit [DecidableEq V] [DecidableEq E] in
/-- One deterministic horizon suffices to stop the first route for all
assignments in the finite initial posterior. -/
theorem exists_uniform_trace_stop [Fintype G.AcyclicAssignments] (source : E) :
    ∃ N : ℕ, ∀ P : G.AcyclicAssignments, traceLabel (P.val.next G) source N = none := by
  let stop (P : G.AcyclicAssignments) := Nat.find (P.property source)
  refine ⟨Finset.univ.sup stop, fun P => ?_⟩
  apply traceLabel_none_of_le (n := stop P)
  · rw [traceLabel_eq_iterate]
    exact Nat.find_spec (P.property source)
  · exact Finset.le_sup (f := stop) (Finset.mem_univ P)

/-- Once the observation has the end marker, recover the actual paused
residual state just before the first absent arrow. -/
theorem exists_stopped_replay_of_traceLabel (P : G.AcyclicAssignments)
    (source : E) (hs : G.tail source = none) (n : ℕ)
    (h : traceLabel (P.val.next G) source n = none) :
    ∃ (F : Type v) (inst : DecidableEq F) (H : ArrowGraph V F)
      (r : @RevealHistory V _ E _ G F inst H) (Q : H.AcyclicAssignments) (a : F),
      r.Replays P Q ∧ r.queryCount ≤ n ∧ r.firstCurrent source = some a ∧
        H.tail a = none ∧ H.head a = none := by
  let hExists : ∃ m, traceLabel (P.val.next G) source m = none := ⟨n,h⟩
  have hmin := Nat.find_spec hExists
  have hle := Nat.find_min' hExists h
  cases hk : Nat.find hExists with
  | zero =>
    rw [hk] at hmin
    exact (Option.some_ne_none _ hmin).elim
  | succ k =>
    have hActive : traceLabel (P.val.next G) source k ≠ none := by
      intro he
      have hbad := Nat.find_min' hExists he
      omega
    obtain ⟨F, inst, H, r, Q, a, hQ, hCount, hCurrent, hSource⟩ :=
      exists_replay_of_traceLabel P source hs k hActive
    have hHead : H.head a = none := by
      have hh := hQ.traceLabel_along hCurrent 1
      rw [hCount, ← hk, hmin] at hh
      change (Q.val.next H a).map r.labelEmbedding = none at hh
      by_contra hne
      simp [ArrowGraph.DirectedAssignment.next, hne] at hh
    exact ⟨F, inst, H, r, Q, a, hQ, hCount ▸ (by omega), hCurrent, hSource, hHead⟩

/-- An actual stopped history describes every padded prefix at a later
time, using the same residual-assignment posterior. -/
theorem exists_replays_iff_stopped_tracePrefix (r : RevealHistory G H)
    (P A : G.AcyclicAssignments) (source : E) (a : F)
    (path : r.firstCurrent source = some a) (finish : H.head a = none)
    (hA : ∃ Q, r.Replays A Q) {m : ℕ} (hle : r.queryCount ≤ m) :
    (∃ Q, r.Replays P Q) ↔
      tracePrefix (P.val.next G) source m = tracePrefix (A.val.next G) source m := by
  have hPath : r.firstCurrent source ≠ none := by simp [path]
  let short := r.queryCount
  have hBase := r.exists_replays_iff_tracePrefix A source hPath |>.mp hA
  constructor
  · intro hP
    have hSame := (r.exists_replays_iff_tracePrefix P source hPath |>.mp hP).trans hBase.symm
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨R,hR⟩ := hA
    have hEnd (S : H.AcyclicAssignments) : traceLabel (S.val.next H) a 1 = none := by
      change S.val.next H a = none
      simp [ArrowGraph.DirectedAssignment.next, finish]
    have h₁ := hQ.traceLabel_along path 1
    have h₂ := hR.traceLabel_along path 1
    rw [hEnd Q, Option.map_none] at h₁
    rw [hEnd R, Option.map_none] at h₂
    exact tracePrefix_eq_of_stopped source hle hSame h₁.symm h₂.symm
  · intro h
    have ht := congrArg (List.take short) h
    rw [tracePrefix_take _ _ hle, tracePrefix_take _ _ hle] at ht
    exact (r.exists_replays_iff_tracePrefix P source hPath).mpr (ht.trans hBase)

/-- Finite chronological history fibers can be averaged by enumerating
the residual assignments. -/
noncomputable def replayTraceEquiv (r : RevealHistory G H)
    (A : G.AcyclicAssignments) (source : E) (path : r.firstCurrent source ≠ none)
    (hA : ∃ Q, r.Replays A Q) :
    H.AcyclicAssignments ≃ {P : G.AcyclicAssignments //
      traceHistory (P.val.next G) source r.queryCount =
        traceHistory (A.val.next G) source r.queryCount} := by
  have hBase := (r.exists_replays_iff_tracePrefix A source path).mp hA
  let project (Q : H.AcyclicAssignments) :
      {P : G.AcyclicAssignments // traceHistory (P.val.next G) source r.queryCount =
        traceHistory (A.val.next G) source r.queryCount} :=
    ⟨r.restore Q, Subtype.ext (((r.exists_replays_iff_tracePrefix (r.restore Q) source path).mp
      ⟨Q,r.replays_restore Q⟩).trans hBase.symm)⟩
  refine Equiv.ofBijective project ⟨fun _ _ h => r.restore.injective (congrArg Subtype.val h), ?_⟩
  intro P
  have hTrace := (congrArg Subtype.val P.property).trans hBase
  obtain ⟨Q,hQ⟩ := (r.exists_replays_iff_tracePrefix P.val source path).mpr hTrace
  exact ⟨Q, Subtype.ext (restore_eq_of_replays hQ)⟩

/-- The same equivalence after padding the stopped history to the common
deterministic horizon. -/
noncomputable def replayStoppedTraceEquiv (r : RevealHistory G H)
    (A : G.AcyclicAssignments) (source : E) (a : F)
    (path : r.firstCurrent source = some a) (finish : H.head a = none)
    (hA : ∃ Q, r.Replays A Q) {m : ℕ} (hle : r.queryCount ≤ m) :
    H.AcyclicAssignments ≃ {P : G.AcyclicAssignments //
      traceHistory (P.val.next G) source m = traceHistory (A.val.next G) source m} := by
  let project (Q : H.AcyclicAssignments) :
      {P : G.AcyclicAssignments // traceHistory (P.val.next G) source m =
        traceHistory (A.val.next G) source m} :=
    ⟨r.restore Q, Subtype.ext ((r.exists_replays_iff_stopped_tracePrefix
      (r.restore Q) A source a path finish hA hle).mp ⟨Q,r.replays_restore Q⟩)⟩
  refine Equiv.ofBijective project ⟨fun _ _ h => r.restore.injective (congrArg Subtype.val h), ?_⟩
  intro P
  obtain ⟨Q,hQ⟩ := (r.exists_replays_iff_stopped_tracePrefix P.val A source a path finish hA hle).mpr
    (congrArg Subtype.val P.property)
  exact ⟨Q, Subtype.ext (restore_eq_of_replays hQ)⟩

end RevealHistory

section Physical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  {F : Type} [DecidableEq F] {G : ArrowGraph (Site d) F}
  (r : RevealHistory (B.physicalCompression flags known hW).graph G)
  [Fintype G.AcyclicAssignments]

/-- The actual physical posterior at an active prefix is exactly the
fiber of its finite chronological observation. -/
theorem mem_fairHistoryProfile_iff_tracePrefix (w : FairProfile region cuts)
    (source : (B.physicalCompression flags known hW).Label)
    (path : r.firstCurrent source ≠ none) :
    w ∈ Finset.univ.map (fairHistoryProfile B flags known hW r) ↔
      ∃ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
          B.InactiveCompletions flags known,
        B.compressedFairProfile flags known hW P = w ∧
        tracePrefix (P.1.val.next (B.physicalCompression flags known hW).graph)
          source r.queryCount = r.recordedPrefix := by
  rw [mem_fairHistoryProfile_iff]
  constructor
  · rintro ⟨P, Q, hQ, hw⟩
    exact ⟨P, hw, (r.exists_replays_iff_tracePrefix P.1 source path).mp ⟨Q,hQ⟩⟩
  · rintro ⟨P, hw, hTrace⟩
    obtain ⟨Q,hQ⟩ := (r.exists_replays_iff_tracePrefix P.1 source path).mpr hTrace
    exact ⟨P,Q,hQ,hw⟩

/-- Padding after the end marker does not change the physical
conditioning event. -/
theorem mem_fairHistoryProfile_iff_stopped_trace (w : FairProfile region cuts)
    (source : (B.physicalCompression flags known hW).Label) (a : F)
    (path : r.firstCurrent source = some a) (finish : G.head a = none)
    (A : (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (hA : ∃ Q, r.Replays A Q) {m : ℕ} (hle : r.queryCount ≤ m) :
    w ∈ Finset.univ.map (fairHistoryProfile B flags known hW r) ↔
      ∃ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
          B.InactiveCompletions flags known,
        B.compressedFairProfile flags known hW P = w ∧
        traceHistory (P.1.val.next (B.physicalCompression flags known hW).graph) source m =
          traceHistory (A.val.next (B.physicalCompression flags known hW).graph) source m := by
  rw [mem_fairHistoryProfile_iff]
  constructor
  · rintro ⟨P,Q,hQ,hw⟩
    exact ⟨P,hw,Subtype.ext ((r.exists_replays_iff_stopped_tracePrefix
      P.1 A source a path finish hA hle).mp ⟨Q,hQ⟩)⟩
  · rintro ⟨P,hw,hTrace⟩
    obtain ⟨Q,hQ⟩ := (r.exists_replays_iff_stopped_tracePrefix P.1 A source a path finish hA hle).mpr
      (congrArg Subtype.val hTrace)
    exact ⟨P,Q,hQ,hw⟩

end Physical

end LorentzMirror.Homogenization
