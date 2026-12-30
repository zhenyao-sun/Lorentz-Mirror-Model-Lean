module

public import Lorentz.UniqueRay

@[expose] public section

namespace Lorentz.UniqueRay

variable {α : Type*}

/-- A finite path of the given length exists from this state. -/
def CanWalk (R : α → α → Prop) : ℕ → α → Prop
  | 0, _ => True
  | n + 1, a => ∃ b, R a b ∧ CanWalk R n b

theorem CanWalk.of_le {R : α → α → Prop} {m n : ℕ} (hmn : m ≤ n) {a : α}
    (h : CanWalk R n a) : CanWalk R m a := by
  induction m generalizing n a with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b, hab, hb⟩ := h
      exact ⟨b, hab, ih (by omega) hb⟩

private theorem exists_extendible_successor {R : α → α → Prop}
    (hfin : ∀ a, {b | R a b}.Finite) {a : α} (ha : ∀ n, CanWalk R n a) :
    ∃ b, R a b ∧ ∀ n, CanWalk R n b := by
  classical
  by_contra! hn
  let next := (hfin a).toFinset
  have hbound (b : α) (hb : b ∈ next) : ∃ n, ¬ CanWalk R n b :=
    hn b ((hfin a).mem_toFinset.mp hb)
  let bound (b : α) : ℕ := if hb : b ∈ next then Classical.choose (hbound b hb) else 0
  let n := next.sup bound
  obtain ⟨b, hab, hb⟩ := ha (n + 1)
  have hmem : b ∈ next := (hfin a).mem_toFinset.mpr hab
  have hle : bound b ≤ n := Finset.le_sup hmem
  have hnot : ¬ CanWalk R (bound b) b := by
    simpa only [bound, dite_eq_left hmem] using Classical.choose_spec (hbound b hmem)
  exact hnot (CanWalk.of_le hle hb)

/-- Finitely branching extension with arbitrarily long finite paths
produces one infinite continuation. The state can include the finite
set of contacts used so far, so extension constraints are preserved. -/
theorem exists_retention_branch {R : α → α → Prop} (hfin : ∀ a, {b | R a b}.Finite)
    {a : α} (ha : ∀ n, CanWalk R n a) :
    ∃ path : ℕ → α, path 0 = a ∧ ∀ n, R (path n) (path (n + 1)) := by
  let state := {b : α // ∀ n, CanWalk R n b}
  have hnext (x : state) : ∃ y : state, R x.val y.val := by
    obtain ⟨y, hxy, hy⟩ := exists_extendible_successor hfin x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  let next (x : state) : state := Classical.choose (hnext x)
  refine ⟨fun n ↦ (next^[n] ⟨a, ha⟩).val, rfl, fun n ↦ ?_⟩
  change R (next^[n] ⟨a, ha⟩).val (next^[n + 1] ⟨a, ha⟩).val
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (hnext (next^[n] ⟨a, ha⟩))

/-- At each backward continuation, either use the preceding original
bond or skip to the earlier arrival at the current vertex. Both choices
advance strictly into the original past. -/
def PastStep (ω : Config) (e : Dart) (i j : ℤ) : Prop :=
  j = i - 1 ∨ ∃ k < i, (orbit ω e k).tail = (orbit ω e i).tail ∧ j = k - 1

theorem PastStep.lt {ω : Config} {e : Dart} {i j : ℤ} (h : PastStep ω e i j) : j < i := by
  rcases h with rfl | ⟨k, hk, _, rfl⟩ <;> omega

theorem finite_pastStep {ω : Config} {e : Dart} (he : ¬ Periodic ω e) (i : ℤ) :
    {j | PastStep ω e i j}.Finite := by
  have hvisit : {k : ℤ | (orbit ω e k).tail = (orbit ω e i).tail}.Finite := by
    simpa using finite_orbit_visits he {(orbit ω e i).tail}
  refine ((Set.finite_singleton (i - 1)).union (hvisit.image (fun k ↦ k - 1))).subset ?_
  rintro j (hj | ⟨k, _, hvisit, rfl⟩)
  · exact Or.inl hj
  · exact Or.inr ⟨k, hvisit, rfl⟩

theorem retention_indices_decrease {ω : Config} {e : Dart} {path : ℕ → ℤ}
    (hpath : ∀ n, PastStep ω e (path n) (path (n + 1))) (n : ℕ) :
    path n ≤ path 0 - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (hpath n).lt
    omega

open scoped Classical in
noncomputable def addRetentionContact (ω : Config) (e : Dart) (shared : Set Vertex)
    (seen : Finset Vertex) (j : ℤ) : Finset Vertex :=
  let x := (orbit ω e j).tail
  if x ∈ shared then insert x seen else seen

def CountedPastStep (ω : Config) (e : Dart) (shared : Set Vertex) (cap : ℕ)
    (a b : ℤ × Finset Vertex) : Prop :=
  PastStep ω e a.1 b.1 ∧ b.2 = addRetentionContact ω e shared a.2 b.1 ∧ b.2.card ≤ cap

theorem finite_countedPastStep {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (shared : Set Vertex) (cap : ℕ) (a : ℤ × Finset Vertex) :
    {b | CountedPastStep ω e shared cap a b}.Finite := by
  refine ((finite_pastStep he a.1).image
    (fun j ↦ (j, addRetentionContact ω e shared a.2 j))).subset ?_
  rintro ⟨j, seen⟩ ⟨hstep, hseen, _⟩
  exact ⟨j, hstep, Prod.ext rfl hseen.symm⟩

private theorem exists_finset_cover_of_monotone {α : Type*}
    (seen : ℕ → Finset α) (hmono : Monotone seen) (cap : ℕ) (hcap : ∀ n, (seen n).card ≤ cap) :
    ∃ U : Finset α, U.card ≤ cap ∧ ∀ n, seen n ⊆ U := by
  let counts := Set.range fun n ↦ (seen n).card
  have hbdd : BddAbove counts := by
    refine ⟨cap, ?_⟩
    intro y hy
    obtain ⟨n, hn⟩ := (show ∃ n, (seen n).card = y from hy)
    rw [← hn]
    exact hcap n
  have hne : counts.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem hne hbdd
  refine ⟨seen N, hcap N, fun n ↦ ?_⟩
  rcases le_total n N with hle | hle
  · exact hmono hle
  · have hcard : (seen n).card ≤ (seen N).card :=
      (le_csSup hbdd ⟨n, rfl⟩).trans_eq hN.symm
    rw [Finset.eq_of_subset_of_card_le (hmono hle) hcard]

private theorem countedPastStep_contacts {ω : Config} {e : Dart} {shared : Set Vertex}
    {cap : ℕ} {cut : ℤ} {states : ℕ → ℤ × Finset Vertex}
    (hinit : (addRetentionContact ω e shared ∅ cut).card ≤ cap)
    (hzero : states 0 = (cut, addRetentionContact ω e shared ∅ cut))
    (hstep : ∀ n, CountedPastStep ω e shared cap (states n) (states (n + 1))) :
    ∃ U : Finset Vertex, U.card ≤ cap ∧ ∀ n,
      (orbit ω e (states n).1).tail ∈ shared → (orbit ω e (states n).1).tail ∈ U := by
  classical
  have hmono : Monotone (fun n ↦ (states n).2) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [(hstep n).2.1]
    by_cases hx : (orbit ω e (states (n + 1)).1).tail ∈ shared
    · simp [addRetentionContact, hx]
    · simp [addRetentionContact, hx]
  have hcap (n : ℕ) : (states n).2.card ≤ cap := by
    cases n with
    | zero => simpa only [hzero] using hinit
    | succ n => exact (hstep n).2.2
  obtain ⟨U, hU, hcover⟩ := exists_finset_cover_of_monotone _ hmono _ hcap
  refine ⟨U, hU, ?_⟩
  intro n hn
  apply hcover n
  cases n with
  | zero =>
    change (orbit ω e (states 0).1).tail ∈ shared at hn

    rw [hzero] at hn ⊢
    simp [addRetentionContact, hn]
  | succ n => rw [(hstep n).2.1]; simp [addRetentionContact, hn]

/-- A path can retain only finitely many contacts with a prescribed opposite
half if there are arbitrarily long backward prefixes with one common
contact cap. The initial index is included in the contact record. -/
theorem exists_past_retention_with_contact_cap {ω : Config} {e : Dart}
    (he : ¬ Periodic ω e) (shared : Set Vertex) (cap : ℕ) (cut : ℤ)
    (hinit : (addRetentionContact ω e shared ∅ cut).card ≤ cap)
    (hext : ∀ n, CanWalk (CountedPastStep ω e shared cap) n
      (cut, addRetentionContact ω e shared ∅ cut)) :
    ∃ (path : ℕ → ℤ) (U : Finset Vertex), path 0 = cut ∧ U.card ≤ cap ∧
      (∀ n, PastStep ω e (path n) (path (n + 1))) ∧
      (∀ n, (orbit ω e (path n)).tail ∈ shared → (orbit ω e (path n)).tail ∈ U) := by
  classical
  obtain ⟨states, hzero, hstep⟩ := exists_retention_branch (finite_countedPastStep he shared cap) hext
  obtain ⟨U, hU, hcover⟩ := countedPastStep_contacts hinit hzero hstep
  exact ⟨fun n ↦ (states n).1, U, congrArg Prod.fst hzero, hU, fun n ↦ (hstep n).1, hcover⟩

section MeasurableChoice

variable {Ω : Type*} [MeasurableSpace Ω]
variable [Encodable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem measurableSet_canWalk (R : Ω → α → α → Prop)
    (hR : ∀ a b, MeasurableSet {ω | R ω a b}) (n : ℕ) (a : α) :
    MeasurableSet {ω | CanWalk (R ω) n a} := by
  induction n generalizing a with
  | zero => simp [CanWalk]
  | succ n ih =>
    have he : {ω | CanWalk (R ω) (n + 1) a} =
        ⋃ b : α, {ω | R ω a b} ∩ {ω | CanWalk (R ω) n b} := by
      ext ω
      simp [CanWalk]
    rw [he]
    exact MeasurableSet.iUnion fun b ↦ (hR a b).inter (ih b)

omit [MeasurableSingletonClass α] in
theorem exists_measurable_choose (P : Ω → α → Prop)
    (hP : ∀ a, MeasurableSet {ω | P ω a}) (fallback : α) :
    ∃ choose : Ω → α, Measurable choose ∧ ∀ ω, (∃ b, P ω b) → P ω (choose ω) := by
  classical
  let enum (n : ℕ) : α := (Encodable.decode n).getD fallback
  let Q (ω : Ω) (n : ℕ) := P ω (enum n) ∨ (¬∃ b, P ω b) ∧ n = 0
  have hQ (ω : Ω) : ∃ n, Q ω n := by
    by_cases h : ∃ b, P ω b
    · obtain ⟨b, hb⟩ := h
      obtain ⟨n, rfl⟩ := Encodable.surjective_decode_getD α fallback b
      exact ⟨n, Or.inl hb⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  have hQm (n : ℕ) : MeasurableSet {ω | Q ω n} := by
    have hm : MeasurableSet {ω | ∃ b, P ω b} := by
      have he : {ω | ∃ b, P ω b} = ⋃ b : α, {ω | P ω b} := by ext ω; simp
      rw [he]
      exact MeasurableSet.iUnion hP
    by_cases hn : n = 0
    · have he : {ω | Q ω n} = {ω | P ω (enum n)} ∪ {ω | ∃ b, P ω b}ᶜ := by
        ext ω
        simp [Q, hn]
      rw [he]
      exact (hP (enum n)).union hm.compl
    · have he : {ω | Q ω n} = {ω | P ω (enum n)} := by
        ext ω
        simp [Q, hn]
      rw [he]
      exact hP (enum n)
  refine ⟨fun ω ↦ enum (Nat.find (hQ ω)),
    (measurable_of_countable enum).comp (measurable_find hQ hQm), ?_⟩
  intro ω h
  exact (Nat.find_spec (hQ ω)).resolve_right fun he ↦ he.1 h

/-- Select a measurable continuation by enumerating the next states and
choosing the first one with arbitrarily long extensions. -/
theorem exists_measurable_retention_branch (R : Ω → α → α → Prop)
    (hR : ∀ a b, MeasurableSet {ω | R ω a b}) (start : Ω → α) (hm : Measurable start)
    (fallback : α) :
    ∃ path : ℕ → Ω → α, (∀ n, Measurable (path n)) ∧ path 0 = start ∧
      ∀ ω, (∀ a, {b | R ω a b}.Finite) → (∀ n, CanWalk (R ω) n (start ω)) →
        ∀ n, R ω (path n ω) (path (n + 1) ω) := by
  let P (p : Ω × α) (b : α) := R p.1 p.2 b ∧ ∀ n, CanWalk (R p.1) n b
  have hP (b : α) : MeasurableSet {p | P p b} := by
    have he : {p | P p b} =
        ⋃ a : α, Prod.snd ⁻¹' {a} ∩
          Prod.fst ⁻¹' ({ω | R ω a b} ∩ ⋂ n : ℕ, {ω | CanWalk (R ω) n b}) := by
      ext p
      simp [P]
    rw [he]
    exact MeasurableSet.iUnion fun a ↦ ((measurableSet_singleton a).preimage measurable_snd).inter
      (((hR a b).inter (MeasurableSet.iInter fun n ↦ measurableSet_canWalk R hR n b)).preimage
        measurable_fst)
  obtain ⟨next, hnext, hcorrect⟩ := exists_measurable_choose P hP fallback
  let path : ℕ → Ω → α := Nat.rec start (fun _ prev ω ↦ next (ω, prev ω))
  refine ⟨path, ?_, rfl, ?_⟩
  · intro n
    induction n with
    | zero => exact hm
    | succ n ih => exact hnext.comp (measurable_id.prodMk ih)
  · intro ω hfin hex n
    have hwalk (n : ℕ) : ∀ k, CanWalk (R ω) k (path n ω) := by
      induction n with
      | zero => exact hex
      | succ n ih => exact (hcorrect (ω, path n ω) (exists_extendible_successor hfin ih)).2
    exact (hcorrect (ω, path n ω) (exists_extendible_successor hfin (hwalk n))).1

end MeasurableChoice

def futureVertices (ω : Config) (e : Dart) (cut : ℤ) : Set Vertex :=
  {x | ∃ i ≥ cut, (orbit ω e i).tail = x}

theorem measurableSet_mem_futureVertices (e : Dart) (cut : ℤ) (x : Vertex) :
    MeasurableSet {ω | x ∈ futureVertices ω e cut} := by
  have he : {ω | x ∈ futureVertices ω e cut} =
      ⋃ i : ℤ, ⋃ (_ : cut ≤ i), {ω | (orbit ω e i).tail = x} := by
    ext ω
    simp [futureVertices]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_eq_fun ((measurable_of_countable Dart.tail).comp (measurable_orbit e i))
      measurable_const

theorem measurableSet_pastStep (e : Dart) (i j : ℤ) :
    MeasurableSet {ω | PastStep ω e i j} := by
  have he : {ω | PastStep ω e i j} =
      {ω | j = i - 1} ∪ ⋃ k : ℤ, ⋃ (_ : k < i ∧ j = k - 1),
        {ω | (orbit ω e k).tail = (orbit ω e i).tail} := by
    ext ω
    simp only [PastStep, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
    apply or_congr Iff.rfl
    apply exists_congr
    intro k
    tauto
  rw [he]
  apply MeasurableSet.union
  · by_cases h : j = i - 1 <;> simp [h]
  · exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun
        ((measurable_of_countable Dart.tail).comp (measurable_orbit e k))
        ((measurable_of_countable Dart.tail).comp (measurable_orbit e i))

theorem measurableSet_countedPastStep (e : Dart) (shared : Config → Set Vertex) (cap : ℕ)
    (hm : ∀ x, MeasurableSet {ω | x ∈ shared ω}) (s t : ℤ × Finset Vertex) :
    MeasurableSet {ω | CountedPastStep ω e (shared ω) cap s t} := by
  classical
  have he : {ω | CountedPastStep ω e (shared ω) cap s t} =
      {ω | PastStep ω e s.1 t.1} ∩ {ω | t.2.card ≤ cap} ∩
        ⋃ d : Dart, {ω | orbit ω e t.1 = d} ∩
          {ω | t.2 = if d.tail ∈ shared ω then insert d.tail s.2 else s.2} := by
    ext ω
    simp [CountedPastStep, addRetentionContact, and_assoc, and_left_comm]; tauto
  rw [he]
  refine ((measurableSet_pastStep e _ _).inter ?_).inter (MeasurableSet.iUnion fun d ↦ ?_)
  · by_cases h : t.2.card ≤ cap <;> simp [h]
  · refine (measurable_orbit e _ (measurableSet_singleton d)).inter ?_
    have he : {ω | t.2 = if d.tail ∈ shared ω then insert d.tail s.2 else s.2} =
        ({ω | d.tail ∈ shared ω} ∩ {ω | t.2 = insert d.tail s.2}) ∪
          ({ω | d.tail ∈ shared ω}ᶜ ∩ {ω | t.2 = s.2}) := by
      ext ω
      by_cases h : d.tail ∈ shared ω <;> simp [h]
    rw [he]
    refine ((hm d.tail).inter ?_).union ((hm d.tail).compl.inter ?_)
    · by_cases h : t.2 = insert d.tail s.2 <;> simp [h]
    · by_cases h : t.2 = s.2 <;> simp [h]

/-- Once the finite capped retentions have been obtained, choose a
measurable backward retention meeting the original opposite half at
only finitely many vertices. -/
theorem exists_measurable_past_retention (e : Dart) (cut : ℤ) (cap : ℕ) (futureCut : ℤ := 0) :
    ∃ path : ℕ → Config → ℤ, (∀ n, Measurable (path n)) ∧ (∀ ω, path 0 ω = cut) ∧
      ∀ ω : Config, ¬ Periodic ω e →
        (addRetentionContact ω e (futureVertices ω e futureCut) ∅ cut).card ≤ cap →
        (∀ n, CanWalk (CountedPastStep ω e (futureVertices ω e futureCut) cap) n
          (cut, addRetentionContact ω e (futureVertices ω e futureCut) ∅ cut)) →
        (∀ n, PastStep ω e (path n ω) (path (n + 1) ω)) ∧
        ∃ U : Finset Vertex, U.card ≤ cap ∧ ∀ n,
          (orbit ω e (path n ω)).tail ∈ futureVertices ω e futureCut →
            (orbit ω e (path n ω)).tail ∈ U := by
  classical
  let : MeasurableSpace (Finset Vertex) := ⊤
  let : MeasurableSingletonClass (Finset Vertex) := ⟨fun _ ↦ trivial⟩
  let : Encodable (ℤ × Finset Vertex) := Encodable.ofCountable _
  let start (ω : Config) := (cut, addRetentionContact ω e (futureVertices ω e futureCut) ∅ cut)
  have hstart : Measurable start := by
    apply measurable_const.prodMk
    apply measurable_to_countable'
    intro T
    have he : {ω | addRetentionContact ω e (futureVertices ω e futureCut) ∅ cut = T} =
        ⋃ d : Dart, {ω | orbit ω e cut = d} ∩
          {ω | (if d.tail ∈ futureVertices ω e futureCut then {d.tail} else ∅) = T} := by
      ext ω
      simp [addRetentionContact]
    change MeasurableSet {ω | addRetentionContact ω e (futureVertices ω e futureCut) ∅ cut = T}
    rw [he]
    apply MeasurableSet.iUnion
    intro d
    apply (measurable_orbit e cut (measurableSet_singleton d)).inter
    have heq :
        {ω | (if d.tail ∈ futureVertices ω e futureCut then {d.tail} else ∅) = T} =
          ({ω | d.tail ∈ futureVertices ω e futureCut} ∩ {ω | {d.tail} = T}) ∪
            ({ω | d.tail ∈ futureVertices ω e futureCut}ᶜ ∩ {ω | (∅ : Finset Vertex) = T}) := by
      ext ω
      by_cases h : d.tail ∈ futureVertices ω e futureCut <;> simp [h]
    rw [heq]
    have hm := measurableSet_mem_futureVertices e futureCut d.tail
    refine (hm.inter ?_).union (hm.compl.inter ?_)
    · by_cases h : {d.tail} = T <;> simp [h]
    · by_cases h : (∅ : Finset Vertex) = T <;> simp [h]
  obtain ⟨path, hmeas, hzero, hprop⟩ := exists_measurable_retention_branch
    (fun ω ↦ CountedPastStep ω e (futureVertices ω e futureCut) cap)
    (measurableSet_countedPastStep e (fun ω ↦ futureVertices ω e futureCut) cap
      (measurableSet_mem_futureVertices e futureCut)) start hstart (cut, ∅)
  refine ⟨fun n ω ↦ (path n ω).1, fun n ↦ measurable_fst.comp (hmeas n), ?_, ?_⟩
  · intro ω
    change (path 0 ω).1 = cut
    rw [hzero]
  · intro ω he hinit hext
    have h := hprop ω (finite_countedPastStep he _ _) hext
    exact ⟨fun n ↦ (h n).1, countedPastStep_contacts hinit (congrFun hzero ω) h⟩


/-- A finite physical backward walk whose contacts fit in (U) supplies
the corresponding finite extension in the counted retention tree. -/
theorem canWalk_countedPastStep_of_isChain {ω : Config} {e : Dart} {shared : Set Vertex}
    {U : Finset Vertex} {cap : ℕ} (hU : U.card ≤ cap)
    {cut : ℤ} {rest : List ℤ} (hchain : (cut :: rest).IsChain (PastStep ω e))
    (hvisits : ∀ j ∈ cut :: rest, (orbit ω e j).tail ∈ shared → (orbit ω e j).tail ∈ U) :
    CanWalk (CountedPastStep ω e shared cap) rest.length
      (cut, addRetentionContact ω e shared ∅ cut) := by
  classical
  have hinsert {seen : Finset Vertex} {j : ℤ} (hs : seen ⊆ U)
      (hj : (orbit ω e j).tail ∈ shared → (orbit ω e j).tail ∈ U) :
      addRetentionContact ω e shared seen j ⊆ U := by
    unfold addRetentionContact
    by_cases h : (orbit ω e j).tail ∈ shared
    · rw [ite_eq_left h]
      exact Finset.insert_subset_iff.mpr ⟨hj h, hs⟩
    · simpa [h] using hs
  have h (seen : Finset Vertex) (hseen : seen ⊆ U) :
      CanWalk (CountedPastStep ω e shared cap) rest.length (cut, seen) := by
    induction rest generalizing cut seen with
    | nil => trivial
    | cons j tail ih =>
      obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hchain
      have hj : addRetentionContact ω e shared seen j ⊆ U :=
        hinsert hseen (hvisits j (by simp))
      refine ⟨(j, addRetentionContact ω e shared seen j),
        ⟨hstep, rfl, (Finset.card_le_card hj).trans hU⟩, ?_⟩
      exact ih htail (fun t ht ↦ hvisits t (List.mem_cons_of_mem _ ht)) _ hj
  exact h _ (hinsert (Finset.empty_subset U) (hvisits cut (by simp)))

end Lorentz.UniqueRay
