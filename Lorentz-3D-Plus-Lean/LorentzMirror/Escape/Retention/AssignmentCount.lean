import LorentzMirror.Escape.Retention.ReadForestRecord

namespace LorentzMirror.Retention

open ArrowGraph
open scoped Classical BigOperators

noncomputable section

variable {V B : Type*} {A : V → Type*} [Fintype V] [DecidableEq V]
  [∀ v, Fintype (A v)] [Fintype B]
variable {sourceHead : B → Option V} {target : ∀ v, A v → Option V}

private abbrev NetworkWalk (sourceHead : B → Option V) (target : ∀ v, A v → Option V) :=
  (recordGraph sourceHead target).CompleteWalk

private def OrderedAtSources (sourceRank : B → ℕ) (T : NetworkWalk sourceHead target) : Prop :=
  T.arrows.Pairwise fun a b => ∀ s t, a = Sum.inl s → b = Sum.inl t → sourceRank s < sourceRank t

private def RespectsRecord (sourceRank : B → ℕ) (T : NetworkWalk sourceHead target)
    (R : ForestRecords target) : Prop :=
  T.arrows.Pairwise fun a b => (recordGraph sourceHead target).tail a =
    (recordGraph sourceHead target).tail b → recordRank sourceRank R a < recordRank sourceRank R b

private theorem respects_sources {sourceRank : B → ℕ} {T : NetworkWalk sourceHead target}
    {R : ForestRecords target} (h : RespectsRecord sourceRank T R) : OrderedAtSources sourceRank T := by
  refine h.imp (fun {a b} h s t ha hb => ?_)
  subst a b
  exact h rfl

private theorem rank_lt_of_time_lt {sourceRank : B → ℕ} {T : NetworkWalk sourceHead target}
    {R : ForestRecords target} (h : RespectsRecord sourceRank T R)
    {a b : NetworkArrow B A} (htail : (recordGraph sourceHead target).tail a =
      (recordGraph sourceHead target).tail b) (ht : T.time a < T.time b) :
    recordRank sourceRank R a < recordRank sourceRank R b := by
  have hrel := List.pairwise_iff_getElem.mp h _ _ (T.time_lt_length a) (T.time_lt_length b) ht
  simp only [T.at_time] at hrel
  exact hrel htail

private theorem time_lt_of_rank_lt {sourceRank : B → ℕ} {T : NetworkWalk sourceHead target}
    {R : ForestRecords target} (h : RespectsRecord sourceRank T R)
    {a b : NetworkArrow B A} (htail : (recordGraph sourceHead target).tail a =
      (recordGraph sourceHead target).tail b)
    (hr : recordRank sourceRank R a < recordRank sourceRank R b) : T.time a < T.time b := by
  rcases lt_trichotomy (T.time a) (T.time b) with ht | ht | ht
  · exact ht
  · have he := T.time_injective ht
    subst b
    exact (lt_irrefl _ hr).elim
  · exact (lt_asymm hr (rank_lt_of_time_lt h htail.symm ht)).elim

private theorem record_rank_before_last (sourceRank : B → ℕ) (R : ForestRecords target)
    (v : V) (i : Fin (Fintype.card (A v) - 1)) :
    recordRank sourceRank R (.inr ⟨v, (R.2 v i).val⟩) = i.val := by
  simp [recordRank, (R.2 v i).property]

private theorem compatible_records_eq {sourceRank : B → ℕ} {T : NetworkWalk sourceHead target}
    {R S : ForestRecords target} (hr : RespectsRecord sourceRank T R)
    (hs : RespectsRecord sourceRank T S) : R = S := by
  have max_time (R : ForestRecords target) (h : RespectsRecord sourceRank T R) (v : V) (a : A v) :
      exitTime T v a ≤ exitTime T v (R.1.val v) := by
    by_contra! hlt
    have hc := rank_lt_of_time_lt h (a := .inr ⟨v, R.1.val v⟩) (b := .inr ⟨v, a⟩) rfl hlt
    rw [recordRank_last] at hc
    by_cases he : a = R.1.val v
    · subst a
      rw [recordRank_last] at hc
      exact (lt_irrefl _ hc).elim
    · rw [recordRank_of_ne_last _ _ _ he] at hc
      exact (not_lt_of_ge (Fin.isLt _).le hc).elim
  have hf : R.1 = S.1 := Subtype.ext (funext fun v => exitTime_injective T v
    ((max_time S hs v (R.1.val v)).antisymm (max_time R hr v (S.1.val v))))
  rcases R with ⟨r, e⟩
  rcases S with ⟨s, f⟩
  change r = s at hf
  subst s
  congr 1
  funext v
  let orderMap := (e v).trans (f v).symm
  have hmono : StrictMono orderMap := by
    intro i j hij
    have hrank : recordRank sourceRank ⟨r, e⟩ (.inr ⟨v, (e v i).val⟩) <
        recordRank sourceRank ⟨r, e⟩ (.inr ⟨v, (e v j).val⟩) := by
      rw [record_rank_before_last sourceRank ⟨r, e⟩ v i, record_rank_before_last sourceRank ⟨r, e⟩ v j]
      exact hij
    have htail : (recordGraph sourceHead target).tail (.inr ⟨v, (e v i).val⟩) =
        (recordGraph sourceHead target).tail (.inr ⟨v, (e v j).val⟩) := rfl
    have htime := time_lt_of_rank_lt hr htail hrank
    have hsRank := rank_lt_of_time_lt hs htail htime
    rw [recordRank_of_ne_last sourceRank ⟨r, f⟩ v (e v i).property,
      recordRank_of_ne_last sourceRank ⟨r, f⟩ v (e v j).property] at hsRank
    change ((f v).symm (e v i)).val < ((f v).symm (e v j)).val
    exact hsRank
  have hid := hmono.eq_id
  apply Equiv.ext
  intro i
  exact (f v).symm.injective (by simpa [orderMap] using congrFun hid i)

private theorem read_record_compatible (sourceRank : B → ℕ)
    (T : NetworkWalk sourceHead target) (hT : OrderedAtSources sourceRank T)
    (hn : ∀ v, Nonempty (A v)) : RespectsRecord sourceRank T (readForestRecord T hn) := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij heq => ?_
  let a := T.arrows[i]'hi
  let b := T.arrows[j]'hj
  have ht : T.time a < T.time b := by
    change T.time (T.arrows[i]'hi) < T.time (T.arrows[j]'hj)
    rw [T.time_at, T.time_at]
    exact hij
  change recordRank sourceRank (readForestRecord T hn) a < recordRank sourceRank (readForestRecord T hn) b
  change (recordGraph sourceHead target).tail a = (recordGraph sourceHead target).tail b at heq
  cases ha : a with
  | inl s =>
    cases hb : b with
    | inl t => exact List.pairwise_iff_getElem.mp hT i j hi hj hij s t ha hb
    | inr t => rw [ha, hb] at heq; contradiction
  | inr c =>
    obtain ⟨v,c⟩ := c
    cases hb : b with
    | inl t => rw [ha, hb] at heq; contradiction
    | inr d =>
      obtain ⟨w,d⟩ := d
      rw [ha, hb] at heq
      have he : v = w := Option.some.inj heq
      subst w
      exact readForestRecord_rank_strict T hn sourceRank (by simpa only [ha, hb, exitTime] using ht)

private theorem completeWalk_ext {T U : NetworkWalk sourceHead target} (h : T.arrows = U.arrows) : T = U := by
  cases T
  cases U
  cases h
  rfl

/-- Departure records and complete chronological walks with the fixed source
order are equivalent. -/
noncomputable def recordsEquivWalks (sourceHead : B → Option V) (target : ∀ v, A v → Option V)
    (sourceRank : B → ℕ) (hs : Function.Injective sourceRank) (hn : ∀ v, Nonempty (A v))
    (hb : ∀ v, ((recordGraph sourceHead target).outgoing Finset.univ v).card =
      ((recordGraph sourceHead target).incoming Finset.univ v).card) :
    ForestRecords target ≃ {T : NetworkWalk sourceHead target // OrderedAtSources sourceRank T} where
  toFun R := ⟨(record_complete_walk sourceHead sourceRank hs R hb).choose,
    respects_sources ((record_complete_walk sourceHead sourceRank hs R hb).choose_spec)⟩
  invFun T := readForestRecord T.val hn
  left_inv R := compatible_records_eq
    (read_record_compatible sourceRank _ (respects_sources (record_complete_walk sourceHead sourceRank hs R hb).choose_spec) hn)
      (record_complete_walk sourceHead sourceRank hs R hb).choose_spec
  right_inv T := by
    let R := readForestRecord T.val hn
    let U := (record_complete_walk sourceHead sourceRank hs R hb).choose
    have hU : RespectsRecord sourceRank U R :=
      (record_complete_walk sourceHead sourceRank hs R hb).choose_spec
    apply Subtype.ext
    apply completeWalk_ext
    change U.arrows = T.val.arrows
    exact U.walk.eq_of_ordered _ T.val.walk U.nodup T.val.nodup
      (fun a => iff_of_true (U.complete a) (T.val.complete a)) hU
        (read_record_compatible sourceRank T.val T.property hn)

private abbrev AcyclicAssignment (G : ArrowGraph V (NetworkArrow B A)) :=
  {P : G.DirectedAssignment // P.Acyclic G}

/-- Once the source order is fixed, complete chronological walks carry
exactly one full acyclic assignment each. -/
noncomputable def walksEquivAssignments (sourceHead : B → Option V) (target : ∀ v, A v → Option V)
    (sourceRank : B → ℕ) (hs : Function.Injective sourceRank)
    (hb : ((recordGraph sourceHead target).outgoing Finset.univ none).card =
      ((recordGraph sourceHead target).incoming Finset.univ none).card) :
    {T : NetworkWalk sourceHead target // OrderedAtSources sourceRank T} ≃
      AcyclicAssignment (recordGraph sourceHead target) := by
  let G := recordGraph sourceHead target
  let fullRank : NetworkArrow B A → ℕ := Sum.elim sourceRank (fun _ => 0)
  have induce (T : NetworkWalk sourceHead target)
      (hT : OrderedAtSources sourceRank T) :
      T.arrows.Pairwise (fun a b => G.tail a = none → G.tail b = none → fullRank a < fullRank b) := by
    refine hT.imp ?_
    rintro (a | a) (b | b) h ha hb'
    · exact h a b rfl rfl
    · contradiction
    · contradiction
    · contradiction
  let f : {T : NetworkWalk sourceHead target // OrderedAtSources sourceRank T} → AcyclicAssignment G :=
    fun T => ⟨T.val.assignment, T.val.assignment_acyclic⟩
  apply Equiv.ofBijective f
  constructor
  · intro T U h
    apply Subtype.ext
    apply completeWalk_ext
    exact DirectedAssignment.completeWalk_eq_of_same_assignment G T.val U.val
      (congrArg Subtype.val h) fullRank (induce T.val T.property) (induce U.val U.property)
  · intro P
    have hr : ∀ a b, G.tail a = none → G.tail b = none → fullRank a = fullRank b → a = b := by
      rintro (a | a) (b | b) ha hb' h
      · exact congrArg Sum.inl (hs h)
      · contradiction
      · contradiction
      · contradiction
    obtain ⟨T, hT⟩ := P.val.exists_pathGraph_walk G P.property hb fullRank hr
    let U : NetworkWalk sourceHead target :=
      ⟨T.arrows, P.val.pathGraph_walk_project G T.walk, T.nodup, T.complete⟩
    have hU : OrderedAtSources sourceRank U := by
      refine hT.imp fun {a b} h s t ha hb' => ?_
      subst a b
      exact h rfl rfl
    exact ⟨⟨U,hU⟩, Subtype.ext (P.val.completeWalk_assignment_project G T)⟩

/-- The actual finite acyclic assignments are in bijection with last-exit
forest records, including loops, parallel arrows and direct terminal arrows. -/
noncomputable def recordsEquivAssignments (sourceHead : B → Option V) (target : ∀ v, A v → Option V)
    (sourceRank : B → ℕ) (hs : Function.Injective sourceRank) (hn : ∀ v, Nonempty (A v))
    (hb : ∀ v, ((recordGraph sourceHead target).outgoing Finset.univ v).card =
      ((recordGraph sourceHead target).incoming Finset.univ v).card) :
    ForestRecords target ≃ AcyclicAssignment (recordGraph sourceHead target) :=
  (recordsEquivWalks sourceHead target sourceRank hs hn hb).trans
    (walksEquivAssignments sourceHead target sourceRank hs (hb none))

/-- The finite acyclic-assignment count is exactly the outgoing Laplacian
determinant times the factorials of the non-last departures. -/
theorem card_acyclicAssignments (sourceHead : B → Option V) (target : ∀ v, A v → Option V)
    (hn : ∀ v, Nonempty (A v))
    (hb : ∀ v, ((recordGraph sourceHead target).outgoing Finset.univ v).card =
      ((recordGraph sourceHead target).incoming Finset.univ v).card) :
    (Nat.card (AcyclicAssignment (recordGraph sourceHead target)) : ℤ) =
      (exitLaplacian target).det * ∏ x, ((Fintype.card (A x) - 1).factorial : ℤ) := by
  let e := Fintype.equivFin B
  let f : B → ℕ := fun b => (e b).val
  have hf : Function.Injective f := fun a b h => e.injective (Fin.ext h)
  rw [← Nat.card_congr (recordsEquivAssignments sourceHead target f hf hn hb), Nat.card_eq_fintype_card]
  exact card_forestRecords target

end
end LorentzMirror.Retention
