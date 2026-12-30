import LorentzMirror.Affine.SplitRestoration
import LorentzMirror.Escape.Retention.PathMass

open scoped Classical BigOperators

namespace LorentzMirror.Retention

variable {E : Type*} [DecidableEq E]

/-- If gluing closes an entire terminal path, its former terminal basin
is precisely the set of labels that fail to reach a sink after gluing. -/
theorem not_reachesSink_splice_closed_iff {next : E → Option E} {source sink x : E}
    (hsink : next sink = none) (hacyclic : ∀ x, ReachesSink next x)
    (hclosed : EndsAt next source sink) :
    ¬ReachesSink (splice next sink source) x ↔ EndsAt next x sink := by
  have hns : ¬ReachesSink (splice next sink source) sink := by
    intro h
    have hs : ReachesSink (splice next sink source) source :=
      (reachesSink_iff_next (by simp [splice])).1 h
    have hu : ∀ y, ReachesSink (splice next sink source) y := by
      intro y
      obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (hacyclic y)
      by_cases he : z = sink
      · subst z
        obtain ⟨q,hq⟩ := EndsAt.exists_of_reachesSink hs
        exact (hz.splice_through hsink hq).reachesSink
      · exact (hz.splice_away hsink he).reachesSink
    exact (splice_acyclic_iff hsink hacyclic).1 hu hclosed
  constructor
  · intro h
    obtain ⟨y,hy⟩ := EndsAt.exists_of_reachesSink (hacyclic x)
    by_cases he : y = sink
    · exact he ▸ hy
    · exact (h (hy.splice_away hsink he).reachesSink).elim
  · intro hx hreach
    have hprop : ∀ u v, EndsAt next u v →
        ReachesSink (splice next sink source) u → ReachesSink (splice next sink source) v := by
      intro u v huv
      induction huv with
      | terminal _ => exact id
      | @step u w v huw _ ih =>
        intro hreach'
        have hne : u ≠ sink := by
          rintro rfl
          rw [hsink] at huw
          contradiction
        have hstep : splice next sink source u = some w := by
          rw [splice, Function.update_of_ne hne,huw]
        exact ih ((reachesSink_iff_next hstep).1 hreach')
    exact hns (hprop x sink hx hreach)

/-- A two-vertex split connection closes a circuit after restoring both
forced pairings precisely when the second pair of split terminals is
also connected. First restoring the other split vertex is acyclic. -/
theorem double_splice_cyclic_iff {next : E → Option E} {a b c d : E}
    (hb : next b = none) (hd : next d = none) (hbd : b ≠ d)
    (hacyc : ∀ x, ReachesSink next x) (hab : EndsAt next a b)
    (hcb : ¬ EndsAt next c b) :
    ¬(∀ x, ReachesSink (splice (splice next d a) b c) x) ↔ EndsAt next c d := by
  have hacyc₁ : ∀ x, ReachesSink (splice next d a) x :=
    (splice_acyclic_iff hd hacyc).2 (fun h => hbd (hab.unique h))
  have hb₁ : splice next d a b = none := by rw [splice,Function.update_of_ne hbd,hb]
  have hpath : EndsAt (splice next d a) c b ↔ EndsAt next c d := by
    refine ⟨?_,fun h => h.splice_through hd (hab.splice_away hd hbd)⟩
    intro h
    obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (hacyc c)
    by_cases he : z = d
    · exact he ▸ hz
    · exact (hcb ((h.unique (hz.splice_away hd he)).symm ▸ hz)).elim
  rw [splice_acyclic_iff hb₁ hacyc₁, not_not, hpath]

/-- Both individual splices preserve acyclicity, while their union
closes a circuit, exactly when the two terminal segments cross-connect. -/
theorem single_splices_acyclic_double_cyclic_iff
    {next : E → Option E} {a b c d : E}
    (hb : next b = none) (hd : next d = none) (hbd : b ≠ d)
    (hacyc : ∀ x, ReachesSink next x) :
    ((∀ x, ReachesSink (splice next d a) x) ∧ (∀ x, ReachesSink (splice next b c) x) ∧
      ¬(∀ x, ReachesSink (splice (splice next d a) b c) x)) ↔
      EndsAt next a b ∧ EndsAt next c d := by
  have hb₁ : splice next d a b = none := by rw [splice,Function.update_of_ne hbd,hb]
  constructor
  · rintro ⟨h₁,h₂,hcyc⟩
    have hp : EndsAt (splice next d a) c b := by
      simpa only [splice_acyclic_iff hb₁ h₁,not_not] using hcyc
    obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (hacyc c)
    have hcd : z = d := by
      by_contra hn
      exact (splice_acyclic_iff hb hacyc).1 h₂ ((hp.unique (hz.splice_away hd hn)).symm ▸ hz)
    have hcd' : EndsAt next c d := hcd ▸ hz
    obtain ⟨y,hy⟩ := EndsAt.exists_of_reachesSink (hacyc a)
    have hyd : y ≠ d := fun he => (splice_acyclic_iff hd hacyc).1 h₁ (he ▸ hy)
    exact ⟨(hp.unique (hcd'.splice_through hd (hy.splice_away hd hyd))).symm ▸ hy,hcd'⟩
  · rintro ⟨hab,hcd⟩
    have h₁ := (splice_acyclic_iff hd hacyc).2 (fun h => hbd (hab.unique h))
    have h₂ := (splice_acyclic_iff hb hacyc).2 (fun h => hbd (h.unique hcd))
    refine ⟨h₁,h₂,fun h => ?_⟩
    exact (splice_acyclic_iff hb₁ h₁).1 h (hcd.splice_through hd (hab.splice_away hd hbd))

private theorem acyclic_of_deleting_steps {next new : E → Option E}
    (hold : ∀ x, ReachesSink next x) (hnew : ∀ x, new x = next x ∨ new x = none) :
    ∀ x, ReachesSink new x := by
  intro x
  obtain ⟨y,h⟩ := EndsAt.exists_of_reachesSink (hold x)
  induction h with
  | @terminal x hx =>
    rcases hnew x with he | he
    · exact reachesSink_of_exit (he.trans hx)
    · exact reachesSink_of_exit he
  | @step x z _ h _ ih =>
    rcases hnew x with he | he
    · exact (reachesSink_iff_next (he.trans h)).2 ih
    · exact reachesSink_of_exit he

/-- A common collection of restored circuits contributes a positive
quadratic form even for signed weights. The finite circuit indicators
carry both the diagonal and the cross terms. -/
theorem circuit_gram_nonneg {C M : Type*} [Fintype C] [Fintype M]
    (wt : C → ℝ) (hwt : ∀ c, 0 ≤ wt c) (contains : C → M → Bool) (h : M → ℝ) :
    0 ≤ ∑ i, ∑ j, h i * h j *
      (∑ c, if contains c i && contains c j then wt c else 0) := by
  let f (c : C) (i : M) := if contains c i then h i else 0
  have hterm (c : C) (i j : M) :
      h i * h j * (if contains c i && contains c j then wt c else 0) =
        wt c * (f c i * f c j) := by
    cases hi : contains c i <;> cases hj : contains c j <;> simp [f,hi,hj] <;> ring
  have he :
      (∑ i, ∑ j, h i * h j * (∑ c, if contains c i && contains c j then wt c else 0)) =
        ∑ c, wt c * (∑ i, f c i)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ c, wt c * (f c i * f c j) := by
        simp only [Finset.mul_sum,hterm]
      _ = ∑ i, ∑ c, ∑ j, wt c * (f c i * f c j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ c, ∑ i, ∑ j, wt c * (f c i * f c j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, pow_two]
  rw [he]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (hwt c) (sq_nonneg _)

namespace ArrowGraph.DirectedAssignment

variable {V : Type*} [DecidableEq V] (G : ArrowGraph V E)
  (R : G.DirectedAssignment)

private theorem next_eq_unique_departure (P : G.DirectedAssignment) {v : V} {e f : E}
    (he : G.head e = some v) (hf : ∀ g, G.tail g = some v → g = f) :
    P.next G e = some f := by
  have h : G.head e ≠ none := by rw [he]; simp
  rw [next,dite_eq_right h]
  exact congrArg some (hf _ ((P.atVertex ⟨e,h⟩).trans he))

/-- The restoration for two degree-one vertices is exactly the two
physical successor splices, including the case where a split arrow is
also a boundary source or sink. -/
theorem restore_pair_next {i j : V} (a b c d : E)
    (hb : G.head b = some j) (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hj : ∀ f, G.tail f = some j → f = c)
    (hib : ∀ e, G.head e = some i → e = d) (hjb : ∀ e, G.head e = some j → e = b)
    (Q : (G.splitVertices {i,j}).DirectedAssignment) :
    (restore G {i,j} R Q).next G = splice (splice (Q.next (G.splitVertices {i,j})) d a) b c := by
  let S : Set V := {i,j}
  let H := G.splitVertices S
  let P := restore G S R Q
  have hbd : b ≠ d := fun h => hij (Option.some.inj (hd.symm.trans (h ▸ hb)))
  funext e
  change P.next G e = splice (splice (Q.next H) d a) b c e
  by_cases he : e = b
  · subst e
    rw [next_eq_unique_departure G P hb hj]
    simp [splice]
  · rw [splice,Function.update_of_ne he]
    by_cases hde : e = d
    · subst e
      rw [next_eq_unique_departure G P hd hi]
      simp [splice]
    · rw [splice,Function.update_of_ne hde]
      cases hx : G.head e with
      | none =>
        have hh : H.head e = none := by simp [H,splitVertices,detach,hx]
        rw [next,dite_eq_left hx,next,dite_eq_left hh]
      | some x =>
        have hn : x ∉ S := by
          intro hx'
          rcases (show x = i ∨ x = j by simpa [S] using hx') with rfl | rfl
          · exact hde (hib _ hx)
          · exact he (hjb _ hx)
        have hh : H.head e ≠ none := by simp [H,splitVertices,detach,hx,hn]
        rw [← split_next_eq G P S e hh,show P.split G S = Q from split_restore G S R Q]

private theorem follows_to_source_eq (H : ArrowGraph V E) (Q : H.DirectedAssignment)
    {a b : E} (hb : H.tail b = none) (h : Q.Follows H a b) : a = b := by
  cases h with
  | refl => rfl
  | @tail x y _ hxy =>
    unfold next at hxy
    split at hxy
    · contradiction
    · have he := Option.some.inj hxy
      exact ((Q.pair _).property (he.symm ▸ hb)).elim

/-- The off-diagonal restored-circuit count is exactly the count for
which the other split source and sink also connect. This includes
single-arrow terminal paths after a split. -/
theorem restore_pair_cyclic_iff {i j : V} {a b c d : E}
    (ha : G.tail a = some i) (hc : G.tail c = some j)
    (hb : G.head b = some j) (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hj : ∀ f, G.tail f = some j → f = c)
    (hib : ∀ e, G.head e = some i → e = d) (hjb : ∀ e, G.head e = some j → e = b)
    (Q : (G.splitVertices {i,j}).DirectedAssignment)
    (hQ : Q.Acyclic (G.splitVertices {i,j}))
    (horder : EndsAt (Q.next (G.splitVertices {i,j})) a b) :
    ¬(restore G {i,j} R Q).Acyclic G ↔ EndsAt (Q.next (G.splitVertices {i,j})) c d := by
  let S : Set V := {i,j}
  let H := G.splitVertices S
  have ha₀ : H.tail a = none := by simp [H,splitVertices,detach,ha,S]
  have hc₀ : H.tail c = none := by simp [H,splitVertices,detach,hc,S]
  have hb₀ : Q.next H b = none := by
    have hh : H.head b = none := by simp [H,splitVertices,detach,hb,S]
    rw [next,dite_eq_left hh]
  have hd₀ : Q.next H d = none := by
    have hh : H.head d = none := by simp [H,splitVertices,detach,hd,S]
    rw [next,dite_eq_left hh]
  have hac : a ≠ c := fun h => hij (Option.some.inj (ha.symm.trans (h.symm ▸ hc)))
  have hbd : b ≠ d := fun h => hij (Option.some.inj (hd.symm.trans (h ▸ hb)))
  have hcb : ¬ EndsAt (Q.next H) c b := by
    intro h
    rcases follows_or_follows_of_same_terminal H Q horder h with h' | h'
    · exact hac (follows_to_source_eq H Q hc₀ h')
    · exact hac (follows_to_source_eq H Q ha₀ h').symm
  unfold Acyclic
  rw [restore_pair_next G R a b c d hb hd hij hi hj hib hjb Q]
  exact double_splice_cyclic_iff hb₀ hd₀ hbd hQ horder hcb

/-- Keeping only the split at j amounts to restoring exactly the
forced pairing at i in the simultaneously split graph. -/
theorem split_singleton_next_of_pair (P : G.DirectedAssignment)
    {i j : V} {a d : E} (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hib : ∀ e, G.head e = some i → e = d) :
    (P.split G {j}).next (G.splitVertices {j}) =
      splice ((P.split G {i,j}).next (G.splitVertices {i,j})) d a := by
  funext e
  by_cases he : e = d
  · subst e
    have hh : (G.splitVertices ({j} : Set V)).head d ≠ none := by
      simp [splitVertices,detach,hd,hij]
    rw [split_next_eq G P _ d hh,next_eq_unique_departure G P hd hi]
    simp [splice]
  · rw [splice,Function.update_of_ne he]
    cases hx : G.head e with
    | none =>
      have hh₁ : (G.splitVertices ({j} : Set V)).head e = none := by simp [splitVertices,detach,hx]
      have hh₂ : (G.splitVertices ({i,j} : Set V)).head e = none := by simp [splitVertices,detach,hx]
      rw [split_next_eq_none G P _ _ hh₁,split_next_eq_none G P _ _ hh₂]
    | some x =>
      have hn : x ≠ i := fun h => he (hib e (h ▸ hx))
      by_cases h : x = j
      · subst x
        have hh₁ : (G.splitVertices ({j} : Set V)).head e = none := by simp [splitVertices,detach,hx]
        have hh₂ : (G.splitVertices ({i,j} : Set V)).head e = none := by simp [splitVertices,detach,hx]
        rw [split_next_eq_none G P _ _ hh₁,split_next_eq_none G P _ _ hh₂]
      · have hh₁ : (G.splitVertices ({j} : Set V)).head e ≠ none := by simp [splitVertices,detach,hx,h]
        have hh₂ : (G.splitVertices ({i,j} : Set V)).head e ≠ none := by simp [splitVertices,detach,hx,hn,h]
        rw [split_next_eq G P _ _ hh₁,split_next_eq G P _ _ hh₂]

/-- One common indicator on full assignments replaces both separate
off-diagonal tests: there is a circuit and splitting at the named
vertex is sufficient to destroy every circuit. -/
def badAt (P : G.DirectedAssignment) (i : V) : Prop :=
  ¬P.Acyclic G ∧ (P.split G {i}).Acyclic (G.splitVertices {i})

/-- Exact common-event representation for the off-diagonal excess.
Both directed connections in the split graph appear precisely when
either one of the split vertices alone breaks the restored circuit. -/
theorem badAt_pair_iff (P : G.DirectedAssignment) {i j : V} {a b c d : E}
    (hb : G.head b = some j) (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hj : ∀ f, G.tail f = some j → f = c)
    (hib : ∀ e, G.head e = some i → e = d) (hjb : ∀ e, G.head e = some j → e = b) :
    let H := G.splitVertices {i,j}
    let Q := P.split G {i,j}
    badAt G P i ∧ badAt G P j ↔
      Q.Acyclic H ∧ EndsAt (Q.next H) a b ∧ EndsAt (Q.next H) c d := by
  let S : Set V := {i,j}
  let H := G.splitVertices S
  let Q := P.split G S
  have h₁ := split_singleton_next_of_pair G P hd hij hi hib
  have h₂ := split_singleton_next_of_pair G P hb hij.symm hj hjb
  rw [show ({j,i} : Set V) = S by ext x; simp [S,or_comm]] at h₂
  have he : P.next G = splice (splice (Q.next H) d a) b c := by
    have := restore_pair_next G P a b c d hb hd hij hi hj hib hjb Q
    -- The full assignment is recovered because both removed choices are forced.
    have huniq (v : V) (hv : v ∈ S) (u w : E) (hu : G.tail u = some v)
        (hw : G.tail w = some v) : u = w := by
      rcases (show v = i ∨ v = j by simpa [S] using hv) with rfl | rfl
      · exact (hi u hu).trans (hi w hw).symm
      · exact (hj u hu).trans (hj w hw).symm
    have hr : restore G S P Q = P := (splitRestoreEquiv G S P huniq).symm_apply_apply P
    rw [← hr]
    exact this
  have hb₀ : Q.next H b = none :=
    split_next_eq_none G P S b (by simp [H,splitVertices,detach,hb,S])
  have hd₀ : Q.next H d = none :=
    split_next_eq_none G P S d (by simp [H,splitVertices,detach,hd,S])
  have hbd : b ≠ d := fun h => hij (Option.some.inj (hd.symm.trans (h ▸ hb)))
  change _ ↔ Q.Acyclic H ∧ _
  unfold badAt Acyclic
  rw [h₁,h₂,he]
  constructor
  · rintro ⟨⟨hcyc,h₂'⟩,_,h₁'⟩
    have hQ : ∀ x, ReachesSink (Q.next H) x := by
      apply acyclic_of_deleting_steps h₁'
      intro x
      by_cases hx : x = d
      · subst x
        exact Or.inr hd₀
      · exact Or.inl (by rw [splice,Function.update_of_ne hx])
    exact ⟨hQ,(single_splices_acyclic_double_cyclic_iff hb₀ hd₀ hbd hQ).1 ⟨h₁',h₂',hcyc⟩⟩
  · rintro ⟨hQ,hpath⟩
    obtain ⟨h₁',h₂',hcyc⟩ := (single_splices_acyclic_double_cyclic_iff hb₀ hd₀ hbd hQ).2 hpath
    exact ⟨⟨hcyc,h₂'⟩,hcyc,h₁'⟩

/-- The cyclic excess on a two-point split is counted on the original
assignment space by the common single-point circuit indicators. -/
theorem restored_path_excess_card_eq_badAt_pair [Finite E] {i j : V} {a b c d : E}
    (ha : G.tail a = some i) (hc : G.tail c = some j)
    (hb : G.head b = some j) (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hj : ∀ f, G.tail f = some j → f = c)
    (hib : ∀ e, G.head e = some i → e = d) (hjb : ∀ e, G.head e = some j → e = b) :
    let S : Set V := {i,j}
    let H := G.splitVertices S
    Nat.card {Q : H.DirectedAssignment //
      (Q.Acyclic H ∧ EndsAt (Q.next H) a b) ∧ ¬(restore G S R Q).Acyclic G} =
      Nat.card {P : G.DirectedAssignment // badAt G P i ∧ badAt G P j} := by
  let S : Set V := {i,j}
  let H := G.splitVertices S
  have huniq (v : V) (hv : v ∈ S) (u w : E) (hu : G.tail u = some v)
      (hw : G.tail w = some v) : u = w := by
    rcases (show v = i ∨ v = j by simpa [S] using hv) with rfl | rfl
    · exact (hi u hu).trans (hi w hw).symm
    · exact (hj u hu).trans (hj w hw).symm
  let F := splitRestoreEquiv G S R huniq
  change Nat.card {Q : H.DirectedAssignment //
      (Q.Acyclic H ∧ EndsAt (Q.next H) a b) ∧ ¬(F.symm Q).Acyclic G} = _
  apply Nat.card_congr
  apply F.symm.subtypeEquiv
  intro Q
  have hh := badAt_pair_iff G (F.symm Q) hb hd hij hi hj hib hjb
  change _ ↔ (F (F.symm Q)).Acyclic H ∧
    EndsAt ((F (F.symm Q)).next H) a b ∧ EndsAt ((F (F.symm Q)).next H) c d at hh
  rw [hh,F.apply_symm_apply]
  constructor
  · rintro ⟨⟨hQ,horder⟩,hcyc⟩
    exact ⟨hQ,horder,(restore_pair_cyclic_iff G R ha hc hb hd hij hi hj hib hjb Q hQ horder).1 hcyc⟩
  · rintro ⟨hQ,horder,hcross⟩
    exact ⟨⟨hQ,horder⟩,(restore_pair_cyclic_iff G R ha hc hb hd hij hi hj hib hjb Q hQ horder).2 hcross⟩

/-- The diagonal excess uses the very same event on full assignments.
No additional diagonal correction is applied to the circuit term. -/
theorem restored_diagonal_excess_card_eq_badAt [Finite E] (i : V)
    (hi : ∀ a b, G.tail a = some i → G.tail b = some i → a = b) :
    let S : Set V := {i}
    let H := G.splitVertices S
    Nat.card {Q : H.DirectedAssignment // Q.Acyclic H ∧ ¬(restore G S R Q).Acyclic G} =
      Nat.card {P : G.DirectedAssignment // badAt G P i} := by
  let S : Set V := {i}
  let H := G.splitVertices S
  have huniq (v : V) (hv : v ∈ S) : ∀ a b, G.tail a = some v → G.tail b = some v → a = b := by
    have : v = i := Set.mem_singleton_iff.mp hv
    subst v
    exact hi
  let F := splitRestoreEquiv G S R huniq
  change Nat.card {Q : H.DirectedAssignment // Q.Acyclic H ∧ ¬(F.symm Q).Acyclic G} = _
  apply Nat.card_congr
  apply F.symm.subtypeEquiv
  intro Q
  change Q.Acyclic H ∧ ¬(F.symm Q).Acyclic G ↔
    ¬(F.symm Q).Acyclic G ∧ (F (F.symm Q)).Acyclic H
  rw [F.apply_symm_apply,and_comm]

omit [DecidableEq E] in
/-- The excess count matrix is positive semidefinite on any finite list
of tested vertices. This proves the cancellation needed for the signed
form of the split argument, independently of the Green normalization. -/
theorem badAt_count_quadratic_nonneg [Finite E] {M : Type*} [Fintype M]
    (v : M → V) (h : M → ℝ) :
    0 ≤ ∑ i, ∑ j, h i * h j *
      (Nat.card {P : G.DirectedAssignment // badAt G P (v i) ∧ badAt G P (v j)} : ℝ) := by
  let _ : Finite G.DirectedAssignment :=
    Finite.of_injective (fun P => P.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  let _ : Fintype G.DirectedAssignment := Fintype.ofFinite _
  let C (P : G.DirectedAssignment) (i : M) := decide (badAt G P (v i))
  have he (i j : M) :
      (Nat.card {P : G.DirectedAssignment // badAt G P (v i) ∧ badAt G P (v j)} : ℝ) =
        ∑ P : G.DirectedAssignment, if C P i && C P j then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _
    by_cases hi : badAt G P (v i) <;> by_cases hj : badAt G P (v j) <;> simp [C,hi,hj]
  simp only [he]
  exact circuit_gram_nonneg (fun _ => 1) (fun _ => zero_le_one) C h

end ArrowGraph.DirectedAssignment

end LorentzMirror.Retention
