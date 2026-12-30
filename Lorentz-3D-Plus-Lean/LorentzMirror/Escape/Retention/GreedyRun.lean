import LorentzMirror.Escape.Retention.LastExit
import Mathlib.Data.Finset.Card

namespace LorentzMirror.Retention

/-- Finite labelled arrows, with all boundary sources and sinks represented by
the single extra vertex `none`. The labels preserve parallel arrows. -/
structure ArrowGraph (V E : Type*) where
  tail : E → Option V
  head : E → Option V

namespace ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

def outgoing (R : Finset E) (v : Option V) : Finset E := R.filter fun a => G.tail a = v

def incoming (R : Finset E) (v : Option V) : Finset E := R.filter fun a => G.head a = v

/-- A greedy run starts at the boundary and always consumes the least-ranked
remaining departure from its current position. The consumed arrows are
recorded in reverse chronological order. -/
inductive GreedyRun (rank : E → ℕ) : Finset E → Option V → List E → Prop
  | start (all : Finset E) (h : ∀ a, a ∈ all) : GreedyRun rank all none []
  | step {R : Finset E} {x : Option V} {trace : List E} {a : E} :
      GreedyRun rank R x trace →
      a ∈ G.outgoing R x →
      (∀ b ∈ G.outgoing R x, rank a ≤ rank b) →
      GreedyRun rank (R.erase a) (G.head a) (a :: trace)

theorem GreedyRun.mem_iff_not_remaining {rank : E → ℕ}
    {R : Finset E} {x : Option V} {trace : List E} (h : G.GreedyRun rank R x trace) (a : E) :
    a ∈ trace ↔ a ∉ R := by
  induction h with
  | start all h => simp [h a]
  | @step R x trace b hr hb _ ih =>
    simp only [List.mem_cons, Finset.mem_erase, ih]
    tauto

theorem GreedyRun.nodup {rank : E → ℕ} {R : Finset E} {x : Option V} {trace : List E}
    (h : G.GreedyRun rank R x trace) : trace.Nodup := by
  induction h with
  | start => exact List.nodup_nil
  | step h ha _ ih =>
    exact List.nodup_cons.mpr ⟨fun hm => (GreedyRun.mem_iff_not_remaining G h _).mp hm (Finset.mem_filter.mp ha).1, ih⟩

private theorem filter_card_erase_add (p : E → Prop) [DecidablePred p] {R : Finset E} {a : E}
    (ha : a ∈ R) :
    ((R.erase a).filter p).card + (if p a then 1 else 0) = (R.filter p).card := by
  have hdis : R = insert a (R.erase a) := (Finset.insert_erase ha).symm
  conv_rhs => rw [hdis, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
  · simp

variable [Fintype E]

/-- The remaining imbalance is exactly the boundary-to-current displacement. -/
theorem GreedyRun.balance {rank : E → ℕ} {R : Finset E} {x : Option V} {trace : List E}
    (h : G.GreedyRun rank R x trace)
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (v : Option V) :
    (G.outgoing R v).card + (if v = none then 1 else 0) =
      (G.incoming R v).card + (if x = v then 1 else 0) := by
  induction h with
  | start all hall =>
    have he : all = Finset.univ := Finset.eq_univ_of_forall hall
    subst all
    simp [hb, eq_comm]
  | @step R x trace a _ ha _ ih =>
    have ⟨hmem, htail⟩ := Finset.mem_filter.mp ha
    have hOut := filter_card_erase_add (fun b => G.tail b = v) hmem
    have hIn := filter_card_erase_add (fun b => G.head b = v) hmem
    simp only [htail] at hOut
    simp only [outgoing, incoming] at ih ⊢
    omega

/-- A larger-ranked exit is still available whenever a smaller exit at the same
vertex is still available. -/
theorem GreedyRun.remaining_of_le {rank : E → ℕ} {R : Finset E} {x : Option V} {trace : List E}
    (h : G.GreedyRun rank R x trace)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b)
    {a b : E} (ha : a ∈ R) (htail : G.tail a = G.tail b) (hle : rank a ≤ rank b) : b ∈ R := by
  induction h with
  | start _ h => exact h b
  | @step R x trace c _ hc hmin ih =>
    obtain ⟨hac, haR⟩ := Finset.mem_erase.mp ha
    refine Finset.mem_erase.mpr ⟨?_, ih haR⟩
    intro he
    subst c
    have ham : a ∈ G.outgoing R x :=
      Finset.mem_filter.mpr ⟨haR, htail.trans (Finset.mem_filter.mp hc).2⟩
    exact hac (hrank a b htail (hle.antisymm (hmin a ham)))

/-- Within each departure queue, the complete trace respects the prescribed
order. -/
theorem GreedyRun.ordered {rank : E → ℕ} {R : Finset E} {x : Option V} {trace : List E}
    (h : G.GreedyRun rank R x trace)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b) :
    trace.reverse.Pairwise (fun a b => G.tail a = G.tail b → rank a < rank b) := by
  rw [List.pairwise_reverse]
  induction h with
  | start => exact List.Pairwise.nil
  | @step R x trace b h hb hmin ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih⟩
    intro a ha heq
    by_contra! hle
    have hab := GreedyRun.remaining_of_le G h hrank (Finset.mem_filter.mp hb).1 heq.symm hle
    exact (GreedyRun.mem_iff_not_remaining G h a).mp ha hab

/-- If the ordered last exits form a forest to the boundary, a maximal greedy
run has consumed every arrow and is back at the boundary. -/
theorem greedy_stuck {rank : E → ℕ} {last : V → E}
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b)
    (hlastTail : ∀ v, G.tail (last v) = some v)
    (hlastRank : ∀ v a, G.tail a = some v → rank a ≤ rank (last v))
    (hforest : ∀ v, ReachesSink (fun x => G.head (last x)) v)
    {R : Finset E} {x : Option V} {trace : List E} (h : G.GreedyRun rank R x trace)
    (hstuck : G.outgoing R x = ∅) : R = ∅ ∧ x = none := by
  have hx : x = none := by
    have hi := GreedyRun.balance G h hb x
    by_contra hne
    simp [hne, hstuck] at hi
  subst x
  let remaining : Set V := {v | (G.outgoing R (some v)).Nonempty}
  have hempty : remaining = ∅ := by
    apply no_leftover_of_lastExit hforest
    intro v hv
    obtain ⟨a, ha⟩ := hv
    have ⟨haR, hat⟩ := Finset.mem_filter.mp ha
    have hl : last v ∈ R := GreedyRun.remaining_of_le G h hrank haR (hat.trans (hlastTail v).symm)
      (hlastRank v a hat)
    have hpos : (G.incoming R (G.head (last v))).Nonempty :=
      ⟨last v, Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
    have heq (y : Option V) : (G.outgoing R y).card = (G.incoming R y).card := by
      have hi := GreedyRun.balance G h hb y
      by_cases hy : y = none
      · subst y
        simpa using hi
      · simpa [hy, Ne.symm hy] using hi
    have hout : (G.outgoing R (G.head (last v))).Nonempty := by
      rw [← Finset.card_pos, heq]
      exact Finset.card_pos.mpr hpos
    cases he : G.head (last v) with
    | none => rw [he, hstuck] at hout; exact (Finset.not_nonempty_empty hout).elim
    | some y => exact ⟨y, by change (G.outgoing R (some y)).Nonempty; rwa [he] at hout, rfl⟩
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, rfl⟩
  intro a ha
  have hout : (G.outgoing R (G.tail a)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  cases ht : G.tail a with
  | none => rw [ht, hstuck] at hout; exact Finset.not_nonempty_empty hout
  | some v =>
    have hv : v ∈ remaining := by change (G.outgoing R (some v)).Nonempty; rwa [ht] at hout
    rw [hempty] at hv
    exact hv

/-- Reconstruction theorem for a balanced labelled graph with ordered exits
whose last exits point to the boundary. -/
theorem exists_complete_greedyRun {rank : E → ℕ} {last : V → E}
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b)
    (hlastTail : ∀ v, G.tail (last v) = some v)
    (hlastRank : ∀ v a, G.tail a = some v → rank a ≤ rank (last v))
    (hforest : ∀ v, ReachesSink (fun x => G.head (last x)) v) :
    ∃ trace, G.GreedyRun rank ∅ none trace := by
  suffices ∀ n (R : Finset E) x trace, R.card = n → G.GreedyRun rank R x trace →
      ∃ trace, G.GreedyRun rank ∅ none trace by
    exact this _ _ none [] rfl (.start Finset.univ Finset.mem_univ)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R x trace hn hr
    by_cases he : (G.outgoing R x).Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ rank he
      have hlt := Finset.card_erase_lt_of_mem (Finset.mem_filter.mp ha).1
      exact ih _ (hn ▸ hlt) _ _ _ rfl (.step hr ha hmin)
    · obtain ⟨rfl, rfl⟩ := G.greedy_stuck hb hrank hlastTail hlastRank hforest hr
        (Finset.not_nonempty_iff_eq_empty.mp he)
      exact ⟨trace, hr⟩

end ArrowGraph
end LorentzMirror.Retention
