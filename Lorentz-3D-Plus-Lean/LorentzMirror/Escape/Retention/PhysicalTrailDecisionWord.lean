import LorentzMirror.Escape.Retention.PhysicalTrailMarkVisits
import LorentzMirror.Escape.Retention.ProbeOracleAbort

namespace LorentzMirror.Retention

open LorentzMirror.Escape.Coefficient MeasureTheory
open scoped Classical ENNReal

variable {d M K : ℕ}

/-- The state of the exploration specified by an initial bond and a word of
departures at marked arrivals. A blank always transmits the incoming port. -/
structure TrailWordState (d : ℕ) where
  bond : State d
  cursor : ℕ
  marks : Finset (Site d)

noncomputable def trailWordOracle (word : Fin K → Port d) : ProbeOracle d (TrailWordState d) where
  read s := (reverseState s.bond).1
  update s a :=
    if a.1 then
      ⟨((reverseState s.bond).1, if h : s.cursor < K then word ⟨s.cursor,h⟩ else s.bond.2),
        s.cursor+1, insert (reverseState s.bond).1 s.marks⟩
    else ⟨((reverseState s.bond).1,s.bond.2),s.cursor,s.marks⟩

def trailWordStart (s : State d) : TrailWordState d := ⟨s,0,∅⟩

namespace LinkedBondTrail

noncomputable def markedTimes (trail : LinkedBondTrail d M) (η : MarkedEnvironment d) (n : ℕ) :
    Finset (Fin M) :=
  Finset.univ.filter fun t => t.val < n ∧ (η (trail.state t.succ).1).1 = true

noncomputable def distinctMarks (trail : LinkedBondTrail d M) (η : MarkedEnvironment d) (n : ℕ) :
    Finset (Site d) :=
  (trail.markedTimes η n).image fun t => (trail.state t.succ).1

private theorem markedTimes_succ (trail : LinkedBondTrail d M) (η : MarkedEnvironment d) (t : Fin M) :
    trail.markedTimes η (t.val+1) =
      if (η (trail.state t.succ).1).1 then insert t (trail.markedTimes η t.val)
      else trail.markedTimes η t.val := by
  classical
  by_cases h : (η (trail.state t.succ).1).1 = true
  · rw [if_pos h]
    ext u
    simp only [markedTimes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨hlt,hm⟩
      by_cases he : u.val = t.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr ⟨by omega,hm⟩
    · rintro (rfl | ⟨hlt,hm⟩)
      · exact ⟨by omega,h⟩
      · exact ⟨by omega,hm⟩
  · rw [if_neg h]
    ext u
    simp only [markedTimes,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hlt,hm⟩
      refine ⟨?_,hm⟩
      by_contra! hn
      have he : u = t := Fin.ext (by omega)
      exact h (he ▸ hm)
    · rintro ⟨hlt,hm⟩
      exact ⟨by omega,hm⟩

private theorem markedTimes_rank_mono (trail : LinkedBondTrail d M) (η : MarkedEnvironment d)
    {a b : ℕ} (hab : a ≤ b) : trail.markedTimes η a ⊆ trail.markedTimes η b := by
  intro t ht
  simp only [markedTimes,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hab,ht.2⟩

private theorem markedTimes_rank_lt (trail : LinkedBondTrail d M) (η : MarkedEnvironment d)
    (t : Fin M) (hm : (η (trail.state t.succ).1).1 = true) {n : ℕ} (hn : t.val < n) :
    (trail.markedTimes η t.val).card < (trail.markedTimes η n).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨trail.markedTimes_rank_mono η hn.le,?_⟩)
  intro h
  have ht : t ∈ trail.markedTimes η n := by simp [markedTimes,hn,hm]
  rw [← h] at ht
  exact (Nat.lt_irrefl _) (Finset.mem_filter.mp ht).2.1

theorem markedTimes_card_le (trail : LinkedBondTrail d M) (η : MarkedEnvironment d) :
    (trail.markedTimes η M).card ≤ d*(trail.distinctMarks η M).card := by
  have he : trail.distinctMarks η M =
      (Finset.univ.image (fun t : Fin M => (trail.state t.succ).1)).filter
        (fun x => (η x).1 = true) := by
    ext x
    simp only [distinctMarks,markedTimes,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and,Fin.isLt]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,ht⟩
    · rintro ⟨⟨t,rfl⟩,ht⟩
      exact ⟨t,ht,rfl⟩
  have ht : trail.markedTimes η M = (Finset.univ : Finset (Fin M)).filter
      (fun t => (η (trail.state t.succ).1).1 = true) := by
    ext t
    simp [markedTimes,Fin.isLt]
  rw [he,ht]
  convert trail.markedVisits_card_le (fun x => (η x).1 = true) using 1
  · congr 1
    ext t
    simp
  · congr 2
    ext x
    simp

/-- The word prescribed at marked arrivals reproduces the linked trail if
it transmits straight at every blank. The finite word uses at most one
departure per mark visit. -/
theorem exists_word_replay (trail : LinkedBondTrail d M) (η : MarkedEnvironment d)
    (K : ℕ) (hK : d*(trail.distinctMarks η M).card ≤ K)
    (hblank : ∀ t : Fin M, (η (trail.state t.succ).1).1 = false →
      (trail.state t.succ).2 = (trail.state t.castSucc).2) :
    ∃ word : Fin K → Port d, ∀ n (hn : n ≤ M),
      ((trailWordOracle word).step η)^[n] (trailWordStart (trail.state 0)) =
        ⟨trail.state ⟨n,by omega⟩,(trail.markedTimes η n).card,trail.distinctMarks η n⟩ := by
  classical
  let word (u : Fin K) : Port d :=
    if h : ∃ t : Fin M, (η (trail.state t.succ).1).1 = true ∧
        (trail.markedTimes η t.val).card = u.val then
      (trail.state (Classical.choose h).succ).2
    else (trail.state 0).2
  have hword (t : Fin M) (hm : (η (trail.state t.succ).1).1 = true)
      (hk : (trail.markedTimes η t.val).card < K) :
      word ⟨(trail.markedTimes η t.val).card,hk⟩ = (trail.state t.succ).2 := by
    dsimp [word]
    split
    · rename_i h
      obtain ⟨hc,he⟩ := Classical.choose_spec h
      have hi : Classical.choose h = t := by
        apply Fin.ext
        rcases lt_trichotomy (Classical.choose h).val t.val with hlt | heq | hgt
        · exact (ne_of_lt (trail.markedTimes_rank_lt η _ hc hlt) he).elim
        · exact heq
        · exact (ne_of_gt (trail.markedTimes_rank_lt η t hm hgt) he).elim
      rw [hi]
    · rename_i h
      exact (h ⟨t,hm,rfl⟩).elim
  refine ⟨word,?_⟩
  intro n
  induction n with
  | zero =>
      intro hn
      simp [trailWordStart,distinctMarks,markedTimes]
  | succ n ih =>
      intro hn
      let t : Fin M := ⟨n,by omega⟩
      rw [Function.iterate_succ_apply',ih (by omega)]
      have hlink := trail.linked t
      have hs := trail.markedTimes_succ η t
      have ht : t ∉ trail.markedTimes η t.val := by simp [markedTimes]
      change (trailWordOracle word).step η
          ⟨trail.state t.castSucc,(trail.markedTimes η t.val).card,trail.distinctMarks η t.val⟩ =
        ⟨trail.state t.succ,(trail.markedTimes η (t.val+1)).card,trail.distinctMarks η (t.val+1)⟩
      rcases hb : (η (trail.state t.succ).1).1 with _ | _
      · simp [ProbeOracle.step,trailWordOracle,← hlink,hb,distinctMarks,hs]
        exact Prod.ext rfl (hblank t hb).symm
      · have hk := (trail.markedTimes_rank_lt η t hb t.isLt).trans_le
            (trail.markedTimes_card_le η |>.trans hK)
        simp [ProbeOracle.step,trailWordOracle,← hlink,hb,distinctMarks,hs,ht,hk,hword t hb hk]


/-- The part of the trail up to and including the departure after the
first n arrivals. -/
def take (trail : LinkedBondTrail d M) (n : ℕ) (hn : n ≤ M) : LinkedBondTrail d n where
  state t := trail.state (Fin.castLE (Nat.succ_le_succ hn) t)
  linked t := trail.linked (Fin.castLE hn t)
  simple := trail.simple.comp (Fin.castLE_injective _)

@[simp] theorem take_start (trail : LinkedBondTrail d M) (n : ℕ) (hn : n ≤ M) :
    (trail.take n hn).state 0 = trail.state 0 := rfl

theorem take_distinctMarks (trail : LinkedBondTrail d M) (η : MarkedEnvironment d)
    (n : ℕ) (hn : n ≤ M) :
    (trail.take n hn).distinctMarks η n = trail.distinctMarks η n := by
  classical
  ext x
  simp only [distinctMarks,markedTimes,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨t,ht,hx⟩
    exact ⟨Fin.castLE hn t,ht,hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨⟨t.val,ht.1⟩,ht,hx⟩

private theorem distinctMarks_card_succ_le (trail : LinkedBondTrail d M)
    (η : MarkedEnvironment d) (t : Fin M) :
    (trail.distinctMarks η (t.val+1)).card ≤ (trail.distinctMarks η t.val).card+1 := by
  classical
  unfold distinctMarks
  rw [trail.markedTimes_succ]
  split
  · rw [Finset.image_insert]
    exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

theorem exists_take_exact_marks (trail : LinkedBondTrail d M) (η : MarkedEnvironment d)
    (k : ℕ) (hk : k ≤ (trail.distinctMarks η M).card) :
    ∃ n, ∃ hn : n ≤ M, ((trail.take n hn).distinctMarks η n).card = k := by
  have hhit (r : ℕ) (hr : r ≤ M) (hle : k ≤ (trail.distinctMarks η r).card) :
      ∃ n ≤ r, (trail.distinctMarks η n).card = k := by
    induction r with
    | zero =>
        have he : (trail.distinctMarks η 0).card = 0 := by
          simp [distinctMarks,markedTimes]
        exact ⟨0,le_rfl,by omega⟩
    | succ r ih =>
        by_cases hb : k ≤ (trail.distinctMarks η r).card
        · obtain ⟨n,hn,hc⟩ := ih (by omega) hb
          exact ⟨n,by omega,hc⟩
        · have ht := trail.distinctMarks_card_succ_le η ⟨r,by omega⟩
          change (trail.distinctMarks η (r+1)).card ≤
            (trail.distinctMarks η r).card+1 at ht
          exact ⟨r+1,le_rfl,by omega⟩
  obtain ⟨n,hn,he⟩ := hhit M le_rfl hk
  exact ⟨n,hn,by rwa [take_distinctMarks]⟩

end LinkedBondTrail
end LorentzMirror.Retention
