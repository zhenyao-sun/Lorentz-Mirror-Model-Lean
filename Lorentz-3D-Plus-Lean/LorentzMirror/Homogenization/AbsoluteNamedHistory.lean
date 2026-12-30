import LorentzMirror.Homogenization.AssignedNextStability

open Function
open scoped Classical

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d : ℕ}

/-- Decode a microscopic index from consecutive reported departures.
The first-return record counts elementary steps, not compressed arrows. -/
def decodeNamedHistory
    (advance : PhysicalDart d → PhysicalDart d)
    (ret : PhysicalDart d → Option (ℕ × PhysicalDart d))
    (trace : ℕ → Option (PhysicalDart d)) (j n : ℕ) : Option (PhysicalDart d) :=
  match trace j with
  | none => none
  | some start =>
    if n = 0 then some start else
    match ret start with
    | none => none
    | some (m, e) =>
      if h : 0 < m ∧ m ≤ n then
        match e with
        | .inl _ => decodeNamedHistory advance ret trace (j+1) (n-m)
        | .inr _ => if n = m then some e else none
      else some (advance^[n] start)
termination_by n
decreasing_by omega

/-- At the first exposed stop, restoring the one hidden turn yields
the next microscopic state in the fully paired trajectory. -/
theorem namedIterate_full_at_stop (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (start : PhysicalDart d) (m : ℕ) (hm : 0 < m)
    (hstop : namedTurn ω K ((namedStep ω cut K)^[m] start) = (namedStep ω cut K)^[m] start)
    (hprev : ∀ k, 0 < k → k < m →
      namedTurn ω K ((namedStep ω cut K)^[k] start) ≠ (namedStep ω cut K)^[k] start) :
    namedTurn ω ∅ ((namedStep ω cut K)^[m] start) = (namedStep ω cut ∅)^[m] start := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := namedIterate_eq_full_before_stop ω cut K start k
    (fun i hi hik => hprev i hi (by omega))
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply', ← h]
  rw [Function.iterate_succ_apply'] at hstop
  change namedTurn ω K (namedTurn ω K (namedCross cut ((namedStep ω cut K)^[k] start))) =
    namedTurn ω K (namedCross cut ((namedStep ω cut K)^[k] start)) at hstop
  change namedTurn ω ∅ (namedTurn ω K (namedCross cut ((namedStep ω cut K)^[k] start))) =
    namedTurn ω ∅ (namedCross cut ((namedStep ω cut K)^[k] start))
  generalize namedCross cut ((namedStep ω cut K)^[k] start) = x at hstop ⊢
  cases x with
  | inr a => rfl
  | inl a =>
    by_cases ha : a.1 ∈ K
    · simp [namedTurn,ha]
    · exfalso
      simp only [namedTurn,ha,if_false] at hstop
      exact (ω a.1).property.2 _ (congrArg (fun q : PhysicalDart d =>
        q.elim Prod.snd Prod.snd) hstop)

/-- If the first exposed step stops strictly beyond the first terminal,
the paired and exposed trajectories would already have stopped at that
terminal. Thus each segment ends no later than the terminal. -/
theorem decodeNamedHistory_eq_full
    (ω : Environment d) (cut : PhysicalBond d → Bool) (K : Set (Site d))
    (trace : ℕ → Option (PhysicalDart d))
    (htrace : ∀ j, trace (j+1) =
      (trace j).bind (namedFirstReturnAssignedNext ω cut K))
    (j n T : ℕ) (start : PhysicalDart d) (t : State d)
    (hs : trace j = some start) (hT : 0 < T)
    (hend : (namedStep ω cut ∅)^[T] start = .inr t)
    (hbefore : ∀ k, 0 < k → k < T → ∃ b,
      (namedStep ω cut ∅)^[k] start = .inl b) :
    decodeNamedHistory (namedStep ω cut K) (namedReturn ω cut K) trace j n =
      if n ≤ T then some ((namedStep ω cut ∅)^[n] start) else none := by
  induction n using Nat.strong_induction_on generalizing j T start t with
  | h n ih =>
    rw [decodeNamedHistory, hs]
    by_cases hn : n = 0
    · simp [hn]
    dsimp only
    rw [if_neg hn]
    obtain ⟨m,hm,hmT,hstop,hprev⟩ := exists_namedFirstReturn_of_terminal ω cut K start T hT hend
    have hret := namedReturn_eq_of_witness ω cut K start m hm hstop hprev
    rw [hret]
    dsimp only
    by_cases hmn : m ≤ n
    · have hmhn : 0 < m ∧ m ≤ n := ⟨hm,hmn⟩
      rw [dif_pos hmhn]
      let e := (namedStep ω cut K)^[m] start
      have hvisit : namedTurn ω ∅ e = (namedStep ω cut ∅)^[m] start :=
        namedIterate_full_at_stop ω cut K start m hm hstop hprev
      cases he : e with
      | inr b =>
        have hmt : m = T := by
          by_contra hne
          obtain ⟨q,hq⟩ := hbefore m hm (lt_of_le_of_ne hmT hne)
          rw [he,hq] at hvisit
          cases hvisit
        simp [e] at he
        rw [he]
        have hh : n ≤ T ↔ n = m := by omega
        by_cases heq : n = m
        · have hle := hh.mpr heq
          simp only [if_pos heq,if_pos hle]
          subst n
          simpa [namedTurn, he, e] using hvisit
        · simp [heq, show ¬ n ≤ T from by omega]
      | inl b =>
        have hmLt : m < T := by
          by_contra! hnot
          have hmt : m = T := le_antisymm hmT hnot
          rw [he,hmt,hend] at hvisit
          simp [namedTurn] at hvisit
        have hj : trace (j+1) = some (namedTurn ω ∅ (.inl b)) := by
          rw [htrace,hs]
          simp only [Option.bind_some,namedFirstReturnAssignedNext,hret]
          change (match some (m,e) with
            | some (_, Sum.inl q) => some (namedTurn ω ∅ (.inl q))
            | _ => none) = _
          rw [he]
        rw [he] at hvisit
        have hsum : T-m+m = T := Nat.sub_add_cancel hmT
        have hend' : (namedStep ω cut ∅)^[T-m] (namedTurn ω ∅ (.inl b)) = .inr t := by
          rw [hvisit,← iterate_add_apply,hsum]
          exact hend
        have hbefore' (i : ℕ) (hi : 0 < i) (hiT : i < T-m) :
            ∃ b', (namedStep ω cut ∅)^[i] (namedTurn ω ∅ (.inl b)) = .inl b' := by
          rw [hvisit,← iterate_add_apply]
          exact hbefore (i+m) (by omega) (by omega)
        change (match e with
          | .inl _ => decodeNamedHistory (namedStep ω cut K) (namedReturn ω cut K) trace (j+1) (n-m)
          | .inr _ => if n = m then some e else none) = _
        rw [he]
        rw [ih (n-m) (by omega) (j+1) (T-m) (namedTurn ω ∅ (.inl b)) t hj (by omega) hend' hbefore']
        simp only [show n-m ≤ T-m ↔ n ≤ T from by omega, hvisit, ← iterate_add_apply, Nat.sub_add_cancel hmn]
    · have hnlt : n < m := by omega
      rw [dif_neg (fun h => hmn h.2),if_pos (hnlt.le.trans hmT)]
      congr 1
      exact namedIterate_eq_full_before_stop ω cut K start n
        (fun k hk hkn => hprev k hk (hkn.trans_lt hnlt))

end
end LorentzMirror.Homogenization
