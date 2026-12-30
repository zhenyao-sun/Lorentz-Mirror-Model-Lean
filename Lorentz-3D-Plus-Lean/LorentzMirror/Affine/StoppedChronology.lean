import LorentzMirror.Affine.AdaptiveExteriorFibre

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- Ignore the dummy answers after the first empty queue in a finite
chronological tape. An unfinished tape keeps all its answers. -/
noncomputable def stopFlags (cutoff : ℕ) (s : SearchState d) (tape : List Bool) : List Bool :=
  if h : ∃ j ≤ tape.length, (replay cutoff s (tape.take j)).pending = [] then
    tape.take (Nat.find h)
  else tape

theorem replay_stopFlags (cutoff : ℕ) (s : SearchState d) (tape : List Bool) :
    replay cutoff s (stopFlags cutoff s tape) = replay cutoff s tape := by
  unfold stopFlags
  split
  next h =>
    conv_rhs => rw [← List.take_append_drop (Nat.find h) tape, replay_append]
    exact (replay_eq_of_pending_nil _ _ _ (Nat.find_spec h).2).symm
  next => rfl

/-- The reported flags are a prefix even if the stated horizon is
too short to finish the queue. -/
theorem stopFlags_eq_take (cutoff : ℕ) (s : SearchState d) (tape : List Bool) :
    ∃ j ≤ tape.length, stopFlags cutoff s tape = tape.take j := by
  unfold stopFlags
  split
  next h => exact ⟨Nat.find h,(Nat.find_spec h).1,rfl⟩
  next => exact ⟨tape.length,le_rfl,(List.take_of_length_le le_rfl).symm⟩

/-- At every observation horizon that includes the physical stop,
the actual first-empty prefix is read from the numbered tape. -/
theorem stopFlags_history_eq_stopped (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K n : ℕ) (hc : 1 < cutoff) (f : Site d ⊕ ℕ → Bool)
    (hn : cutoff * (4 * searchBudget d K) ≤ n)
    (ha : f ∉ activeDisagrees cutoff (initial lo₁ lo₂ normal K)) :
    stopFlags cutoff (initial lo₁ lo₂ normal K)
        (Adaptive.history (query cutoff (initial lo₁ lo₂ normal K)) f n) =
      stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => f (.inl x)) := by
  let s := initial lo₁ lo₂ normal K
  let query := Raw.query cutoff s
  let actual := fun j => Adaptive.physicalHistory query (fun x => f (.inl x)) j
  let tape := Adaptive.history query f n
  let hphys := physical_stops cutoff lo₁ lo₂ normal K hc (fun x => f (.inl x))
  let j := Nat.find hphys
  have hj : j ≤ n := by
    apply le_trans _ hn
    apply Nat.find_min'
    exact two_window_terminates cutoff lo₁ lo₂ normal K hc _ (by rw [physicalHistory_length])
  have he (i : ℕ) (hi : i ≤ n) :
      replay cutoff s (tape.take i) = replay cutoff s (actual i) := by
    rw [Adaptive.history_take query f hi]
    exact (replay_physical_eq_ideal cutoff s f ha i).symm
  have hl : tape.length = n := Adaptive.length_history query f n
  have hex : ∃ i ≤ tape.length, (replay cutoff s (tape.take i)).pending = [] := by
    refine ⟨j,hl.symm ▸ hj,?_⟩
    rw [he _ hj]
    exact Nat.find_spec hphys
  have hj' : Nat.find hex = j := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hl ▸ hj,by rw [he _ hj]; exact Nat.find_spec hphys⟩
    · apply Nat.find_min' hphys
      obtain ⟨hi,hs⟩ := Nat.find_spec hex
      rwa [he _ (hl ▸ hi)] at hs
  change stopFlags cutoff s tape = actual j
  unfold stopFlags
  rw [dite_eq_left hex,hj',Adaptive.history_take query f hj]
  have hagree (i : ℕ) (hi : i < j) :
      Adaptive.answer query f i = f (.inl (query (Adaptive.history query f i))) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_contra hne
      apply ha
      refine ⟨i, ?_, (fun k hk => ih k hk (hk.trans hi)), hne⟩
      intro hempty
      have hp := replay_physical_eq_ideal cutoff s f ha i
      have hm : (replay cutoff s (actual i)).pending = [] :=
        (congrArg SearchState.pending hp).trans hempty
      exact (Nat.not_lt_of_ge (Nat.find_min' hphys hm)) hi
  generalize j = k at hagree ⊢
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih fun i hi => hagree i (Nat.lt_succ_of_lt hi)
    simp only [actual,Adaptive.history,Adaptive.physicalHistory] at hp ⊢
    rw [← show Adaptive.answer query f k = f (Adaptive.source query (Adaptive.history query f k)) from rfl, hagree k (Nat.lt_succ_self k), hp]

end LorentzMirror.Affine.Raw
