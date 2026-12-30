import LorentzMirror.Escape.Retention.ProbeFragmentRepeat

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- If the total of used line labels and marks is at most half
the per-box budget times the number of boxes, at least half of the
boxes are available for the next physical plane probe. -/
theorem probe_available_boxes_card {I : Type*} [Fintype I]
    (usedLines disclosedMarks : I → ℕ) (L : ℕ)
    (hbudget : 2*(∑ i, (usedLines i+disclosedMarks i)) ≤ L*Fintype.card I) :
    Fintype.card I ≤ 2*(Finset.univ.filter (fun i =>
      usedLines i ≤ L ∧ disclosedMarks i ≤ L)).card := by
  classical
  let available := Finset.univ.filter (fun i => usedLines i ≤ L ∧ disclosedMarks i ≤ L)
  let used := Finset.univ.filter (fun i => ¬(usedLines i ≤ L ∧ disclosedMarks i ≤ L))
  have hbad (i : I) (hi : i ∈ used) : L+1 ≤ usedLines i+disclosedMarks i := by
    have h := (Finset.mem_filter.mp hi).2
    by_contra! hh
    exact h ⟨by omega,by omega⟩
  have hsum : used.card*(L+1) ≤ ∑ i, (usedLines i+disclosedMarks i) := by
    calc
      _ = ∑ _ ∈ used, (L+1) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ used, (usedLines i+disclosedMarks i) := Finset.sum_le_sum hbad
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hsplit : available.card+used.card = Fintype.card I := by
    unfold available used
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  change Fintype.card I ≤ 2*available.card
  by_contra! h
  have hlt : Fintype.card I < 2*used.card := by omega
  have hle := Nat.mul_le_mul_left L hlt.le
  nlinarith [hsum,hbudget,hle]

/-- A previous record with short end pieces and full traversals
has a deterministic used-line budget. Multiplicity of line labels
never increases the bound. -/
theorem probe_usedLines_card_le {Line : Type*} [DecidableEq Line] {I : Type*}
    (records : Finset I) (lines : I → Finset Line)
    (marks turns endpoints fullRows : I → ℕ) (factor : ℕ)
    (hcount : ∀ i ∈ records, (lines i).card ≤
      factor*(marks i+turns i+endpoints i+fullRows i)) :
    (records.biUnion lines).card ≤ factor * ∑ i ∈ records,
      (marks i+turns i+endpoints i+fullRows i) := by
  calc
    _ ≤ ∑ i ∈ records, (lines i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ records, factor*(marks i+turns i+endpoints i+fullRows i) :=
      Finset.sum_le_sum hcount
    _ = _ := (Finset.mul_sum _ _ _).symm

end LorentzMirror.Retention
