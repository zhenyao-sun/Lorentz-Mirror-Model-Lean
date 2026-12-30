import LorentzMirror.Escape.Retention.ClippedDisclosedProbeRows

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The actual next-probe test budgets all prior incoming rows and all
rows through disclosed marks together. Its budget charges a marked
site once per direction, even when earlier probes revisited it. -/
theorem PriorProbeRun.combined_available_boxes {J : Type*}
    (marks : Finset (Σ j, ClippedGrid (width j))) (runs : Finset J) (clock : J → ℕ)
    (tape : ∀ i : J, PriorProbeRun report marks (clock i))
    (W L : ℕ) (hWpos : 0 < W) (hW : ∀ j i, W ≤ width j i)
    (hbudget : 2*((marks.card*(2*d)+2*runs.card)*W + ∑ i ∈ runs, (clock i+1)) ≤
      L*Fintype.card I*W) :
    let rows (j : I) := (runs.biUnion fun i => (tape i).usedRows report).filter fun r => r.box = j
    let sites (j : I) := marks.filter fun z => z.1 = j
    Fintype.card I ≤ 2*(Finset.univ.filter fun j =>
      (rows j ∪ markedCanonicalRows (sites j)).card ≤ L).card := by
  intro rows sites
  let allRows := runs.biUnion fun i => (tape i).usedRows report
  have hrows : (∑ j, (rows j).card) = allRows.card := by
    simpa [rows,allRows] using
      (Finset.sum_card_fiberwise_eq_card_filter allRows (Finset.univ : Finset I) ClippedProbeRow.box)
  have hmarked : (∑ j, (sites j).card) = marks.card := by
    simpa [sites] using
      (Finset.sum_card_fiberwise_eq_card_filter marks (Finset.univ : Finset I) Sigma.fst)
  let used (j : I) := (rows j).card+d*(sites j).card
  have hused : (∑ j, used j) = allRows.card+d*marks.card := by
    simp only [used,Finset.sum_add_distrib,← Finset.mul_sum,hrows,hmarked]
  have hbudget' : 2*(∑ j, (used j+0)) ≤ L*Fintype.card I := by
    simp only [add_zero,hused]
    apply Nat.le_of_mul_le_mul_right (c := W) _ hWpos
    have hb := priorProbeRuns_usedRows_card_le report runs clock tape W hW
    change allRows.card*W ≤ _ at hb
    rw [Nat.mul_assoc,Nat.add_mul]
    refine (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hb (d*marks.card*W))).trans ?_
    rwa [show (marks.card*d+2*runs.card)*W+∑ i ∈ runs,(clock i+1)+d*marks.card*W =
      (marks.card*(2*d)+2*runs.card)*W+∑ i ∈ runs,(clock i+1) by ring]
  have hhalf := probe_available_boxes_card used (fun _ => 0) L hbudget'
  refine hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro j hj
  have hu := (Finset.mem_filter.mp hj).2.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add_left
    ((markedCanonicalRows_card_le (sites j)).trans_eq (Nat.mul_comm _ _)) _).trans hu

end LorentzMirror.Retention.ClippedUnionExterior
