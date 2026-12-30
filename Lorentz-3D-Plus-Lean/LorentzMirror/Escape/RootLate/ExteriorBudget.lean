import LorentzMirror.Escape.RootLate.BlankPassage
import LorentzMirror.Escape.Retention.LateQueryBudget

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (η : MarkedEnvironment d) (s : State d) (low high : ℤ)

def inBoxAt (k : ℕ) : Prop := inCoordinateBox low high (stateAt (matchingField η) s k).1

/-- Entries are indexed by the last outside state before an inside
decision, using physical chronology throughout. -/
noncomputable def exteriorEntryTimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i =>
    i+1 < N ∧ ¬ inBoxAt η s low high i ∧ inBoxAt η s low high (i+1)

noncomputable def interiorTimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun k => 0 < k ∧ inBoxAt η s low high k

private theorem exists_passageEnd (N i : ℕ) (hi : i < N) :
    ∃ j, i < j ∧ j ≤ N ∧ (j = N ∨ ¬ inBoxAt η s low high j) :=
  ⟨N,hi,le_rfl,Or.inl rfl⟩

noncomputable def passageEnd (N i : ℕ) : ℕ :=
  if hi : i < N then Nat.find (exists_passageEnd η s low high N i hi) else N

theorem passageEnd_spec {N i : ℕ} (hi : i < N) :
    i < passageEnd η s low high N i ∧ passageEnd η s low high N i ≤ N ∧
      (passageEnd η s low high N i = N ∨ ¬ inBoxAt η s low high (passageEnd η s low high N i)) := by
  rw [passageEnd,dif_pos hi]
  exact Nat.find_spec (exists_passageEnd η s low high N i hi)

theorem passageEnd_interior {N i j : ℕ} (hi : i < N) (hij : i < j)
    (hj : j < passageEnd η s low high N i) : inBoxAt η s low high j := by
  have hN := (passageEnd_spec η s low high hi).2.1
  have hjN := hj.le.trans hN
  rw [passageEnd,dif_pos hi] at hj
  exact Classical.byContradiction fun h => Nat.find_min _ hj ⟨hij,hjN,Or.inr h⟩

noncomputable def passageQueries (N i : ℕ) : Finset ℕ :=
  Finset.Ico (i+1) (passageEnd η s low high N i)

theorem exteriorPassageQueries_subset {N i : ℕ} (hi : i ∈ exteriorEntryTimes η s low high N) :
    passageQueries η s low high N i ⊆ interiorTimes η s low high N := by
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  intro q hq
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hq
  have hEnd := passageEnd_spec η s low high hiN
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb.trans_le hEnd.2.1),
    by omega,passageEnd_interior η s low high hiN (by omega) hb⟩

theorem exteriorPassageQueries_disjoint {N i j : ℕ}
    (hi : i ∈ exteriorEntryTimes η s low high N)
    (hj : j ∈ exteriorEntryTimes η s low high N) (hne : i ≠ j) :
    Disjoint (passageQueries η s low high N i) (passageQueries η s low high N j) := by
  have hbefore {a b : ℕ} (ha : a ∈ exteriorEntryTimes η s low high N)
      (hb : b ∈ exteriorEntryTimes η s low high N) (hab : a < b) :
      Disjoint (passageQueries η s low high N a) (passageQueries η s low high N b) := by
    have haN := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbout := (Finset.mem_filter.mp hb).2.2.1
    have hend : passageEnd η s low high N a ≤ b :=
      le_of_not_gt fun h => hbout (passageEnd_interior η s low high haN hab h)
    rw [Finset.disjoint_left]
    intro q hqa hqb
    have h₁ := (Finset.mem_Ico.mp hqa).2
    have h₂ := (Finset.mem_Ico.mp hqb).1
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact hbefore hi hj h
  · exact (hbefore hj hi h).symm

/-- All completely blank passages that end before the cutoff consume a
full row of actual interior decisions. -/
theorem exteriorPassage_blank_row (hη : ValidMarks η) {N i : ℕ}
    (hi : i ∈ exteriorEntryTimes η s low high N)
    (hcomplete : passageEnd η s low high N i < N)
    (hblank : ∀ k ∈ passageQueries η s low high N i,
      (η (stateAt (matchingField η) s k).1).1 = false) :
    ((passageQueries η s low high N i).card : ℤ) = high-low+1 := by
  let j := passageEnd η s low high N i
  let n := j-i-1
  have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  obtain ⟨hi₁,hiout,hiin⟩ := (Finset.mem_filter.mp hi).2
  have hjs := passageEnd_spec η s low high hiN
  have hjout : ¬ inBoxAt η s low high j := hjs.2.2.resolve_left hcomplete.ne
  have hinit : i+1 < j := by
    by_contra! h
    have hjpos : i < j := hjs.1
    have he : j = i+1 := by omega
    exact hjout (he.symm ▸ hiin)
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : i + (n+1) = j := by dsimp [n]; omega
  let start := stateAt (matchingField η) s i
  have hstart : ¬ inCoordinateBox low high start.1 := hiout
  have hfin : ¬ inCoordinateBox low high (stateAt (matchingField η) start (n+1)).1 := by
    rw [← stateAt_add, hn']
    exact hjout
  have hinside (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
      inCoordinateBox low high (stateAt (matchingField η) start k).1 := by
    rw [← stateAt_add]
    exact passageEnd_interior η s low high hiN (by omega) (by dsimp [n] at hk; omega)
  have hbl (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
      (η (stateAt (matchingField η) start k).1).1 = false := by
    rw [← stateAt_add]
    exact hblank (i+k) (Finset.mem_Ico.mpr ⟨by omega, by dsimp [n] at hk; omega⟩)
  have hrow := blankPassage_fullRow hη start low high hn hstart hinside hfin hbl
  unfold passageQueries
  rw [Nat.card_Ico]
  change ((j-(i+1):ℕ):ℤ) = _
  rw [show j-(i+1) = n by dsimp [n]; omega]
  exact hrow

/-- The actual exterior entries before a root stop are accounted for by
marked visits, complete blank rows, or the unique incomplete last row. -/
theorem exteriorEntry_budget (hη : ValidMarks η) {N B : ℕ} (hB : (B : ℤ) = high-low+1)
    (V : Finset (Site d))
    (hknown : ∀ k ∈ interiorTimes η s low high N,
      (η (stateAt (matchingField η) s k).1).1 = true → (stateAt (matchingField η) s k).1 ∈ V)
    (hstop : ∀ k, 0 < k → k < N → stateAt (matchingField η) s k ≠ s) :
    (exteriorEntryTimes η s low high N).card * B ≤
      (interiorTimes η s low high N).card + (2*d*V.card+1)*B := by
  classical
  let E := exteriorEntryTimes η s low high N
  let Q := passageQueries η s low high N
  let marked (i : ℕ) := ∃ k ∈ Q i, (η (stateAt (matchingField η) s k).1).1 = true
  let M := E.filter marked
  let U := E.filter fun i => passageEnd η s low high N i = N
  let F := E.filter fun i => ¬ marked i ∧ passageEnd η s low high N i < N
  have hcover : E ⊆ M ∪ U ∪ F := by
    intro i hi
    by_cases hm : marked i
    · exact Finset.mem_union_left F (Finset.mem_union_left U (Finset.mem_filter.mpr ⟨hi,hm⟩))
    by_cases hu : passageEnd η s low high N i = N
    · exact Finset.mem_union_left F (Finset.mem_union_right M (Finset.mem_filter.mpr ⟨hi,hu⟩))
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hh := (passageEnd_spec η s low high hiN).2.1
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hm,lt_of_le_of_ne hh hu⟩)
  have hU : U.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    by_contra hne
    have hbad {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hab : a < b) : False := by
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb,_⟩ := Finset.mem_filter.mp hb
      have haN := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbN := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact (Finset.mem_filter.mp hb).2.2.1
        (passageEnd_interior η s low high haN hab (he.symm ▸ hbN))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hbad hi hj h
    · exact hbad hj hi h
  have hM : M.card ≤ 2*d*V.card := by
    have hw (i : ↥M) : ∃ k ∈ Q i.val, (η (stateAt (matchingField η) s k).1).1 = true :=
      (Finset.mem_filter.mp i.property).2
    let choose := fun i : ↥M => Classical.choose (hw i)
    let A := (Finset.range N).filter (fun k => (stateAt (matchingField η) s k).1 ∈ V)
    have hmem (i : ↥M) : choose i ∈ A := by
      obtain ⟨hqi,hm⟩ := Classical.choose_spec (hw i)
      have hi := (Finset.mem_filter.mp i.property).1
      have hk := exteriorPassageQueries_subset η s low high hi hqi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,hknown _ hk hm⟩
    let f : ↥M → ↥A := fun i => ⟨choose i,hmem i⟩
    have hfi : Function.Injective f := by
      intro i j he
      have hh : choose i = choose j := congrArg Subtype.val he
      apply Subtype.ext
      by_contra hij
      have hdis := exteriorPassageQueries_disjoint η s low high (Finset.mem_filter.mp i.property).1
        (Finset.mem_filter.mp j.property).1 hij
      have hqi : choose i ∈ Q i.val := (Classical.choose_spec (hw i)).1
      have hqj : choose j ∈ Q j.val := (Classical.choose_spec (hw j)).1
      rw [← hh] at hqj
      exact (Finset.disjoint_left.mp hdis) hqi hqj
    have hc := Fintype.card_le_of_injective f hfi
    simp only [Fintype.card_coe] at hc
    exact hc.trans (count_visits_before_return (matchingField η) s N hstop V)
  have hF : F.card * B ≤ (interiorTimes η s low high N).card := by
    have hq (i : ℕ) (hi : i ∈ F) : (Q i).card = B := by
      obtain ⟨he,hm,hc⟩ := Finset.mem_filter.mp hi
      have hb (k : ℕ) (hk : k ∈ Q i) : (η (stateAt (matchingField η) s k).1).1 = false := by
        by_contra! h
        exact hm ⟨k,hk,Bool.eq_true_of_not_eq_false h⟩
      have hr := exteriorPassage_blank_row η s low high hη he hc hb
      exact_mod_cast hr.trans hB.symm
    have hd : (F : Set ℕ).PairwiseDisjoint Q :=
      fun i hi j hj hne => exteriorPassageQueries_disjoint η s low high
        (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
    calc
      _ = ∑ i ∈ F, B := by simp
      _ = ∑ i ∈ F, (Q i).card := Finset.sum_congr rfl (fun i hi => (hq i hi).symm)
      _ = (F.biUnion Q).card := (Finset.card_biUnion hd).symm
      _ ≤ _ := Finset.card_le_card (by
        intro k hk
        obtain ⟨i,hi,hki⟩ := Finset.mem_biUnion.mp hk
        exact exteriorPassageQueries_subset η s low high (Finset.mem_filter.mp hi).1 hki)
  have hE : E.card ≤ M.card + U.card + F.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (by
      have h := Finset.card_union_le M U
      omega))
  have hE' := Nat.mul_le_mul_right B hE
  rw [Nat.add_mul,Nat.add_mul] at hE'
  have hM' := Nat.mul_le_mul_right B hM
  have hU' := Nat.mul_le_mul_right B hU
  simp only [Nat.one_mul] at hU'
  rw [Nat.add_mul,Nat.one_mul]
  change E.card * B ≤ _
  omega

end LorentzMirror.Escape.RootLate
