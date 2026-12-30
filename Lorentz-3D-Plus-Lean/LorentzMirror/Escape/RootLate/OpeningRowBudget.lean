import LorentzMirror.Escape.RootLate.LinkedPhysicalClock
import LorentzMirror.Escape.RootLate.ChronologicalCoincidence

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))

theorem lineKey_reverseState (r : State d) : lineKey (reverseState r) = lineKey r := by
  unfold lineKey
  refine Prod.ext rfl ?_
  change Function.update (r.1+r.2.displacement) r.2.1 0 =
      Function.update r.1 r.2.1 0
  funext i
  by_cases hi : i = r.2.1
  · subst i
    simp
  · simp [Function.update_of_ne hi,Port.displacement,hi]

private theorem incidenceLine_of_outState (a : GridState region) :
    incidenceLine a = ⟨(lineKey (outState region a)).1,(lineKey (outState region a)).2⟩ := rfl

/-- The opening linked record has at most one row per physical
incoming line plus the lines through marked sites and the root.
The physical incoming-line bound applies at the synchronized
physical horizon. -/
theorem linkedUsedRows_physical_budget
    (η : MarkedEnvironment d) (hη : ValidMarks η) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d)
    (low high : ℤ) (B n : ℕ)
    (hB : (B : ℤ) = high-low+1)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start n →
      stateAt (matchingField η) s k ≠ s) :
    let L := physicalExteriorLinksWithin region exterior keep
    let V := linkedKnownMarks L start η n
    (linkedUsedRows L start η n).card ≤ n/B+5*d*V.card+3 := by
  intro L V
  have hB0 : 0 < B := by
    have haBox := (hregion _).mp a.1.property
    have hd := Nat.zero_lt_of_lt a.2.1.isLt
    have hh := haBox ⟨0,hd⟩
    omega
  let T := linkedPhysicalClock region η exterior keep start
  let N := T n+1
  let I := interiorTimes η s low high N
  let E := exteriorEntryTimes η s low high N
  let toRow := fun r : Fin d × Site d => (⟨r.1,r.2⟩ : ProbeLine d)
  let rows := (incomingLines η s low high N).image toRow
  have hI := linkedClock_interiorTimes_image region η exterior keep start s low high hregion hexterior hstart n a ha
  change I = (Finset.range n).image (fun j => T j+1) at hI
  have hIcard : I.card ≤ n := by rw [hI]; exact Finset.card_image_le.trans_eq (Finset.card_range n)
  have hknown (k : ℕ) (hk : k ∈ I) (hm : (η (stateAt (matchingField η) s k).1).1 = true) :
      (stateAt (matchingField η) s k).1 ∈ V := by
    rw [hI] at hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_range.mp hj
    have hl : (linkedState L start η n).isSome = true := by simp [L,ha]
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (linkedState_live_earlier region L start η hj'.le hl)
    have hp := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j b hb).1
    have hbpos : b.1.val = (stateAt (matchingField η) s (T j+1)).1 :=
      (congrArg Prod.fst hp).trans (nextIncoming_physical_site _ _ _)
    exact (mem_linkedKnownMarks_iff L start η n _).mpr ⟨j,hj',b,hb,hbpos,hm⟩
  have hstop' : ∀ k, 0 < k → k < N → stateAt (matchingField η) s k ≠ s :=
    fun k h0 hk => hstop k h0 (by dsimp [N,T] at hk; omega)
  have hE := exteriorEntry_budget η s low high hη hB V hknown hstop'
  change E.card*B ≤ I.card+(2*d*V.card+1)*B at hE
  have hEc : E.card ≤ n/B+(2*d*V.card+1) := by
    have he : (E.card-(2*d*V.card+1))*B ≤ n := by
      rw [Nat.mul_sub_right_distrib]
      omega
    have he' := (Nat.le_div_iff_mul_le hB0).mpr he
    omega
  have hrow : rows.card ≤ E.card+2*d*V.card+1 :=
    Finset.card_image_le.trans (incomingLines_count_le hη s low high V hknown hstop')
  have hcover : linkedUsedRows L start η n ⊆
      insert (incidenceLine start) (rows ∪ V.biUnion linesThrough) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Finset.mem_insert_self _ _
    · obtain ⟨j,hj,hrowj⟩ := Finset.mem_biUnion.mp hl
      have hj' := Finset.mem_range.mp hj
      change l ∈ (match linkedState L start η j with
        | none => ∅
        | some b => {incidenceLine b,incidenceLine (b.1,(η b.1.val).2 b.2)}) at hrowj
      cases hb : linkedState L start η j with
      | none => simp [hb] at hrowj
      | some b =>
        have hpos := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j b hb).1
        have hr : incidenceLine b ∈ rows := by
          apply Finset.mem_image.mpr
          let k := T j+1
          have hk : k ∈ I := by rw [hI]; exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
          refine ⟨_,Finset.mem_image.mpr ⟨k,hk,rfl⟩,?_⟩
          have hline : lineKey (outState region b) = lineKey (stateAt (matchingField η) s (T j)) := by
            rw [hpos,nextIncoming,lineKey_reverseState]
          rw [incidenceLine_of_outState]
          change toRow (lineKey (stateAt (matchingField η) s (T j+1-1))) = _
          rw [Nat.add_sub_cancel,hline]
        have he : l = incidenceLine b ∨ l = incidenceLine (b.1,(η b.1.val).2 b.2) := by
          simpa [hb] using hrowj
        rcases he with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hr)
        · by_cases hm : (η b.1.val).1 = true
          · have hV : b.1.val ∈ V := (mem_linkedKnownMarks_iff L start η n _).mpr ⟨j,hj',b,hb,rfl,hm⟩
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨b.1.val,hV,tapePortLine_mem _ _⟩))
          · rw [hη _ (Bool.eq_false_of_not_eq_true hm)]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hr)
  have hmrows : (V.biUnion linesThrough).card ≤ V.card*d := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ V, d := Finset.sum_le_sum fun z _ => linesThrough_card z
      _ = _ := by simp [Nat.mul_comm]
  rw [Nat.mul_comm V.card d] at hmrows
  have htwice : 2*d*V.card = 2*(d*V.card) := Nat.mul_assoc _ _ _
  have hfives : 5*d*V.card = 5*(d*V.card) := Nat.mul_assoc _ _ _
  rw [htwice] at hEc hrow
  rw [hfives]
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_insert_le _ _).trans (by have := Finset.card_union_le rows (V.biUnion linesThrough); omega))

end LorentzMirror.Escape.RootLate
