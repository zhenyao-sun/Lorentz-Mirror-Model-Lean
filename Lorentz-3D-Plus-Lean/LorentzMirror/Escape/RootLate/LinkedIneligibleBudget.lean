import LorentzMirror.Escape.RootLate.LinkedIncidenceDistinct
import LorentzMirror.Escape.RootLate.OpeningRowBudget

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}

theorem linkedUsedRows_mono_time (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) {i n : ℕ} (hin : i ≤ n) :
    linkedUsedRows L start η i ⊆ linkedUsedRows L start η n := by
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact Finset.mem_insert_self _ _
  · obtain ⟨j,hj,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hin),hl⟩)

theorem linkedUsedRows_mem_incoming (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) {j n : ℕ} (hjn : j < n) {a : GridState region}
    (ha : linkedState L start η j = some a) :
    incidenceLine a ∈ linkedUsedRows L start η n := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr hjn,?_⟩
  simp [ha]

/-- Every unavailable seed query is at a marked site (including the
virtual root), or at the intersection of its incoming line and a
transverse line in the full record. An old unmarked decision used both
ports on its line, so a return to that site has to use a transverse line. -/
theorem linkedIneligible_site_or_transverse
    (η : MarkedEnvironment d) (hη : ValidMarks η) (exterior : Environment d)
    (keep : Set (Site d)) (start endState : GridState region) (s : State d) (j n : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hn : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some endState)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start n →
      stateAt (matchingField η) s k ≠ s)
    (hjn : j < n) (a : GridState region) :
    let L := physicalExteriorLinksWithin region exterior keep
    let V := insert (0 : Site d) (linkedKnownMarks L start η n)
    let U := linkedUsedRows L start η n
    linkedState L start η j = some a → η ∉ linkedSeedEligible L start j →
    a.1.val ∈ V ∨ ∃ v ∈ U ∪ V.biUnion linesThrough, v.axis ≠ a.2.1 ∧ v.Contains a.1.val := by
  intro L V U ha hbad
  by_cases hm : a.1.val ∈ V
  · exact Or.inl hm
  · right
    have hz : a.1.val ≠ 0 := fun he => hm (he ▸ Finset.mem_insert_self _ _)
    by_cases hf : ∀ k < j, ∀ y, linkedState L start η k = some y → y.1.val ≠ a.1.val
    · by_cases hr : ∀ v ∈ linkedUsedRows L start η j, v.axis ≠ a.2.1 → ¬v.Contains a.1.val
      · have ho : ¬∀ z ∈ insert (0 : Site d) (linkedKnownMarks L start η j),
          ∀ i, i ≠ a.2.1 → ¬(tapePortLine z i).Contains a.1.val :=
          fun h => hbad ⟨a,ha,hz,hf,hr,h⟩
        push_neg at ho
        obtain ⟨z,hz',i,hi,hcontains⟩ := ho
        have hzV : z ∈ V := by
          rcases Finset.mem_insert.mp hz' with rfl | hmark
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            obtain ⟨k,hk,b,hb,he,ht⟩ := (mem_linkedKnownMarks_iff L start η j z).mp hmark
            exact (mem_linkedKnownMarks_iff L start η n z).mpr ⟨k,hk.trans hjn,b,hb,he,ht⟩
        exact ⟨tapePortLine z i,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z,hzV,tapePortLine_mem z i⟩),hi,hcontains⟩
      · push_neg at hr
        obtain ⟨v,hv,haxis,hcontains⟩ := hr
        exact ⟨v,Finset.mem_union_left _ (linkedUsedRows_mono_time L start η hjn.le hv),
          haxis,hcontains⟩
    · push_neg at hf
      obtain ⟨k,hkj,y,hy,he⟩ := hf
      have hflag : (η y.1.val).1 = false := by
        apply Bool.eq_false_of_not_eq_true
        intro h
        apply hm
        exact Finset.mem_insert_of_mem ((mem_linkedKnownMarks_iff L start η n a.1.val).mpr
          ⟨k,hkj.trans hjn,y,hy,he,he ▸ h⟩)
      obtain ⟨hinc,hout⟩ := linkedPhysicalClock_incidence_distinct region η exterior keep start
        endState s n hexterior hstart hn hstop hkj hjn hy ha
      have haxis : y.2.1 ≠ a.2.1 := by
        intro h
        rcases port_same_axis_eq_or_opposite y.2 a.2 h with hp | hp
        · exact hinc (Prod.ext (Subtype.ext he.symm) hp.symm)
        · apply hout
          exact Prod.ext (Subtype.ext he.symm)
            (by
              have hop := congrArg Port.opposite hp
              rw [Port.opposite_opposite] at hop
              exact hop.symm.trans (congrArg (fun m : Matching d => m y.2) (hη _ hflag)).symm)
      exact ⟨incidenceLine y,Finset.mem_union_left _ (linkedUsedRows_mem_incoming L start η
        (hkj.trans hjn) hy),haxis,he ▸ incidenceLine_contains y⟩

/-- A uniform bound for ineligible queries in any portion of a genuine
stopped linked history. Every charge is to a physical incoming half-port
at one of the two kinds of identified sites. -/
theorem linkedIneligible_physical_count
    (η : MarkedEnvironment d) (hη : ValidMarks η) (exterior : Environment d)
    (keep : Set (Site d)) (start endState : GridState region) (s : State d) (n : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hn : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some endState)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start n →
      stateAt (matchingField η) s k ≠ s)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range n) :
    let L := physicalExteriorLinksWithin region exterior keep
    let V := insert (0 : Site d) (linkedKnownMarks L start η n)
    let U := linkedUsedRows L start η n
    (Q.filter fun j => η ∉ linkedSeedEligible L start j).card ≤
      (V.card+U.card*(U.card+V.card*d))*Fintype.card (Port d) := by
  intro L V U
  let S := Q.filter fun j => η ∉ linkedSeedEligible L start j
  let W := U ∪ V.biUnion linesThrough
  have hlt (j : ↥S) : j.val < n := Finset.mem_range.mp (hQ (Finset.mem_filter.mp j.property).1)
  have hlive : (linkedState L start η n).isSome = true := by simp [L,hn]
  have hex (j : ↥S) : ∃ a, linkedState L start η j.val = some a :=
    Option.isSome_iff_exists.mp (linkedState_live_earlier region L start η (hlt j).le hlive)
  let a (j : ↥S) := (hex j).choose
  have ha (j : ↥S) := (hex j).choose_spec
  have huniq : Function.Injective a := by
    intro i j he
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((linkedPhysicalClock_incidence_distinct region η exterior keep start
        endState s n hexterior hstart hn hstop h (hlt j) (ha i) (ha j)).1 he.symm)
    · exact h
    · exact False.elim ((linkedPhysicalClock_incidence_distinct region η exterior keep start
        endState s n hexterior hstart hn hstop h (hlt i) (ha j) (ha i)).1 he)
  have hc (j : ↥S) (hm : (a j).1.val ∉ V) :
      ∃ v ∈ W, v.axis ≠ (a j).2.1 ∧ v.Contains (a j).1.val :=
    (linkedIneligible_site_or_transverse η hη exterior keep start endState s j.val n
      hexterior hstart hn hstop (hlt j) (a j) (ha j) (Finset.mem_filter.mp j.property).2).resolve_left hm
  let old (j : ↥S) (hm : (a j).1.val ∉ V) := (hc j hm).choose
  have hold (j : ↥S) (hm : (a j).1.val ∉ V) := (hc j hm).choose_spec
  let f (j : ↥S) : (↥V ⊕ (↥U × ↥W)) × Port d :=
    (if hm : (a j).1.val ∈ V then Sum.inl ⟨(a j).1.val,hm⟩ else
      Sum.inr (⟨incidenceLine (a j),linkedUsedRows_mem_incoming L start η (hlt j) (ha j)⟩,
        ⟨old j hm,(hold j hm).1⟩), (a j).2)
  have hf : Function.Injective f := by
    intro i j he
    have hp : (a i).2 = (a j).2 := congrArg (fun q : (↥V ⊕ (↥U × ↥W)) × Port d => q.2) he
    have hfirst := congrArg Prod.fst he
    apply huniq
    apply Prod.ext _ hp
    apply Subtype.ext
    by_cases hi : (a i).1.val ∈ V <;> by_cases hj : (a j).1.val ∈ V
    · simpa [f,hi,hj] using hfirst
    · simp [f,hi,hj] at hfirst
    · simp [f,hi,hj] at hfirst
    · simp only [f,dif_neg hi,dif_neg hj,Sum.inr.injEq,Prod.mk.injEq,Subtype.mk.injEq] at hfirst
      exact ProbeLine.intersection_unique (incidenceLine (a i)) (old i hi) (hold i hi).2.1.symm
        (incidenceLine_contains _) (hold i hi).2.2
        (hfirst.1 ▸ incidenceLine_contains _) (hfirst.2 ▸ (hold j hj).2.2)
  have hw : W.card ≤ U.card+V.card*d := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ V, d := Finset.sum_le_sum fun z _ => linesThrough_card z
      _ = _ := by simp [Nat.mul_comm]
  exact (by simpa only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe]
    using Fintype.card_le_of_injective f hf : S.card ≤ _).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _))

end LorentzMirror.Escape.RootLate
