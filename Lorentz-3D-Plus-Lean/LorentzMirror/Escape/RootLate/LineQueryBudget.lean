import LorentzMirror.Escape.RootLate.ExteriorBudget
import LorentzMirror.Escape.RootLate.LinkGeometry

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

/-- A canonical representative of the line around a directed bond. -/
noncomputable def lineKey {d : ℕ} (s : State d) : Fin d × Site d :=
  (s.2.1,Function.update s.1 s.2.1 0)

theorem lineKey_fixed {d : ℕ} (s : State d) {i : Fin d} (hi : i ≠ s.2.1) :
    (lineKey s).2 i = s.1 i := Function.update_of_ne hi _ _

theorem lineKey_site_injective_on_axis_value {d : ℕ} {s t : State d}
    (hl : lineKey s = lineKey t) (h : s.1 s.2.1 = t.1 t.2.1) : s.1 = t.1 := by
  have ha := congrArg Prod.fst hl
  change s.2.1 = t.2.1 at ha
  funext i
  by_cases hi : i = s.2.1
  · subst i
    simpa only [← ha] using h
  · have hv := congrFun (congrArg Prod.snd hl) i
    rwa [lineKey_fixed _ hi,lineKey_fixed _ (ha ▸ hi)] at hv

/-- Coincidence queries on a stopped finite physical trajectory can be
charged to a line, an old value and the incoming port. This also handles
different interior passages on the same axis-parallel line. -/
theorem line_coordinate_query_budget {d N : ℕ} (ω : Environment d) (s : State d)
    (hstop : ∀ k, 0 < k → k < N → stateAt ω s k ≠ s)
    (lines : Finset (Fin d × Site d)) (values : Finset ℤ) (Q : Finset (Fin N))
    (hline : ∀ k ∈ Q, lineKey (stateAt ω s k.val) ∈ lines)
    (hval : ∀ k ∈ Q, let u := stateAt ω s k.val; u.1 u.2.1 ∈ values) :
    Q.card ≤ lines.card * values.card * Fintype.card (Port d) := by
  let f : ↥Q → (↥lines × ↥values) × Port d := fun k =>
    let u := stateAt ω s k.val.val
    (⟨⟨lineKey u,hline k.val k.property⟩,⟨u.1 u.2.1,hval k.val k.property⟩⟩,u.2)
  have hf : Function.Injective f := by
    intro k l h
    have hl := congrArg (fun q => q.1.1.val) h
    have hv := congrArg (fun q => q.1.2.val) h
    have hp := congrArg Prod.snd h
    have hx := lineKey_site_injective_on_axis_value hl hv
    apply Subtype.ext
    apply before_firstReturn_bond_injective ω s hstop
    exact congrArg physicalBond (Prod.ext hx hp)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Transverse ineligibility is charged to the pair of lines and the
incoming port. The old line can be a line through a disclosed mark or
through the virtual marked origin. -/
theorem line_transverse_query_budget {d N : ℕ} (ω : Environment d) (s : State d)
    (hstop : ∀ k, 0 < k → k < N → stateAt ω s k ≠ s)
    (lines oldLines : Finset (Fin d × Site d)) (Q : Finset (Fin N))
    (hline : ∀ k ∈ Q, lineKey (stateAt ω s k.val) ∈ lines)
    (hold : ∀ k ∈ Q, ∃ a ∈ oldLines,
      a.1 ≠ (stateAt ω s k.val).2.1 ∧ onLine a.1 a.2 (stateAt ω s k.val).1) :
    Q.card ≤ lines.card * oldLines.card * Fintype.card (Port d) := by
  let old (k : ↥Q) := Classical.choose (hold k.val k.property)
  have ho (k : ↥Q) := Classical.choose_spec (hold k.val k.property)
  let f : ↥Q → (↥lines × ↥oldLines) × Port d := fun k =>
    let u := stateAt ω s k.val.val
    (⟨⟨lineKey u,hline k.val k.property⟩,⟨old k,(ho k).1⟩⟩,u.2)
  have hf : Function.Injective f := by
    intro k l h
    let u := stateAt ω s k.val.val
    let v := stateAt ω s l.val.val
    have hline' : lineKey u = lineKey v := congrArg (fun q => q.1.1.val) h
    have hold' : old k = old l := congrArg (fun q => q.1.2.val) h
    have hp : u.2 = v.2 := congrArg (fun q : (↥lines × ↥oldLines) × Port d => q.2) h
    have htrav : onLine (lineKey u).1 (lineKey u).2 u.1 :=
      fun i hi => (lineKey_fixed _ hi).symm
    have htrav' : onLine (lineKey u).1 (lineKey u).2 v.1 := by
      rw [hline']
      exact fun i hi => (lineKey_fixed _ hi).symm
    have hold'u : onLine (old k).1 (old k).2 u.1 := (ho k).2.2
    have hold'v : onLine (old k).1 (old k).2 v.1 := hold'.symm ▸ (ho l).2.2
    have hx := transverse_link_intersection_unique (Ne.symm (ho k).2.1)
      _ _ _ _ htrav hold'u htrav' hold'v
    apply Subtype.ext
    apply before_firstReturn_bond_injective ω s hstop
    exact congrArg physicalBond (Prod.ext hx hp)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem lineKey_straight_step {d : ℕ} (ω : Environment d) (s : State d)
    (h : (step ω s).2 = s.2) : lineKey (step ω s) = lineKey s := by
  apply Prod.ext
  · change (step ω s).2.1 = s.2.1
    exact congrArg Prod.fst h
  · have hp := congrArg Prod.fst h
    change (step ω s).2.1 = s.2.1 at hp
    change Function.update (step ω s).1 (step ω s).2.1 0 =
      Function.update s.1 s.2.1 0
    rw [hp]
    funext i
    by_cases hi : i = s.2.1
    · subst i; simp
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      change s.1 i + s.2.displacement i = s.1 i
      simp [Port.displacement,hi]

/-- The lines actually used by incoming decisions strictly before the
physical stop. Every new line starts with the root, an exterior entry,
or a preceding marked arrival. -/
noncomputable def incomingLines {d : ℕ} (η : MarkedEnvironment d) (s : State d)
    (low high : ℤ) (N : ℕ) : Finset (Fin d × Site d) :=
  (interiorTimes η s low high N).image
    (fun k => lineKey (stateAt (matchingField η) s (k-1)))

theorem incomingLines_count_le {d N : ℕ} {η : MarkedEnvironment d}
    (hη : ValidMarks η) (s : State d) (low high : ℤ)
    (V : Finset (Site d))
    (hknown : ∀ k ∈ interiorTimes η s low high N,
      (η (stateAt (matchingField η) s k).1).1 = true → (stateAt (matchingField η) s k).1 ∈ V)
    (hstop : ∀ k, 0 < k → k < N → stateAt (matchingField η) s k ≠ s) :
    (incomingLines η s low high N).card ≤
      (exteriorEntryTimes η s low high N).card + 2*d*V.card + 1 := by
  classical
  let ω := matchingField η
  let K := fun k => lineKey (stateAt ω s (k-1))
  let E := exteriorEntryTimes η s low high N
  let M := (Finset.range N).filter fun k => (stateAt ω s k).1 ∈ V
  let C := insert 0 (E ∪ M)
  have hz : incomingLines η s low high N ⊆ C.image (fun j => lineKey (stateAt ω s j)) := by
    intro l hl
    let U := (interiorTimes η s low high N).filter fun k => K k = l
    have hU : U.Nonempty := by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hl
      exact ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩
    let k := U.min' hU
    obtain ⟨hk,hkl⟩ := Finset.mem_filter.mp (Finset.min'_mem U hU)
    obtain ⟨hr,hk₀,hkin⟩ := Finset.mem_filter.mp hk
    have hkN := Finset.mem_range.mp hr
    refine Finset.mem_image.mpr ⟨k-1,?_,hkl⟩
    by_cases h₀ : k-1 = 0
    · rw [h₀]
      exact Finset.mem_insert_self _ _
    by_cases hout : inBoxAt η s low high (k-1)
    · have hki : k-1 ∈ interiorTimes η s low high N :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hout⟩
      have hm : (η (stateAt ω s (k-1)).1).1 = true := by
        by_contra h
        have hb : (η (stateAt ω s (k-1)).1).1 = false := Bool.eq_false_of_not_eq_true h
        have htime : k-1-1+1 = k-1 := by omega
        have he : (stateAt ω s (k-1)).2 = (stateAt ω s (k-1-1)).2 := by
          have h' := hη _ hb
          rw [← htime,stateAt_succ] at h' ⊢
          change (η ((stateAt ω s (k-1-1)).1 + (stateAt ω s (k-1-1)).2.displacement)).2 =
            Matching.straight d at h'
          change (η ((stateAt ω s (k-1-1)).1 + (stateAt ω s (k-1-1)).2.displacement)).2
            (stateAt ω s (k-1-1)).2.opposite = (stateAt ω s (k-1-1)).2
          rw [h']
          exact Port.opposite_opposite _
        have hkeys : K (k-1) = K k := by
          change lineKey (stateAt ω s (k-1-1)) = lineKey (stateAt ω s (k-1))
          have hstep : stateAt ω s (k-1) = step ω (stateAt ω s (k-1-1)) := by
            conv_lhs => rw [← htime,stateAt_succ]
          rw [hstep]
          rw [hstep] at he
          exact (lineKey_straight_step _ _ he).symm
        have hu : k-1 ∈ U := Finset.mem_filter.mpr ⟨hki,hkeys.trans hkl⟩
        have hmin := Finset.min'_le U (k-1) hu
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_union_right E
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hknown _ hki hm⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left M
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
          have he : k-1+1 = k := by omega
          rw [he]
          exact ⟨hkN,hout,hkin⟩⟩))
  have hM : M.card ≤ 2*d*V.card := count_visits_before_return ω s N hstop V
  calc
    _ ≤ (C.image (fun j => lineKey (stateAt ω s j))).card := Finset.card_le_card hz
    _ ≤ C.card := Finset.card_image_le
    _ ≤ (E ∪ M).card+1 := Finset.card_insert_le _ _
    _ ≤ _ := by
      change (E ∪ M).card+1 ≤ E.card+2*d*V.card+1
      have he := Finset.card_union_le E M
      omega

/-- All coordinate witnesses, including the virtual origin. -/
noncomputable def oldValueSet {d : ℕ} (V : Finset (Site d)) : Finset ℤ :=
  insert 0 (V.biUnion (fun z => Finset.univ.image z))

theorem oldValueSet_card {d : ℕ} (V : Finset (Site d)) : (oldValueSet V).card ≤ d*V.card+1 := by
  have h : (V.biUnion (fun z => Finset.univ.image z)).card ≤ V.card*d := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ V, d := by
        apply Finset.sum_le_sum
        intro z _
        simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := z))
      _ = _ := by simp
  unfold oldValueSet
  exact (Finset.card_insert_le _ _).trans (by simpa only [Nat.mul_comm] using Nat.add_le_add_right h 1)

/-- Fixed-path count for the predictable coincidence opportunities in
the actual interior clock. The incoming port at the next site is used
as the final part of the injection, so exterior jumps do not require
splitting the coordinate lists in chronological order. -/
theorem interior_coincidence_budget {d N : ℕ} {η : MarkedEnvironment d}
    (hη : ValidMarks η) (s : State d) (low high : ℤ) (V : Finset (Site d))
    (hknown : ∀ k ∈ interiorTimes η s low high N,
      (η (stateAt (matchingField η) s k).1).1 = true → (stateAt (matchingField η) s k).1 ∈ V)
    (hstop : ∀ k, 0 < k → k < N → stateAt (matchingField η) s k ≠ s)
    (Q : Finset (Fin N))
    (hinside : ∀ k ∈ Q, k.val+1 ∈ interiorTimes η s low high N)
    (hvalue : ∀ k ∈ Q, let u := stateAt (matchingField η) s k.val
      (step (matchingField η) u).1 u.2.1 ∈ oldValueSet V) :
    Q.card ≤ ((exteriorEntryTimes η s low high N).card + 2*d*V.card+1) *
      (d*V.card+1) * Fintype.card (Port d) := by
  classical
  let ω := matchingField η
  let L := incomingLines η s low high N
  let W := oldValueSet V
  let f : ↥Q → (↥L × ↥W) × Port d := fun k =>
    let u := stateAt ω s k.val.val
    (⟨⟨lineKey u,Finset.mem_image.mpr ⟨k.val.val+1,hinside k.val k.property,by simp [u,ω]⟩⟩,
       ⟨(step ω u).1 u.2.1,hvalue k.val k.property⟩⟩,u.2)
  have hf : Function.Injective f := by
    intro a b h
    let u := stateAt ω s a.val.val
    let v := stateAt ω s b.val.val
    have hl : lineKey u = lineKey v := congrArg (fun q => q.1.1.val) h
    have hv : (step ω u).1 u.2.1 = (step ω v).1 v.2.1 := congrArg (fun q => q.1.2.val) h
    have hp : u.2 = v.2 := congrArg (fun q : (↥L × ↥W) × Port d => q.2) h
    change u.1 u.2.1 + u.2.displacement u.2.1 = v.1 v.2.1 + v.2.displacement v.2.1 at hv
    have hv' : u.1 u.2.1 = v.1 v.2.1 := by
      have he : u.2.displacement u.2.1 = v.2.displacement v.2.1 :=
        congrArg (fun w : Port d => w.displacement w.1) hp
      omega
    have hx := lineKey_site_injective_on_axis_value hl hv'
    apply Subtype.ext
    apply before_firstReturn_bond_injective ω s hstop
    exact congrArg physicalBond (Prod.ext hx hp)
  have hcard : Q.card ≤ L.card * W.card * Fintype.card (Port d) := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf
  exact hcard.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (incomingLines_count_le hη s low high V hknown hstop) (oldValueSet_card V)))

/-- Combine the incoming-line injection with the full-row passage
accounting. The bound depends on the number of interior decisions,
regardless of the physical durations of exterior connections. -/
theorem interior_coincidence_budget_by_passages {d N B : ℕ} {η : MarkedEnvironment d}
    (hη : ValidMarks η) (s : State d) (low high : ℤ) (V : Finset (Site d))
    (hB : 0 < B) (hwidth : (B:ℤ) = high-low+1)
    (hknown : ∀ k ∈ interiorTimes η s low high N,
      (η (stateAt (matchingField η) s k).1).1 = true → (stateAt (matchingField η) s k).1 ∈ V)
    (hstop : ∀ k, 0 < k → k < N → stateAt (matchingField η) s k ≠ s)
    (Q : Finset (Fin N))
    (hinside : ∀ k ∈ Q, k.val+1 ∈ interiorTimes η s low high N)
    (hvalue : ∀ k ∈ Q, let u := stateAt (matchingField η) s k.val
      (step (matchingField η) u).1 u.2.1 ∈ oldValueSet V) :
    Q.card ≤ ((interiorTimes η s low high N).card/B + 4*d*V.card + 3) *
      (d*V.card+1) * (2*d) := by
  let T := (interiorTimes η s low high N).card
  let E := (exteriorEntryTimes η s low high N).card
  have h := exteriorEntry_budget η s low high hη hwidth V hknown hstop
  change E*B ≤ T+(2*d*V.card+1)*B at h
  have hm := Nat.mod_add_div T B
  have hmod := Nat.mod_lt T hB
  have ht : T ≤ (T/B+1)*B := by
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (T/B)]
    omega
  have hE : E ≤ T/B+2*d*V.card+2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hB
    rw [show T/B+2*d*V.card+2 = (T/B+1)+(2*d*V.card+1) by omega, Nat.add_mul]
    exact h.trans (Nat.add_le_add_right ht _)
  have hL : E+2*d*V.card+1 ≤ T/B+4*d*V.card+3 := by
    rw [show 4*d*V.card = (2*d*V.card)+(2*d*V.card) by ring]
    omega
  have hc := interior_coincidence_budget hη s low high V hknown hstop Q hinside hvalue
  change Q.card ≤ (E+2*d*V.card+1)*(d*V.card+1)*_ at hc
  have hport : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  rw [hport] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL))

end LorentzMirror.Escape.RootLate
