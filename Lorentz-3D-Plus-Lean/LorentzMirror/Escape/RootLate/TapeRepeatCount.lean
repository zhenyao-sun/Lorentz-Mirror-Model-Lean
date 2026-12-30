import LorentzMirror.Escape.RootLate.TapeRepeatedQueries
import LorentzMirror.Escape.RootLate.ActualUnsafeInclusion

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {region : Finset (Site d)}

/-- All rows actually reached or finitely anticipated by the live
tape. On a turn the whole preceding stock is retired. -/
noncomputable def tapeRowStock (L : ExteriorLinks ↥region d) (cap : ℕ)
    (t : RootFlightTape region) : Finset (ProbeLine d) :=
  t.rows ∪ straightRowsAhead L t.flightStart cap

theorem tapeRowStock_incidence (L : ExteriorLinks ↥region d) (cap : ℕ)
    (t : RootFlightTape region) {n : ℕ} (hn : n ≤ cap) {a : GridState region}
    (ha : straightArrival L t.flightStart n = some a) : incidenceLine a ∈ tapeRowStock L cap t :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),by simp [ha]⟩)

theorem tapeRowStock_used (L : ExteriorLinks ↥region d) (cap : ℕ)
    (t : RootFlightTape region) (R : DepartureCylinder d) (rows : Finset (ProbeLine d))
    (hR : TapeReportInvariant L cap t R) (ht : TapeIncidenceInvariant L cap t rows)
    (z : Site d) (a : Port d) (ha : (z,a) ∈ t.used) :
    tapePortLine z a.1 ∈ tapeRowStock L cap t := by
  rcases ht.used z a ha with h | h | ⟨n,hn,b,hb,hpair⟩
  · exact Finset.mem_union_left _ (ht.retired_subset h)
  · exact Finset.mem_union_left _ (hR.lastCovered z h a.1)
  · have he : tapePortLine z a.1 = incidenceLine b := by
      rcases Finset.mem_insert.mp hpair with hp | hp
      · rcases Prod.mk.inj hp with ⟨rfl,rfl⟩
        rfl
      · rcases Prod.mk.inj (Finset.mem_singleton.mp hp) with ⟨rfl,rfl⟩
        rfl
    rw [he]
    exact tapeRowStock_incidence L cap t (hn.le.trans hR.elapsed) hb

private theorem advance_repeat_data (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (ht : s.advance low forward L cap turns b = some t) :
    t.used = insert (s.arrival.1.val,s.arrival.2) (insert (s.arrival.1.val,b) s.used) ∧
    tapeRowStock L cap s ⊆ tapeRowStock L cap t := by
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht
    · split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          exact ⟨rfl,Finset.Subset.rfl⟩
      · cases ht
    · split at ht
      · cases hm : L.move (s.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          exact ⟨rfl,Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩
      · cases ht

/-- A blank-compatible known site has actually used both incidences
on an earlier queried line. -/
def TapeBlankWitness (t : RootFlightTape region) (R : DepartureCylinder d) : Prop :=
  ∀ z ∈ R.sites, (false,Matching.straight d) ∈ R.localReport z →
    ∃ a, straightUsedAt t.used z a

private theorem advance_blankWitness (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (R : DepartureCylinder d) (hw : TapeBlankWitness s R)
    (ht : s.advance low forward L cap turns b = some t) :
    TapeBlankWitness t (R.observe s.arrival.1.val (departureReport s.arrival.2 b)) := by
  have hused := (advance_repeat_data low forward L cap turns s t b ht).1
  intro z hz hb
  by_cases he : z = s.arrival.1.val
  · subst z
    rw [DepartureCylinder.localReport_observe_same] at hb
    have hstraight : b = s.arrival.2.opposite := hb.2.symm
    rw [hused,hstraight]
    exact ⟨s.arrival.2,Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · rw [DepartureCylinder.localReport_observe_other _ _ _ _ he] at hb
    obtain ⟨a,h1,h2⟩ := hw z ((Finset.mem_insert.mp hz).resolve_left he) hb
    rw [hused]
    exact ⟨a,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)⟩

/-- A repeat count can be charged to a transverse line pair and the
incoming port. A repeated charge would force repetition of precisely
that incoming incidence. -/
structure RepeatCharges (t : RootFlightTape region) (stock : Finset (ProbeLine d))
    (count : ℕ) : Type where
  charges : Finset ((ProbeLine d × ProbeLine d) × Port d)
  card_eq : charges.card = count
  active : ∀ q ∈ charges, q.1.1 ∈ stock ∧ q.1.2 ∈ stock ∧ q.1.1.axis ≠ q.1.2.axis ∧
    ∃ z, q.1.1.Contains z ∧ q.1.2.Contains z ∧ (z,q.2) ∈ t.used

theorem RepeatCharges.card_bound {t : RootFlightTape region} {U : Finset (ProbeLine d)}
    {n : ℕ} (r : RepeatCharges t U n) : n ≤ U.card*U.card*Fintype.card (Port d) := by
  rw [← r.card_eq]
  calc
    r.charges.card ≤ ((U ×ˢ U) ×ˢ (Finset.univ : Finset (Port d))).card := by
      apply Finset.card_le_card
      intro q hq
      have h := r.active q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,Finset.mem_univ _⟩
    _ = _ := by simp

theorem RepeatCharges.advance (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turns : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (R : DepartureCylinder d) (rows : Finset (ProbeLine d))
    (hR : TapeReportInvariant L cap s R) (hi : TapeIncidenceInvariant L cap s rows)
    (hw : TapeBlankWitness s R)
    (hunused : (s.arrival.1.val,s.arrival.2) ∉ s.used)
    (hlast : s.lastTurn ≠ some s.arrival.1.val)
    (ht : s.advance low forward L cap turns b = some t)
    {n : ℕ} (r : RepeatCharges s (tapeRowStock L cap s) n) :
    Nonempty (RepeatCharges t (tapeRowStock L cap t)
      (n + if s.arrival.1.val ∈ R.sites then 1 else 0)) := by
  obtain ⟨hu,hstock⟩ := advance_repeat_data low forward L cap turns s t b ht
  have hold (q) (hq : q ∈ r.charges) :
      q.1.1 ∈ tapeRowStock L cap t ∧ q.1.2 ∈ tapeRowStock L cap t ∧
      q.1.1.axis ≠ q.1.2.axis ∧
      ∃ z, q.1.1.Contains z ∧ q.1.2.Contains z ∧ (z,q.2) ∈ t.used := by
    obtain ⟨h1,h2,h3,z,hx,hy,hz⟩ := r.active q hq
    exact ⟨hstock h1,hstock h2,h3,z,hx,hy,hu ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)⟩
  by_cases hsite : s.arrival.1.val ∈ R.sites
  · obtain ⟨a,ha⟩ := hw _ hsite (tapeReport_preQuery L cap s R hR.clear hR.elapsed hR.clock hlast)
    let v := incidenceLine s.arrival
    let w := tapePortLine s.arrival.1.val a.1
    let q := ((v,w),s.arrival.2)
    have h1 : v ∈ tapeRowStock L cap s := tapeRowStock_incidence L cap s hR.elapsed hR.clock
    have h2 : w ∈ tapeRowStock L cap s := tapeRowStock_used L cap s R rows hR hi _ _ ha.1
    have hn : v.axis ≠ w.axis := fresh_incidence_transverse _ _ _ _ ha hunused
    have hv : v.Contains s.arrival.1.val := incidenceLine_contains _
    have hw' : w.Contains s.arrival.1.val := fun i j => (Function.update_of_ne j _ _).symm
    have hnot : q ∉ r.charges := by
      intro hq
      obtain ⟨_,_,_,z,hu',hv',hz⟩ := r.active q hq
      have he := v.intersection_unique w hn hu' hv' hv hw'
      exact hunused (he ▸ hz)
    refine ⟨⟨insert q r.charges,by rw [if_pos hsite,Finset.card_insert_of_notMem hnot,r.card_eq],?_⟩⟩
    intro u hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hstock h1,hstock h2,hn,s.arrival.1.val,hv,hw',hu ▸ Finset.mem_insert_self _ _⟩
    · exact hold _ hq
  · exact ⟨⟨r.charges,by simp [hsite,r.card_eq],hold⟩⟩

/-- Along the actual safe tape, the chronological used incidence set
ensures that every counted query receives a distinct physical charge. -/
theorem tape_live_repeat_charges (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B)
    (initial t : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d)
    (retired : Finset (ProbeLine d)) (word : List (Port d)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap initial C → TapeIncidenceInvariant L cap initial retired →
    TapeBlankWitness initial C → initial.run low forward L cap turnCap word = some t →
    (∃ R rows, routedHistory Subtype.val L initial.arrival C word = some (t.arrival,R) ∧
        TapeReportInvariant L cap t R ∧ TapeIncidenceInvariant L cap t rows ∧ TapeBlankWitness t R) ∧
      Nonempty (RepeatCharges t (tapeRowStock L cap t)
        (spentQueries Subtype.val L initial.arrival C word)) ∧
      t.rows.card ≤ initial.rows.card+(2+d)*(t.turns-initial.turns) ∧
      initial.turns ≤ t.turns ∧ t.turns ≤ max turnCap initial.turns := by
  intro L hI hret hblank ht
  induction word using List.reverseRecOn generalizing t with
  | nil =>
    change some initial = some t at ht
    cases ht
    refine ⟨⟨C,retired,rfl,hI,hret,hblank⟩,⟨⟨∅,?_,by simp⟩⟩,by simp,le_rfl,le_max_right _ _⟩
    simp [spentQueries]
  | append_singleton w b ih =>
    rw [RootFlightTape.run_append_decision] at ht
    cases hu : initial.run low forward L cap turnCap w with
    | none => simp [hu] at ht
    | some u =>
      rw [hu,Option.bind_some] at ht
      obtain ⟨⟨R,rows,hR,hR',hrows,hbw⟩,⟨charges⟩,hg,hturn,hturn'⟩ := ih u hu
      have hguards : (u.arrival.1.val,u.arrival.2) ∉ u.used ∧ u.lastTurn ≠ some u.arrival.1.val := by
        by_contra h
        have he : (u.arrival.1.val,u.arrival.2) ∈ u.used ∨ u.lastTurn = some u.arrival.1.val := by
          by_contra hn
          exact h ⟨fun ha => hn (Or.inl ha),fun ha => hn (Or.inr ha)⟩
        have hkill : u.advance low forward L cap turnCap b = none := by
          unfold RootFlightTape.advance
          rw [if_pos he]
        rw [ht] at hkill
        cases hkill
      have hr := RootFlightTape.advance_route low forward L cap turnCap b u t ht
      have htR := tapeReportInvariant_advance low forward ω keep hkeep cap turnCap hcap u t b R hR' ht
      obtain ⟨trows,htrows⟩ := tapeIncidence_advance low forward ω keep hkeep cap turnCap hcap
        u t rows b R hR' hrows ht
      refine ⟨⟨_,trows,?_,htR,htrows,advance_blankWitness low forward L cap turnCap u t b R hbw ht⟩,?_,?_⟩
      · unfold routedHistory
        rw [List.foldl_append]
        change routeRecord Subtype.val L b (routedHistory Subtype.val L initial.arrival C w) = _
        rw [hR]
        simp [routeRecord,hr]
      · rw [spentQueries_append]
        unfold repeatQuery
        rw [hR]
        exact RepeatCharges.advance low forward L cap turnCap u t b R rows hR' hrows hbw
          hguards.1 hguards.2 ht charges
      · obtain ⟨hh,hk,hl⟩ := RootFlightTape.advance_row_growth low forward ω keep hkeep cap turnCap
          (by omega) b u t ht
        refine ⟨?_,hturn.trans hk,hl.trans (max_le (le_max_left _ _) hturn')⟩
        have he : t.turns-initial.turns = (u.turns-initial.turns)+(t.turns-u.turns) := by omega
        rw [he,Nat.mul_add]
        omega

/-- A single deterministic cap suffices on every live routed prefix,
including the prospective query at its current arrival. -/
theorem tape_live_repeat_bound (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B)
    (initial t : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d)
    (retired : Finset (ProbeLine d)) (word : List (Port d)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let U := initial.rows.card+(2+d)*turnCap+2
    TapeReportInvariant L cap initial C → TapeIncidenceInvariant L cap initial retired →
    TapeBlankWitness initial C → initial.run low forward L cap turnCap word = some t →
    spentQueries Subtype.val L initial.arrival C word + repeatQuery Subtype.val L initial.arrival C word ≤
      U*U*Fintype.card (Port d)+1 := by
  intro L U hI hret hblank ht
  obtain ⟨⟨R,rows,hR,hR',hrows,hbw⟩,⟨charges⟩,hg,hturn,hturn'⟩ :=
    tape_live_repeat_charges low forward ω keep hkeep cap turnCap hcap initial t C retired
      word hI hret hblank ht
  have hs := straightRowsAhead_card low forward ω keep hkeep t.flightStart cap (by omega : cap < B)
  have hc : (tapeRowStock L cap t).card ≤ U := by
    have hsub : t.turns-initial.turns ≤ turnCap := by omega
    have hg' := hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2+d) hsub) _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hg' hs)
  have hq : repeatQuery Subtype.val L initial.arrival C word ≤ 1 := by
    unfold repeatQuery
    rw [hR]
    change (if t.arrival.1.val ∈ R.sites then 1 else 0) ≤ 1
    split <;> omega
  exact Nat.add_le_add (charges.card_bound.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul hc hc))) hq

end LorentzMirror.Escape.RootLate
