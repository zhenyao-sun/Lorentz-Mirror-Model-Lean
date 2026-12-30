import LorentzMirror.Escape.Retention.ClippedFlightRowStock
import LorentzMirror.Escape.Retention.ProbeFragmentRepeat
import LorentzMirror.Escape.Retention.ProbePivotCharge

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem flightTrace_on_reentry (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (s : Bool) (k last : Fin (width j i)) (hlast : last.val+1 = width j i)
    (j' : I) (i' : Fin d) (u : ClippedGrid (width j')) (q : Bool)
    (hm : report.link (flightState j i x s last) = some (⟨j',u⟩,(i',q)))
    (n : ℕ) (hcut : width j i-k.val ≤ n) (hn : n-(width j i-k.val) < width j' i') :
    report.flightTrace (flightState j i x s k) n =
      some (flightState j' i' u (!q) ⟨n-(width j i-k.val),hn⟩) := by
  have hsum : width j i-k.val+(n-(width j i-k.val)) = n := by omega
  conv_lhs => rw [← hsum,report.flightTrace_add,report.flightTrace_at_row_exit j i x s k last hlast,hm]
  simp only [Option.map_some,Option.bind_some]
  change (fun a => a.bind report.straightNext)^[n-(width j i-k.val)]
    (some (⟨j',u⟩,(i',!q))) = _
  rw [report.exteriorArrival_starts_flight hm,
    report.straightNext_iterate_flightState j' i' u (!q) (u i').isLt.pos _ hn]

/-- Each actual short flight visits a given physical site on a given
axis at most once. Equal-axis wraparound in the same box is covered
even when the two fragments use the very same canonical row. -/
theorem flightTrace_time_eq_of_parallel_site
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (x a b : FlightVelocity width) (m n : ℕ) (hm : m < C) (hn : n < C)
    (ha : report.flightTrace x m = some a) (hb : report.flightTrace x n = some b)
    (haxis : a.2.1 = b.2.1)
    (hsite : clippedSite (lower a.1.1) (positive a.1.1) a.1.2 =
      clippedSite (lower b.1.1) (positive b.1.1) b.1.2) :
    m = n := by
  wlog hmn : m ≤ n generalizing a b m n
  · exact (this b a n m hn hm hb ha haxis.symm hsite.symm (by omega)).symm
  obtain ⟨k,hk⟩ := velocity_eq_flightState x
  obtain ⟨⟨j,u⟩,i,s⟩ := x
  rw [← hk] at ha hb
  change Fin (width j i) at k
  let last : Fin (width j i) := ⟨width j i-1,by have := k.isLt; omega⟩
  have hlast : last.val+1 = width j i := by dsimp [last]; have := k.isLt; omega
  let cut := width j i-k.val
  have hfirst (v : ℕ) (hv : v < cut) :
      report.flightTrace (flightState j i u s k) v =
        some (flightState j i u s ⟨k.val+v,by dsimp [cut] at hv; omega⟩) :=
    report.straightNext_iterate_from_flightState j i u s k v _
  by_cases hbefore : n < cut
  · rw [hfirst m (hmn.trans_lt hbefore)] at ha
    rw [hfirst n hbefore] at hb
    have hae := Option.some.inj ha
    have hbe := Option.some.inj hb
    rw [← hae,← hbe] at hsite
    have hgrid := hgeom hsite
    have hx : flightState j i u s ⟨k.val+m,by dsimp [cut] at hbefore; omega⟩ =
        flightState j i u s ⟨k.val+n,by dsimp [cut] at hbefore; omega⟩ :=
      Prod.ext hgrid rfl
    have he := congrArg Fin.val (flightState_injective j i u s hx)
    change k.val+m = k.val+n at he
    omega
  · have hcut : cut ≤ n := by omega
    cases he : report.link (flightState j i u s last) with
    | none =>
        have hsum : n = cut+(n-cut) := by omega
        rw [hsum,report.flightTrace_add,report.flightTrace_at_row_exit j i u s k last hlast,he] at hb
        simp at hb
    | some bound =>
        obtain ⟨⟨j',v⟩,i',q⟩ := bound
        have hnn : n-cut < width j' i' := (Nat.sub_le ..).trans_lt (hn.trans_le (hC _ _))
        rw [report.flightTrace_on_reentry j i u s k last hlast j' i' v q he n hcut hnn] at hb
        have hbe := Option.some.inj hb
        rw [← hbe] at hsite haxis
        by_cases hm' : m < cut
        · rw [hfirst m hm'] at ha
          have hae := Option.some.inj ha
          rw [← hae] at hsite haxis
          have hj : j = j' := congrArg Sigma.fst (hgeom hsite)
          subst j'
          have hi : i = i' := haxis
          subst i'
          have hlt : n-cut < k.val := by
            have hw := hC j i
            dsimp [cut]
            have hk' := k.isLt
            omega
          exact (report.sameBox_parallel_flight_no_repeat j i u v s q k
            ⟨k.val+m,by dsimp [cut] at hm'; omega⟩ ⟨n-cut,hnn⟩ last hlast
            (by change k.val ≤ k.val+m; omega) hlt he (hlink _) hsite).elim
        · have hmm : m-cut < width j' i' := (Nat.sub_le ..).trans_lt (hm.trans_le (hC _ _))
          rw [report.flightTrace_on_reentry j i u s k last hlast j' i' v q he m (by omega) hmm] at ha
          have hae := Option.some.inj ha
          rw [← hae] at hsite haxis
          have hgrid := hgeom hsite
          have hx : flightState j' i' v (!q) ⟨m-cut,hmm⟩ = flightState j' i' v (!q) ⟨n-cut,hnn⟩ :=
            Prod.ext hgrid rfl
          have heq := congrArg Fin.val (flightState_injective j' i' v (!q) hx)
          change m-cut = n-cut at heq
          omega


/-- Every physical arrival lies on its canonical labeled row. -/
theorem canonicalPhysicalLine_contains (a : FlightVelocity width) :
    (ClippedProbeRow.physicalLine (lower := lower) (positive := positive)
      (ClippedProbeRow.canonicalOfPort a)).Contains
      (clippedSite (lower a.1.1) (positive a.1.1) a.1.2) := by
  obtain ⟨⟨j,u⟩,i,s⟩ := a
  intro r hr
  change r ≠ i at hr
  simp [ClippedProbeRow.physicalLine,ClippedProbeRow.canonicalOfPort,ClippedProbeRow.ofPort,
    ClippedProbeRow.normalize,clippedSite,Function.update_of_ne hr]

/-- At the same labeled site, a change of canonical row is exactly
a change of axis. In particular, the sign is irrelevant. -/
theorem canonicalOfPort_eq_of_site_axis (a b : FlightVelocity width)
    (hs : a.1 = b.1) (hi : a.2.1 = b.2.1) :
    ClippedProbeRow.canonicalOfPort a = ClippedProbeRow.canonicalOfPort b := by
  obtain ⟨u,i,s⟩ := a
  obtain ⟨v,j,t⟩ := b
  change u = v at hs
  change i = j at hi
  subst v
  subst j
  rfl

/-- Actual short-flight decisions meeting listed transverse rows
occur at most twice per listed row. The bound counts times, even
if the flight reaches one site on two distinct axes. -/
theorem flightTrace_transverse_queries_card_le
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (x : FlightVelocity width) {T : ℕ} (hT : T ≤ C)
    (atTime : Fin T → FlightVelocity width)
    (htrace : ∀ t : Fin T, report.flightTrace x t.val = some (atTime t))
    (listed : Finset (ClippedProbeRow (d := d) width)) :
    (Finset.univ.filter fun t => ∃ row ∈ listed, (atTime t).2.1 ≠ row.axis ∧
      (row.physicalLine (lower := lower) (positive := positive)).Contains
        (clippedSite (lower (atTime t).1.1) (positive (atTime t).1.1) (atTime t).1.2)).card ≤
      2*listed.card := by
  let row := ClippedProbeRow.canonicalOfPort ∘ atTime
  let site (t : Fin T) := clippedSite (lower (atTime t).1.1) (positive (atTime t).1.1) (atTime t).1.2
  let line := ClippedProbeRow.physicalLine (width := width) (lower := lower) (positive := positive)
  let stock := report.flightRowStock C x
  let costs (pair : ClippedProbeRow (d := d) width × ClippedProbeRow width) :=
    Finset.univ.filter fun t : Fin T => row t = pair.1 ∧ (row t).axis ≠ pair.2.axis ∧
      (line pair.2).Contains (site t)
  have hsub : (Finset.univ.filter fun t => ∃ r ∈ listed, (atTime t).2.1 ≠ r.axis ∧
      (line r).Contains (site t)) ⊆ (stock ×ˢ listed).biUnion costs := by
    intro t ht
    obtain ⟨r,hr,ha,hs⟩ := (Finset.mem_filter.mp ht).2
    have hm := report.canonicalOfPort_mem_flightRowStock C x (atTime t) t.val
      (t.isLt.trans_le hT) (htrace t)
    exact Finset.mem_biUnion.mpr ⟨(row t,r),Finset.mem_product.mpr ⟨hm,hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,ha,hs⟩⟩
  have hcost (p : ClippedProbeRow (d := d) width × ClippedProbeRow width) :
      (costs p).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro m n hm hn
    obtain ⟨hrm,ham,hsm⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨hrn,_,hsn⟩ := (Finset.mem_filter.mp hn).2
    have hmRow : (line (row m)).Contains (site m) := canonicalPhysicalLine_contains _
    have hnRow : (line (row n)).Contains (site n) := canonicalPhysicalLine_contains _
    rw [hrm] at hmRow ham
    rw [hrn] at hnRow
    have hs := ProbeLine.intersection_unique (line p.1) (line p.2) ham hmRow hsm hnRow hsn
    have ha : (atTime m).2.1 = (atTime n).2.1 :=
      congrArg ClippedProbeRow.axis (hrm.trans hrn.symm)
    exact Fin.ext (report.flightTrace_time_eq_of_parallel_site hgeom hlink C hC x _ _ _ _
      (m.isLt.trans_le hT) (n.isLt.trans_le hT) (htrace m) (htrace n) ha hs)
  calc
    _ ≤ ((stock ×ˢ listed).biUnion costs).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ stock ×ˢ listed, (costs p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ stock ×ˢ listed, 1 := Finset.sum_le_sum fun p _ => hcost p
    _ = stock.card*listed.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (report.flightRowStock_card_le C hC x)


/-- Under the actual retired-row guard, all repeat times of one
short flight are charged to its two current and its retired rows. -/
theorem flightTrace_repeat_queries_card_le
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (x : FlightVelocity width) {T : ℕ} (hT : T ≤ C)
    (atTime : Fin T → FlightVelocity width)
    (htrace : ∀ t : Fin T, report.flightTrace x t.val = some (atTime t))
    (prior : Finset (FlightVelocity width))
    (retired : Finset (ClippedProbeRow (d := d) width))
    (hretired : ∀ u ∈ prior, ClippedProbeRow.canonicalOfPort u ∈ retired)
    (hguard : Disjoint (report.flightRowStock C x) retired) :
    (Finset.univ.filter fun t =>
      (∃ u ∈ prior, u.1 = (atTime t).1) ∨
      ∃ s : Fin T, s < t ∧ (atTime s).1 = (atTime t).1).card ≤
      2*(retired.card+2) := by
  let stock := report.flightRowStock C x
  let listed := retired ∪ stock
  let line := ClippedProbeRow.physicalLine (width := width) (lower := lower) (positive := positive)
  let site (a : FlightVelocity width) := clippedSite (lower a.1.1) (positive a.1.1) a.1.2
  let S := Finset.univ.filter fun t => ∃ r ∈ listed, (atTime t).2.1 ≠ r.axis ∧
    (line r).Contains (site (atTime t))
  have hsub : (Finset.univ.filter fun t =>
      (∃ u ∈ prior, u.1 = (atTime t).1) ∨
      ∃ s : Fin T, s < t ∧ (atTime s).1 = (atTime t).1) ⊆ S := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp ht).2 with ⟨u,hu,he⟩ | ⟨s,hs,he⟩
    · let r := ClippedProbeRow.canonicalOfPort u
      have hm := hretired u hu
      refine ⟨r,Finset.mem_union_left _ hm,?_,?_⟩
      · intro ha
        have heq := canonicalOfPort_eq_of_site_axis (atTime t) u he.symm ha
        have hmem := report.canonicalOfPort_mem_flightRowStock C x (atTime t) t.val
          (t.isLt.trans_le hT) (htrace t)
        rw [heq] at hmem
        exact Finset.disjoint_left.mp hguard hmem hm
      · have hh : (line r).Contains (site u) := canonicalPhysicalLine_contains u
        have he' : site u = site (atTime t) := congrArg
          (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2) he
        exact he' ▸ hh
    · let r := ClippedProbeRow.canonicalOfPort (atTime s)
      have hm := report.canonicalOfPort_mem_flightRowStock C x (atTime s) s.val
        (s.isLt.trans_le hT) (htrace s)
      refine ⟨r,Finset.mem_union_right _ hm,?_,?_⟩
      · intro ha
        have he' : site (atTime t) = site (atTime s) := congrArg
          (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2) he.symm
        have hh := report.flightTrace_time_eq_of_parallel_site hgeom hlink C hC x _ _ _ _
          (t.isLt.trans_le hT) (s.isLt.trans_le hT) (htrace t) (htrace s) ha he'
        exact (ne_of_lt hs) (Fin.ext hh.symm)
      · have hh : (line r).Contains (site (atTime s)) := canonicalPhysicalLine_contains _
        have he' : site (atTime s) = site (atTime t) := congrArg
          (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2) he
        exact he' ▸ hh
  refine (Finset.card_le_card hsub).trans
    ((report.flightTrace_transverse_queries_card_le hgeom hlink C hC x hT atTime htrace listed).trans ?_)
  exact Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (report.flightRowStock_card_le C hC x) _))

/-- Revisiting the departure site of a short flight is possible
only at an actual transverse exterior pivot. -/
theorem flightTrace_return_to_start_pivot
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    (x a : FlightVelocity width) (n : ℕ) (hn : n < C) (hpos : 0 < n)
    (ha : report.flightTrace x n = some a) (hsite : x.1 = a.1) :
    report.transversePivot x.1 := by
  have hs := congrArg (fun u : Σ j, ClippedGrid (width j) =>
    clippedSite (lower u.1) (positive u.1) u.2) hsite
  have haxis : x.2.1 ≠ a.2.1 := by
    intro he
    have hh := report.flightTrace_time_eq_of_parallel_site hgeom hlink C hC x x a 0 n
      (hpos.trans hn) hn rfl ha he hs
    omega
  obtain ⟨k,hk⟩ := velocity_eq_flightState x
  obtain ⟨⟨j,u⟩,i,s⟩ := x
  change Fin (width j i) at k
  change flightState j i u s k = (⟨j,u⟩,(i,s)) at hk
  rw [← hk] at ha hs haxis ⊢
  let cut := width j i-k.val
  by_cases hbefore : n < cut
  · have ht := report.straightNext_iterate_from_flightState j i u s k n
      (by dsimp [cut] at hbefore; omega)
    change report.flightTrace (flightState j i u s k) n = _ at ht
    rw [ht] at ha
    rw [← Option.some.inj ha] at haxis
    exact (haxis rfl).elim
  · let last : Fin (width j i) := ⟨width j i-1,by have := k.isLt; omega⟩
    have hlast : last.val+1 = width j i := by dsimp [last]; have := k.isLt; omega
    cases he : report.link (flightState j i u s last) with
    | none =>
        have hsum : n = cut+(n-cut) := by omega
        rw [hsum,report.flightTrace_add,report.flightTrace_at_row_exit j i u s k last hlast,he] at ha
        simp at ha
    | some out =>
        obtain ⟨⟨j',v⟩,i',q⟩ := out
        have hnn : n-cut < width j' i' := (Nat.sub_le ..).trans_lt (hn.trans_le (hC _ _))
        rw [report.flightTrace_on_reentry j i u s k last hlast j' i' v q he n (by omega) hnn] at ha
        rw [← Option.some.inj ha] at hs haxis
        exact report.transversePivot_of_flight_revisit j j' i i' u v s q k last
          ⟨n-cut,hnn⟩ hlast haxis he hs


/-- A turn is tested before the physical hop. Its cap includes the
turn site itself and every site of the following capped arrival tape. -/
theorem flightRowStock_of_departure_subset (C : ℕ) (dep next : FlightVelocity width)
    (h : report.straightNext dep = some next) :
    report.flightRowStock C next ⊆ report.flightRowStock (C+1) dep := by
  intro row hrow
  obtain ⟨n,hn,hr⟩ := Finset.mem_biUnion.mp hrow
  have hn' := Finset.mem_range.mp hn
  refine Finset.mem_biUnion.mpr ⟨1+n,Finset.mem_range.mpr (by omega),?_⟩
  have hstep : report.flightTrace dep 1 = some next := by
    unfold flightTrace
    simpa using h
  rw [report.flightTrace_add,hstep,Option.bind_some]
  exact hr

end LorentzMirror.Retention.ClippedUnionExterior
