import LorentzMirror.Escape.Retention.ClippedFlightRowStock
import LorentzMirror.Escape.Retention.ProbeAvailability

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- One completed probe up to its last observed query. The last
query may have killed the probe, so only its preceding decisions
have a specified next arrival. Marks are full disclosed sites. -/
structure PriorProbeRun (marks : Finset (Σ j, ClippedGrid (width j))) (M : ℕ) where
  arrival : Fin (M+1) → FlightVelocity width
  departure : Fin M → Port d
  follows : ∀ t : Fin M, report.straightNext ((arrival t.castSucc).1,departure t) =
    some (arrival t.succ)
  straight_off_marks : ∀ t : Fin M, (arrival t.castSucc).1 ∉ marks →
    departure t = (arrival t.castSucc).2

noncomputable def markedCanonicalRows (marks : Finset (Σ j, ClippedGrid (width j))) :
    Finset (ClippedProbeRow (d := d) width) :=
  (rowsThroughSites marks).image ClippedProbeRow.normalize

theorem canonicalOfPort_mem_markedCanonicalRows
    (marks : Finset (Σ j, ClippedGrid (width j))) (x : FlightVelocity width) (hx : x.1 ∈ marks) :
    ClippedProbeRow.canonicalOfPort x ∈ markedCanonicalRows marks := by
  exact Finset.mem_image.mpr ⟨ClippedProbeRow.ofPort x,mem_rowsThroughSites marks x.1 hx x.2.1,rfl⟩

theorem markedCanonicalRows_card_le (marks : Finset (Σ j, ClippedGrid (width j))) :
    (markedCanonicalRows marks).card ≤ marks.card*d :=
  Finset.card_image_le.trans (rowsThroughSites_card_le marks)

namespace PriorProbeRun

variable {marks : Finset (Σ j, ClippedGrid (width j))} {M : ℕ}

noncomputable def usedRows (run : PriorProbeRun report marks M) :
    Finset (ClippedProbeRow (d := d) width) :=
  Finset.univ.image fun t => ClippedProbeRow.canonicalOfPort (run.arrival t)

noncomputable def endRows (run : PriorProbeRun report marks M) :
    Finset (ClippedProbeRow (d := d) width) :=
  {ClippedProbeRow.canonicalOfPort (run.arrival 0),ClippedProbeRow.canonicalOfPort (run.arrival (Fin.last M))}

noncomputable def cleanRows (run : PriorProbeRun report marks M) :
    Finset (ClippedProbeRow (d := d) width) :=
  (run.usedRows report) \ (markedCanonicalRows marks ∪ run.endRows report)

theorem row_mem_usedRows (run : PriorProbeRun report marks M) (t : Fin (M+1)) :
    ClippedProbeRow.canonicalOfPort (run.arrival t) ∈ run.usedRows report :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

private theorem straightNext_injective_on_live
    {x z y : FlightVelocity width} (hx : report.straightNext x = some y)
    (hz : report.straightNext z = some y) : x = z := by
  unfold straightNext at hx hz
  cases h₁ : report.exteriorLinks.move x with
  | none => simp [h₁] at hx
  | some a =>
      cases h₂ : report.exteriorLinks.move z with
      | none => simp [h₂] at hz
      | some b =>
          have ha : (a.1,a.2.opposite) = y := by simpa only [h₁,Option.map_some,Option.some.injEq] using hx
          have hb : (b.1,b.2.opposite) = y := by simpa only [h₂,Option.map_some,Option.some.injEq] using hz
          have h := congrArg (fun v : FlightVelocity width => (v.1,v.2.opposite)) (ha.trans hb.symm)
          have hab : a = b := by
            simpa only [Port.opposite_opposite,Prod.mk.eta] using h
          exact report.exteriorLinks.injective_on_live h₁ (hab ▸ h₂)

private theorem follow_clean_forward (run : PriorProbeRun report marks M)
    (j : I) (i : Fin d) (u : ClippedGrid (width j)) (s : Bool)
    (k : Fin (width j i)) (hk : k.val+1 < width j i)
    (row : (⟨j,i,u⟩ : ClippedProbeRow width).normalize ∈ run.cleanRows report)
    (t : Fin (M+1)) (ht : run.arrival t = flightState j i u s k) :
    ∃ v : Fin (M+1), run.arrival v = flightState j i u s ⟨k.val+1,hk⟩ := by
  have hn := (Finset.mem_sdiff.mp row).2
  have hnotLast : t.val < M := by
    by_contra! he
    have he' : t = Fin.last M := Fin.ext (by have ht := t.isLt; simp; omega)
    apply hn
    apply Finset.mem_union_right
    unfold endRows
    rw [← he',ht,canonicalOfPort_flightState]
    simp
  let prev : Fin M := ⟨t.val,hnotLast⟩
  have ht' : prev.castSucc = t := rfl
  have hmark : (run.arrival t).1 ∉ marks := by
    intro hm
    apply hn
    apply Finset.mem_union_left
    have hrow := canonicalOfPort_mem_markedCanonicalRows marks (run.arrival t) hm
    rwa [ht,canonicalOfPort_flightState] at hrow
  have hstraight := run.straight_off_marks prev (ht'.symm ▸ hmark)
  have hmove := run.follows prev
  rw [hstraight,ht',ht] at hmove
  refine ⟨prev.succ,?_⟩
  exact Option.some.inj (hmove.symm.trans (report.straightNext_flightState j i u s k hk))

private theorem follow_clean_backward (run : PriorProbeRun report marks M)
    (j : I) (i : Fin d) (u : ClippedGrid (width j)) (s : Bool)
    (k : Fin (width j i)) (hk : 0 < k.val)
    (row : (⟨j,i,u⟩ : ClippedProbeRow width).normalize ∈ run.cleanRows report)
    (t : Fin (M+1)) (ht : run.arrival t = flightState j i u s k) :
    ∃ v : Fin (M+1), run.arrival v = flightState j i u s ⟨k.val-1,by have := k.isLt; omega⟩ := by
  have hn := (Finset.mem_sdiff.mp row).2
  have hnotFirst : 0 < t.val := by
    by_contra! he
    have he' : t = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero he)
    apply hn
    apply Finset.mem_union_right
    unfold endRows
    rw [← he',ht,canonicalOfPort_flightState]
    simp
  let prev : Fin M := ⟨t.val-1,by have := t.isLt; omega⟩
  have ht' : prev.succ = t := Fin.ext (by change t.val-1+1 = t.val; omega)
  let u' : Fin (width j i) := ⟨k.val-1,by have := k.isLt; omega⟩
  have hsucc : u'.val+1 < width j i := by change k.val-1+1 < width j i; omega
  have hu : (⟨u'.val+1,hsucc⟩ : Fin (width j i)) = k := by
    apply Fin.ext
    change k.val-1+1 = k.val
    omega
  have hnext := report.straightNext_flightState j i u s u' hsucc
  rw [hu] at hnext
  have hmove := run.follows prev
  rw [ht',ht] at hmove
  have he := straightNext_injective_on_live report hmove hnext
  have hmark : (run.arrival prev.castSucc).1 ∉ marks := by
    intro hm
    apply hn
    apply Finset.mem_union_left
    have hr := canonicalOfPort_mem_markedCanonicalRows marks
      ((run.arrival prev.castSucc).1,run.departure prev) hm
    rwa [he,canonicalOfPort_flightState] at hr
  have hstraight := run.straight_off_marks prev hmark
  rw [hstraight] at he
  exact ⟨prev.castSucc,he⟩

/-- A row uncharged to a disclosed mark or an endpoint is traversed
in every directed coordinate of the box by the actual probe. -/
theorem every_index_of_clean_row
    (run : PriorProbeRun report marks M) (j : I) (i : Fin d) (u : ClippedGrid (width j))
    (s : Bool) (k : Fin (width j i)) (initial : Fin (M+1))
    (hi : run.arrival initial = flightState j i u s k)
    (hrow : (⟨j,i,u⟩ : ClippedProbeRow width).normalize ∈ run.cleanRows report)
    (q : Fin (width j i)) :
    ∃ t : Fin (M+1), run.arrival t = flightState j i u s q := by
  let occupied : Nat → Prop := fun r =>
    ∃ hr : r < width j i, ∃ t : Fin (M+1), run.arrival t = flightState j i u s ⟨r,hr⟩
  have hprev (r : ℕ) : occupied (r+1) → occupied r := by
    rintro ⟨hr,t,ht⟩
    obtain ⟨v,hv⟩ := follow_clean_backward report run j i u s ⟨r+1,hr⟩ (by change 0 < r+1; omega) hrow t ht
    exact ⟨by omega,v,by simpa using hv⟩
  have hnext (r : ℕ) (hr : r+1 < width j i) : occupied r → occupied (r+1) := by
    rintro ⟨_,t,ht⟩
    obtain ⟨v,hv⟩ := follow_clean_forward report run j i u s ⟨r,by omega⟩ hr hrow t ht
    exact ⟨hr,v,hv⟩
  have hzero (r : ℕ) (hr : occupied r) : occupied 0 := by
    induction r with
    | zero => exact hr
    | succ r ih => exact ih (hprev r hr)
  have hzero' : occupied 0 := hzero k.val ⟨k.isLt,initial,hi⟩
  have hfill (r : ℕ) (hr : r < width j i) : occupied r := by
    induction r with
    | zero => exact hzero'
    | succ r ih => exact hnext r hr (ih (by omega))
  obtain ⟨_,t,ht⟩ := hfill q.val q.isLt
  exact ⟨t,ht⟩

/-- The intrinsic coordinate within a labeled probe row. -/
def queryRowCoordinate (a : FlightVelocity width) : ℕ := (a.1.2 a.2.1).val

private theorem cleanRow_coordinate_witness
    (run : PriorProbeRun report marks M) (row : ClippedProbeRow width)
    (hrow : row ∈ run.cleanRows report) (r : Nat) (hr : r < width row.box row.axis) :
    ∃ t : Fin (M+1), ClippedProbeRow.canonicalOfPort (run.arrival t) = row ∧
      queryRowCoordinate (run.arrival t) = r := by
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hrow).1
  rcases harrival : run.arrival t with ⟨⟨j,u⟩,i,s⟩
  obtain ⟨k,hk⟩ := velocity_eq_flightState (⟨j,u⟩,(i,s))
  rw [harrival,← hk,canonicalOfPort_flightState] at he
  subst row
  change r < width j i at hr
  let target : FlightVelocity width := (⟨j,Function.update u i ⟨r,hr⟩⟩,(i,s))
  obtain ⟨q,hq⟩ := velocity_eq_flightState target
  change flightState j i (Function.update u i ⟨r,hr⟩) s q = target at hq
  have hsame : flightState j i u s q = flightState j i (Function.update u i ⟨r,hr⟩) s q := by
    unfold flightState
    congr 2
    funext z
    by_cases hz : z = i
    · subst z
      simp
    · simp [Function.update_of_ne hz]
  have hstart : run.arrival t = flightState j i u s k := harrival.trans hk.symm
  obtain ⟨t',ht'⟩ := every_index_of_clean_row report run j i u s k t hstart hrow q
  refine ⟨t',?_,?_⟩
  · rw [ht',canonicalOfPort_flightState]
  · rw [ht',hsame,hq]
    simp [target,queryRowCoordinate]

/-- Every clean row accounts for at least the minimum box width in
distinct decision times, with no double charging between rows. -/
theorem cleanRows_card_mul_le (run : PriorProbeRun report marks M)
    (W : ℕ) (hW : ∀ j i, W ≤ width j i) :
    (run.cleanRows report).card*W ≤ M+1 := by
  let R := run.cleanRows report
  have hw (a : ↥R × Fin W) := cleanRow_coordinate_witness report run a.1.val a.1.property
    a.2.val (a.2.isLt.trans_le (hW _ _))
  let f (a : ↥R × Fin W) : Fin (M+1) := (hw a).choose
  have hinj : Function.Injective f := by
    intro a b he
    obtain ⟨ha,h'a⟩ := (hw a).choose_spec
    obtain ⟨hb,h'b⟩ := (hw b).choose_spec
    change f a = f b at he
    change ClippedProbeRow.canonicalOfPort (run.arrival (f a)) = a.1.val at ha
    change ClippedProbeRow.canonicalOfPort (run.arrival (f b)) = b.1.val at hb
    change queryRowCoordinate (run.arrival (f a)) = a.2.val at h'a
    change queryRowCoordinate (run.arrival (f b)) = b.2.val at h'b
    rw [he] at ha h'a
    exact Prod.ext (Subtype.ext (ha.symm.trans hb)) (Fin.ext (h'a.symm.trans h'b))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,R] using
    Fintype.card_le_of_injective f hinj

/-- Count marked rows only once across all prior probe runs.
Each other row is charged to one of the two endpoints of a run
or to a complete row traversal in that run. -/
theorem priorProbeRuns_usedRows_card_le {J : Type*}
    (runs : Finset J) (clock : J → ℕ)
    (tape : ∀ i : J, PriorProbeRun report marks (clock i))
    (W : ℕ) (hW : ∀ j i, W ≤ width j i) :
    ((runs.biUnion fun i => (tape i).usedRows report).card)*W ≤
      (marks.card*d+2*runs.card)*W + ∑ i ∈ runs, (clock i+1) := by
  let ends := runs.biUnion fun i => (tape i).endRows report
  let clean := runs.biUnion fun i => (tape i).cleanRows report
  have hsub : (runs.biUnion fun i => (tape i).usedRows report) ⊆
      markedCanonicalRows marks ∪ ends ∪ clean := by
    intro r hr
    obtain ⟨i,hi,hused⟩ := Finset.mem_biUnion.mp hr
    by_cases hm : r ∈ markedCanonicalRows marks
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
    by_cases hEnd : r ∈ (tape i).endRows report
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hEnd⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_sdiff.mpr ⟨hused,by simp [hm,hEnd]⟩⟩)
  have hend : ends.card ≤ 2*runs.card := by
    unfold ends
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => 2) fun i _ => ?_).trans_eq ?_)
    · unfold endRows
      exact (Finset.card_insert_le _ _).trans_eq (by simp)
    · simp [Nat.mul_comm]
  have hclean : clean.card*W ≤ ∑ i ∈ runs, (clock i+1) := by
    refine (Nat.mul_le_mul_right W Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => cleanRows_card_mul_le report (tape i) W hW
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  refine (Nat.mul_le_mul_right W hcard).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right W (Nat.add_le_add (markedCanonicalRows_card_le marks) hend)) hclean

/-- A budget on genuinely disclosed marks and spent decision times guarantees
that at least half of the boxes have both budgets available. -/
theorem priorProbeRuns_available_boxes {J : Type*}
    (runs : Finset J) (clock : J → ℕ)
    (tape : ∀ i : J, PriorProbeRun report marks (clock i))
    (W L : ℕ) (hWpos : 0 < W) (hW : ∀ j i, W ≤ width j i)
    (hbudget : 2*((marks.card*(d+1)+2*runs.card)*W +
      ∑ i ∈ runs, (clock i+1)) ≤ L*Fintype.card I*W) :
    Fintype.card I ≤ 2*(Finset.univ.filter fun j =>
      ((runs.biUnion fun i => (tape i).usedRows report).filter fun r => r.box = j).card ≤ L ∧
      (marks.filter fun z => z.1 = j).card ≤ L).card := by
  let rows := runs.biUnion fun i => (tape i).usedRows report
  let used (j : I) := (rows.filter fun r => r.box = j).card
  let disclosed (j : I) := (marks.filter fun z => z.1 = j).card
  have hused : (∑ j, used j) = rows.card := by
    simpa [used] using
      (Finset.sum_card_fiberwise_eq_card_filter rows (Finset.univ : Finset I)
        ClippedProbeRow.box)
  have hdisclosed : (∑ j, disclosed j) = marks.card := by
    simpa [disclosed] using
      (Finset.sum_card_fiberwise_eq_card_filter marks (Finset.univ : Finset I)
        Sigma.fst)
  apply probe_available_boxes_card used disclosed L
  rw [Finset.sum_add_distrib,hused,hdisclosed]
  have hrows := priorProbeRuns_usedRows_card_le report runs clock tape W hW
  change rows.card*W ≤ _ at hrows
  refine Nat.le_of_mul_le_mul_right (c := W) ?_ hWpos
  rw [Nat.mul_assoc,Nat.add_mul]
  refine (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hrows (marks.card*W))).trans ?_
  rwa [show (marks.card*d+2*runs.card)*W + ∑ i ∈ runs, (clock i+1) + marks.card*W =
    (marks.card*(d+1)+2*runs.card)*W + ∑ i ∈ runs, (clock i+1) by ring]

end PriorProbeRun
end LorentzMirror.Retention.ClippedUnionExterior
