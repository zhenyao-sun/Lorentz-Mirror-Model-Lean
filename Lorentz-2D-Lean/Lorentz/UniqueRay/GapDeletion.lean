module

public import Lorentz.UniqueRay.GapExtraction
public import Lorentz.UniqueRay.Reinsertion

@[expose] public section

namespace Lorentz.UniqueRay

theorem windowVisits_snoc (ω : Config) (e : Dart) (lo hi : ℤ) (h : lo ≤ hi) :
    windowVisits ω e lo hi = windowVisits ω e lo (hi - 1) ++ [orbitVisit ω e hi] := by
  rw [windowVisits_split ω e lo (hi - 1) hi (by omega) (by omega), sub_add_cancel]
  simp [windowVisits]

/-- Removing the omitted portion of a single final gap has no effect on
the sparse erasure, including when it contains nested pops. Old indices
are retained here and can be changed by `sparseErase_reindex`. -/
theorem sparseErase_delete_extractedGap {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} {p : ℤ × ℤ}
    (hp : p ∈ extractedGapPairs ω e lo hi flags) :
    sparseErase flags (windowVisits ω e lo p.1 ++ windowVisits ω e (p.2 + 1) hi) =
      sparseErase flags (windowVisits ω e lo hi) := by
  have hclosed := extractedGapPairs_closed hp
  obtain ⟨a, ha, b, hb, hab, _, rfl⟩ := mem_extractedGapPairs.mp hp
  let i := a.1
  let j := b.1 - 1
  let earlier := windowVisits ω e lo (i - 1)
  let anchor := orbitVisit ω e i
  let interior := windowVisits ω e (i + 1) (j - 1)
  let close := orbitVisit ω e j
  let later := windowVisits ω e (j + 1) hi
  let stack := Surgery.eraseFrom (flagKey flags) [] earlier
  have hai := mem_windowVisits.mp ((sparseErase_sublist flags _).subset ha)
  have hbi := mem_windowVisits.mp ((sparseErase_sublist flags _).subset hb)
  have hlo : lo ≤ i := hai.1
  have hlt : i < j := by dsimp [i, j]; omega
  have hhi : j ≤ hi := by dsimp [j]; omega
  have hfirst : windowVisits ω e lo i = earlier ++ [anchor] :=
    windowVisits_snoc ω e lo i hlo
  have hwhole : windowVisits ω e lo hi = earlier ++ anchor :: (interior ++ close :: later) := by
    rw [windowVisits_split ω e lo i hi (by omega) (by omega), hfirst,
      windowVisits_split ω e (i + 1) j hi (by omega) (by omega),
      windowVisits_snoc ω e (i + 1) j (by omega)]
    simp [interior, close, later]
  have hsurv : anchor ∈ sparseErase flags (windowVisits ω e lo hi) := by
    change orbitVisit ω e a.1 ∈ _
    rw [← hai.2.2]
    exact ha
  have hnotEarlier : anchor ∉ earlier := fun h ↦ by
    have h' := (mem_windowVisits.mp h).2.1
    change i ≤ i - 1 at h'
    omega
  have hnotLater : anchor ∉ interior ++ close :: later := by
    -- The suffix uses only times strictly after the anchor.
    intro h
    have heq : interior ++ close :: later = windowVisits ω e (i + 1) hi := by
      rw [windowVisits_split ω e (i + 1) j hi (by omega) (by omega),
        windowVisits_snoc ω e (i + 1) j (by omega)]
      simp [interior, close, later]
    rw [heq] at h
    have h' := (mem_windowVisits.mp h).1
    change i + 1 ≤ i at h'
    omega
  have hkey : flagKey flags anchor ∉ stack.map (flagKey flags) := by
    intro h
    have hn : anchor ∉ stack := Surgery.not_mem_eraseFrom _ (by simp) hnotEarlier
    have hstep : anchor ∉ Surgery.eraseStep (flagKey flags) stack anchor := by
      rw [Surgery.eraseStep, ite_eq_left h]
      exact fun ha ↦ hn ((List.dropWhile_sublist _).subset ha)
    apply Surgery.not_mem_eraseFrom (flagKey flags) hstep hnotLater
    rw [hwhole] at hsurv
    simpa only [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_append,
      Surgery.eraseFrom_cons, stack] using hsurv
  have hstack : Surgery.eraseFrom (flagKey flags) [] (earlier ++ [anchor]) = anchor :: stack := by
    rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil]
    exact Surgery.eraseStep_of_fresh _ _ _ hkey
  have hsurv' : anchor ∈ sparseErase flags ((earlier ++ [anchor]) ++ (interior ++ close :: later)) := by
    rw [List.append_assoc, List.singleton_append, ← hwhole]
    exact hsurv
  have havoid := sparseErase_final_gap_avoids_earlier_flags flags (earlier ++ [anchor])
    (interior ++ close :: later) stack anchor hstack hnotLater hsurv'
  have hind {v : Visit} (hv : v ∈ interior) : i < v.1 ∧ v.1 < j := by
    have hv' := mem_windowVisits.mp hv
    omega
  have hdata : anchor.2 ∈ flags ∧ close.2 = anchor.2 :=
    ⟨hclosed.1, hclosed.2.symm⟩
  have hIndex (v : Visit) (hv : v ∈ interior) (w : Visit) (hw : w ∈ anchor :: stack) :
      v.1 ≠ w.1 := by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ne_of_gt (hind hv).1
    · have hw' : w ∈ earlier := by
        have hg := (Surgery.eraseFrom_sublist (flagKey flags) [] earlier).subset hw
        simpa using hg
      have hw'' := (mem_windowVisits.mp hw').2.1
      exact by have hv' := (hind hv).1; omega
  have hAvoid (v : Visit) (hv : v ∈ interior) (w : Visit) (hw : w ∈ anchor :: stack)
      (hf : v.2 ∈ flags) : v.2 ≠ w.2 := by
    rcases List.mem_cons.mp hw with rfl | hw
    · intro h
      have hv' := congrArg Prod.snd (mem_windowVisits.mp hv).2.2
      rcases orbit_visit_only_two he hlt.ne rfl hclosed.2.symm (hv'.symm.trans h) with hh | hh
      · exact (ne_of_gt (hind hv).1) hh
      · exact (ne_of_lt (hind hv).2) hh
    · exact havoid v (List.mem_append_left _ hv) w hw hf
  rw [hfirst, List.append_assoc, List.singleton_append, hwhole]
  exact (sparseErase_delete_erased_block flags earlier later interior anchor close
    hdata.1 hdata.2 hkey hIndex hAvoid).symm


/-- A finite physical trace and its old labels produce the same retained
vertices as the successor exploration with a fresh clock. -/
theorem erasedHeads_following_input (ω : Config) (root : Dart) (flags : Finset Vertex)
    (times : List ℤ) (dartAt : ℤ → Dart) (hTimes : times.Nodup)
    (hTrace : TraceSegment.follows ω (times.map dartAt))
    (hroot : (times.map dartAt).head? = some root) :
    let oldArrivals := times.map fun t ↦ (t, (dartAt t).head)
    let newArrivals := (List.range times.length).map fun j : ℕ ↦
      ((j : ℤ), ((successor ω)^[j] root).head)
    (sparseErase flags newArrivals).map Prod.snd = (sparseErase flags oldArrivals).map Prod.snd := by
  intro oldArrivals newArrivals
  let clock (t : ℤ) : ℤ := times.idxOf t
  let relabel (v : Visit) : Visit := (clock v.1, v.2)
  have he : newArrivals = oldArrivals.map relabel := by
    apply List.ext_getElem (by simp [newArrivals, oldArrivals])
    intro j hj₁ hj₂
    have hj : j < times.length := by simpa [newArrivals] using hj₁
    have hTra : (successor ω)^[j] root = dartAt times[j] := by
      have hlen : j < (times.map dartAt).length := by simpa
      have hh := hTrace.iterate_eq_of_apply_eq j hlen
      have hlen0 : 0 < (times.map dartAt).length := by omega
      have hhead := hroot
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen0, Option.some.injEq] at hhead
      change (successor ω)^[j] ((times.map dartAt)[0]'hlen0) = (times.map dartAt)[j] at hh
      rw [hhead, List.getElem_map] at hh
      exact hh
    have hidx : times.idxOf times[j] = j := hTimes.idxOf_getElem j hj
    simp [newArrivals, oldArrivals, relabel, clock, hTra, hidx]
  have hinj : Set.InjOn clock {t | ∃ x, (t, x) ∈ oldArrivals} := by
    intro a ha b hb h
    have hmem (t : ℤ) (ht : ∃ x, (t, x) ∈ oldArrivals) : t ∈ times := by
      obtain ⟨x, hx⟩ := ht
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
      have hy' : y = t := congrArg Prod.fst heq
      simpa [hy'] using hy
    have hi : times.idxOf a = times.idxOf b := Int.ofNat_inj.mp h
    exact (List.idxOf_inj (hmem a ha)).mp hi
  rw [he, sparseErase_reindex flags oldArrivals clock hinj, List.map_map]
  rfl


private theorem released_times_spec {ω : Config} {e : Dart} {lo hi : ℤ}
    {flags : Finset Vertex} (p : ↥(extractedOmittedIntervals ω e lo hi flags).gaps) :
    let data := extractedOmittedIntervals ω e lo hi flags
    let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
    let times := sub.keptTimes (lo - 1) (hi - 1)
    times.Nodup ∧ times.head? = some (lo - 1) ∧
      times.map (fun t ↦ (t + 1, (orbit ω e t).head)) =
        windowVisits ω e lo p.val.1 ++ windowVisits ω e (p.val.2 + 1) hi := by
  classical
  intro data sub times
  have hpair := mem_extractedGapPairs.mp p.property
  obtain ⟨a, ha, b, hb, hab, _, hp⟩ := hpair
  have haI := mem_windowVisits.mp ((sparseErase_sublist flags _).subset ha)
  have hbI := mem_windowVisits.mp ((sparseErase_sublist flags _).subset hb)
  have hpa : a.1 = p.val.1 := congrArg Prod.fst hp
  have hpb : b.1 - 1 = p.val.2 := congrArg Prod.snd hp
  have hfirst : lo ≤ p.val.1 := by omega
  have hlast : p.val.2 < hi := by omega
  have hord : p.val.1 < p.val.2 := data.ordered p p.property
  have hrem (t : ℤ) : sub.Removed t ↔ p.val.1 ≤ t ∧ t < p.val.2 := by
    constructor
    · rintro ⟨r, hr⟩
      have he : r.val = p.val := Finset.mem_singleton.mp r.property
      rw [he] at hr
      exact hr
    · intro h
      exact ⟨⟨p.val, Finset.mem_singleton_self _⟩, h⟩
  have hsort : times.SortedLT := by
    dsimp [times, OmittedIntervals.keptTimes]
    exact Finset.sortedLT_sort _
  refine ⟨hsort.nodup, ?_, ?_⟩
  · have hmem : lo - 1 ∈ times := sub.mem_keptTimes.mpr
      ⟨le_rfl, by omega, fun h ↦ by have hn := (hrem _).mp h; omega⟩
    cases ht : times with
    | nil => simp [ht] at hmem
    | cons t rest =>
      have htMem : t ∈ times := by simp [ht]
      have htlo := (sub.mem_keptTimes.mp htMem).1
      rcases List.mem_cons.mp (ht ▸ hmem) with h | h
      · simpa [ht] using h.symm
      · have hsort' := hsort.pairwise
        rw [ht] at hsort'
        exact ((not_lt_of_ge htlo) ((List.pairwise_cons.mp hsort').1 _ h)).elim
  · let left := (Finset.Icc lo p.val.1).sort (· ≤ ·)
    let right := (Finset.Icc (p.val.2 + 1) hi).sort (· ≤ ·)
    have hs₁ : (times.map (· + 1)).SortedLT := List.Pairwise.sortedLT (by
      rw [List.pairwise_map]
      exact hsort.pairwise.imp (fun h ↦ by omega))
    have hs₂ : (left ++ right).SortedLT := List.Pairwise.sortedLT (List.pairwise_append.mpr
      ⟨(Finset.sortedLT_sort _).pairwise, (Finset.sortedLT_sort _).pairwise, fun x hx y hy ↦ by
        have hxl := (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hx)).2
        have hyr := (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hy)).1
        omega⟩)
    have hp : (times.map (· + 1)).Perm (left ++ right) :=
      (List.perm_ext_iff_of_nodup hs₁.nodup hs₂.nodup).mpr fun x ↦ by
        simp only [left, right, List.mem_map, List.mem_append, Finset.mem_sort, Finset.mem_Icc]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨ha', hb', hn⟩ := sub.mem_keptTimes.mp ht
          have hn' := (hrem t).not.mp hn
          omega
        · intro h
          refine ⟨x - 1, sub.mem_keptTimes.mpr ⟨by omega, by omega, ?_⟩, by omega⟩
          rw [hrem]
          omega
    have hlist := List.Perm.eq_of_sortedLE hs₁.sortedLE hs₂.sortedLE hp
    have hmap := congrArg (fun xs : List ℤ ↦ xs.map (orbitVisit ω e)) hlist
    simp only [List.map_map, List.map_append, Function.comp_def] at hmap
    calc
      _ = times.map (fun t ↦ orbitVisit ω e (t + 1)) := by
        congr 1
        funext t
        change (t + 1, (orbit ω e t).head) = (t + 1, (orbit ω e (t + 1)).tail)
        rw [orbit_add_one, successor_tail]
      _ = _ := hmap

/-- The one-base release preserves the retained vertex trace on the
physical exploration, with no assumption that the released circuit is
simple. `n` is the length of the shortened physical exploration. -/
theorem released_gap_retains_erased_vertices {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} (p : ↥(extractedOmittedIntervals ω e lo hi flags).gaps) :
    let data := extractedOmittedIntervals ω e lo hi flags
    let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
    let n := (sub.keptTimes (lo - 1) (hi - 1)).length
    let root := orbit ω e (lo - 1)
    (sparseErase flags ((List.range n).map fun j : ℕ ↦
      ((j : ℤ), ((successor sub.field)^[j] root).head))).map Prod.snd =
        (sparseErase flags (windowVisits ω e lo hi)).map Prod.snd := by
  intro data sub n root
  obtain ⟨hnodup, hhead, htrace⟩ := released_times_spec p
  have hroot : ((sub.keptTimes (lo - 1) (hi - 1)).map (orbit ω e)).head? = some root := by
    rw [List.head?_map, hhead, Option.map_some]
  have herase := erasedHeads_following_input sub.field root flags
    (sub.keptTimes (lo - 1) (hi - 1)) (orbit ω e) hnodup
    (sub.follows_keptTimes he (lo - 1) (hi - 1)) hroot
  have hmap :
      (sub.keptTimes (lo - 1) (hi - 1)).map (fun t ↦ (t, (orbit ω e t).head)) =
      (windowVisits ω e lo p.val.1 ++ windowVisits ω e (p.val.2 + 1) hi).map
        (fun a ↦ (a.1 - 1, a.2)) := by
    have h := congrArg (List.map fun a : Visit ↦ (a.1 - 1, a.2)) htrace
    simpa only [List.map_map, Function.comp_def, add_sub_cancel_right] using h
  have hclock : Set.InjOn (fun i : ℤ ↦ i - 1) Set.univ := by
    intro x _ y _ h
    change x - 1 = y - 1 at h
    omega
  have hkeep := sparseErase_reindex flags
    (windowVisits ω e lo p.val.1 ++ windowVisits ω e (p.val.2 + 1) hi)
    (fun i ↦ i - 1) (hclock.mono (Set.subset_univ _))
  change _ = _ at herase
  rw [herase, hmap, hkeep, List.map_map]
  simpa only [Function.comp_def] using congrArg (List.map Prod.snd) (sparseErase_delete_extractedGap he p.property)


/-- Read the first flagged vertex shared by the erased directed
exploration and the forward circuit of a tagged dart. -/
noncomputable def decodeReleasedBase (ω : Config) (root tag : Dart) (length : ℕ)
    (flags : Finset Vertex) : Option Vertex := by
  classical
  let visits : List Visit := (List.range length).map fun j : ℕ ↦
    ((j : ℤ), ((successor ω)^[j] root).head)
  exact ((sparseErase flags visits).map Prod.snd).find? fun x ↦
    decide (x ∈ flags ∧ ∃ j : ℕ, ((successor ω)^[j] tag).tail = x)

/-- For a one-base release, the first flagged contact of the released
tagged circuit along the erased exploration recovers the actual base.
The exploration is anchored at the unchanged incoming dart. -/
theorem decodeReleasedBase_eq {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} (p : ↥(extractedOmittedIntervals ω e lo hi flags).gaps)
    {k : ℤ} (hlo : p.val.1 ≤ k) (hhi : k < p.val.2) :
    let data := extractedOmittedIntervals ω e lo hi flags
    let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
    let n := (sub.keptTimes (lo - 1) (hi - 1)).length
    decodeReleasedBase sub.field (orbit ω e (lo - 1)) (orbit ω e k) n flags =
      some (data.base p) := by
  classical
  intro data sub n
  let tag := orbit ω e k
  let p' : ↥sub.gaps := ⟨p.val, Finset.mem_singleton_self _⟩
  have hsupport := sub.forwardOrbit_of_inside_gap_eq he p' hlo hhi
  let test (x : Vertex) : Bool := decide
    (x ∈ flags ∧ ∃ j : ℕ, ((successor sub.field)^[j] tag).tail = x)
  have hbase : test (data.base p) = true := by
    apply decide_eq_true
    refine ⟨(extractedGapPairs_closed p.property).1, ?_⟩
    have hmem : orbit ω e p.val.1 ∈ (orbit ω e) '' Set.Ico p.val.1 p.val.2 :=
      ⟨p.val.1, ⟨le_rfl, data.ordered p p.property⟩, rfl⟩
    rw [← hsupport] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, congrArg Dart.tail hj⟩
  have hp := mem_extractedGapPairs.mp p.property
  obtain ⟨a, ha, b, hb, _, _, heq⟩ := hp
  have hpa : a.1 = p.val.1 := congrArg Prod.fst heq
  have haV := (mem_windowVisits.mp ((sparseErase_sublist flags _).subset ha)).2.2
  have haBase : a.2 = data.base p := by
    change a.2 = (orbit ω e p.val.1).tail
    rw [← hpa]
    exact congrArg Prod.snd haV
  obtain ⟨earlier, later, hret, _⟩ := List.eq_append_cons_of_mem ha
  have hsort := (windowVisits_ordered ω e lo hi).sublist (sparseErase_sublist flags _)
  rw [hret] at hsort
  have hnone : (earlier.map Prod.snd).find? test = none := by
    apply List.find?_eq_none.mpr
    intro x hx htest
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvOrder := (List.pairwise_append.mp hsort).2.2 v hv a (by simp)
    change v.1 < a.1 at hvOrder
    have hvRet : v ∈ sparseErase flags (windowVisits ω e lo hi) := by
      rw [hret]
      exact List.mem_append_left _ hv
    have hvV := (mem_windowVisits.mp ((sparseErase_sublist flags _).subset hvRet)).2.2
    obtain ⟨hvFlag, j, htail⟩ := of_decide_eq_true htest
    have hmem : ((successor sub.field)^[j] tag) ∈
        Set.range (fun n : ℕ ↦ (successor sub.field)^[n] tag) := ⟨j, rfl⟩
    rw [hsupport] at hmem
    obtain ⟨t, ht, hd⟩ := hmem
    have hEq : (orbit ω e t).tail = v.2 := (congrArg Dart.tail hd).trans htail
    have hv' : orbitVisit ω e v.1 ∈ sparseErase flags (windowVisits ω e lo hi) := by
      rw [← hvV]
      exact hvRet
    exact extractedGapPairs_earliest_flagged he p.property hv'
      (hvOrder.trans_le hpa.le) ht.1 ht.2.le (hEq ▸ hvFlag)
      (hEq.trans (congrArg Prod.snd hvV))
  change ((sparseErase flags ((List.range n).map fun j : ℕ ↦
      ((j : ℤ), ((successor sub.field)^[j] (orbit ω e (lo - 1))).head))).map Prod.snd).find?
      test = some (data.base p)
  rw [released_gap_retains_erased_vertices he p, hret, List.map_append, List.find?_append, hnone]
  rw [List.map_cons, List.find?_cons, haBase]
  simp [hbase]


/-- A fixed last dart determines the exploration length from the released
field, provided the anchored orbit is nonperiodic. -/
noncomputable def releasedLengthThrough (ω : Config) (root last : Dart) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, (successor ω)^[n] root = last then Nat.find h + 1 else 0

private theorem releasedLengthThrough_eq {ω : Config} {root last : Dart}
    (he : ¬ Periodic ω root) {n : ℕ} (hn : (successor ω)^[n] root = last) :
    releasedLengthThrough ω root last = n + 1 := by
  classical
  have h : ∃ n : ℕ, (successor ω)^[n] root = last := ⟨n, hn⟩
  rw [releasedLengthThrough, dite_eq_left h]
  congr 1
  apply Int.ofNat_inj.mp
  apply orbit_bond_injective he
  have hl : orbit ω root (Nat.find h : ℤ) = last := by
    rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
    exact Nat.find_spec h
  have hr : orbit ω root (n : ℤ) = last := by
    rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
    exact hn
  exact congrArg Dart.bond (hl.trans hr.symm)

private theorem keptTimes_last {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    {lo hi : ℤ} (hlo : lo ≤ hi) (hkeep : ¬ data.Removed hi) :
    (data.keptTimes lo hi).getLast? = some hi := by
  classical
  let times := data.keptTimes lo hi
  have hmem : hi ∈ times := data.mem_keptTimes.mpr ⟨hlo, le_rfl, hkeep⟩
  have hsort : times.SortedLT := by
    dsimp [times, OmittedIntervals.keptTimes]
    exact Finset.sortedLT_sort _
  have hdis : times.reverse.Pairwise (fun a b ↦ b < a) := by
    simpa [List.pairwise_reverse] using hsort.pairwise
  have hmem' : hi ∈ times.reverse := by simpa using hmem
  change times.getLast? = _
  rw [← List.head?_reverse]
  cases h : times.reverse with
  | nil => simp [h] at hmem'
  | cons j rest =>
    have hJ : j ∈ times := List.mem_reverse.mp (by simp [h])
    rcases List.mem_cons.mp (h ▸ hmem') with rfl | hR
    · rfl
    · rw [h] at hdis
      exact ((not_lt_of_ge (data.mem_keptTimes.mp hJ).2.1)
        ((List.pairwise_cons.mp hdis).1 _ hR)).elim

/-- The released traversal still connects the unchanged boundary darts
in its original direction, with a nonperiodic incoming orbit. -/
theorem released_trace_between {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} (p : ↥(extractedOmittedIntervals ω e lo hi flags).gaps) :
    let data := extractedOmittedIntervals ω e lo hi flags
    let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
    let root := orbit ω e (lo - 1)
    let last := orbit ω e (hi - 1)
    let n := (sub.keptTimes (lo - 1) (hi - 1)).length
    0 < n ∧ ¬ Periodic sub.field root ∧ (successor sub.field)^[(n - 1)] root = last := by
  classical
  intro data sub root last
  let times := sub.keptTimes (lo - 1) (hi - 1)
  obtain ⟨a, ha, b, hb, _, _, hp⟩ := mem_extractedGapPairs.mp p.property
  have haI := (mem_windowVisits.mp ((sparseErase_sublist flags _).subset ha)).1
  have hbI := (mem_windowVisits.mp ((sparseErase_sublist flags _).subset hb)).2.1
  have hpa : a.1 = p.val.1 := congrArg Prod.fst hp
  have hpb : b.1 - 1 = p.val.2 := congrArg Prod.snd hp
  have hlt := data.ordered p p.property
  have hmissing {i : ℤ} (h : sub.Removed i) : p.val.1 ≤ i ∧ i < p.val.2 := by
    obtain ⟨t, ht⟩ := h
    have heq : t.val = p.val := Finset.mem_singleton.mp t.property
    rwa [heq] at ht
  have hrootKeep : ¬ sub.Removed (lo - 1) := fun h ↦ by
    have hn := hmissing h
    omega
  have hlastKeep : ¬ sub.Removed (hi - 1) := fun h ↦ by
    have hn := hmissing h
    omega
  have hrootNP : ¬ Periodic sub.field root := sub.nonperiodic_of_kept he hrootKeep
  obtain ⟨_, hhead, _⟩ := released_times_spec p
  have hlast : times.getLast? = some (hi - 1) := keptTimes_last sub (by omega) hlastKeep
  let trace := times.map (orbit ω e)
  have hhead' : trace.head? = some root := by
    dsimp only [trace]
    rw [List.head?_map, hhead, Option.map_some]
  have hlast' : trace.getLast? = some last := by
    dsimp only [trace]
    rw [List.getLast?_map, hlast, Option.map_some]
  have hne : trace ≠ [] := by
    intro h
    simp [h] at hhead'
  have hl : 0 < trace.length := List.length_pos_of_ne_nil hne
  have ht : TraceSegment.follows sub.field trace := sub.follows_keptTimes he _ _
  have hn : (successor sub.field)^[trace.length - 1] root = last := by
    have h := ht.iterate_eq_of_apply_eq (trace.length - 1) (by omega)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] at hhead'
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hlast'
    rw [hhead', hlast'] at h
    exact h
  have hlen : trace.length = times.length := List.length_map (orbit ω e)
  rw [hlen] at hl hn
  exact ⟨hl, hrootNP, hn⟩

/-- If the unchanged incoming and last darts are known, the release
decoder can determine its own exploration length from the output. -/
theorem decodeReleasedBase_between_eq {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} (p : ↥(extractedOmittedIntervals ω e lo hi flags).gaps)
    {k : ℤ} (hlo : p.val.1 ≤ k) (hhi : k < p.val.2) :
    let data := extractedOmittedIntervals ω e lo hi flags
    let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
    let root := orbit ω e (lo - 1)
    let last := orbit ω e (hi - 1)
    decodeReleasedBase sub.field root (orbit ω e k)
      (releasedLengthThrough sub.field root last) flags = some (data.base p) := by
  intro data sub root last
  obtain ⟨hpos, hnonperiodic, hlast⟩ := released_trace_between he p
  rw [releasedLengthThrough_eq hnonperiodic hlast, Nat.sub_add_cancel hpos]
  exact decodeReleasedBase_eq he p hlo hhi


end Lorentz.UniqueRay
