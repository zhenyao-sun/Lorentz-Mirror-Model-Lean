module

public import Lorentz.SupportingArc

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

/-- The directed circuit, cut immediately before its indicated dart. -/
noncomputable def circuitTrace (ω : Config) (e : Dart) : List Dart :=
  (List.range (minimalPeriod (successor ω) e)).map fun i ↦ (successor ω)^[i] e

@[simp] theorem circuitTrace_length (ω : Config) (e : Dart) :
    (circuitTrace ω e).length = minimalPeriod (successor ω) e := by
  simp [circuitTrace]

theorem periodic_minimalPeriod_pos {ω : Config} {e : Dart} (h : Periodic ω e) :
    0 < minimalPeriod (successor ω) e := by
  obtain ⟨n, hn, he⟩ := h
  exact (show IsPeriodicPt (successor ω) n e from he).minimalPeriod_pos hn

private theorem circuitTrace_get (ω : Config) (e : Dart) (i : ℕ)
    (hi : i < (circuitTrace ω e).length) : (circuitTrace ω e)[i] = (successor ω)^[i] e := by
  simp [circuitTrace]

theorem circuitTrace_head {ω : Config} {e : Dart} (h : Periodic ω e) :
    (circuitTrace ω e).head? = some e := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using periodic_minimalPeriod_pos h),
    circuitTrace_get, iterate_zero_apply]

theorem circuitTrace_last {ω : Config} {e : Dart} (h : Periodic ω e) :
    (circuitTrace ω e).getLast? = some ((successor ω)^[minimalPeriod (successor ω) e - 1] e) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
    rw [circuitTrace_length]; have := periodic_minimalPeriod_pos h; omega), circuitTrace_get,
    circuitTrace_length]

theorem circuitTrace_follows_closed {ω : Config} {e : Dart} (h : Periodic ω e) :
    TraceSegment.follows ω (circuitTrace ω e ++ [e]) := by
  refine List.isChain_append.mpr ⟨?_, List.IsChain.singleton _, ?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [circuitTrace_get, circuitTrace_get, iterate_succ_apply']
  · intro d hd f hf
    have hd' : d = (successor ω)^[minimalPeriod (successor ω) e - 1] e := by
      simpa [circuitTrace_last h, eq_comm] using hd
    have hf' : f = e := by simpa [eq_comm] using hf
    have hpos := periodic_minimalPeriod_pos h
    rw [hd', hf', ← iterate_succ_apply' (successor ω) (minimalPeriod (successor ω) e - 1) e,
      show (minimalPeriod (successor ω) e - 1).succ = minimalPeriod (successor ω) e by omega,
      iterate_minimalPeriod]

theorem circuitTrace_bond_nodup (ω : Config) (e : Dart) :
    ((circuitTrace ω e).map Dart.bond).Nodup := by
  rw [circuitTrace, List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj he
  change ((successor ω)^[i] e).bond = ((successor ω)^[j] e).bond at he
  rw [List.mem_range] at hi hj
  rcases (Dart.bond_eq_iff _ _).mp he with h | h
  · exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  · rcases le_total i j with hij | hji
    · have hrev : (successor ω)^[j] e = ((successor ω)^[i] e).reverse := by
        simpa only [Dart.reverse_reverse] using (congrArg Dart.reverse h).symm
      exact (iterate_ne_reverse ω (j-i) ((successor ω)^[i] e) (by
        rwa [← iterate_add_apply, Nat.sub_add_cancel hij])).elim
    · exact (iterate_ne_reverse ω (i-j) ((successor ω)^[j] e) (by
        rwa [← iterate_add_apply, Nat.sub_add_cancel hji])).elim

theorem mem_circuitTrace_iff {ω : Config} {e d : Dart} (h : Periodic ω e) :
    d ∈ circuitTrace ω e ↔ ∃ n, (successor ω)^[n] e = d := by
  constructor
  · intro hd
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hd
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i % minimalPeriod (successor ω) e,
      List.mem_range.mpr (Nat.mod_lt _ (periodic_minimalPeriod_pos h)), iterate_mod_minimalPeriod_eq⟩

theorem circuitTrace_walk {ω : Config} {e : Dart} (h : Periodic ω e) :
    EdgeWalk e.tail (circuitTrace ω e) e.tail := by
  have hf := (List.isChain_append.mp (circuitTrace_follows_closed h)).1
  have he := edgeWalk_of_followed hf (circuitTrace_head h) (circuitTrace_last h)
  have hpos := periodic_minimalPeriod_pos h
  have hh : (((successor ω)^[minimalPeriod (successor ω) e - 1]) e).head = e.tail := by
    rw [← successor_tail ω, ← iterate_succ_apply' (successor ω) (minimalPeriod (successor ω) e - 1) e,
      show (minimalPeriod (successor ω) e - 1).succ = minimalPeriod (successor ω) e by omega,
      iterate_minimalPeriod]
  exact hh ▸ he

theorem circuitTrace_head_of_incident {ω : Config} {e : Dart} (h : Periodic ω e) {w : Vertex}
    (hinc : ∃ d ∈ circuitTrace ω e, d.tail = w ∨ d.head = w) :
    ∃ d ∈ circuitTrace ω e, d.head = w := by
  by_cases he : w = e.tail
  · have hlast := circuitTrace_last h
    let d := (successor ω)^[minimalPeriod (successor ω) e - 1] e
    have hd : d ∈ circuitTrace ω e := by
      rw [← List.dropLast_append_getLast? d (show d ∈ (circuitTrace ω e).getLast? from hlast)]
      simp
    have hw := circuitTrace_walk h
    have hdl : (circuitTrace ω e).dropLast ++ [d] = circuitTrace ω e :=
      List.dropLast_append_getLast? d hlast
    rw [← hdl] at hw
    exact ⟨d, hd, hw.split_last.2.trans he.symm⟩
  · exact (circuitTrace_walk h).incident_head he hinc

/-- Changing the start to the outgoing dart at a contact rotates the
directed circuit and puts the contact dart at its end. -/
theorem circuitTrace_after_contact {ω : Config} {e b : Dart} (h : Periodic ω e)
    (hb : b ∈ circuitTrace ω e) :
    ∃ middle : List Dart,
      circuitTrace ω (successor ω b) = (successor ω b :: middle) ++ [b] ∧
      (∀ d, d ∈ circuitTrace ω (successor ω b) ↔ d ∈ circuitTrace ω e) ∧
      TraceSegment.follows ω (circuitTrace ω (successor ω b) ++ [successor ω b]) := by
  let F := successor ω
  obtain ⟨i, hi⟩ := (mem_circuitTrace_iff h).mp hb
  have hp : e ∈ periodicPts F := by
    obtain ⟨n, hn, he⟩ := h
    exact ⟨n, hn, he⟩
  have hForm : F b = F^[i+1] e := by
    rw [← hi, iterate_succ_apply']
  have hbper : Periodic ω (F b) := by
    obtain ⟨n, hn, he⟩ := h
    have hpn : IsPeriodicPt F n e := he
    rw [hForm]
    exact ⟨n, hn, hpn.apply_iterate (i+1)⟩
  have hperiod : minimalPeriod F (F b) = minimalPeriod F e := by
    rw [hForm, minimalPeriod_apply_iterate hp]
  have horb : periodicOrbit F (F b) = periodicOrbit F e := by
    rw [hForm, periodicOrbit_apply_iterate_eq hp]
  have hmem (d : Dart) : d ∈ circuitTrace ω (F b) ↔ d ∈ circuitTrace ω e := by
    rw [← Cycle.mem_coe_iff, ← Cycle.mem_coe_iff (l := circuitTrace ω e)]
    change d ∈ periodicOrbit F (F b) ↔ d ∈ periodicOrbit F e
    rw [horb]
  have hlast : (circuitTrace ω (F b)).getLast? = some b := by
    rw [circuitTrace_last hbper]
    change some (F^[minimalPeriod F (F b) - 1] (F b)) = some b
    have hpos := periodic_minimalPeriod_pos hbper
    have hn : (minimalPeriod F (F b) - 1).succ = minimalPeriod F (F b) :=
      Nat.sub_add_cancel (show 1 ≤ minimalPeriod F (F b) from hpos)
    rw [← iterate_succ_apply, hn]
    congr 1
    rw [hperiod, ← hi, ← iterate_add_apply, Nat.add_comm, iterate_add_minimalPeriod_eq]
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
  cases l with
  | nil =>
    have he := circuitTrace_head hbper
    rw [hl] at he
    have hfix : F b = b := (Option.some.inj he).symm
    exact (dart_head_ne_tail b ((successor_tail ω b).symm.trans (congrArg Dart.tail hfix))).elim
  | cons d middle =>
    have he := circuitTrace_head hbper
    rw [hl] at he
    have hd : d = F b := Option.some.inj he
    exact ⟨middle, by simpa only [hd] using hl, hmem, circuitTrace_follows_closed hbper⟩

end Lorentz.Geometry
