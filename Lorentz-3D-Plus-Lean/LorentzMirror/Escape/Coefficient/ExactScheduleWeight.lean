import LorentzMirror.Escape.Coefficient.SchedulePassages

open Finset MeasureTheory

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

noncomputable def passageWeight (p : ℝ) (t : ℕ) : ℝ :=
   if (r.velocity t).1 ≠ (r.velocity (r.phaseNext t)).1 then turnWeight d p else straightWeight d p

theorem local_schedule_weight {i k : Fin d} (hlines : r.DistinctLines) (halt : r.RunsAlternate i k)
    (hclose : r.corner r.count = 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hd : 2 ≤ d)
    (hh : straightWeight d p ≠ 0) {x : Site d} (hx : x ∈ r.passageSites) :
    (siteLaw d p (r.scheduleConnections x)).toReal =
      (∏ t ∈ r.passageTimes x, r.passageWeight p t) *
        (if x ∈ r.crossingSites then crossingWeight d p / straightWeight d p ^ 2 else 1) := by
  classical
  obtain ⟨t,ht,hta⟩ := mem_image.mp hx
  have ht' := mem_range.mp ht
  by_cases hcross : x ∈ r.crossingSites
  · rw [if_pos hcross]
    obtain ⟨a,ha,b,hb,hab,hax,hbx⟩ := (mem_filter.mp hcross).2
    rw [r.passageTimes_pair hlines halt hclose ha hb hab hax hbx]
    obtain ⟨haxes,hva,hvb⟩ := r.repeated_arrival_straight hlines halt hclose
      ha hb hab (hax.trans hbx.symm)
    have he : r.scheduleConnections x =
        (RegularConnections.crossing (r.velocity a).opposite (r.velocity b).opposite haxes).event := by
      ext m
      constructor
      · intro hm
        exact ⟨by simpa [hva] using hm a ha hax,by simpa [hvb] using hm b hb hbx⟩
      · intro hm u hu hux
        have hmem : u ∈ r.passageTimes x := mem_filter.mpr ⟨mem_range.mpr hu,hux⟩
        rw [r.passageTimes_pair hlines halt hclose ha hb hab hax hbx,mem_insert,mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · simpa only [hva,Port.opposite_opposite] using hm.1
        · simpa only [hvb,Port.opposite_opposite] using hm.2
    rw [he,RegularConnections.event_weight _ hp hd,prod_pair hab]
    simp [RegularConnections.weight,passageWeight,hva,hvb,← pow_two]
    field_simp
  · rw [if_neg hcross,mul_one]
    have hs (u : ℕ) (hu : u < r.period) (hux : r.arrival u = x) : u = t := by
      by_contra h
      exact hcross (mem_filter.mpr ⟨hx,⟨t,ht',u,hu,Ne.symm h,hta,hux⟩⟩)
    have hp' : r.passageTimes x = {t} := by
      ext u
      simp only [passageTimes,mem_filter,mem_range,mem_singleton]
      exact ⟨fun h => hs u h.1 h.2,fun h => h.symm ▸ ⟨ht',hta⟩⟩
    have he : r.scheduleConnections x =
        {m | m (r.velocity t).opposite = r.velocity (r.phaseNext t)} := by
      ext m
      exact ⟨fun hm => hm t ht' hta,fun hm u hu hux => by simpa [hs u hu hux] using hm⟩
    rw [hp',prod_singleton,he]
    obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht'
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · rw [passageWeight,r.velocity_phaseNext_straight hj hlo h,if_neg (by simp)]
      simpa [RegularConnections.event,RegularConnections.weight] using
        (RegularConnections.straight (r.velocity t).opposite).event_weight hp hd
    · have haxis : (r.velocity t).1 ≠ (r.velocity (r.phaseNext t)).1 := by
        rw [r.velocity_on_run hj hlo hhi,r.velocity_phaseNext_turn hj h]
        exact halt.2 j hj
      rw [passageWeight,if_pos haxis]
      exact (RegularConnections.turn (r.velocity t).opposite (r.velocity (r.phaseNext t))
        (fun h => haxis (congrArg Prod.fst h).symm)
        (fun h => haxis (by simpa using congrArg Prod.fst h))).event_weight hp hd

/-- Exact probability of the constructed physical itinerary. Every turn is
counted once, and every crossing replaces two straight weights by the
two-pair matching weight. -/
theorem traceEvent_weight_exact {i k : Fin d} (hlines : r.DistinctLines) (halt : r.RunsAlternate i k)
    (hclose : r.corner r.count = 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hd : 2 ≤ d)
    (hh : straightWeight d p ≠ 0) {offset : ℕ} (hoff : offset < r.period) :
    (environmentLaw d p (traceEvent (r.rooted offset) r.period)).toReal =
      turnWeight d p ^ r.count * straightWeight d p ^ (r.period-r.count) *
        (crossingWeight d p / straightWeight d p ^ 2) ^ r.crossingSites.card := by
  classical
  rw [r.traceEvent_weight_schedule hclose hoff]
  rw [prod_congr rfl (fun x hx => r.local_schedule_weight hlines halt hclose hp hd hh hx),prod_mul_distrib]
  congr 1
  · unfold passageTimes
    rw [prod_fiberwise_of_maps_to (s := range r.period) (t := r.passageSites) (g := r.arrival)
      (fun t ht => mem_image_of_mem r.arrival ht)]
    have hr : r.turnPassages ⊆ range r.period := filter_subset _ _
    let rest := range r.period \ r.turnPassages
    have hdisj : Disjoint r.turnPassages rest := disjoint_sdiff_self_right
    have htotal : r.turnPassages ∪ rest = range r.period := union_sdiff_of_subset hr
    rw [← htotal,prod_union hdisj]
    have hturn : (∏ t ∈ r.turnPassages, r.passageWeight p t) = turnWeight d p ^ r.count := by
      have hv (t : ℕ) (ht : t ∈ r.turnPassages) : r.passageWeight p t = turnWeight d p :=
        if_pos (mem_filter.mp ht).2
      rw [prod_congr rfl hv,prod_const,r.turnPassages_card halt]
    have hstraight : (∏ t ∈ rest, r.passageWeight p t) = straightWeight d p ^ (r.period-r.count) := by
      have hv (t : ℕ) (ht : t ∈ rest) : r.passageWeight p t = straightWeight d p :=
        if_neg (fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩))
      rw [prod_congr rfl hv,prod_const,card_sdiff_of_subset hr,card_range,r.turnPassages_card halt]
    rw [hturn,hstraight]
  · rw [← prod_filter]
    have he : r.passageSites.filter (· ∈ r.crossingSites) = r.crossingSites := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [he,prod_const]

end LorentzMirror.Escape.Coefficient.RunSchedule
