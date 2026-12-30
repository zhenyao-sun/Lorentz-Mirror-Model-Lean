import LorentzMirror.Escape.Coefficient.RunCrossings

open MeasureTheory

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

theorem phase_add_next (offset t : ℕ) :
    (offset+(t+1)) % r.period = r.phaseNext ((offset+t) % r.period) := by
  rw [phaseNext,← Nat.add_assoc,Nat.mod_add_mod]

theorem phase_add_surjective {offset u : ℕ} (hoff : offset < r.period) (hu : u < r.period) :
    ∃ t < r.period, (offset+t) % r.period = u := by
  by_cases h : offset ≤ u
  · refine ⟨u-offset,by omega,?_⟩
    rw [show offset+(u-offset)=u by omega,Nat.mod_eq_of_lt hu]
  · refine ⟨r.period+u-offset,by omega,?_⟩
    rw [show offset+(r.period+u-offset)=u+r.period by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt hu]

theorem phase_add_injective {offset t u : ℕ} (hoff : offset < r.period)
    (ht : t < r.period) (hu : u < r.period)
    (he : (offset+t) % r.period = (offset+u) % r.period) : t = u := by
  have hh (j : ℕ) (hj : j < r.period) (h : r.period ≤ offset+j) :
      (offset+j) % r.period = offset+j-r.period := by
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  by_cases ht' : offset+t < r.period <;> by_cases hu' : offset+u < r.period
  · rw [Nat.mod_eq_of_lt ht',Nat.mod_eq_of_lt hu'] at he
    omega
  · rw [Nat.mod_eq_of_lt ht',hh u hu (by omega)] at he
    omega
  · rw [hh t ht (by omega),Nat.mod_eq_of_lt hu'] at he
    omega
  · rw [hh t ht (by omega),hh u hu (by omega)] at he
    omega

noncomputable def scheduleConnections (x : Site d) : Set (Matching d) :=
  {m | ∀ t < r.period, r.arrival t = x →
    m (r.velocity t).opposite = r.velocity (r.phaseNext t)}

theorem arrival_phaseNext (hpos : 0 < r.period) (hclose : r.corner r.count = 0)
    {t : ℕ} (ht : t < r.period) : r.arrival t = r.point (r.phaseNext t) := by
  rw [arrival,← r.point_step ht,phaseNext]
  rcases (Nat.succ_le_of_lt ht).lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h]
  · change t + 1 = r.period at h
    rw [h,Nat.mod_self,r.point_period,hclose]
    simpa using (r.point_time (Nat.zero_le r.count)).symm

theorem rooted_localConnections (hclose : r.corner r.count = 0)
    {offset : ℕ} (hoff : offset < r.period) (x : Site d) :
    localConnections (r.rooted offset) r.period x =
      r.scheduleConnections (x + r.point offset) := by
  have hpos := Nat.zero_lt_of_lt hoff
  ext m
  constructor
  · intro h t ht hx
    obtain ⟨u,hu,he⟩ := r.phase_add_surjective hoff ht
    have ha : (r.rooted offset (u+1)).1 = x := by
      change r.point ((offset+(u+1)) % r.period) - r.point offset = x
      rw [r.phase_add_next,he,← r.arrival_phaseNext hpos hclose ht,hx,add_sub_cancel_right]
    have hw := h u hu ha
    change m (r.velocity ((offset+u) % r.period)).opposite =
      r.velocity ((offset+(u+1)) % r.period) at hw
    rwa [r.phase_add_next,he] at hw
  · intro h t ht hx
    let u := (offset+t) % r.period
    have hu : u < r.period := Nat.mod_lt _ hpos
    have ha : r.arrival u = x + r.point offset := by
      change r.point ((offset+(t+1)) % r.period) - r.point offset = x at hx
      rw [r.phase_add_next,← r.arrival_phaseNext hpos hclose hu] at hx
      exact sub_eq_iff_eq_add.mp hx
    change m (r.velocity u).opposite = r.velocity ((offset+(t+1)) % r.period)
    rw [r.phase_add_next]
    exact h u hu ha

private theorem velocity_axis_mem {i k : Fin d} (halt : r.RunsAlternate i k)
    {t : ℕ} (ht : t < r.period) : (r.velocity t).1 = i ∨ (r.velocity t).1 = k := by
  obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
  rw [r.velocity_on_run hj hlo hhi]
  exact halt.1 j hj

/-- A visited site has the exact one- or two-pair event of a corner, straight
passage, or crossing. The construction is on the cyclic schedule, so the
site chosen as the root may itself be a crossing. -/
theorem scheduleConnections_regular {i k : Fin d} (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) (hclose : r.corner r.count = 0)
    {x : Site d} {t : ℕ} (ht : t < r.period) (hx : r.arrival t = x) :
    ∃ c : RegularConnections d, r.scheduleConnections x = c.event := by
  classical
  by_cases hr : ∃ u < r.period, r.arrival u = x ∧ u ≠ t
  · obtain ⟨u,hu,hux,hne⟩ := hr
    obtain ⟨ha,hvt,hvu⟩ := r.repeated_arrival_straight hlines halt hclose ht hu hne.symm (hx.trans hux.symm)
    refine ⟨.crossing (r.velocity t).opposite (r.velocity u).opposite ha,?_⟩
    ext m
    constructor
    · intro h
      exact ⟨by simpa [RegularConnections.event,hvt] using h t ht hx,
        by simpa [RegularConnections.event,hvu] using h u hu hux⟩
    · intro h a ha' hax
      have hcase : a = t ∨ a = u := by
        have h₁ := r.velocity_axis_mem halt ht
        have h₂ := r.velocity_axis_mem halt hu
        have h₃ := r.velocity_axis_mem halt ha'
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact (ha (h₁.trans h₂.symm)).elim
        · rcases h₃ with h₃ | h₃
          · exact Or.inl (r.arrival_inj_on_axis hlines ha' ht (h₃.trans h₁.symm) (hax.trans hx.symm))
          · exact Or.inr (r.arrival_inj_on_axis hlines ha' hu (h₃.trans h₂.symm) (hax.trans hux.symm))
        · rcases h₃ with h₃ | h₃
          · exact Or.inr (r.arrival_inj_on_axis hlines ha' hu (h₃.trans h₂.symm) (hax.trans hux.symm))
          · exact Or.inl (r.arrival_inj_on_axis hlines ha' ht (h₃.trans h₁.symm) (hax.trans hx.symm))
        · exact (ha (h₁.trans h₂.symm)).elim
      rcases hcase with rfl | rfl
      · simpa only [hvt,Port.opposite_opposite] using h.1
      · simpa only [hvu,Port.opposite_opposite] using h.2
  · have hsingle : r.scheduleConnections x =
        {m | m (r.velocity t).opposite = r.velocity (r.phaseNext t)} := by
      ext m
      constructor
      · exact fun h => h t ht hx
      · intro h u hu hux
        have : u = t := by by_contra hh; exact hr ⟨u,hu,hux,hh⟩
        subst u
        exact h
    obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · refine ⟨.straight (r.velocity t).opposite,?_⟩
      rw [hsingle,r.velocity_phaseNext_straight hj hlo h]
      simp [RegularConnections.event]
    · have haxis : (r.velocity t).1 ≠ (r.velocity (r.phaseNext t)).1 := by
        rw [r.velocity_on_run hj hlo hhi,r.velocity_phaseNext_turn hj h]
        exact halt.2 j hj
      have hn : r.velocity (r.phaseNext t) ≠ (r.velocity t).opposite :=
        fun h => haxis (congrArg Prod.fst h).symm
      have hs : (r.velocity t).opposite.opposite ≠ r.velocity (r.phaseNext t) :=
        fun h => haxis (by simpa using congrArg Prod.fst h)
      exact ⟨.turn (r.velocity t).opposite (r.velocity (r.phaseNext t)) hn hs, hsingle⟩

/-- The frozen product law applies to a constructed rooted schedule with
no extra local constraints beyond its regular passages. -/
theorem rooted_weight {i k : Fin d} (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) (hclose : r.corner r.count = 0)
    {offset : ℕ} (hoff : offset < r.period) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hd : 2 ≤ d) :
    ∃ c : Site d → RegularConnections d,
      (∀ x ∈ arrivalSites (r.rooted offset) r.period,
        localConnections (r.rooted offset) r.period x = (c x).event) ∧
      (environmentLaw d p (traceEvent (r.rooted offset) r.period)).toReal =
        ∏ x ∈ arrivalSites (r.rooted offset) r.period, (c x).weight p := by
  classical
  have hpos := Nat.zero_lt_of_lt hoff
  have h (x : Site d) (hx : x ∈ arrivalSites (r.rooted offset) r.period) :
      ∃ c : RegularConnections d, localConnections (r.rooted offset) r.period x = c.event := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    have ht' := Finset.mem_range.mp ht
    rw [r.rooted_localConnections hclose hoff]
    apply r.scheduleConnections_regular hlines halt hclose
      (t := (offset+t) % r.period) (Nat.mod_lt _ hpos)
    rw [r.arrival_phaseNext hpos hclose (Nat.mod_lt _ hpos),← r.phase_add_next]
    change _ = r.point ((offset+(t+1)) % r.period) - r.point offset + r.point offset
    rw [sub_add_cancel]
  let c (x : Site d) : RegularConnections d :=
    if hx : x ∈ arrivalSites (r.rooted offset) r.period then Classical.choose (h x hx)
    else .straight ⟨⟨0,by omega⟩,true⟩
  have hc (x : Site d) (hx : x ∈ arrivalSites (r.rooted offset) r.period) :
      localConnections (r.rooted offset) r.period x = (c x).event := by
    simp only [c,dite_eq_left hx]
    exact Classical.choose_spec (h x hx)
  exact ⟨c,hc,regularTrace_weight hp hd _ _ (fun _ _ => r.rooted_step hpos hclose) c hc⟩

end LorentzMirror.Escape.Coefficient.RunSchedule
