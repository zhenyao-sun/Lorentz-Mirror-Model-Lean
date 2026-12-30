import LorentzMirror.Escape.Coefficient.SchedulePassages

open Finset

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

theorem phaseNext_inj {t u : ℕ} (ht : t < r.period) (hu : u < r.period)
    (h : r.phaseNext t = r.phaseNext u) : t = u := by
  by_cases hb : 1 < r.period
  · apply r.phase_add_injective (offset := 1) hb ht hu
    simpa [phaseNext,add_comm] using h
  · omega

private theorem physical_prev_phase {t : ℕ} (ht : t < r.period) (offset : ℕ) :
    r.phaseNext ((offset + prevTime r.period t) % r.period) = (offset+t) % r.period := by
  rw [← r.phase_add_next]
  by_cases h : t = 0
  · subst t
    rw [prevTime,ite_eq_left rfl,show r.period-1+1 = r.period by omega,
      Nat.add_mod_right,add_zero]
  · rw [prevTime,ite_eq_right h,show t-1+1 = t by omega]

private theorem phase_of_end {j : ℕ} (hj : j < r.count) :
    r.phaseNext (r.time (j+1)-1) = r.time (r.nextRun j) := by
  have hpos : r.time j < r.time (j+1) := r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
  rw [phaseNext,show r.time (j+1)-1+1 = r.time (j+1) by omega,nextRun]
  split
  · rename_i hh
    exact Nat.mod_eq_of_lt (r.time_lt hh le_rfl)
  · rename_i hh
    rw [show j+1 = r.count by omega,show r.time r.count = r.period from rfl,Nat.mod_self,r.time_zero]

theorem rooted_runStarts_iff {i k : Fin d} (halt : r.RunsAlternate i k)
    {offset t : ℕ} :
    t ∈ runStarts (r.rooted offset) r.period ↔
      t < r.period ∧ ∃ j < r.count, (offset+t) % r.period = r.time j := by
  constructor
  · intro ht
    obtain ⟨htR,haxis⟩ := mem_filter.mp ht
    have ht' := mem_range.mp htR
    let u := (offset+prevTime r.period t) % r.period
    have hu : u < r.period := Nat.mod_lt _ (Nat.zero_lt_of_lt ht')
    have hturn : u ∈ r.turnPassages := by
      refine mem_filter.mpr ⟨mem_range.mpr hu,?_⟩
      change (r.velocity u).1 ≠ (r.velocity ((offset+t) % r.period)).1 at haxis
      rw [r.physical_prev_phase ht']
      exact haxis
    rw [r.turnPassages_eq halt] at hturn
    obtain ⟨j,hj,h⟩ := mem_image.mp hturn
    refine ⟨ht',r.nextRun j,r.nextRun_lt (mem_range.mp hj),?_⟩
    rw [← r.physical_prev_phase ht']
    change r.phaseNext u = _
    rw [← h,r.phase_of_end (mem_range.mp hj)]
  · rintro ⟨ht,j,hj,hph⟩
    have hpos := Nat.zero_lt_of_lt ht
    let a := if j = 0 then r.count-1 else j-1
    have ha : a < r.count := by unfold a; split <;> omega
    have he : r.nextRun a = j := by
      unfold nextRun a
      by_cases hz : j = 0
      · rw [ite_eq_left hz,show r.count-1+1=r.count by omega,ite_eq_right (lt_irrefl _),hz]
      · rw [ite_eq_right hz,show j-1+1=j by omega,ite_eq_left hj]
    let q := r.time (a+1)-1
    have hq : q < r.period := by
      have h₁ : r.time (a+1) ≤ r.period := r.time_mono (Nat.succ_le_of_lt ha)
      have h₂ := r.time_lt (Nat.lt_succ_self a) (Nat.succ_le_of_lt ha)
      change r.time a < r.time (a+1) at h₂
      dsimp only [q]
      omega
    have hu : (offset+prevTime r.period t) % r.period < r.period := Nat.mod_lt _ hpos
    have huq : (offset+prevTime r.period t) % r.period = q := by
      apply r.phaseNext_inj hu hq
      rw [r.physical_prev_phase ht,hph,r.phase_of_end ha,he]
    refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
    change (r.velocity ((offset+prevTime r.period t) % r.period)).1 ≠
      (r.velocity ((offset+t) % r.period)).1
    rw [huq,← r.physical_prev_phase ht,huq,r.phase_of_end ha,he]
    have he' : q+1 = r.time (a+1) := by
      have h₂ := r.time_lt (Nat.lt_succ_self a) (Nat.succ_le_of_lt ha)
      change r.time a < r.time (a+1) at h₂
      dsimp only [q]
      omega
    have hturn := halt.2 a ha
    have hqlo : r.time a ≤ q := by
      have h₂ := r.time_lt (Nat.lt_succ_self a) (Nat.succ_le_of_lt ha)
      change r.time a < r.time (a+1) at h₂
      dsimp only [q]
      omega
    rw [r.velocity_on_run ha hqlo (by omega),
      r.velocity_on_run hj le_rfl (r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj))]
    rwa [he] at hturn

theorem rooted_runStarts_phase {i k : Fin d} (halt : r.RunsAlternate i k)
    {offset : ℕ} (hoff : offset < r.period) :
    (runStarts (r.rooted offset) r.period).image (fun t => (offset+t) % r.period) =
      (range r.count).image r.time := by
  ext x
  constructor
  · rintro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨_,j,hj,he⟩ := (r.rooted_runStarts_iff halt).mp ht
    exact mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩
  · rintro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := mem_range.mp hj
    have ht : r.time j < r.period := r.time_lt hj' le_rfl
    obtain ⟨t,ht',he⟩ := r.phase_add_surjective hoff ht
    exact mem_image.mpr ⟨t,(r.rooted_runStarts_iff halt).mpr ⟨ht',j,hj',he⟩,he⟩


theorem rooted_axis_runs_card {i k : Fin d} (halt : r.RunsAlternate i k)
    {offset : ℕ} (hoff : offset < r.period) (q : Fin d) :
    ((runStarts (r.rooted offset) r.period).filter (fun j => (r.rooted offset j).2.1 = q)).card =
      (r.axisRuns q).card := by
  classical
  let R := (runStarts (r.rooted offset) r.period).filter (fun j => (r.rooted offset j).2.1 = q)
  let f := fun t => (offset+t) % r.period
  have hR (t : ℕ) (ht : t ∈ R) : t < r.period :=
    mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
  have hinj : Set.InjOn f (R : Set ℕ) := fun t ht u hu he =>
    r.phase_add_injective hoff (hR t ht) (hR u hu) he
  have hj (j : ℕ) (hj : j < r.count) : r.velocity (r.time j) = r.port j :=
    r.velocity_on_run hj le_rfl (r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj))
  have htime : Set.InjOn r.time (r.axisRuns q : Set ℕ) := by
    intro a ha b hb h
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((r.time_lt hab hb'.le).ne h).elim
    · exact hab
    · exact ((r.time_lt hab ha'.le).ne h.symm).elim
  have he : R.image f = (r.axisRuns q).image r.time := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨ht',j,hj',he⟩ := (r.rooted_runStarts_iff halt).mp (mem_filter.mp ht).1
      have hh := (mem_filter.mp ht).2
      change (r.velocity (f t)).1 = q at hh
      change f t = r.time j at he
      rw [he,hj j hj'] at hh
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj',hh⟩,he.symm⟩
    · intro hx
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
      obtain ⟨hjr,hjq⟩ := mem_filter.mp hj'
      have hj' := mem_range.mp hjr
      obtain ⟨t,ht,he⟩ := r.phase_add_surjective hoff (r.time_lt hj' le_rfl)
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨(r.rooted_runStarts_iff halt).mpr ⟨ht,j,hj',he⟩,?_⟩,he⟩
      change (r.velocity (f t)).1 = q
      change f t = r.time j at he
      rwa [he,hj j hj']
  change R.card = _
  rw [← card_image_of_injOn hinj,he,card_image_of_injOn htime]

/-- Cyclic rooting preserves the exact run counts and the separation of
parallel lines. -/
theorem rooted_regularShape {i k : Fin d} (hik : k ≠ i) (halt : r.RunsAlternate i k)
    (hlines : r.DistinctLines) {offset n : ℕ} (hoff : offset < r.period)
    (hi : (r.axisRuns i).card = n+2) (hk : (r.axisRuns k).card = n+2) :
    RegularShape (r.rooted offset) r.period i n := by
  refine ⟨k,hik,?_,(r.rooted_axis_runs_card halt hoff i).trans hi,
    (r.rooted_axis_runs_card halt hoff k).trans hk,?_⟩
  · intro t ht
    obtain ⟨a,ha,hlo,hhi⟩ := r.exists_run (Nat.mod_lt (offset+t) (Nat.zero_lt_of_lt ht))
    change (r.velocity ((offset+t) % r.period)).1 = i ∨
      (r.velocity ((offset+t) % r.period)).1 = k
    rw [r.velocity_on_run ha hlo hhi]
    exact halt.1 _ ha
  · intro t ht u hu hl
    obtain ⟨ht',a,ha,he⟩ := (r.rooted_runStarts_iff halt).mp ht
    obtain ⟨hu',b,hb,hf⟩ := (r.rooted_runStarts_iff halt).mp hu
    have hvel (a : ℕ) (ha : a < r.count) (t : ℕ) (he : (offset+t)%r.period = r.time a) :
        (r.rooted offset t).2 = r.port a := by
      change r.velocity ((offset+t)%r.period) = r.port a
      rw [he,r.velocity_on_run ha le_rfl (r.time_lt (Nat.lt_succ_self a) (Nat.succ_le_of_lt ha))]
    obtain ⟨hax,hcoords⟩ := hl
    rw [hvel a ha t he,hvel b hb u hf] at hax
    have h := hlines a ha b hb hax (fun q hq => by
      have hh := hcoords q (by rwa [hvel a ha t he])
      change (r.point ((offset+t)%r.period) - r.point offset) q =
        (r.point ((offset+u)%r.period) - r.point offset) q at hh
      rw [he,hf,r.point_time ha.le,r.point_time hb.le,Pi.sub_apply,Pi.sub_apply] at hh
      exact sub_left_inj.mp hh)
    exact r.phase_add_injective hoff ht' hu' (he.trans (h ▸ hf.symm))

end LorentzMirror.Escape.Coefficient.RunSchedule
