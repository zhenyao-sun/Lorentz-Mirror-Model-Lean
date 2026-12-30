import LorentzMirror.Escape.Coefficient.ScheduleWeights
import LorentzMirror.Escape.Coefficient.CrossingCount

open Finset MeasureTheory

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

noncomputable def passageTimes (x : Site d) : Finset ℕ := by
  classical
  exact (range r.period).filter fun t => r.arrival t = x

noncomputable def passageSites : Finset (Site d) := (range r.period).image r.arrival

noncomputable def turnPassages : Finset ℕ :=
  (range r.period).filter fun t => (r.velocity t).1 ≠ (r.velocity (r.phaseNext t)).1

theorem turnPassages_eq {i k : Fin d} (halt : r.RunsAlternate i k) :
    r.turnPassages = (range r.count).image fun j => r.time (j+1)-1 := by
  ext t
  constructor
  · intro ht
    obtain ⟨htp,hturn⟩ := mem_filter.mp ht
    obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run (mem_range.mp htp)
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · exact (hturn (congrArg Prod.fst (r.velocity_phaseNext_straight hj hlo h).symm)).elim
    · exact mem_image.mpr ⟨j,mem_range.mpr hj,by omega⟩
  · rintro ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hj' := mem_range.mp hj
    have hz : r.time j < r.time (j+1) := r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj')
    have hlast : r.time (j+1)-1+1 = r.time (j+1) := by omega
    have hb : r.time (j+1) ≤ r.period := r.time_mono (Nat.succ_le_of_lt hj')
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [r.velocity_on_run hj' (by omega) (by omega),r.velocity_phaseNext_turn hj' hlast]
    exact halt.2 j hj'

theorem turnPassages_card {i k : Fin d} (halt : r.RunsAlternate i k) :
    r.turnPassages.card = r.count := by
  classical
  rw [r.turnPassages_eq halt,card_image_of_injOn,card_range]
  intro j hj m hm h
  have hj' := mem_range.mp hj
  have hm' := mem_range.mp hm
  change r.time (j+1)-1 = r.time (m+1)-1 at h
  have hjp : r.time j < r.time (j+1) := r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj')
  have hmp : r.time m < r.time (m+1) := r.time_lt (Nat.lt_succ_self m) (Nat.succ_le_of_lt hm')
  rcases lt_trichotomy j m with hlt | heq | hlt
  · have hh : r.time (j+1) < r.time (m+1) := r.time_lt (by omega) (Nat.succ_le_of_lt hm')
    omega
  · exact heq
  · have hh : r.time (m+1) < r.time (j+1) := r.time_lt (by omega) (Nat.succ_le_of_lt hj')
    omega

theorem passageTimes_pair {i k : Fin d} (hlines : r.DistinctLines) (halt : r.RunsAlternate i k)
    (hclose : r.corner r.count = 0) {x : Site d} {t u : ℕ}
    (ht : t < r.period) (hu : u < r.period) (hne : t ≠ u)
    (htx : r.arrival t = x) (hux : r.arrival u = x) : r.passageTimes x = {t,u} := by
  classical
  have haxes := (r.repeated_arrival_straight hlines halt hclose ht hu hne (htx.trans hux.symm)).1
  ext a
  simp only [passageTimes,mem_filter,mem_range,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha,hax⟩
    have pax (j : ℕ) (hj : j < r.period) : (r.velocity j).1 = i ∨ (r.velocity j).1 = k := by
      obtain ⟨b,hb,hlo,hhi⟩ := r.exists_run hj
      rw [r.velocity_on_run hb hlo hhi]
      exact halt.1 b hb
    rcases pax t ht with hti | htk <;> rcases pax u hu with hui | huk
    · exact (haxes (hti.trans hui.symm)).elim
    · rcases pax a ha with hai | hak
      · exact Or.inl (r.arrival_inj_on_axis hlines ha ht (hai.trans hti.symm) (hax.trans htx.symm))
      · exact Or.inr (r.arrival_inj_on_axis hlines ha hu (hak.trans huk.symm) (hax.trans hux.symm))
    · rcases pax a ha with hai | hak
      · exact Or.inr (r.arrival_inj_on_axis hlines ha hu (hai.trans hui.symm) (hax.trans hux.symm))
      · exact Or.inl (r.arrival_inj_on_axis hlines ha ht (hak.trans htk.symm) (hax.trans htx.symm))
    · exact (haxes (htk.trans huk.symm)).elim
  · rintro (rfl | rfl)
    · exact ⟨ht,htx⟩
    · exact ⟨hu,hux⟩

theorem passageSites_eq_rooted (hclose : r.corner r.count = 0)
    {offset : ℕ} (hoff : offset < r.period) :
    arrivalSites (r.rooted offset) r.period =
      r.passageSites.image (fun x => x - r.point offset) := by
  classical
  have hpos := Nat.zero_lt_of_lt hoff
  have he (t : ℕ) :
      (r.rooted offset (t+1)).1 = r.arrival ((offset+t) % r.period) - r.point offset := by
    change r.point ((offset+(t+1)) % r.period) - r.point offset = _
    rw [r.phase_add_next,← r.arrival_phaseNext hpos hclose (Nat.mod_lt _ hpos)]
  ext x
  simp only [arrivalSites,passageSites,mem_image,mem_range]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨(offset+t)%r.period,Nat.mod_lt _ hpos,rfl⟩,(he t).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨u,hu,hh⟩ := r.phase_add_surjective hoff ht
    exact ⟨u,hu,by rw [he,hh]⟩

theorem traceEvent_weight_schedule (hclose : r.corner r.count = 0)
    {offset : ℕ} (hoff : offset < r.period) (p : ℝ) :
    (environmentLaw d p (traceEvent (r.rooted offset) r.period)).toReal =
      ∏ x ∈ r.passageSites, (siteLaw d p (r.scheduleConnections x)).toReal := by
  classical
  rw [traceEvent_measure p _ _ (fun _ _ => r.rooted_step (Nat.zero_lt_of_lt hoff) hclose),
    ENNReal.toReal_prod,r.passageSites_eq_rooted hclose hoff,prod_image]
  · apply prod_congr rfl
    intro x hx
    rw [r.rooted_localConnections hclose hoff,sub_add_cancel]
  · intro x hx y hy h
    exact sub_left_inj.mp h

end LorentzMirror.Escape.Coefficient.RunSchedule
