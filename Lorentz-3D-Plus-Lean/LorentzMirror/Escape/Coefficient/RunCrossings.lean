import LorentzMirror.Escape.Coefficient.RunSchedule
import LorentzMirror.Escape.Coefficient.RunWeights

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

def nextRun (j : ℕ) : ℕ := if j+1 < r.count then j+1 else 0

theorem nextRun_lt {j : ℕ} (hj : j < r.count) : r.nextRun j < r.count := by
  unfold nextRun
  split <;> omega

noncomputable def arrival (t : ℕ) : Site d := r.point t + (r.velocity t).displacement

noncomputable def phaseNext (t : ℕ) : ℕ := (t+1) % r.period

def RunsAlternate (i k : Fin d) : Prop :=
  (∀ j < r.count, (r.port j).1 = i ∨ (r.port j).1 = k) ∧
    ∀ j < r.count, (r.port j).1 ≠ (r.port (r.nextRun j)).1

theorem arrival_on_run {t j : ℕ} (hj : j < r.count) (hlo : r.time j ≤ t)
    (hhi : t < r.time (j+1)) :
    r.arrival t = r.corner j + (t-r.time j+1) • (r.port j).displacement := by
  rw [arrival,r.point_on_run hj hlo hhi,r.velocity_on_run hj hlo hhi,add_nsmul,one_nsmul,add_assoc]

theorem arrival_off {t j : ℕ} (hj : j < r.count) (hlo : r.time j ≤ t)
    (hhi : t < r.time (j+1)) {k : Fin d} (hk : k ≠ (r.port j).1) :
    r.arrival t k = r.corner j k := by
  rw [r.arrival_on_run hj hlo hhi,Pi.add_apply,Pi.smul_apply]
  simp [Port.displacement,hk]

theorem arrival_inj_within_run {t u j : ℕ} (hj : j < r.count)
    (ht : r.time j ≤ t) (ht' : t < r.time (j+1))
    (hu : r.time j ≤ u) (hu' : u < r.time (j+1)) :
    r.arrival t = r.arrival u → t = u := by
  intro h
  have ha := congrFun h (r.port j).1
  rw [r.arrival_on_run hj ht ht',r.arrival_on_run hj hu hu',Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply] at ha
  cases hv : (r.port j).2 <;> simp [Port.displacement,hv] at ha <;> omega

theorem arrival_ne_run_start {t j : ℕ} (hj : j < r.count)
    (ht : r.time j ≤ t) (ht' : t < r.time (j+1)) : r.arrival t ≠ r.corner j := by
  intro h
  have ha := congrFun h (r.port j).1
  rw [r.arrival_on_run hj ht ht',Pi.add_apply,Pi.smul_apply] at ha
  cases hv : (r.port j).2 <;> simp [Port.displacement,hv] at ha <;> omega

theorem arrival_at_end (hclose : r.corner r.count = 0) {t j : ℕ}
    (hj : j < r.count) (he : t+1 = r.time (j+1)) :
    r.arrival t = r.corner (r.nextRun j) := by
  have ht : t < r.period := by
    have he' : r.time (j+1) ≤ r.time r.count := r.time_mono (Nat.succ_le_of_lt hj)
    change t < r.time r.count
    omega
  rw [arrival,← r.point_step ht,he,r.point_time (Nat.succ_le_of_lt hj),nextRun]
  split
  · rfl
  · rename_i h
    change r.corner (j+1) = r.corner 0
    rw [show j+1 = r.count by omega,hclose,r.corner_zero]

theorem velocity_phaseNext_turn {t j : ℕ} (hj : j < r.count) (he : t+1 = r.time (j+1)) :
    r.velocity (r.phaseNext t) = r.port (r.nextRun j) := by
  rw [phaseNext,he,nextRun]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt (show r.time (j+1) < r.period from r.time_lt h le_rfl)]
    exact r.velocity_on_run h le_rfl (r.time_lt (Nat.lt_succ_self _) (Nat.succ_le_of_lt h))
  · rename_i h
    rw [show j+1 = r.count by omega,show r.time r.count = r.period from rfl,Nat.mod_self]
    exact r.velocity_on_run (Nat.zero_lt_of_lt hj) (by simp)
      (by have := r.time_lt (show 0 < 1 by omega) (Nat.zero_lt_of_lt hj); simpa using this)

theorem velocity_phaseNext_straight {t j : ℕ} (hj : j < r.count)
    (hlo : r.time j ≤ t) (hhi : t+1 < r.time (j+1)) :
    r.velocity (r.phaseNext t) = r.velocity t := by
  rw [phaseNext,Nat.mod_eq_of_lt (show t+1 < r.period from hhi.trans_le (r.time_mono (Nat.succ_le_of_lt hj))),
    r.velocity_on_run hj (hlo.trans (Nat.le_succ t)) hhi,r.velocity_on_run hj hlo (by omega)]

/-- Distinct visits with the same incoming axis cannot coincide. -/
theorem arrival_inj_on_axis (hlines : r.DistinctLines) {t u : ℕ} (ht : t < r.period)
    (hu : u < r.period) (ha : (r.velocity t).1 = (r.velocity u).1)
    (hx : r.arrival t = r.arrival u) : t = u := by
  obtain ⟨i,hi,hit,hit'⟩ := r.exists_run ht
  obtain ⟨j,hj,hju,hju'⟩ := r.exists_run hu
  rw [r.velocity_on_run hi hit hit',r.velocity_on_run hj hju hju'] at ha
  have hij := hlines i hi j hj ha (fun k hk => by
    rw [← r.arrival_off hi hit hit' hk, hx, r.arrival_off hj hju hju' (by rwa [← ha])])
  subst j
  exact r.arrival_inj_within_run hi hit hit' hju hju' hx

/-- A corner cannot be a repeated arrival. At a repeated site the second
arrival would have to follow the outgoing line of the corner and reach its
initial point after a strictly positive number of steps. -/
theorem corner_arrival_unique {i k : Fin d} (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) (hclose : r.corner r.count = 0)
    {t u j : ℕ} (hj : j < r.count) (ht : r.time j ≤ t) (he : t+1 = r.time (j+1))
    (hu : u < r.period) (hx : r.arrival t = r.arrival u) : t = u := by
  have ht' : t < r.time (j+1) := by omega
  have htp : t < r.period := ht'.trans_le (r.time_mono (Nat.succ_le_of_lt hj))
  obtain ⟨m,hm,hmu,hmu'⟩ := r.exists_run hu
  by_cases heq : (r.port j).1 = (r.port m).1
  · apply r.arrival_inj_on_axis hlines htp hu _ hx
    rwa [r.velocity_on_run hj ht ht',r.velocity_on_run hm hmu hmu']
  have hnext : (r.port (r.nextRun j)).1 = (r.port m).1 := by
    rcases halt.1 j hj with h | h <;>
      rcases halt.1 m hm with h' | h' <;>
      rcases halt.1 (r.nextRun j) (r.nextRun_lt hj) with h'' | h'' <;>
      rw [h'',h'] <;> first | rfl | exact (heq (h.trans h'.symm)).elim |
        exact ((halt.2 j hj) (h.trans h''.symm)).elim
  have hcorner := r.arrival_at_end hclose hj he
  have hh := hlines (r.nextRun j) (r.nextRun_lt hj) m hm hnext (fun q hq => by
    rw [← hcorner,hx,r.arrival_off hm hmu hmu' (by rwa [← hnext])])
  subst m
  exact (r.arrival_ne_run_start (r.nextRun_lt hj) hmu hmu' (hx.symm.trans hcorner)).elim

/-- A repeated arrival consists of straight passages on the two different
axes. This is the geometric condition for a two-pair matching constraint. -/
theorem repeated_arrival_straight {i k : Fin d} (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) (hclose : r.corner r.count = 0)
    {t u : ℕ} (ht : t < r.period) (hu : u < r.period) (hne : t ≠ u)
    (hx : r.arrival t = r.arrival u) :
    (r.velocity t).1 ≠ (r.velocity u).1 ∧
      r.velocity (r.phaseNext t) = r.velocity t ∧ r.velocity (r.phaseNext u) = r.velocity u := by
  refine ⟨fun h => hne (r.arrival_inj_on_axis hlines ht hu h hx),?_,?_⟩
  · obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · exact r.velocity_phaseNext_straight hj hlo h
    · exact (hne (r.corner_arrival_unique hlines halt hclose hj hlo h hu hx)).elim
  · obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run hu
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · exact r.velocity_phaseNext_straight hj hlo h
    · exact (hne (r.corner_arrival_unique hlines halt hclose hj hlo h ht hx.symm).symm).elim

end LorentzMirror.Escape.Coefficient.RunSchedule
