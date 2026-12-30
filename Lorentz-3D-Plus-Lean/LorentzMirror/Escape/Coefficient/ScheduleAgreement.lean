import LorentzMirror.Escape.Coefficient.RunSchedule

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r s : RunSchedule d)

/-- Agreement on the finite run list. Values beyond its end are irrelevant. -/
structure Agrees : Prop where
  count : r.count = s.count
  length : ∀ j < r.count, r.length j = s.length j
  port : ∀ j < r.count, r.port j = s.port j

theorem Agrees.time_eq {r s : RunSchedule d} (h : r.Agrees s) {j : ℕ} (hj : j ≤ r.count) :
    r.time j = s.time j := by
  unfold time
  exact Finset.sum_congr rfl fun j' hj' => h.length _ ((Finset.mem_range.mp hj').trans_le hj)

theorem Agrees.corner_eq {r s : RunSchedule d} (h : r.Agrees s) {j : ℕ} (hj : j ≤ r.count) :
    r.corner j = s.corner j := by
  unfold corner
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := (Finset.mem_range.mp ha).trans_le hj
  rw [h.length _ ha',h.port _ ha']

theorem Agrees.period_eq {r s : RunSchedule d} (h : r.Agrees s) : r.period = s.period := by
  exact (h.time_eq le_rfl).trans (congrArg s.time h.count)

theorem Agrees.on_clock {r s : RunSchedule d} (h : r.Agrees s) {t : ℕ} (ht : t < r.period) :
    r.runAt t = s.runAt t := by
  obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
  rw [r.runAt_eq hj hlo hhi,s.runAt_eq (h.count ▸ hj)]
  · rwa [← h.time_eq hj.le]
  · rwa [← h.time_eq (Nat.succ_le_of_lt hj)]

theorem Agrees.velocity_eq {r s : RunSchedule d} (h : r.Agrees s) {t : ℕ} (ht : t < r.period) :
    r.velocity t = s.velocity t := by
  unfold velocity
  rw [← h.on_clock ht,h.port _ (r.runAt_spec ht).1]

theorem Agrees.point_eq {r s : RunSchedule d} (h : r.Agrees s) (t : ℕ) : r.point t = s.point t := by
  by_cases ht : t < r.period
  · obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
    rw [r.point_on_run hj hlo hhi,s.point_on_run (h.count ▸ hj)
      (by rwa [← h.time_eq hj.le]) (by rwa [← h.time_eq (Nat.succ_le_of_lt hj)])]
    rw [h.corner_eq hj.le,h.time_eq hj.le,h.port _ hj]
  · rw [point,ite_eq_right ht,point,ite_eq_right (by simpa only [← h.period_eq] using ht),
      h.corner_eq le_rfl,h.count]

theorem Agrees.rooted_eq {r s : RunSchedule d} (h : r.Agrees s) {o t : ℕ} (hp : 0 < r.period) :
    r.rooted o t = s.rooted o t := by
  unfold rooted
  rw [← h.period_eq,h.point_eq,h.point_eq,h.velocity_eq (Nat.mod_lt _ hp)]

theorem Agrees.distinctLines {r s : RunSchedule d} (h : r.Agrees s) (hr : r.DistinctLines) :
    s.DistinctLines := by
  intro i hi j hj he hoff
  have hi' : i < r.count := h.count.symm ▸ hi
  have hj' : j < r.count := h.count.symm ▸ hj
  apply hr i hi' j hj'
  · rwa [h.port _ hi',h.port _ hj']
  · intro k hk
    rw [h.corner_eq hi'.le,h.corner_eq hj'.le]
    exact hoff k (by rwa [← h.port _ hi'])

end LorentzMirror.Escape.Coefficient.RunSchedule
