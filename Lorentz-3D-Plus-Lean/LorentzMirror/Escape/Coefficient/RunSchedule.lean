import LorentzMirror.Escape.Coefficient.RegularCircuit

open Finset

namespace LorentzMirror.Escape.Coefficient

/-- A list of directed straight runs described by its positive lengths and
ports. Indices outside the finite list are unused. -/
structure RunSchedule (d : ℕ) where
  count : ℕ
  length : ℕ → ℕ
  port : ℕ → Port d
  length_pos : ∀ j < count, 0 < length j

namespace RunSchedule

variable {d : ℕ} (r : RunSchedule d)

def time (j : ℕ) : ℕ := ∑ i ∈ range j, r.length i

def corner (j : ℕ) : Site d := ∑ i ∈ range j, r.length i • (r.port i).displacement

def period : ℕ := r.time r.count

@[simp] theorem time_zero : r.time 0 = 0 := by simp [time]

@[simp] theorem corner_zero : r.corner 0 = 0 := by simp [corner]

theorem time_succ (j : ℕ) : r.time (j+1) = r.time j + r.length j := sum_range_succ _ _

theorem corner_succ (j : ℕ) :
    r.corner (j+1) = r.corner j + r.length j • (r.port j).displacement := sum_range_succ _ _

theorem time_mono : Monotone r.time := by
  apply monotone_nat_of_le_succ
  intro j
  rw [r.time_succ]
  omega

theorem time_lt {i j : ℕ} (hij : i < j) (hj : j ≤ r.count) : r.time i < r.time j := by
  have hp := r.length_pos i (hij.trans_le hj)
  rw [← Nat.add_one_le_iff] at hij
  exact (show r.time i < r.time (i+1) by rw [r.time_succ]; omega).trans_le (r.time_mono hij)

/-- Every half-open time before the period belongs to a unique run. -/
theorem exists_run {t : ℕ} (ht : t < r.period) :
    ∃ j, j < r.count ∧ r.time j ≤ t ∧ t < r.time (j+1) := by
  classical
  have h : ∃ j, j ≤ r.count ∧ t < r.time j := ⟨r.count,le_rfl,ht⟩
  obtain ⟨hj,htj⟩ := Nat.find_spec h
  have hz : 0 < Nat.find h := by
    by_contra! hh
    rw [show Nat.find h = 0 by omega,r.time_zero] at htj
    omega
  refine ⟨Nat.find h-1,by omega,le_of_not_gt fun hlt => ?_,?_⟩
  · exact Nat.find_min h (by omega) ⟨by omega,hlt⟩
  · rwa [show Nat.find h-1+1=Nat.find h by omega]

theorem run_unique {t i j : ℕ}
    (hi : r.time i ≤ t) (hi' : t < r.time (i+1))
    (hj : r.time j ≤ t) (hj' : t < r.time (j+1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi'.not_ge ((r.time_mono (Nat.succ_le_of_lt h)).trans hj))
  · exact h
  · exact False.elim (hj'.not_ge ((r.time_mono (Nat.succ_le_of_lt h)).trans hi))

noncomputable def runAt (t : ℕ) : ℕ :=
  if ht : t < r.period then Classical.choose (r.exists_run ht) else 0

theorem runAt_spec {t : ℕ} (ht : t < r.period) :
    r.runAt t < r.count ∧ r.time (r.runAt t) ≤ t ∧ t < r.time (r.runAt t+1) := by
  rw [runAt,dite_eq_left ht]
  exact Classical.choose_spec (r.exists_run ht)

theorem runAt_eq {t j : ℕ} (hj : j < r.count)
    (hlo : r.time j ≤ t) (hhi : t < r.time (j+1)) : r.runAt t = j := by
  have h := r.runAt_spec (hhi.trans_le (r.time_mono (Nat.succ_le_of_lt hj)))
  exact r.run_unique h.2.1 h.2.2 hlo hhi

/-- Position on the linear itinerary, with a separate endpoint value. -/
noncomputable def point (t : ℕ) : Site d :=
  if t < r.period then
    r.corner (r.runAt t) + (t-r.time (r.runAt t)) • (r.port (r.runAt t)).displacement
  else r.corner r.count

noncomputable def velocity (t : ℕ) : Port d := r.port (r.runAt t)

theorem point_on_run {t j : ℕ} (hj : j < r.count)
    (hlo : r.time j ≤ t) (hhi : t < r.time (j+1)) :
    r.point t = r.corner j + (t-r.time j) • (r.port j).displacement := by
  rw [point,if_pos (show t < r.period from hhi.trans_le (r.time_mono (Nat.succ_le_of_lt hj))),r.runAt_eq hj hlo hhi]

theorem velocity_on_run {t j : ℕ} (hj : j < r.count)
    (hlo : r.time j ≤ t) (hhi : t < r.time (j+1)) :
    r.velocity t = r.port j := by
  unfold velocity
  rw [r.runAt_eq hj hlo hhi]

theorem point_time {j : ℕ} (hj : j ≤ r.count) : r.point (r.time j) = r.corner j := by
  rcases hj.lt_or_eq with h | rfl
  · rw [r.point_on_run h le_rfl (r.time_lt (Nat.lt_succ_self j) (Nat.succ_le_of_lt h))]
    simp
  · simp [point,period]

theorem point_period : r.point r.period = r.corner r.count := r.point_time le_rfl

theorem point_step {t : ℕ} (ht : t < r.period) :
    r.point (t+1) = r.point t + (r.velocity t).displacement := by
  obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run ht
  rw [r.point_on_run hj hlo hhi,r.velocity_on_run hj hlo hhi]
  rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
  · rw [r.point_on_run hj (by omega) h,show t+1-r.time j = (t-r.time j)+1 by omega,add_nsmul,
      one_nsmul,add_assoc]
  · change t + 1 = r.time (j+1) at h
    rw [h,r.point_time (Nat.succ_le_of_lt hj),r.corner_succ]
    have ht' := h
    rw [r.time_succ] at ht'
    rw [show r.length j = (t-r.time j)+1 by omega,add_nsmul,one_nsmul,add_assoc]

/-- The geometric separation condition on parallel runs. -/
def DistinctLines : Prop :=
  ∀ i < r.count, ∀ j < r.count, (r.port i).1 = (r.port j).1 →
    (∀ k ≠ (r.port i).1, r.corner i k = r.corner j k) → i = j

theorem point_off {j t : ℕ} (hj : j < r.count)
    (hlo : r.time j ≤ t) (hhi : t < r.time (j+1)) {k : Fin d} (hk : k ≠ (r.port j).1) :
    r.point t k = r.corner j k := by
  rw [r.point_on_run hj hlo hhi,Pi.add_apply,Pi.smul_apply]
  simp [Port.displacement,hk]

theorem point_inj_within_run {j t u : ℕ} (hj : j < r.count)
    (ht : r.time j ≤ t) (ht' : t < r.time (j+1))
    (hu : r.time j ≤ u) (hu' : u < r.time (j+1)) :
    r.point t = r.point u → t = u := by
  intro hh
  have he := congrFun hh (r.port j).1
  rw [r.point_on_run hj ht ht',r.point_on_run hj hu hu',Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply] at he
  simp only [Port.displacement,ite_eq_left rfl] at he
  cases hv : (r.port j).2 <;> simp [hv] at he <;> omega

theorem directed_line_inj (h : r.DistinctLines) {t u : ℕ} (ht : t < r.period) (hu : u < r.period)
    (ha : (r.velocity t).1 = (r.velocity u).1) (hx : r.point t = r.point u) : t = u := by
  obtain ⟨i,hi,hit,hit'⟩ := r.exists_run ht
  obtain ⟨j,hj,hju,hju'⟩ := r.exists_run hu
  rw [r.velocity_on_run hi hit hit',r.velocity_on_run hj hju hju'] at ha
  have hij := h i hi j hj ha (fun k hk => by
    rw [← r.point_off hi hit hit' hk, hx, r.point_off hj hju hju' (by rwa [← ha])])
  subst j
  exact r.point_inj_within_run hi hit hit' hju hju' hx

/-- Rooting at an offset translates the itinerary to put its position at zero
and reads its run schedule cyclically from that offset. -/
noncomputable def rooted (offset t : ℕ) : State d :=
  (r.point ((offset+t) % r.period) - r.point offset, r.velocity ((offset+t) % r.period))

theorem rooted_zero {offset : ℕ} (h : offset < r.period) :
    r.rooted offset 0 = (0,r.velocity offset) := by simp [rooted,Nat.mod_eq_of_lt h]

theorem rooted_period {offset : ℕ} (h : offset < r.period) :
    r.rooted offset r.period = r.rooted offset 0 := by simp [rooted,Nat.mod_eq_of_lt h]

theorem rooted_step {offset t : ℕ} (hpos : 0 < r.period) (hclose : r.corner r.count = 0) :
    (r.rooted offset (t+1)).1 = (r.rooted offset t).1 + (r.rooted offset t).2.displacement := by
  let u := (offset+t) % r.period
  have hu : u < r.period := Nat.mod_lt _ hpos
  have hu' : (offset+(t+1)) % r.period = (u+1) % r.period := by
    rw [← Nat.add_assoc,show u = (offset+t) % r.period from rfl,Nat.mod_add_mod]
  change r.point ((offset+(t+1)) % r.period) - r.point offset =
    r.point u - r.point offset + (r.velocity u).displacement
  rw [hu']
  have hstep := r.point_step hu
  rcases (Nat.succ_le_of_lt hu).lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h,hstep]
    abel
  · change u + 1 = r.period at h
    rw [h,Nat.mod_self]
    have hzero : r.point 0 = 0 := by simpa using r.point_time (Nat.zero_le r.count)
    rw [h,r.point_period,hclose] at hstep
    rw [hzero,hstep]
    abel

theorem rooted_first_period (hlines : r.DistinctLines) {offset t : ℕ} (hoff : offset < r.period)
    (ht : 0 < t) (ht' : t < r.period) : r.rooted offset t ≠ r.rooted offset 0 := by
  intro h
  rw [r.rooted_zero hoff] at h
  have hx := congrArg Prod.fst h
  have ha := congrArg (fun st : State d => st.2.1) h
  have hm : (offset+t) % r.period < r.period := Nat.mod_lt _ (Nat.zero_lt_of_lt hoff)
  have he := r.directed_line_inj hlines hm hoff ha (sub_eq_zero.mp hx)
  by_cases hb : offset+t < r.period
  · rw [Nat.mod_eq_of_lt hb] at he
    omega
  · have hh : (offset+t) % r.period = offset+t-r.period := by
      rw [Nat.mod_eq_sub_mod (by omega : r.period ≤ offset+t), Nat.mod_eq_of_lt (by omega)]
    omega

end RunSchedule

end LorentzMirror.Escape.Coefficient
