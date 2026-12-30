import LorentzMirror.Escape.Coefficient.RunCrossings
import Mathlib.Data.Finset.Sort

open Finset

namespace LorentzMirror.Escape.Coefficient.RunSchedule

/-- Recover a run schedule from an increasing list of boundary times. -/
def ofClock {d : ℕ} (count : ℕ) (clock : ℕ → ℕ) (v : ℕ → Port d)
    (hclock : ∀ j < count, clock j < clock (j+1)) : RunSchedule d where
  count := count
  length j := clock (j+1)-clock j
  port j := v (clock j)
  length_pos j hj := Nat.sub_pos_of_lt (hclock j hj)

theorem ofClock_time {d : ℕ} (count : ℕ) (clock : ℕ → ℕ) (v : ℕ → Port d)
    (hclock : ∀ j < count, clock j < clock (j+1)) (hzero : clock 0 = 0)
    {j : ℕ} (hj : j ≤ count) : (ofClock count clock v hclock).time j = clock j := by
  induction j with
  | zero => simpa using hzero.symm
  | succ j ih =>
    rw [time_succ,ih (by omega)]
    change clock j + (clock (j+1)-clock j) = clock (j+1)
    have h := hclock j (by omega)
    omega

/-- The observed turns, enumerated in order, with the closing time appended. -/
noncomputable def observedClock {d : ℕ} (s : ℕ → State d) (N j : ℕ) : ℕ :=
  if h : j < (runStarts s N).card then (runStarts s N).orderEmbOfFin rfl ⟨j,h⟩ else N

theorem observedClock_lt {d : ℕ} (s : ℕ → State d) (N : ℕ)
    {j : ℕ} (hj : j < (runStarts s N).card) : observedClock s N j < N := by
  rw [observedClock,dite_eq_left hj]
  exact mem_range.mp (mem_filter.mp (orderEmbOfFin_mem _ _ _)).1

theorem observedClock_mem {d : ℕ} (s : ℕ → State d) (N : ℕ)
    {j : ℕ} (hj : j < (runStarts s N).card) : observedClock s N j ∈ runStarts s N := by
  rw [observedClock,dite_eq_left hj]
  exact orderEmbOfFin_mem _ _ _

theorem observedClock_step {d : ℕ} (s : ℕ → State d) (N : ℕ)
    (j : ℕ) (hj : j < (runStarts s N).card) : observedClock s N j < observedClock s N (j+1) := by
  by_cases hk : j+1 < (runStarts s N).card
  · rw [observedClock,dite_eq_left hj,observedClock,dite_eq_left hk]
    exact (orderEmbOfFin _ _).strictMono (show (⟨j,hj⟩ : Fin (runStarts s N).card) < ⟨j+1,hk⟩ by
      exact Nat.lt_succ_self j)
  · have he : observedClock s N (j+1) = N := by simp [observedClock,hk]
    rw [he]
    exact observedClock_lt s N hj

theorem observedClock_gap {d : ℕ} (s : ℕ → State d) (N : ℕ)
    {j t : ℕ} (hj : j < (runStarts s N).card)
    (hlo : observedClock s N j < t) (hhi : t < observedClock s N (j+1)) :
    t ∉ runStarts s N := by
  intro ht
  obtain ⟨a,he⟩ := Set.mem_range.mp (show t ∈ Set.range ((runStarts s N).orderEmbOfFin rfl) by
    rwa [range_orderEmbOfFin])
  rw [observedClock,dite_eq_left hj,← he,(orderEmbOfFin _ _).lt_iff_lt] at hlo
  change j < a.val at hlo
  have hk : j+1 < (runStarts s N).card := by have := a.isLt; omega
  rw [observedClock,dite_eq_left hk,← he,(orderEmbOfFin _ _).lt_iff_lt] at hhi
  change a.val < j+1 at hhi
  omega

theorem observedClock_zero {d : ℕ} (s : ℕ → State d) (N : ℕ)
    (h0 : 0 ∈ runStarts s N) : observedClock s N 0 = 0 := by
  have hpos : 0 < (runStarts s N).card := card_pos.mpr ⟨0,h0⟩
  rw [observedClock,dite_eq_left hpos,orderEmbOfFin_zero]
  exact le_antisymm (min'_le _ _ h0) (Nat.zero_le _)

noncomputable def observed {d : ℕ} (s : ℕ → State d) (N : ℕ) : RunSchedule d :=
  ofClock (runStarts s N).card (observedClock s N) (fun t => (s t).2) (observedClock_step s N)

theorem observed_period {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N) :
    (observed s N).period = N := by
  unfold period observed
  change (ofClock _ _ _ _).time (runStarts s N).card = N
  rw [ofClock_time _ _ _ _ (observedClock_zero s N h0) le_rfl]
  simp [observedClock]

/-- Between successive observed turns the velocity is constant if an
observed same-axis step preserves its port. -/
theorem observed_velocity {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    (hs : ∀ t, t+1 < N → (s t).2.1 = (s (t+1)).2.1 → (s t).2 = (s (t+1)).2)
    {t : ℕ} (ht : t < N) : (observed s N).velocity t = (s t).2 := by
  let r := observed s N
  have hper : r.period = N := observed_period s N h0
  obtain ⟨j,hj,hlo,hhi⟩ := r.exists_run (show t < r.period by rwa [hper])
  rw [r.velocity_on_run hj hlo hhi]
  have htime (a : ℕ) (ha : a ≤ r.count) : r.time a = observedClock s N a :=
    ofClock_time _ _ _ _ (observedClock_zero s N h0) ha
  rw [htime _ hj.le] at hlo
  rw [htime _ (Nat.succ_le_of_lt hj)] at hhi
  change (s (observedClock s N j)).2 = (s t).2
  induction t, hlo using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    have h₁ : a+1 ∉ runStarts s N := observedClock_gap s N hj (by omega) hhi
    have h₂ : (s a).2.1 = (s (a+1)).2.1 := by
      by_contra h
      exact h₁ (mem_filter.mpr ⟨mem_range.mpr ht,by simpa [prevTime] using h⟩)
    exact (ih (by omega) (by omega)).trans (hs a ht h₂)

/-- The reconstructed itinerary tracks the observed positions after
translation to the first observed corner. -/
theorem observed_point {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    (hs : ∀ t, t+1 < N → (s t).2.1 = (s (t+1)).2.1 → (s t).2 = (s (t+1)).2)
    (hstep : ∀ t < N, (s (t+1)).1 = (s t).1 + (s t).2.displacement)
    {t : ℕ} (ht : t ≤ N) : (observed s N).point t = (s t).1 - (s 0).1 := by
  let r := observed s N
  have hper : r.period = N := observed_period s N h0
  induction t with
  | zero => simpa using r.point_time (Nat.zero_le _)
  | succ t ih =>
    rw [r.point_step (show t < r.period by rw [hper]; omega),ih (by omega),
      observed_velocity s N h0 hs (by omega),hstep t (by omega)]
    abel


theorem observed_time {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    {j : ℕ} (hj : j ≤ (observed s N).count) :
    (observed s N).time j = observedClock s N j :=
  ofClock_time _ _ _ _ (observedClock_zero s N h0) hj

theorem observed_start_mem {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    {j : ℕ} (hj : j < (observed s N).count) : (observed s N).time j ∈ runStarts s N := by
  rw [observed_time s N h0 hj.le]
  exact observedClock_mem s N hj

theorem observed_port_eq {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    {j : ℕ} (hj : j < (observed s N).count) : (observed s N).port j = (s ((observed s N).time j)).2 := by
  rw [observed_time s N h0 hj.le]
  rfl

theorem observed_alternates {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    (hs : ∀ t, t+1 < N → (s t).2.1 = (s (t+1)).2.1 → (s t).2 = (s (t+1)).2)
    {i k : Fin d} (haxes : ∀ t < N, (s t).2.1 = i ∨ (s t).2.1 = k) :
    (observed s N).RunsAlternate i k := by
  let r := observed s N
  have hr : r.period = N := observed_period s N h0
  constructor
  · intro j hj
    change j < r.count at hj
    change (r.port j).1 = i ∨ (r.port j).1 = k
    rw [observed_port_eq s N h0 hj]
    exact haxes _ ((r.time_lt hj le_rfl).trans_le hr.le)
  · intro j hj
    change j < r.count at hj
    change (r.port j).1 ≠ (r.port (r.nextRun j)).1
    have hk := r.nextRun_lt hj
    have hturn := mem_filter.mp (observed_start_mem s N h0 hk)
    have hz : r.time j < r.time (j+1) := r.time_lt (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj)
    let t := r.time (j+1)-1
    have ht : t < N := by
      have h := (r.time_mono (Nat.succ_le_of_lt hj)).trans hr.le
      change r.time (j+1) ≤ N at h
      dsimp [t]
      omega
    have ht' : t = prevTime N (r.time (r.nextRun j)) := by
      unfold nextRun
      split
      · rename_i h
        have hne : r.time (j+1) ≠ 0 := by omega
        simp [prevTime,hne,t]
      · rename_i h
        rw [r.time_zero,prevTime,ite_eq_left rfl]
        change ¬ j+1 < r.count at h
        change r.time (j+1)-1 = N-1
        rw [show j+1 = r.count by omega]
        change r.period-1 = N-1
        rw [hr]
    rw [← r.velocity_on_run hj (show r.time j ≤ t by dsimp [t]; omega)
         (show t < r.time (j+1) by dsimp [t]; omega),observed_velocity s N h0 hs ht,
      ht',observed_port_eq s N h0 hk]
    exact hturn.2

theorem observed_distinctLines {d : ℕ} (s : ℕ → State d) (N : ℕ) (h0 : 0 ∈ runStarts s N)
    (hs : ∀ t, t+1 < N → (s t).2.1 = (s (t+1)).2.1 → (s t).2 = (s (t+1)).2)
    (hstep : ∀ t < N, (s (t+1)).1 = (s t).1 + (s t).2.displacement)
    (hline : ∀ t ∈ runStarts s N, ∀ u ∈ runStarts s N, sameLine s t u → t = u) :
    (observed s N).DistinctLines := by
  let r := observed s N
  have hr : r.period = N := observed_period s N h0
  intro a ha b hb he h
  change (r.port a).1 = (r.port b).1 at he
  rw [observed_port_eq s N h0 ha,observed_port_eq s N h0 hb] at he
  have hp (j : ℕ) (hj : j < r.count) : r.corner j = (s (r.time j)).1 - (s 0).1 := by
    rw [← r.point_time hj.le]
    exact observed_point s N h0 hs hstep ((r.time_lt hj le_rfl).le.trans hr.le)
  have hh := hline _ (observed_start_mem s N h0 ha) _ (observed_start_mem s N h0 hb) ⟨he,?_⟩
  · rcases lt_trichotomy a b with hab | hab | hab
    · exact ((r.time_lt hab hb.le).ne hh).elim
    · exact hab
    · exact ((r.time_lt hab ha.le).ne hh.symm).elim
  · intro k hk
    have h' := h k (by rwa [observed_port_eq s N h0 ha])
    change r.corner a k = r.corner b k at h'
    rw [hp a ha,hp b hb,Pi.sub_apply,Pi.sub_apply] at h'
    exact sub_left_inj.mp h'

end LorentzMirror.Escape.Coefficient.RunSchedule
