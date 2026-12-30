import LorentzMirror.Escape.Coefficient.ExactScheduleWeight
import LorentzMirror.Escape.Coefficient.ScheduleStarts

open Finset

namespace LorentzMirror.Escape.Coefficient

theorem alternatingSchedule_alternates {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hik : i ≠ k) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (alternatingSchedule u v i k hu hv).RunsAlternate i k := by
  let r := alternatingSchedule u v i k hu hv
  have ha (j : ℕ) : (r.port j).1 = if j % 2 = 0 then i else k := rfl
  constructor
  · intro j _
    change (r.port j).1 = i ∨ (r.port j).1 = k
    rw [ha]
    split <;> simp
  · intro j hj
    change j < 2*l at hj
    change (r.port j).1 ≠ (r.port (r.nextRun j)).1
    rw [ha,ha,RunSchedule.nextRun]
    change (if j % 2 = 0 then i else k) ≠
      (if (if j+1 < 2*l then j+1 else 0) % 2 = 0 then i else k)
    by_cases h : j+1 < 2*l
    · rw [ite_eq_left h]
      by_cases he : j % 2 = 0
      · simp [he,show (j+1)%2 ≠ 0 by omega,hik]
      · simp [he,show (j+1)%2 = 0 by omega,hik.symm]
    · simp [h,show j % 2 ≠ 0 by omega,hik.symm]

theorem alternatingSchedule_axisRuns_card {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hik : i ≠ k) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) :
    ((alternatingSchedule u v i k hu hv).axisRuns i).card = l ∧
      ((alternatingSchedule u v i k hu hv).axisRuns k).card = l := by
  classical
  let r := alternatingSchedule u v i k hu hv
  have ha (j : ℕ) : (r.port j).1 = if j % 2 = 0 then i else k := rfl
  have hi : r.axisRuns i = (range l).image (fun j => 2*j) := by
    ext a
    simp only [RunSchedule.axisRuns,mem_filter,mem_range,mem_image,ha]
    change (a < 2*l ∧ (if a%2=0 then i else k) = i) ↔ ∃ j < l, 2*j = a
    constructor
    · rintro ⟨ha,he⟩
      have h : a%2=0 := by by_contra h; simp [h,hik.symm] at he
      exact ⟨a/2,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by omega,by simp [show (2*j)%2=0 by omega]⟩
  have hk : r.axisRuns k = (range l).image (fun j => 2*j+1) := by
    ext a
    simp only [RunSchedule.axisRuns,mem_filter,mem_range,mem_image,ha]
    change (a < 2*l ∧ (if a%2=0 then i else k) = k) ↔ ∃ j < l, 2*j+1 = a
    constructor
    · rintro ⟨ha,he⟩
      have h : a%2≠0 := by intro h; simp [h,hik] at he
      exact ⟨a/2,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by omega,by simp [show (2*j+1)%2≠0 by omega]⟩
  change (r.axisRuns i).card = l ∧ (r.axisRuns k).card = l
  rw [hi,hk,card_image_of_injective _ (fun _ _ h => by omega),
    card_image_of_injective _ (fun _ _ h => by omega),card_range]
  exact ⟨rfl,rfl⟩

/-- The actual data counted by a regular rooted bridge word. The two ordered
signed words are indexed from the root's horizontal run, and the offset
is half-open in that run. -/
structure PhysicalWord (hd : 0 < d) (n : ℕ) where
  transverse : Fin d
  transverse_ne : transverse ≠ (Port.first hd).1
  first : Fin (n+2) → ℤ
  second : Fin (n+2) → ℤ
  first_nonzero : ∀ j, first j ≠ 0
  second_nonzero : ∀ j, second j ≠ 0
  first_closed : wordTotal first = 0
  second_closed : wordTotal second = 0
  positive_first : 0 < first 0
  first_distinct : Set.InjOn (runCoordinate first) (Set.Iio (n+2))
  second_distinct : Set.InjOn (runCoordinate second) (Set.Iio (n+2))
  offset : ℕ
  offset_lt : offset < (first 0).natAbs

namespace PhysicalWord

variable {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n)

def schedule : RunSchedule d := alternatingSchedule b.first b.second
  (Port.first hd).1 b.transverse b.first_nonzero b.second_nonzero

noncomputable def ports : Fin (b.schedule.period+1) → Port d :=
  fun t => (b.schedule.rooted b.offset t.val).2

theorem closes : b.schedule.corner b.schedule.count = 0 :=
  alternating_corner_closes _ _ _ _ _ _ b.first_closed b.second_closed

theorem distinct : b.schedule.DistinctLines :=
  alternatingSchedule_distinctLines _ _ _ _ b.transverse_ne.symm _ _
    b.first_closed b.first_distinct b.second_distinct

theorem alternates : b.schedule.RunsAlternate (Port.first hd).1 b.transverse :=
  alternatingSchedule_alternates _ _ _ _ b.transverse_ne.symm _ _

theorem offset_lt_period : b.offset < b.schedule.period := by
  have he : b.schedule.time 1 = (b.first 0).natAbs := by
    change b.schedule.time (0+1) = _
    rw [b.schedule.time_succ,b.schedule.time_zero,zero_add]
    simp [schedule,alternatingSchedule,signedEntry]
  exact (he ▸ b.offset_lt).trans_le
    (b.schedule.time_mono (show 1 ≤ b.schedule.count by change 1 ≤ 2*(n+2); omega))

theorem firstReturnWord : FirstReturnWord hd b.ports :=
  alternating_rooted_firstReturn (show 0 < n+2 by omega) hd _ _ _ b.transverse_ne
    _ _ b.positive_first b.first_closed b.second_closed b.first_distinct b.second_distinct
    b.offset b.offset_lt

theorem rooted_regular : RegularShape (b.schedule.rooted b.offset)
    b.schedule.period (Port.first hd).1 n := by
  obtain ⟨hi,hk⟩ := alternatingSchedule_axisRuns_card b.first b.second _ _ b.transverse_ne.symm
    b.first_nonzero b.second_nonzero
  exact b.schedule.rooted_regularShape b.transverse_ne b.alternates b.distinct b.offset_lt_period hi hk

theorem crossingCount_le : b.schedule.crossingSites.card ≤ (n+2)^2 := by
  obtain ⟨hi,hk⟩ := alternatingSchedule_axisRuns_card b.first b.second _ _ b.transverse_ne.symm
    b.first_nonzero b.second_nonzero
  have he := b.schedule.crossingSites_card_le b.transverse_ne.symm b.distinct b.alternates
  change (b.schedule.axisRuns (Port.first hd).1).card = n+2 at hi
  change (b.schedule.axisRuns b.transverse).card = n+2 at hk
  rw [hi,hk,← sq] at he
  exact he

end PhysicalWord

end LorentzMirror.Escape.Coefficient
