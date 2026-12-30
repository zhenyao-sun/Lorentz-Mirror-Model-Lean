import LorentzMirror.Escape.Coefficient.ScheduleStarts
import LorentzMirror.Escape.Coefficient.ScheduleAgreement
import LorentzMirror.Escape.Coefficient.RotateTrace

open Finset

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

theorem rooted_recovers_offset {i k : Fin d} (halt : r.RunsAlternate i k)
    {offset : ℕ} (hcnt : 0 < r.count) (hoff : offset < r.length 0) :
    offsetForStart r.period (rootRunStart (r.rooted offset) r.period) = offset := by
  classical
  have hl : offset < r.time (0+1) := by simpa [r.time_succ] using hoff
  have hp : offset < r.period := hl.trans_le (r.time_mono hcnt)
  have hN := Nat.zero_lt_of_lt hp
  have hx : offset = 0 → 0 ∈ runStarts (r.rooted offset) r.period := by
    rintro rfl
    exact (r.rooted_runStarts_iff halt).mpr ⟨hN,0,hcnt,by simp⟩
  by_cases ho : offset = 0
  · have h := hx ho
    have hn : (runStarts (r.rooted offset) r.period).Nonempty := ⟨0,h⟩
    rw [rootRunStart,dite_eq_left hn,ite_eq_left h,offsetForStart,ite_eq_left rfl]
    exact ho.symm
  · let t := r.period-offset
    have ht : t < r.period := by dsimp [t]; omega
    have htr : t ∈ runStarts (r.rooted offset) r.period := by
      refine (r.rooted_runStarts_iff halt).mpr ⟨ht,0,hcnt,?_⟩
      rw [show offset+t=r.period by dsimp [t]; omega,Nat.mod_self,r.time_zero]
    have hn : 0 ∉ runStarts (r.rooted offset) r.period := by
      intro hh
      obtain ⟨_,j,hj,h⟩ := (r.rooted_runStarts_iff halt).mp hh
      rw [add_zero,Nat.mod_eq_of_lt hp] at h
      by_cases hz : j = 0
      · rw [hz,r.time_zero] at h
        exact ho h
      · have hp' := r.time_mono (show 0+1 ≤ j by omega)
        omega
    have hmax (u : ℕ) (hu : u ∈ runStarts (r.rooted offset) r.period) : u ≤ t := by
      by_contra! h
      obtain ⟨hu',j,hj,hq⟩ := (r.rooted_runStarts_iff halt).mp hu
      have he : (offset+u)%r.period = offset+u-r.period := by
        rw [Nat.mod_eq_sub_mod (by dsimp [t] at h; omega),Nat.mod_eq_of_lt (by omega)]
      rw [he] at hq
      by_cases hz : j = 0
      · rw [hz,r.time_zero] at hq
        dsimp [t] at h
        omega
      · have hp' := r.time_mono (show 0+1 ≤ j by omega)
        omega
    have hne : (runStarts (r.rooted offset) r.period).Nonempty := ⟨t,htr⟩
    have hMt : (runStarts (r.rooted offset) r.period).max' hne = t :=
      le_antisymm (hmax _ (max'_mem _ _)) (le_max' _ _ htr)
    rw [rootRunStart,dite_eq_left hne,ite_eq_right hn,hMt,offsetForStart,
      ite_eq_right (show t ≠ 0 by dsimp [t]; omega)]
    dsimp [t]
    omega

private theorem time_inj : Set.InjOn r.time (range r.count : Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact ((r.time_lt h hj'.le).ne he).elim
  · exact h
  · exact ((r.time_lt h hi'.le).ne he.symm).elim

private theorem time_rank {j : ℕ} (hj : j < r.count) :
    (((range r.count).image r.time).filter (· < r.time j)).card = j := by
  classical
  have he : ((range r.count).image r.time).filter (· < r.time j) = (range j).image r.time := by
    ext u
    constructor
    · rintro hu
      obtain ⟨ha,hb⟩ := mem_filter.mp hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨k,mem_range.mpr ?_,rfl⟩
      by_contra! hh
      exact hb.not_ge (r.time_mono hh)
    · rintro hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      have hk' := mem_range.mp hk
      exact mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_range.mpr (hk'.trans hj),rfl⟩,r.time_lt hk' hj.le⟩
  rw [he,card_image_of_injOn,card_range]
  exact r.time_inj.mono fun _ hk => mem_range.mpr ((mem_range.mp hk).trans hj)

/-- A rooted itinerary determines its canonical offset and every entry in
its run list. Equality is required only within the physical period. -/
theorem rooted_schedule_injective {s : RunSchedule d} {i k₁ k₂ : Fin d}
    (hr : r.RunsAlternate i k₁) (hs : s.RunsAlternate i k₂)
    {o o' : ℕ} (hc : 0 < r.count) (hc' : 0 < s.count)
    (ho : o < r.length 0) (ho' : o' < s.length 0) (hp : r.period = s.period)
    (he : ∀ t < r.period, r.rooted o t = s.rooted o' t) :
    o = o' ∧ r.Agrees s := by
  classical
  have hrp : o < r.period :=
    (show o < r.time (0+1) by simpa [r.time_succ] using ho).trans_le (r.time_mono hc)
  have hsp : o' < s.period :=
    (show o' < s.time (0+1) by simpa [s.time_succ] using ho').trans_le (s.time_mono hc')
  have hstarts : runStarts (r.rooted o) r.period = runStarts (s.rooted o') s.period := by
    ext t
    rw [← hp]
    by_cases ht : t < r.period
    · have hprev : prevTime r.period t < r.period := by unfold prevTime; split <;> omega
      simp only [runStarts,mem_filter,mem_range,ht,he _ ht,he _ hprev]
    · simp [runStarts,ht]
  have heo : o = o' := by
    rw [← r.rooted_recovers_offset hr hc ho,← s.rooted_recovers_offset hs hc' ho']
    unfold rootRunStart
    rw [hstarts,hp]
  subst o'
  have hsets := r.rooted_runStarts_phase hr hrp
  rw [hstarts,hp,s.rooted_runStarts_phase hs hsp] at hsets
  have hcount : r.count = s.count := by
    have h := congrArg Finset.card hsets
    rw [card_image_of_injOn s.time_inj,card_image_of_injOn r.time_inj,card_range,card_range] at h
    exact h.symm
  have htime (j : ℕ) (hj : j ≤ r.count) : r.time j = s.time j := by
    rcases hj.lt_or_eq with hj | rfl
    · have hm : r.time j ∈ (range s.count).image s.time := by
        rw [hsets]
        exact mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
      obtain ⟨a,ha,he⟩ := mem_image.mp hm
      have hjk := r.time_rank hj
      have hak := s.time_rank (mem_range.mp ha)
      rw [he,hsets] at hak
      have haj := hak.symm.trans hjk
      exact haj ▸ he.symm
    · change r.period = s.time r.count
      rw [hcount]
      exact hp
  refine ⟨rfl,⟨hcount,?_,?_⟩⟩
  · intro j hj
    have h₁ := htime j hj.le
    have h₂ := htime (j+1) (Nat.succ_le_of_lt hj)
    rw [r.time_succ,s.time_succ,h₁] at h₂
    omega
  · intro j hj
    have ht : r.time j < r.period := r.time_lt hj le_rfl
    obtain ⟨t,ht',hph⟩ := r.phase_add_surjective hrp ht
    have hver := congrArg Prod.snd (he t ht')
    change r.velocity ((o+t)%r.period) = s.velocity ((o+t)%s.period) at hver
    rw [← hp,hph,r.velocity_on_run hj le_rfl (r.time_lt (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj)),
      htime j hj.le] at hver
    have hj' : j < s.count := hcount ▸ hj
    rwa [s.velocity_on_run hj' le_rfl (s.time_lt (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj'))] at hver

end LorentzMirror.Escape.Coefficient.RunSchedule
