import LorentzMirror.Escape.Coefficient.ObservedSchedule
import LorentzMirror.Escape.Coefficient.ScheduleWeights
import LorentzMirror.Escape.Coefficient.PhysicalRuns

open Finset

namespace LorentzMirror.Escape.Coefficient

/-- Cyclic reindexing of a finite physical trace. Its original spatial
coordinates are kept until the run schedule is rooted. -/
def rotateTrace {d : ℕ} (s : ℕ → State d) (N start t : ℕ) : State d :=
  s ((start+t)%N)

private theorem rotate_prev {N start t : ℕ} (ht : t < N) :
    (start + prevTime N t) % N = prevTime N ((start+t)%N) := by
  let a := (start+prevTime N t)%N
  let b := (start+t)%N
  have hn : 0 < N := by omega
  have ha : a < N := Nat.mod_lt _ hn
  have hb : b < N := Nat.mod_lt _ hn
  have h₁ : (a+1)%N = b := by
    dsimp [a,b]
    rw [Nat.mod_add_mod,Nat.add_assoc]
    by_cases h : t = 0
    · subst t
      rw [prevTime,ite_eq_left rfl,show N-1+1=N by omega,Nat.add_mod_right,add_zero]
    · rw [prevTime,ite_eq_right h,show t-1+1=t by omega]
  have h₂ : (prevTime N b + 1) % N = b := by
    by_cases h : b = 0
    · rw [prevTime,ite_eq_left h,show N-1+1=N by omega,Nat.mod_self,h]
    · rw [prevTime,ite_eq_right h,show b-1+1=b by omega,Nat.mod_eq_of_lt hb]
  have h₃ : prevTime N b < N := by unfold prevTime; split <;> omega
  change a = prevTime N b
  rcases (Nat.succ_le_of_lt ha).lt_or_eq with hl | he <;>
    rcases (Nat.succ_le_of_lt h₃).lt_or_eq with hl' | he'
  · rw [Nat.mod_eq_of_lt hl] at h₁
    rw [Nat.mod_eq_of_lt hl'] at h₂
    omega
  · change prevTime N b + 1 = N at he'
    rw [he',Nat.mod_self] at h₂
    rw [Nat.mod_eq_of_lt hl] at h₁
    omega
  · change a + 1 = N at he
    rw [he,Nat.mod_self] at h₁
    rw [Nat.mod_eq_of_lt hl'] at h₂
    omega
  · omega

theorem rotateTrace_runStarts_iff {d : ℕ} (s : ℕ → State d) {N start t : ℕ} (ht : t < N) :
    t ∈ runStarts (rotateTrace s N start) N ↔ (start+t)%N ∈ runStarts s N := by
  constructor
  · intro h
    have ha := (mem_filter.mp h).2
    change (s ((start+prevTime N t)%N)).2.1 ≠ (s ((start+t)%N)).2.1 at ha
    rw [rotate_prev ht] at ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt ht)),ha⟩
  · intro h
    have ha := (mem_filter.mp h).2
    rw [← rotate_prev ht] at ha
    exact mem_filter.mpr ⟨mem_range.mpr ht,ha⟩

private theorem rotate_phase_step {N start t : ℕ} (hN : 0 < N) :
    (start+(t+1))%N = if (start+t)%N+1 = N then 0 else (start+t)%N+1 := by
  rw [← Nat.add_assoc,← Nat.mod_add_mod]
  have h := Nat.mod_lt (start+t) hN
  split
  · rename_i he
    rw [he,Nat.mod_self]
  · rename_i he
    rw [Nat.mod_eq_of_lt (by omega)]

theorem rotateTrace_step {d : ℕ} (ω : Environment d) (s : State d) {N start t : ℕ}
    (hN : 0 < N) (hclose : stateAt ω s N = s) :
    (rotateTrace (stateAt ω s) N start (t+1)).1 =
      (rotateTrace (stateAt ω s) N start t).1 +
        (rotateTrace (stateAt ω s) N start t).2.displacement := by
  let u := (start+t)%N
  change (stateAt ω s ((start+(t+1))%N)).1 = _
  have he : (stateAt ω s ((start+(t+1))%N)).1 = (stateAt ω s (u+1)).1 := by
    rw [rotate_phase_step hN]
    change (stateAt ω s (if u+1=N then 0 else u+1)).1 = _
    split
    · rename_i h
      rw [h,hclose,stateAt_zero]
    · rfl
  rw [he,stateAt_succ]
  rfl

theorem rotateTrace_sameAxis {d : ℕ} (ω : Environment d) (s : State d) {N start t : ℕ}
    (hN : 0 < N) (hclose : stateAt ω s N = s)
    (h : (rotateTrace (stateAt ω s) N start t).2.1 =
      (rotateTrace (stateAt ω s) N start (t+1)).2.1) :
    (rotateTrace (stateAt ω s) N start t).2 =
      (rotateTrace (stateAt ω s) N start (t+1)).2 := by
  let u := (start+t)%N
  have he : stateAt ω s ((start+(t+1))%N) = stateAt ω s (u+1) := by
    rw [rotate_phase_step hN]
    change stateAt ω s (if u+1=N then 0 else u+1) = _
    split
    · rename_i h
      rw [h,hclose,stateAt_zero]
    · rfl
  change (stateAt ω s u).2.1 = (stateAt ω s ((start+(t+1))%N)).2.1 at h
  rw [he] at h
  change (stateAt ω s u).2 = (stateAt ω s ((start+(t+1))%N)).2
  rw [he]
  exact (stateAt_direction_of_same_axis ω s u h).symm

/-- The start of the cyclic run containing the outgoing bond at time zero. -/
noncomputable def rootRunStart {d : ℕ} (s : ℕ → State d) (N : ℕ) : ℕ :=
  if h : (runStarts s N).Nonempty then
    if 0 ∈ runStarts s N then 0 else (runStarts s N).max' h
  else 0

def offsetForStart (N j : ℕ) : ℕ := if j = 0 then 0 else N-j

theorem rootRunStart_mem {d : ℕ} (s : ℕ → State d) (N : ℕ)
    (hne : (runStarts s N).Nonempty) : rootRunStart s N ∈ runStarts s N := by
  unfold rootRunStart
  rw [dite_eq_left hne]
  split
  · assumption
  · exact max'_mem _ _

theorem rootRunStart_offset {d : ℕ} (s : ℕ → State d) (N : ℕ)
    (hne : (runStarts s N).Nonempty) :
    let j := rootRunStart s N
    let o := offsetForStart N j
    j < N ∧ o < N ∧ (j+o)%N = 0 ∧
      ∀ t, 0 < t → t ≤ o → t ∉ runStarts (rotateTrace s N j) N := by
  classical
  have hj := rootRunStart_mem s N hne
  have hx := mem_range.mp (mem_filter.mp hj).1
  change rootRunStart s N < N ∧ _
  unfold offsetForStart
  by_cases hz : 0 ∈ runStarts s N
  · simp [rootRunStart,hne,hz] at hx ⊢
    exact ⟨hx,by omega⟩
  · let j := (runStarts s N).max' hne
    have hj0 : j ≠ 0 := fun h => hz (h ▸ max'_mem _ hne)
    have he : rootRunStart s N = j := by simp [rootRunStart,hne,hz,j]
    rw [he,ite_eq_right hj0]
    refine ⟨by rwa [he] at hx,by omega,?_,?_⟩
    · rw [show j+(N-j)=N by omega,Nat.mod_self]
    · intro t ht hto hturn
      have hm := (rotateTrace_runStarts_iff s (start := j) (show t < N by omega)).mp hturn
      by_cases hl : j+t < N
      · rw [Nat.mod_eq_of_lt hl] at hm
        have hmax := le_max' _ _ hm
        change j+t ≤ j at hmax
        omega
      · rw [show j+t=N by omega,Nat.mod_self] at hm
        exact hz hm


private theorem rotateTrace_axisCount {d : ℕ} (s : ℕ → State d) {N start : ℕ}
    (hs : start < N) (i : Fin d) :
    ((runStarts (rotateTrace s N start) N).filter (fun t => (rotateTrace s N start t).2.1 = i)).card =
      ((runStarts s N).filter (fun t => (s t).2.1 = i)).card := by
  classical
  let r : RunSchedule d := ⟨1,fun _ => N,fun _ => (s 0).2,fun _ _ => by omega⟩
  have hp : r.period = N := by simp [RunSchedule.period,RunSchedule.time,r]
  have hinj : Set.InjOn (fun t => (start+t)%N)
      (↑((runStarts (rotateTrace s N start) N).filter
        (fun t => (rotateTrace s N start t).2.1 = i)) : Set ℕ) := by
    intro t ht u hu he
    have ht' := mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
    have hu' := mem_range.mp (mem_filter.mp (mem_filter.mp hu).1).1
    exact r.phase_add_injective (hp ▸ hs) (hp ▸ ht') (hp ▸ hu') (hp ▸ he)
  rw [← card_image_of_injOn hinj]
  congr 1
  ext t
  constructor
  · rintro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hu',haxis⟩ := mem_filter.mp hu
    have hu'' := mem_range.mp (mem_filter.mp hu').1
    exact mem_filter.mpr ⟨(rotateTrace_runStarts_iff s hu'').mp hu',haxis⟩
  · rintro ht
    obtain ⟨ht',haxis⟩ := mem_filter.mp ht
    have ht'' := mem_range.mp (mem_filter.mp ht').1
    obtain ⟨u,hu,he⟩ := r.phase_add_surjective (hp ▸ hs) (hp ▸ ht'')
    rw [hp] at hu he
    exact mem_image.mpr ⟨u,mem_filter.mpr
      ⟨(rotateTrace_runStarts_iff s hu).mpr (he.symm ▸ ht'), by simpa [rotateTrace,he] using haxis⟩,he⟩

theorem rotateTrace_regularShape {d : ℕ} (s : ℕ → State d) {N start n : ℕ}
    (hs : start < N) {i : Fin d} (h : RegularShape s N i n) :
    RegularShape (rotateTrace s N start) N i n := by
  obtain ⟨k,hki,haxes,hi,hk,hline⟩ := h
  refine ⟨k,hki,fun _ _ => haxes _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hs)),
    (rotateTrace_axisCount s hs i).trans hi,(rotateTrace_axisCount s hs k).trans hk,?_⟩
  intro t ht u hu hl
  have ht' := mem_range.mp (mem_filter.mp ht).1
  have hu' := mem_range.mp (mem_filter.mp hu).1
  have he := hline _ ((rotateTrace_runStarts_iff s ht').mp ht)
    _ ((rotateTrace_runStarts_iff s hu').mp hu) hl
  let r : RunSchedule d := ⟨1,fun _ => N,fun _ => (s 0).2,fun _ _ => by omega⟩
  have hp : r.period = N := by simp [RunSchedule.period,RunSchedule.time,r]
  exact r.phase_add_injective (hp ▸ hs) (hp ▸ ht') (hp ▸ hu') (hp ▸ he)

end LorentzMirror.Escape.Coefficient
