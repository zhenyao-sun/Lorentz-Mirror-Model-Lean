import LorentzMirror.Escape.Coefficient.RotateTrace
import LorentzMirror.Escape.Coefficient.RegularCap

open Finset

namespace LorentzMirror.Escape.Coefficient

/-- Every actual planar regular return is recovered from its ordered turns,
starting at the beginning of the positive run containing the root bond. -/
theorem recover_regularSchedule {d n N : ℕ} {hd : 0 < d}
    (ω : Environment d) (hclose : stateAt ω (root hd) N = root hd) (hN : 0 < N)
    (hshape : RegularShape (stateAt ω (root hd)) N (Port.first hd).1 n) :
    ∃ (r : RunSchedule d) (offset : ℕ) (k : Fin d),
      k ≠ (Port.first hd).1 ∧ r.count = 2*(n+2) ∧ r.period = N ∧
      r.corner r.count = 0 ∧ r.DistinctLines ∧ r.RunsAlternate (Port.first hd).1 k ∧
      r.port 0 = Port.first hd ∧ offset < r.length 0 ∧
      ∀ t ≤ N, r.rooted offset t = stateAt ω (root hd) t := by
  classical
  let s := stateAt ω (root hd)
  have hc := regularShape_runStarts_card hshape
  change (runStarts s N).card = 2*(n+2) at hc
  have hne : (runStarts s N).Nonempty := card_pos.mp (by change 0 < (runStarts s N).card; omega)
  let j := rootRunStart s N
  let o := offsetForStart N j
  obtain ⟨hj,ho,hjo,hno⟩ := rootRunStart_offset s N hne
  change j < N at hj
  change o < N at ho
  change (j+o)%N = 0 at hjo
  change ∀ t, 0 < t → t ≤ o → t ∉ runStarts (rotateTrace s N j) N at hno
  let s' := rotateTrace s N j
  have h0 : 0 ∈ runStarts s' N := by
    apply (rotateTrace_runStarts_iff s hN).mpr
    rw [add_zero,Nat.mod_eq_of_lt hj]
    exact rootRunStart_mem s N hne
  have hshape' := rotateTrace_regularShape s hj hshape
  let r := RunSchedule.observed s' N
  have hcnt : r.count = 2*(n+2) := regularShape_runStarts_card hshape'
  have hper : r.period = N := RunSchedule.observed_period s' N h0
  have hsame (t : ℕ) (_ : t+1 < N) (h : (s' t).2.1 = (s' (t+1)).2.1) :
      (s' t).2 = (s' (t+1)).2 := rotateTrace_sameAxis ω (root hd) hN hclose h
  have hstep (t : ℕ) (_ : t < N) :
      (s' (t+1)).1 = (s' t).1 + (s' t).2.displacement := rotateTrace_step ω (root hd) hN hclose
  have hpoint (t : ℕ) (ht : t ≤ N) : r.point t = (s' t).1 - (s' 0).1 :=
    RunSchedule.observed_point s' N h0 hsame hstep ht
  have hvelocity (t : ℕ) (ht : t < N) : r.velocity t = (s' t).2 :=
    RunSchedule.observed_velocity s' N h0 hsame ht
  obtain ⟨k,hki,haxes,_,_,hline⟩ := hshape'
  have hdis := RunSchedule.observed_distinctLines s' N h0 hsame hstep hline
  have halt := RunSchedule.observed_alternates s' N h0 hsame haxes
  have hoff : o < r.length 0 := by
    by_contra! h
    have ht : r.time 1 ≤ o := by rwa [show (1:ℕ)=0+1 by rfl,r.time_succ,r.time_zero,zero_add]
    have ht₀ : 0 < r.time 1 := by
      simpa using r.time_lt (show (0:ℕ)<1 by omega) (show 1 ≤ r.count by omega)
    exact hno _ ht₀ ht (RunSchedule.observed_start_mem s' N h0 (show 1 < r.count by omega))
  have hrc : r.corner r.count = 0 := by
    rw [← r.point_period,hper,hpoint N le_rfl]
    simp [s',rotateTrace]
  have htrack (t : ℕ) (ht : t < N) : r.rooted o t = s t := by
    have ht' : (o+t)%N < N := Nat.mod_lt _ hN
    have he : (j + (o+t)%N)%N = t := by
      rw [Nat.add_mod_mod,← Nat.add_assoc,← Nat.mod_add_mod,hjo,zero_add,Nat.mod_eq_of_lt ht]
    have hpt := hpoint ((o+t)%N) ht'.le
    have hpo := hpoint o ho.le
    have hv := hvelocity ((o+t)%N) ht'
    change (r.point ((o+t)%r.period)-r.point o,r.velocity ((o+t)%r.period)) = s t
    rw [hper,hpt,hpo,hv]
    change ((s ((j+(o+t)%N)%N)).1-(s' 0).1-((s ((j+o)%N)).1-(s' 0).1),
      (s ((j+(o+t)%N)%N)).2) = s t
    rw [he,hjo]
    rw [show s 0 = root hd by exact stateAt_zero _ _]
    apply Prod.ext
    · simp [root]
    · rfl
  have hport : r.port 0 = Port.first hd := by
    have ht : o < r.time 1 := by simpa [r.time_succ] using hoff
    have hv := r.velocity_on_run (show 0 < r.count by omega) (show r.time 0 ≤ o by simp) ht
    have h := congrArg Prod.snd (htrack 0 hN)
    rw [r.rooted_zero (show o < r.period by rwa [hper]),hv] at h
    exact h
  refine ⟨r,o,k,hki,hcnt,hper,hrc,hdis,halt,hport,hoff,fun t ht => ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact htrack t ht
  · rw [← hper,r.rooted_period (show o < r.period by rwa [hper]),hper]
    rw [htrack 0 hN,hclose]
    exact stateAt_zero _ _

end LorentzMirror.Escape.Coefficient
