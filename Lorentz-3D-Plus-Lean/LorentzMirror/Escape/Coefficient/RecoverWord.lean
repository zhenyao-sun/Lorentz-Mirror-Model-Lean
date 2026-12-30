import LorentzMirror.Escape.Coefficient.PhysicalWord
import LorentzMirror.Escape.Coefficient.RecoverSchedule
import LorentzMirror.Escape.Coefficient.ScheduleAgreement

namespace LorentzMirror.Escape.Coefficient

open RunSchedule

def signedLength {d : ℕ} (r : RunSchedule d) (j : ℕ) : ℤ :=
  if (r.port j).2 then r.length j else -(r.length j : ℤ)

@[simp] private theorem signedLength_natAbs {d : ℕ} (r : RunSchedule d) (j : ℕ) :
    (signedLength r j).natAbs = r.length j := by simp [signedLength]; split <;> simp

private theorem signedLength_ne {d : ℕ} (r : RunSchedule d) {j : ℕ} (hj : j < r.count) :
    signedLength r j ≠ 0 := by
  have h := r.length_pos j hj
  intro he
  have : (signedLength r j).natAbs = 0 := by simp [he]
  rw [signedLength_natAbs] at this
  exact h.ne' this

private theorem signedLength_sign {d : ℕ} (r : RunSchedule d) {j : ℕ} (hj : j < r.count) :
    decide (0 < signedLength r j) = (r.port j).2 := by
  have h := r.length_pos j hj
  cases hs : (r.port j).2 <;> simp [signedLength,hs,h]

private theorem schedule_axis_parity {d : ℕ} (r : RunSchedule d) {i k : Fin d}
    (hik : i ≠ k) (h : r.RunsAlternate i k) (h0 : (r.port 0).1 = i) :
    ∀ j < r.count, (r.port j).1 = if j%2=0 then i else k := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa using h0
  | succ j ih =>
    intro hj
    have hh : j < r.count := by omega
    have hpre := ih hh
    have hturn := h.2 j hh
    have hnext : r.nextRun j = j+1 := by simp [nextRun,hj]
    rw [hnext,hpre] at hturn
    rcases h.1 (j+1) hj with he | he
    · by_cases hp : j%2=0
      · exact (hturn (by simpa [hp] using he.symm)).elim
      · simpa [show (j+1)%2=0 by omega] using he
    · by_cases hp : j%2=0
      · simpa [show (j+1)%2≠0 by omega] using he
      · exact (hturn (by simpa [hp] using he.symm)).elim

/-- Turn data of a recovered schedule give the two signed words in their
physical order, with the same half-open offset. -/
theorem signedWord_of_schedule {d n : ℕ} {hd : 0 < d} (r : RunSchedule d) (offset : ℕ) {k : Fin d}
    (hk : k ≠ (Port.first hd).1) (hcnt : r.count = 2*(n+2))
    (hclose : r.corner r.count = 0) (hdis : r.DistinctLines)
    (halt : r.RunsAlternate (Port.first hd).1 k)
    (hport : r.port 0 = Port.first hd) (hoff : offset < r.length 0) :
    ∃ b : PhysicalWord hd n, r.Agrees b.schedule ∧ b.offset = offset := by
  let i := (Port.first hd).1
  let u : Fin (n+2) → ℤ := fun j => signedLength r (2*j.val)
  let v : Fin (n+2) → ℤ := fun j => signedLength r (2*j.val+1)
  have hu (j : Fin (n+2)) : u j ≠ 0 := signedLength_ne r (by have := j.isLt; omega)
  have hv (j : Fin (n+2)) : v j ≠ 0 := signedLength_ne r (by have := j.isLt; omega)
  let s := alternatingSchedule u v i k hu hv
  have hpos : 0 < u 0 := by
    change 0 < signedLength r (2*(0:ℕ))
    simpa [signedLength,hport,Port.first] using r.length_pos 0 (by omega)
  have ha : r.Agrees s := by
    refine ⟨hcnt,?_,?_⟩
    · intro j hj
      have hj' : j/2 < n+2 := by omega
      change r.length j = (signedEntry (if j%2=0 then u else v) (j/2)).natAbs
      by_cases h : j%2=0
      · simp [h,signedEntry,hj',u,signedLength_natAbs,show 2*(j/2)=j by omega]
      · simp [h,signedEntry,hj',v,signedLength_natAbs,show 2*(j/2)+1=j by omega]
    · intro j hj
      have hj' : j/2 < n+2 := by omega
      apply Prod.ext
      · exact schedule_axis_parity r hk.symm halt (congrArg Prod.fst hport) j hj
      · change (r.port j).2 = decide (0 < signedEntry (if j%2=0 then u else v) (j/2))
        rw [← signedLength_sign r hj]
        by_cases h : j%2=0
        · simp [h,signedEntry,hj',u,show 2*(j/2)=j by omega]
        · simp [h,signedEntry,hj',v,show 2*(j/2)+1=j by omega]
  have hs : s.corner (2*(n+2)) = 0 := by
    have h := (ha.corner_eq le_rfl).symm.trans hclose
    rwa [hcnt] at h
  have hcu : wordTotal u = 0 := by
    have h := congrFun hs i
    change (alternatingSchedule u v i k hu hv).corner (2*(n+2)) i = 0 at h
    rw [alternating_corner_pair u v i k i hu hv] at h
    simpa [show i ≠ k from hk.symm,runCoordinate_final] using h
  have hcv : wordTotal v = 0 := by
    have h := congrFun hs k
    change (alternatingSchedule u v i k hu hv).corner (2*(n+2)) k = 0 at h
    rw [alternating_corner_pair u v i k k hu hv] at h
    simpa [show k ≠ i from hk,runCoordinate_final] using h
  have ⟨hdu,hdv⟩ := alternating_distinctPrefixes u v i k hk.symm hu hv hcu (ha.distinctLines hdis)
  exact ⟨⟨k,hk,u,v,hu,hv,hcu,hcv,hpos,hdu,hdv,offset,by simpa [u] using hoff⟩,ha,rfl⟩

theorem recover_regularPhysicalWord {d n N : ℕ} {hd : 0 < d}
    (ω : Environment d) (hclose : stateAt ω (root hd) N = root hd) (hN : 0 < N)
    (hshape : RegularShape (stateAt ω (root hd)) N (Port.first hd).1 n) :
    ∃ b : PhysicalWord hd n, b.schedule.period = N ∧
      ∀ t ≤ N, b.schedule.rooted b.offset t = stateAt ω (root hd) t := by
  obtain ⟨r,o,k,hk,hcnt,hper,hrc,hdis,halt,hport,hoff,htrack⟩ :=
    recover_regularSchedule ω hclose hN hshape
  obtain ⟨b,ha,ho⟩ := signedWord_of_schedule r o hk hcnt hrc hdis halt hport hoff
  refine ⟨b,ha.period_eq.symm.trans hper,fun t ht => ?_⟩
  rw [ho,← ha.rooted_eq (hper ▸ hN)]
  exact htrack _ ht

end LorentzMirror.Escape.Coefficient
