import LorentzMirror.Escape.Coefficient.RunSchedule
import LorentzMirror.Escape.Coefficient.WordIntervals

open Finset

namespace LorentzMirror.Escape.Coefficient

/-- Extend a finite signed word by zero. Only its in-range entries become
runs of the alternating schedule. -/
def signedEntry {l : ℕ} (u : Fin l → ℤ) (j : ℕ) : ℤ :=
  if h : j < l then u ⟨j,h⟩ else 0

@[simp] theorem signedEntry_at {l : ℕ} (u : Fin l → ℤ) (j : Fin l) :
    signedEntry u j.val = u j := by simp [signedEntry,j.isLt]

private theorem sum_signedEntry {l : ℕ} (u : Fin l → ℤ) :
    (∑ j ∈ range l, signedEntry u j) = wordTotal u := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [wordTotal]

private theorem signed_scaled_displacement (x : ℤ) (i k : Fin d) :
    (x.natAbs • Port.displacement (i,decide (0 < x))) k =
      if k = i then x else 0 := by
  rw [Pi.smul_apply,Port.displacement]
  by_cases hk : k = i
  · simp only [hk,Prod.fst,Prod.snd,ite_true,decide_eq_true_eq,nsmul_eq_mul]
    split <;> omega
  · simp [hk]

/-- A horizontal word and a transverse word specify alternate runs.
A designated positive first entry and the root offset are handled by rooting
the resulting schedule. -/
def alternatingSchedule {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) : RunSchedule d where
  count := 2*l
  length j := (signedEntry (if j % 2 = 0 then u else v) (j/2)).natAbs
  port j := (if j % 2 = 0 then i else k,
    decide (0 < signedEntry (if j % 2 = 0 then u else v) (j/2)))
  length_pos j hj := by
    have hj' : j/2 < l := by omega
    by_cases h : j % 2 = 0
    · simpa [h,signedEntry,hj',Int.natAbs_pos] using hu ⟨j/2,hj'⟩
    · simpa [h,signedEntry,hj',Int.natAbs_pos] using hv ⟨j/2,hj'⟩

theorem alternating_corner_pair {l : ℕ} (u v : Fin l → ℤ) (i k q : Fin d)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) (j : ℕ) :
    (alternatingSchedule u v i k hu hv).corner (2*j) q =
      (if q = i then runCoordinate u j else 0) +
      (if q = k then runCoordinate v j else 0) := by
  let r := alternatingSchedule u v i k hu hv
  change r.corner (2*j) q = _
  have hterm (j : ℕ) :
      (r.length (2*j) • (r.port (2*j)).displacement) q =
        if q = i then signedEntry u j else 0 := by
    dsimp [r,alternatingSchedule]
    rw [show 2*j % 2 = 0 by omega,show 2*j / 2 = j by omega]
    simp only [ite_true]
    exact signed_scaled_displacement _ _ _
  have hterm' (j : ℕ) :
      (r.length (2*j+1) • (r.port (2*j+1)).displacement) q =
        if q = k then signedEntry v j else 0 := by
    dsimp [r,alternatingSchedule]
    rw [show (2*j+1) % 2 = 1 by omega,show (2*j+1) / 2 = j by omega]
    simp only [Nat.one_ne_zero,ite_false]
    exact signed_scaled_displacement _ _ _
  induction j with
  | zero => simp [runCoordinate]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,r.corner_succ,r.corner_succ,Pi.add_apply,Pi.add_apply,
      hterm,hterm',ih]
    have hrc (w : Fin l → ℤ) : runCoordinate w (j+1) = runCoordinate w j + signedEntry w j :=
      sum_range_succ _ _
    rw [hrc u,hrc v]
    split_ifs <;> abel

theorem alternating_corner_odd {l : ℕ} (u v : Fin l → ℤ) (i k q : Fin d)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) (j : ℕ) :
    (alternatingSchedule u v i k hu hv).corner (2*j+1) q =
      (if q = i then runCoordinate u (j+1) else 0) +
      (if q = k then runCoordinate v j else 0) := by
  let r := alternatingSchedule u v i k hu hv
  change r.corner (2*j+1) q = _
  rw [r.corner_succ,Pi.add_apply,alternating_corner_pair u v i k q hu hv]
  have hterm : (r.length (2*j) • (r.port (2*j)).displacement) q =
      if q = i then signedEntry u j else 0 := by
    dsimp [r,alternatingSchedule]
    rw [show 2*j%2 = 0 by omega,show 2*j/2 = j by omega]
    simp only [ite_true]
    exact signed_scaled_displacement _ _ _
  rw [hterm,show runCoordinate u (j+1) = runCoordinate u j + signedEntry u j from sum_range_succ _ _]
  split_ifs <;> abel

theorem alternating_corner_closes {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hc : wordTotal u = 0) (hc' : wordTotal v = 0) :
    (alternatingSchedule u v i k hu hv).corner (2*l) = 0 := by
  ext q
  rw [alternating_corner_pair u v i k q hu hv]
  change (if q = i then (∑ j ∈ range l, signedEntry u j) else 0) +
    (if q = k then (∑ j ∈ range l, signedEntry v j) else 0) = 0
  simp [sum_signedEntry,hc,hc']


theorem runCoordinate_final {l : ℕ} (u : Fin l → ℤ) : runCoordinate u l = wordTotal u :=
  sum_signedEntry u

private theorem distinctPrefix_distinctSuffix {l : ℕ} (u : Fin l → ℤ) (hclose : wordTotal u = 0)
    (hinj : Set.InjOn (runCoordinate u) (Set.Iio l)) :
    Set.InjOn (runCoordinate u) (Set.Ioc 0 l) := by
  intro a ha b hb he
  obtain ⟨ha₀,hal⟩ := ha
  obtain ⟨hb₀,hbl⟩ := hb
  have hz : runCoordinate u l = runCoordinate u 0 := by
    rw [runCoordinate_final,hclose]
    simp [runCoordinate]
  rcases hal.lt_or_eq with ha | heqa
  · rcases hbl.lt_or_eq with hb | heqb
    · exact hinj ha hb he
    · rw [heqb,hz] at he
      have h := hinj ha (show 0 < l by omega) he
      omega
  · subst a
    rcases hbl.lt_or_eq with hb | heqb
    · rw [hz] at he
      have h := hinj (show 0 < l by omega) hb he
      omega
    · exact heqb.symm

theorem alternatingSchedule_distinctLines {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hik : i ≠ k) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hc : wordTotal u = 0)
    (hdu : Set.InjOn (runCoordinate u) (Set.Iio l))
    (hdv : Set.InjOn (runCoordinate v) (Set.Iio l)) :
    (alternatingSchedule u v i k hu hv).DistinctLines := by
  let r := alternatingSchedule u v i k hu hv
  have haxis (a : ℕ) : (r.port a).1 = if a % 2 = 0 then i else k := rfl
  have heven (a : ℕ) : r.corner (2*a) k = runCoordinate v a := by
    rw [alternating_corner_pair u v i k k hu hv]
    simp [hik.symm]
  have hodd (a : ℕ) : r.corner (2*a+1) i = runCoordinate u (a+1) := by
    rw [r.corner_succ,Pi.add_apply,alternating_corner_pair u v i k i hu hv]
    have h : (r.length (2*a) • (r.port (2*a)).displacement) i = signedEntry u a := by
      dsimp [r,alternatingSchedule]
      rw [show 2*a % 2 = 0 by omega,show 2*a / 2 = a by omega]
      simpa only [ite_true,ite_eq_left rfl] using (show ((signedEntry u a).natAbs : ℤ) * Port.displacement (i,decide (0 < signedEntry u a)) i = _ from by simpa [Pi.smul_apply,nsmul_eq_mul] using signed_scaled_displacement (signedEntry u a) i i)
    rw [h]
    simp [hik,runCoordinate,sum_range_succ,signedEntry]
  have hdu' := distinctPrefix_distinctSuffix u hc hdu
  intro a ha b hb hab hline
  change (r.port a).1 = (r.port b).1 at hab
  change (∀ q ≠ (r.port a).1, r.corner a q = r.corner b q) at hline
  change a < 2*l at ha
  change b < 2*l at hb
  by_cases ha' : a % 2 = 0 <;> by_cases hb' : b % 2 = 0
  · have h := hline k (by simp [haxis,ha',hik.symm])
    rw [show a = 2*(a/2) by omega,show b = 2*(b/2) by omega,heven,heven] at h
    have hc' := hdv (show a/2 < l by omega) (show b/2 < l by omega) h
    omega
  · simp [haxis,ha',hb',hik] at hab
  · simp [haxis,ha',hb',hik.symm] at hab
  · have h := hline i (by simp [haxis,ha',hik])
    rw [show a = 2*(a/2)+1 by omega,show b = 2*(b/2)+1 by omega,hodd,hodd] at h
    have hc' := hdu' (show 0 < a/2+1 ∧ a/2+1 ≤ l from ⟨by omega,by omega⟩)
      (show 0 < b/2+1 ∧ b/2+1 ≤ l from ⟨by omega,by omega⟩) h
    omega

theorem alternating_distinctPrefixes {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hik : i ≠ k) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hc : wordTotal u = 0)
    (h : (alternatingSchedule u v i k hu hv).DistinctLines) :
    Set.InjOn (runCoordinate u) (Set.Iio l) ∧ Set.InjOn (runCoordinate v) (Set.Iio l) := by
  let r := alternatingSchedule u v i k hu hv
  have hr (a : ℕ) : (r.port a).1 = if a%2=0 then i else k := rfl
  have h_u : Set.InjOn (runCoordinate u) (Set.Ioc 0 l) := by
    intro a ha b hb he
    obtain ⟨ha₀,hal⟩ := ha
    obtain ⟨hb₀,hbl⟩ := hb
    have haxis : (r.port (2*(a-1)+1)).1 = k := by rw [hr,ite_eq_right (by omega)]
    have haxis' : (r.port (2*(b-1)+1)).1 = k := by rw [hr,ite_eq_right (by omega)]
    have he' := h (2*(a-1)+1) (show 2*(a-1)+1 < 2*l by omega)
      (2*(b-1)+1) (show 2*(b-1)+1 < 2*l by omega) (haxis.trans haxis'.symm)
      (fun q hq => by
        change q ≠ (r.port (2*(a-1)+1)).1 at hq
        rw [haxis] at hq
        rw [alternating_corner_odd u v i k q hu hv,alternating_corner_odd u v i k q hu hv,
          show a-1+1=a by omega,show b-1+1=b by omega,he]
        simp [hq])
    omega
  constructor
  · intro a ha b hb he
    change a < l at ha
    change b < l at hb
    have hz : runCoordinate u l = runCoordinate u 0 := by rw [runCoordinate_final,hc]; simp [runCoordinate]
    by_cases ha₀ : a = 0 <;> by_cases hb₀ : b = 0
    · omega
    · rw [ha₀,← hz] at he
      have h' := h_u (show 0 < l ∧ l ≤ l from ⟨by omega,le_rfl⟩)
        (show 0 < b ∧ b ≤ l from ⟨by omega,hb.le⟩) he
      omega
    · rw [hb₀,← hz] at he
      have h' := h_u (show 0 < a ∧ a ≤ l from ⟨by omega,ha.le⟩)
        (show 0 < l ∧ l ≤ l from ⟨by omega,le_rfl⟩) he
      omega
    · exact h_u (show 0 < a ∧ a ≤ l from ⟨by omega,ha.le⟩)
        (show 0 < b ∧ b ≤ l from ⟨by omega,hb.le⟩) he
  · intro a ha b hb he
    change a < l at ha
    change b < l at hb
    have hi : (r.port (2*a)).1 = i := by rw [hr,ite_eq_left (by omega)]
    have hi' : (r.port (2*b)).1 = i := by rw [hr,ite_eq_left (by omega)]
    have h' := h (2*a) (show 2*a < 2*l by omega) (2*b) (show 2*b < 2*l by omega)
      (hi.trans hi'.symm) (fun q hq => by
        change q ≠ (r.port (2*a)).1 at hq
        rw [hi] at hq
        rw [alternating_corner_pair u v i k q hu hv,alternating_corner_pair u v i k q hu hv,he]
        simp [hq])
    omega

/-- Construct a first-return port word by rooting the alternating itinerary at
the given offset. A root at a crossing has the same directed return criterion. -/
theorem alternating_rooted_firstReturn {l : ℕ} (hl : 0 < l) (hd : 0 < d)
    (u v : Fin l → ℤ) (k : Fin d) (hk : k ≠ (Port.first hd).1)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) (hpositive : 0 < u ⟨0,hl⟩)
    (hc : wordTotal u = 0) (hc' : wordTotal v = 0)
    (hdu : Set.InjOn (runCoordinate u) (Set.Iio l))
    (hdv : Set.InjOn (runCoordinate v) (Set.Iio l))
    (offset : ℕ) (hoff : offset < (u ⟨0,hl⟩).natAbs) :
    let r := alternatingSchedule u v (Port.first hd).1 k hu hv
    let w : Fin (r.period+1) → Port d := fun t => (r.rooted offset t.val).2
    FirstReturnWord hd w := by
  let r := alternatingSchedule u v (Port.first hd).1 k hu hv
  let w : Fin (r.period+1) → Port d := fun t => (r.rooted offset t.val).2
  have hj : 0 < r.count := by change 0 < 2*l; omega
  have ht : offset < r.time 1 := by
    rw [show 1 = 0+1 by rfl,r.time_succ,r.time_zero,zero_add]
    simpa [r,alternatingSchedule,signedEntry,hl] using hoff
  have hR : offset < r.period := ht.trans_le (r.time_mono hj)
  have hclose : r.corner r.count = 0 := alternating_corner_closes _ _ _ _ _ _ hc hc'
  have hroot : r.rooted offset 0 = root hd := by
    rw [r.rooted_zero hR,r.velocity_on_run hj (by simp) ht]
    simp [r,alternatingSchedule,root,Port.first,signedEntry,hl,hpositive]
  have htrack (t : ℕ) (ht : t ≤ r.period) : wordTrace w t = r.rooted offset t := by
    induction t with
    | zero =>
      change (∑ j ∈ range 0, _, _) = _
      rw [sum_range_zero,wordVelocity_eq _ (Nat.zero_le r.period)]
      exact Prod.ext (by rw [hroot]; rfl) rfl
    | succ t ih =>
      apply Prod.ext
      · rw [wordTrace_step,ih (by omega),r.rooted_step (Nat.zero_lt_of_lt hR) hclose]
      · change wordVelocity w (t+1) = (r.rooted offset (t+1)).2
        rw [wordVelocity_eq _ ht]
  refine ⟨(htrack 0 (Nat.zero_le _)).trans hroot,?_,?_⟩
  · exact (htrack r.period le_rfl).trans ((r.rooted_period hR).trans hroot)
  · intro t ht ht'
    rw [htrack t ht'.le,← hroot]
    exact r.rooted_first_period (alternatingSchedule_distinctLines u v _ k hk.symm hu hv hc hdu hdv) hR ht ht'

end LorentzMirror.Escape.Coefficient
