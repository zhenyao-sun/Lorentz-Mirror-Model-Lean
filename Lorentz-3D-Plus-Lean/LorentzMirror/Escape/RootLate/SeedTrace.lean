import LorentzMirror.Escape.RootLate.SeedLength
import LorentzMirror.Escape.RootLate.SeedLaw
import LorentzMirror.Escape.Retention.Trail
import LorentzMirror.Escape.Coefficient.PhysicalRuns

namespace LorentzMirror.Escape.RootLate

open Coefficient MeasureTheory

def trialPort {d : ℕ} (axis : Fin d ≃ Fin d) (forward : Fin d → Bool) (j : Fin d) : Port d :=
  (axis j,forward j)

def trialNext {d : ℕ} (j : Fin d) : Fin d :=
  ⟨(j.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

@[simp] theorem trialNext_val {d : ℕ} (j : Fin d) (h : j.val + 1 < d) :
    (trialNext j).val = j.val + 1 := Nat.mod_eq_of_lt h

@[simp] theorem trialNext_last {d : ℕ} (j : Fin d) (h : j.val + 1 = d) :
    (trialNext j).val = 0 := by simp [trialNext,h]

def alongTrial {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (j : Fin d) (k : ℕ) : Site d :=
  (seedOfLengths axis x forward len h).onSegment j (signedOffset (forward j) k)

theorem alongTrial_succ {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (j : Fin d) (k : ℕ) :
    alongTrial axis x forward len h j (k + 1) =
      alongTrial axis x forward len h j k + (trialPort axis forward j).displacement := by
  ext i
  by_cases hi : i = axis j
  · subst i
    simp only [alongTrial,SeedTrial.onSegment,seedOfLengths,Function.update_self,Pi.add_apply,
      trialPort,Port.displacement,ite_eq_left rfl]
    unfold signedOffset
    cases forward j <;> simp <;> omega
  · simp [alongTrial,SeedTrial.onSegment,trialPort,Port.displacement,hi,seedOfLengths,
      Function.update_of_ne]

/-- The observation event for one trial vector in the original marked field.
Testing the conditions in order can stop at the first failure. -/
def trialEvent {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
    (incoming : Port d) (first : Fin d) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) :
    Set (MarkedEnvironment d) :=
  {η | η x ∈ markedPair incoming.opposite (trialPort axis forward first) ∧
    (∀ j, η (alongTrial axis x forward len h j (len j)) ∈
      markedPair (trialPort axis forward j).opposite (trialPort axis forward (trialNext j))) ∧
    (∀ j k, 0 < k → k < len j → η (alongTrial axis x forward len h j k) ∈ blank d)}

/-- Distinct length vectors have disjoint trial events. At the first
different length the shorter trial marks a site that the longer trial
requires to be blank. -/
theorem trialEvent_disjoint {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (first : Fin d)
    {a b : Fin d → ℕ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hne : a ≠ b) :
    Disjoint (trialEvent axis x forward incoming first a ha)
      (trialEvent axis x forward incoming first b hb) := by
  classical
  let D := (Finset.univ : Finset (Fin d)).filter (fun j => a j ≠ b j)
  have hD : D.Nonempty := by
    have h : ∃ j, a j ≠ b j := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨j,hj⟩ := h
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := D.min' hD
  have hi : i ∈ D := Finset.min'_mem _ _
  have hneq := (Finset.mem_filter.mp hi).2
  have hprev (j : Fin d) (hj : j < i) : a j = b j := by
    by_contra h
    have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact (not_le_of_gt hj) (Finset.min'_le D j hjD)
  have he (k : ℕ) : alongTrial axis x forward a ha i k = alongTrial axis x forward b hb i k :=
    seedOfLengths_agree_onSegment axis x forward ha hb i hprev _
  rw [Set.disjoint_left]
  intro η hη hζ
  rcases lt_or_gt_of_ne hneq with hab | hab
  · have hm := (hη.2.1 i).1
    have hn := hζ.2.2 i (a i) (ha i) hab
    rw [he] at hm
    exact Bool.noConfusion (hm.symm.trans hn)
  · have hm := (hζ.2.1 i).1
    have hn := hη.2.2 i (b i) (hb i) hab
    rw [he] at hn
    exact Bool.noConfusion (hm.symm.trans hn)

theorem blank_is_straight {d : ℕ} (p : ℝ) :
    ∀ᵐ η ∂markedEnvironmentLaw d p, ∀ z, η z ∈ blank d → (η z).2 = Matching.straight d := by
  exact (validMarks_ae d p).mono fun _ hη z hz => hη z hz

/-- The actual trace follows a successful flight, including the matching
at the endpoint. Time here counts the physical decisions along the flight. -/
theorem trial_flight_step {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (first : Fin d)
    (len : Fin d → ℕ) (h : ∀ j, 0 < len j) (η : MarkedEnvironment d)
    (hη : η ∈ trialEvent axis x forward incoming first len h)
    (hblank : ∀ z, η z ∈ blank d → (η z).2 = Matching.straight d)
    (j : Fin d) (k : ℕ) (hk : k ≤ len j) :
    stateAt (matchingField η)
      (alongTrial axis x forward len h j 0,trialPort axis forward j) k =
    (alongTrial axis x forward len h j k,
      if k = len j then trialPort axis forward (trialNext j) else trialPort axis forward j) := by
  induction k with
  | zero => simp [Ne.symm (Nat.ne_of_gt (h j))]
  | succ k ih =>
    have hn : k ≠ len j := by omega
    rw [stateAt_succ,ih (by omega),ite_eq_right hn]
    change (alongTrial axis x forward len h j k + (trialPort axis forward j).displacement,
      (η (alongTrial axis x forward len h j k + (trialPort axis forward j).displacement)).2
        (trialPort axis forward j).opposite) = _
    rw [← alongTrial_succ]
    by_cases he : k+1 = len j
    · rw [ite_eq_left he,he]
      exact Prod.ext rfl (hη.2.1 j).2
    · rw [ite_eq_right he,hblank _ (hη.2.2 j (k+1) (by omega) (by omega))]
      exact Prod.ext rfl (Port.opposite_opposite _)

def cumulativeLength {d : ℕ} (len : Fin d → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if h : k < d then len ⟨k,h⟩ else 0

theorem cumulativeLength_succ {d : ℕ} (len : Fin d → ℕ) (j : Fin d) :
    cumulativeLength len (j.val + 1) = cumulativeLength len j.val + len j := by
  rw [cumulativeLength,Finset.sum_range_succ, dif_pos j.isLt]
  rfl

/-- The actual frozen field reaches every starting corner of the
prescribed trial with the prescribed outgoing port. -/
theorem trial_frozenCorner {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d)
    (hη : η ∈ trialEvent axis x forward incoming ⟨0,hd⟩ len h)
    (hblank : ∀ z, η z ∈ blank d → (η z).2 = Matching.straight d)
    (n : ℕ) (hn : n < d) :
    stateAt (matchingField η) (x - incoming.displacement,incoming)
      (1 + cumulativeLength len n) =
      ((seedOfLengths axis x forward len h).corner n,trialPort axis forward ⟨n,hn⟩) := by
  let seed := seedOfLengths axis x forward len h
  let ω := matchingField η
  let start : State d := (x - incoming.displacement,incoming)
  have hstart : stateAt ω start 1 = (x,trialPort axis forward ⟨0,hd⟩) := by
    change step ω start = _
    simp only [step,start,sub_add_cancel]
    exact Prod.ext rfl hη.1.2
  change stateAt ω start (1 + cumulativeLength len n) = (seed.corner n,trialPort axis forward ⟨n,hn⟩)
  induction n with
  | zero =>
    have hx : seed.corner 0 = x := by funext i; simp [seed,seedOfLengths,SeedTrial.corner]
    simpa [hx,cumulativeLength] using hstart
  | succ n ih =>
    let j : Fin d := ⟨n,by omega⟩
    have ht := trial_flight_step axis x forward incoming ⟨0,hd⟩ len h η hη hblank j (len j) le_rfl
    rw [ite_eq_left rfl] at ht
    have he : trialNext j = ⟨n+1,hn⟩ := Fin.ext (trialNext_val j hn)
    rw [he] at ht
    change stateAt ω (seed.onSegment j (signedOffset (forward j) 0),_) (len j) =
      (seed.onSegment j (seed.displacement j),_) at ht
    have hz : signedOffset (forward j) 0 = 0 := by simp [signedOffset]
    rw [hz,SeedTrial.onSegment_zero,SeedTrial.onSegment_end] at ht
    rw [cumulativeLength_succ len j, ← Nat.add_assoc,
      Retention.stateAt_add, ih j.isLt]
    exact ht

/-- Every bond of a successful seed flight belongs to the actual
frozen trajectory, including its last step into the next corner. -/
theorem trial_frozenFlight {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d)
    (hη : η ∈ trialEvent axis x forward incoming ⟨0,hd⟩ len h)
    (hblank : ∀ z, η z ∈ blank d → (η z).2 = Matching.straight d)
    (j : Fin d) (k : ℕ) (hk : k ≤ len j) :
    stateAt (matchingField η) (x - incoming.displacement,incoming)
      (1 + cumulativeLength len j.val + k) =
      (alongTrial axis x forward len h j k,
        if k = len j then trialPort axis forward (trialNext j) else trialPort axis forward j) := by
  rw [Retention.stateAt_add,trial_frozenCorner hd axis x forward incoming len h η hη hblank j.val j.isLt]
  have ht := trial_flight_step axis x forward incoming ⟨0,hd⟩ len h η hη hblank j k hk
  change stateAt (matchingField η)
    ((seedOfLengths axis x forward len h).onSegment j (signedOffset (forward j) 0),_) k = _ at ht
  rw [show signedOffset (forward j) 0 = 0 by simp [signedOffset],SeedTrial.onSegment_zero] at ht
  exact ht

/-- A successful seed cylinder prescribes the actual frozen post-seed
state. This uses successive physical flights, with no resampling. -/
theorem trial_frozenEndpoint {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d)
    (hη : η ∈ trialEvent axis x forward incoming ⟨0,hd⟩ len h)
    (hblank : ∀ z, η z ∈ blank d → (η z).2 = Matching.straight d) :
    stateAt (matchingField η) (x - incoming.displacement,incoming)
      (1 + cumulativeLength len d) =
      ((seedOfLengths axis x forward len h).corner d,trialPort axis forward ⟨0,hd⟩) := by
  let seed := seedOfLengths axis x forward len h
  let ω := matchingField η
  let start : State d := (x - incoming.displacement,incoming)
  let j : Fin d := ⟨d-1, by omega⟩
  have hj : j.val + 1 = d := by dsimp [j]; omega
  have he : trialNext j = ⟨0,hd⟩ := Fin.ext (trialNext_last j hj)
  have ht := trial_flight_step axis x forward incoming ⟨0,hd⟩ len h η hη hblank j (len j) le_rfl
  rw [ite_eq_left rfl,he] at ht
  change stateAt ω (seed.onSegment j (signedOffset (forward j) 0),_) (len j) =
    (seed.onSegment j (seed.displacement j),_) at ht
  have hz : signedOffset (forward j) 0 = 0 := by simp [signedOffset]
  rw [hz,SeedTrial.onSegment_zero,SeedTrial.onSegment_end,hj] at ht
  have hl : cumulativeLength len d = cumulativeLength len j.val + len j := by
    simpa only [hj] using cumulativeLength_succ len j
  change stateAt ω start (1 + cumulativeLength len d) = _
  rw [hl,← Nat.add_assoc,Retention.stateAt_add,trial_frozenCorner hd axis x forward incoming len h η hη hblank j.val j.isLt]
  exact ht

end LorentzMirror.Escape.RootLate
