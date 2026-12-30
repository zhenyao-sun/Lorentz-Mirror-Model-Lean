import LorentzMirror.Escape.RootLate.TrialCylinder

namespace LorentzMirror.Escape.RootLate

open Coefficient
open scoped Classical

/-- Values excluded at the end of a trial leg. A used line only contributes
on coordinates that stay constant along the line. -/
def forbiddenCoordinates {d : ℕ} (oldLines : Finset (Fin d × Site d))
    (oldMarks : Finset (Site d)) (x : Site d) (axis : Fin d) : Finset ℤ :=
  insert (x axis) ((oldMarks.image fun z => z axis) ∪
    ((oldLines.filter fun a => a.1 ≠ axis).image fun a => a.2 axis))

theorem forbiddenCoordinates_card_le {d : ℕ} (oldLines : Finset (Fin d × Site d))
    (oldMarks : Finset (Site d)) (x : Site d) (axis : Fin d) :
    (forbiddenCoordinates oldLines oldMarks x axis).card ≤ oldLines.card + oldMarks.card + 1 := by
  have hL : ((oldLines.filter fun a => a.1 ≠ axis).image fun a => a.2 axis).card ≤ oldLines.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hM : (oldMarks.image fun z => z axis).card ≤ oldMarks.card := Finset.card_image_le
  unfold forbiddenCoordinates
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_union_le _ _).trans (by omega)))

variable {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d) (x : Site d)
  (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
  (oldLines : Finset (Fin d × Site d)) (oldMarks : Finset (Site d))

/-- Any marked endpoint of the prescribed trial is fresh. Eligibility
clears the initial parallel line, and the first newly changed coordinate
clears all later parallels. The endpoint's own changed coordinate clears
old transverse lines. -/
theorem trialMarks_fresh_of_line_record (S : Finset (Site d))
    (hx : x ∉ S)
    (hcover : ∀ z ∈ S, ∃ a ∈ oldLines, onLine a.1 a.2 z)
    (hclear : ∀ a ∈ oldLines, a.1 = axis ⟨0,hd⟩ → ¬ onLine a.1 a.2 x)
    (hnew : ∀ j, x (axis j) + signedOffset (forward j) (len j) ∉
      forbiddenCoordinates oldLines oldMarks x (axis j)) :
    Disjoint S (trialMarkedSites axis x forward len h) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rcases Finset.mem_insert.mp hz' with he | he
  · exact hx (he ▸ hz)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a,ha,hl⟩ := hcover _ hz
  let t := seedOfLengths axis x forward len h
  change onLine a.1 a.2 (t.onSegment j (t.displacement j)) at hl
  by_cases hpar : a.1 = axis j
  · by_cases hj : j = ⟨0,hd⟩
    · apply hclear a ha (hpar.trans (congrArg axis hj))
      intro k hk
      have hk' : k ≠ t.axis j := fun he => hk (he.trans hpar.symm)
      have ht : t.corner j k = x k := by
        have hz : j.val = 0 := congrArg Fin.val hj
        simp [t,SeedTrial.corner,seedOfLengths,hz]
      have he := hl k hk
      simpa only [SeedTrial.onSegment,Function.update_of_ne hk',ht] using he
    · let k : Fin d := ⟨0,hd⟩
      have hkj : k < j := lt_of_le_of_ne (show k ≤ j from Nat.zero_le _) (fun he => hj he.symm)
      have ht : a.1 ≠ axis k := fun he => (ne_of_gt hkj) (axis.injective (hpar.symm.trans he))
      have hv : x (axis k) + signedOffset (forward k) (len k) ≠ a.2 (axis k) :=
        fun he => hnew k (he ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,ht⟩))))
      have hline : onLine (t.axis j) a.2 (t.onSegment j (t.displacement j)) := hpar ▸ hl
      exact t.later_avoids_old_parallel hkj a.2 _ hv hline
  · have hv : x (axis j) + signedOffset (forward j) (len j) ≠ a.2 (axis j) :=
      fun he => hnew j (he ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hpar⟩))))
    rw [SeedTrial.onSegment_end] at hl
    exact t.end_avoids_transverse_line j a.1 a.2 hpar hv hl

/-- The positive sites of the trial avoid all marks known before the
seed. In particular an already queried interior site can only be blank. -/
theorem trialPositive_avoids_oldMarks
    (hclear : ∀ z ∈ oldMarks, ¬ onLine (axis ⟨0,hd⟩) x z)
    (hnew : ∀ j, x (axis j) + signedOffset (forward j) (len j) ∉
      forbiddenCoordinates oldLines oldMarks x (axis j))
    (j : Fin d) (n : ℕ) :
    alongTrial axis x forward len h j n ∉ oldMarks := by
  intro he
  let t := seedOfLengths axis x forward len h
  change t.onSegment j (signedOffset (forward j) n) ∈ oldMarks at he
  let k : Fin d := ⟨0,hd⟩
  by_cases hj : j = k
  · apply hclear _ he
    intro i hi
    have hi' : i ≠ t.axis j := fun he => hi (he.trans (congrArg axis hj))
    have hz : j.val = 0 := congrArg Fin.val hj
    rw [SeedTrial.onSegment,Function.update_of_ne hi']
    simp [t,SeedTrial.corner,seedOfLengths,hz]
  · have hkj : k < j := lt_of_le_of_ne (show k ≤ j from Nat.zero_le _) (fun he => hj he.symm)
    let z := t.onSegment j (signedOffset (forward j) n)
    apply hnew k
    have hz : z (axis k) = x (axis k) + signedOffset (forward k) (len k) := by
      change t.onSegment j (signedOffset (forward j) n) (t.axis k) = _
      rw [SeedTrial.onSegment_axis,ite_eq_right (ne_of_lt hkj),ite_eq_left hkj]
      rfl
    rw [← hz]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))

end LorentzMirror.Escape.RootLate
