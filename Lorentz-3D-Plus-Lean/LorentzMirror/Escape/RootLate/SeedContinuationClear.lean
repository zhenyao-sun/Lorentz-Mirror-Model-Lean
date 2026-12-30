import LorentzMirror.Escape.RootLate.InitialSeedTape

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ}

theorem trialTurn_firstCoordinate (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (j : Fin d) :
    turnSite axis x forward len h j (axis ⟨0,hd⟩) =
      seedEndpoint x axis forward len (axis ⟨0,hd⟩) := by
  let f : Fin d := ⟨0,hd⟩
  change turnSite axis x forward len h j (axis f) = seedEndpoint x axis forward len (axis f)
  rw [turnSite,alongTrial_eq_seedPoint]
  by_cases he : f = j
  · subst j
    simp [seedPoint,seedEndpoint]
  · have hh : f < j := by
      exact lt_of_le_of_ne (show f.val ≤ j.val from Nat.zero_le _) he
    simp only [seedPoint,seedEndpoint,Equiv.symm_apply_apply,ite_eq_left hh]

/-- The prospective first outgoing flight from a successful seed
cannot meet a trial mark. Its first coordinate has already passed
their common extremal value in the prescribed direction. -/
theorem seedContinuation_avoids_trialMarks (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (n : ℕ) :
    seedEndpoint x axis forward len + (n+1) • (trialPort axis forward ⟨0,hd⟩).displacement ∉
      trialMarkedSites axis x forward len h := by
  let f : Fin d := ⟨0,hd⟩
  intro hm
  have hfirst := h f
  rcases Finset.mem_insert.mp hm with he | he
  · have hh := congrArg (fun x : Site d => x (axis f)) he
    cases hf : forward f <;>
      simp [seedEndpoint,trialPort,Port.displacement,hf,f] at hh
    all_goals omega
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    have hh := congrArg (fun x : Site d => x (axis f)) hj
    change turnSite axis x forward len h j (axis f) =
      (seedEndpoint x axis forward len + (n+1) • (trialPort axis forward f).displacement) (axis f) at hh
    rw [trialTurn_firstCoordinate hd] at hh
    cases hf : forward f <;> simp [trialPort,Port.displacement,hf,f] at hh <;> omega

/-- If the seed chooses a fresh coordinate on its last axis, the first
outgoing flight also avoids every marked site in the preceding report.
The first and last axes are distinct. -/
theorem seedContinuation_avoids_old (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ)
    (last : Fin d) (hlast : last ≠ ⟨0,hd⟩) (old : Finset (Site d))
    (hnew : ∀ z ∈ old, z (axis last) ≠ seedEndpoint x axis forward len (axis last))
    (n : ℕ) :
    seedEndpoint x axis forward len + (n+1) • (trialPort axis forward ⟨0,hd⟩).displacement ∉ old := by
  intro h
  apply hnew _ h
  have hne : axis last ≠ axis ⟨0,hd⟩ := fun h => hlast (axis.injective h)
  simp [trialPort,Port.displacement,hne]

/-- The actual physical first continuation has the initial invariant
once its certified straight room and seed arrival are supplied. -/
theorem seededTape_physical_initial {B : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (last : Fin d) (hlast : last ≠ ⟨0,hd⟩)
    (low : Site d) (boxSign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low boxSign B, z ∈ keep)
    (start arrival : GridState (gridRegion low boxSign B))
    (answer : ℕ → MarkedSite d) (N cap : ℕ) (oldRows : Finset (ProbeLine d))
    (incoming : Port d)
    (hvalid : ∀ n < N, (answer n).1 = false → (answer n).2 = Matching.straight d) :
    let L := physicalExteriorLinksWithin (gridRegion low boxSign B) ω keep
    let v := trialPort axis forward ⟨0,hd⟩
    arrival.2 = v.opposite →
    arrival.1.val = seedEndpoint x axis forward len + v.displacement →
    (∀ z ∈ linkedReportMarks L start answer N,
      z (axis last) ≠ seedEndpoint x axis forward len (axis last)) →
    (∀ n ≤ cap, seedEndpoint x axis forward len + (n+1) • v.displacement ∈ gridRegion low boxSign B) →
    TapeReportInvariant L cap (seededTape axis x forward len h L start answer N arrival oldRows)
      (successfulSeedRecord axis x forward incoming ⟨0,hd⟩ len h
        (linkedDepartureCylinder L start answer N)) := by
  intro L v hvel hx hnew hroom
  apply seededTape_initialInvariant axis x forward incoming ⟨0,hd⟩ len h L start answer N arrival oldRows cap hvalid
  intro n hn a ha
  have hroom' (j : ℕ) (hj : j ≤ n) : arrival.1.val + j • arrival.2.opposite.displacement ∈
      gridRegion low boxSign B := by
    rw [hvel,Port.opposite_opposite,hx]
    rw [add_assoc,add_comm v.displacement,← succ_nsmul]
    exact hroom j (hj.trans hn)
  obtain ⟨b,hb,hfrag⟩ := physical_straightArrival_room ω keep hkeep arrival n hroom'
  have hb' : b = a := Option.some.inj (hb.symm.trans ha)
  subst b
  have hpos := (straightFragment_geometry hfrag).2
  rw [hvel,Port.opposite_opposite,hx,add_assoc,add_comm v.displacement,← succ_nsmul] at hpos
  rw [hpos,Finset.mem_union]
  exact not_or_intro (seedContinuation_avoids_old hd axis x forward len last hlast _ hnew n)
    (seedContinuation_avoids_trialMarks hd axis x forward len h n)

end LorentzMirror.Escape.RootLate
