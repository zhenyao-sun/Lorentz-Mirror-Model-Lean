import LorentzMirror.Escape.RootLate.TrialOldHit
import LorentzMirror.Escape.RootLate.PhysicalChronology

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

/-- In an uninterrupted interior root window, a successful trial
followed by root closure forces two scheduled marked discoveries.
The first old hit, its physical partition, and the two clock times
are all obtained within this theorem. -/
theorem seedToScheduledHits (hd : 3 ≤ d) (η : MarkedEnvironment d) (hη : ValidMarks η)
    (a : ↥region × Port d) (axis : Fin d ≃ Fin d) (forward : Fin d → Bool)
    (len : Fin d → ℕ) (hlen : ∀ j, 0 < len j)
    (htrial : η ∈ trialEvent axis a.1.val forward a.2.opposite ⟨0,by omega⟩ len hlen)
    (seed finish B M K : ℕ) (hfinish : 0 < finish) (hM : seed + finish < M)
    (gate : ℕ → Set (MarkedEnvironment d)) :
    let x := a.1.val
    let s : State d := (x,trialPort axis forward ⟨0,by omega⟩)
    let A := insert x (insert (0 : Site d) (linkedKnownMarks L start η seed))
    let eligible := fun j => gate j ∩ linkedCoincidence L start B j
    (∀ z ∈ A, (∀ i ≠ axis ⟨0,by omega⟩, z i = x i) → z = x) →
    (∀ z ∈ A, z (axis ⟨0,by omega⟩) ≠
      seedEndpoint x axis forward len (axis ⟨0,by omega⟩)) →
    (∀ t ≤ finish, ∃ y, linkedState L start η (seed+t) = some y ∧
      y.1.val = (walk s η t).1 ∧
      (∀ ht : 0 < t, y.2.1 = (walk s η (t-1)).2.1)) →
    (walk s η finish).1 = 0 →
    (∀ t ≤ finish, (linkedKnownMarks L start η (seed+t)).card ≤ B) →
    (∀ t ≤ finish, η ∈ gate (seed+t)) →
    ((Finset.range M).filter fun j => η ∈ eligible j).card ≤ K →
    ∃ i j : Fin K, i < j ∧
      η ∈ linkedScheduledHit L start eligible M i ∧ η ∈ linkedScheduledHit L start eligible M j := by
  intro x s A eligible hline hcoord hlink hroot hcap hgate hK
  let hit := fun t => 0 < t ∧ (walk s η t).1 ∈ A
  have he : hit finish := ⟨hfinish,by rw [hroot]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let hE : ∃ t, hit t := ⟨finish,he⟩
  let N := Nat.find hE
  have hNfin : N ≤ finish := Nat.find_min' hE he
  obtain ⟨hN,hyA⟩ := Nat.find_spec hE
  have hold (t : ℕ) (ht : 0 < t) (htN : t < N) : (walk s η t).1 ∉ A :=
    fun hz => Nat.find_min hE htN ⟨ht,hz⟩
  have hdef := trial_firstOldHit_deficit hd axis x forward a.2.opposite len hlen η hη htrial A
    (Finset.mem_insert_self _ _) hN hline hcoord hold hyA
  have hfirstPoint : compressedPoint s η N 0 = x := by
    rw [compressedPoint,compressedTime_zero]
    rfl
  have hseed : (η s.1).1 = true := htrial.1.1
  refine physical_deficit_to_scheduled L start η hη s seed N B M K (by omega) hseed
    (fun t ht => hlink t (ht.trans hNfin)) ?_ (fun t ht => hcap t (ht.trans hNfin))
    hyA gate (fun t ht => hgate t (ht.trans hNfin)) ?_ ?_
  · intro t ht htN heq
    exact hold t ht htN (heq.symm ▸ Finset.mem_insert_self _ _)
  · convert hK using 1
  · simpa only [hfirstPoint] using hdef

end LorentzMirror.Escape.RootLate
