import LorentzMirror.Escape.RootLate.ChronologicalCoincidence

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

/-- A return to the root after the seed forces a first subsequent hit of
the sites already known at the seed, with the seed and root included. -/
theorem firstOldHit_of_root (η : MarkedEnvironment d) (seed finish : ℕ)
    (x : ↥region × Port d) (_hx : linkedState L start η seed = some x)
    (hlen : seed < finish)
    (hroot : ∃ y, linkedState L start η finish = some y ∧ y.1.val = 0) :
    let old := insert x.1.val (insert (0 : Site d) (linkedKnownMarks L start η seed))
    ∃ k, seed < k ∧ k ≤ finish ∧
      (∃ a, linkedState L start η k = some a ∧ a.1.val ∈ old) ∧
      ∀ j, seed < j → j < k → ∀ a, linkedState L start η j = some a → a.1.val ∉ old := by
  intro old
  let hit := fun k => seed < k ∧ ∃ a, linkedState L start η k = some a ∧ a.1.val ∈ old
  have he : hit finish := by
    obtain ⟨a,ha,hz⟩ := hroot
    exact ⟨hlen,a,ha,by simp [old,hz]⟩
  let hE : ∃ k, hit k := ⟨finish,he⟩
  obtain ⟨hk,hfirst⟩ := Nat.find_spec hE
  refine ⟨Nat.find hE,hk,Nat.find_min' hE he,hfirst,?_⟩
  intro j hj hjk a ha hold
  exact (Nat.find_min hE hjk) ⟨hj,a,ha,hold⟩

end LorentzMirror.Escape.RootLate
