import LorentzMirror.Escape.RootLate.SeedTrace
import LorentzMirror.Escape.Retention.RootSeedGeometry

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

theorem alongTrial_eq_seedPoint {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) (j : Fin d) (k : ℕ) :
    alongTrial axis x forward len h j k = seedPoint x axis forward len j k := by
  funext i
  obtain ⟨i,rfl⟩ := axis.surjective i
  change (seedOfLengths axis x forward len h).onSegment j (signedOffset (forward j) k)
    ((seedOfLengths axis x forward len h).axis i) = _
  rw [SeedTrial.onSegment_axis]
  simp only [seedOfLengths, seedPoint, Equiv.symm_apply_apply]
  by_cases hij : i = j
  · subst i
    cases forward j <;> simp [signedOffset]
  · by_cases hil : i < j
    · cases forward i <;> simp [signedOffset,hij,hil]
    · simp [signedOffset,hij,hil]

/-- Index every positive-offset query in a trial once. The initial seed
is handled separately because its flag has already been read. -/
abbrev FlightQuery {d : ℕ} (len : Fin d → ℕ) := Σ j : Fin d, Fin (len j)

def querySite {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (q : FlightQuery len) : Site d :=
  alongTrial axis x forward len h q.1 (q.2.val + 1)

theorem querySite_inj {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) :
    Function.Injective (querySite axis x forward len h) := by
  intro a b he
  simp only [querySite,alongTrial_eq_seedPoint] at he
  have hab : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with hlt | hEq | hgt
    · exact False.elim (seedPoint_ne_of_leg_lt x axis forward len hlt (Nat.succ_pos _) he)
    · exact hEq
    · exact False.elim (seedPoint_ne_of_leg_lt x axis forward len hgt (Nat.succ_pos _) he.symm)
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  change i = j at hab
  subst j
  have hkl := seedPoint_injective x axis forward len i he
  have hh : k = l := Fin.ext (Nat.add_right_cancel hkl)
  subst l
  rfl

theorem querySite_ne_seed {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) (q : FlightQuery len) :
    querySite axis x forward len h q ≠ x := by
  intro he
  have hc := congrFun he (axis q.1)
  simp only [querySite, alongTrial_eq_seedPoint, seedPoint, Equiv.symm_apply_apply,
    lt_irrefl, ite_eq_right, ite_eq_left rfl] at hc
  cases forward q.1 <;> simp at hc <;> omega

theorem querySite_card {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) :
    (Finset.univ.image (querySite axis x forward len h)).card = ∑ j, len j := by
  classical
  rw [Finset.card_image_of_injective _ (querySite_inj axis x forward len h),
    Finset.card_univ,Fintype.card_sigma]
  simp


/-- Eligibility clears the first trial line. Its new endpoint coordinate
then clears every later trial leg of the pre-seed sites. -/
theorem trial_positive_queries_avoid_old {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (old : Set (Site d))
    (hfirst : ∀ z ∈ old, (∀ i ≠ axis ⟨0,hd⟩, z i = x i) → z = x)
    (hcoord : ∀ z ∈ old, z (axis ⟨0,hd⟩) ≠
      seedEndpoint x axis forward len (axis ⟨0,hd⟩))
    (q : FlightQuery len) :
    querySite axis x forward len h q ∉ old := by
  let a : Fin d := ⟨0,hd⟩
  intro ho
  by_cases hqa : q.1 = a
  · apply querySite_ne_seed axis x forward len h q
    apply hfirst _ ho
    intro i hi
    obtain ⟨j,rfl⟩ := axis.surjective i
    have hja : j ≠ a := fun he => hi (congrArg axis he)
    have hn : ¬j < a := by
      intro hh
      change j.val < 0 at hh
      omega
    simp [querySite,alongTrial_eq_seedPoint,seedPoint,hqa,hja,hn]
  · apply hcoord _ ho
    have hlt : a < q.1 := by
      change 0 < q.1.val
      by_contra! he
      exact hqa (Fin.ext (show q.1.val = 0 by omega))
    simp only [querySite,alongTrial_eq_seedPoint,seedPoint,seedEndpoint,Equiv.symm_apply_apply,ite_eq_left (show (⟨0,hd⟩ : Fin d) < q.1 from hlt)]

end LorentzMirror.Escape.RootLate
