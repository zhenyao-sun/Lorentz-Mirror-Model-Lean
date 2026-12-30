import LorentzMirror.Homogenization.InfiniteNetwork
import LorentzMirror.Moments.TerminalBridge
import LorentzMirror.Moments.ActivityBridge
import LorentzMirror.Escape.Retention.Stabilization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- The kept bonds in the infinite independently cut lattice. Only actual
nearest-neighbor physical bonds are included. -/
def infiniteKept (cut : PhysicalBond d → Bool) : Set (PhysicalBond d) :=
  {b | b ∈ Set.range (physicalBond : State d → PhysicalBond d) ∧ cut b = false}

@[simp]
theorem physicalBond_mem_infiniteKept (cut : PhysicalBond d → Bool) (a : State d) :
    physicalBond a ∈ infiniteKept cut ↔ cut (physicalBond a) = false := by
  exact ⟨fun h => h.2, fun h => ⟨⟨a, rfl⟩, h⟩⟩

def cutSet (cut : PhysicalBond d → Bool) : Set (PhysicalBond d) :=
  {b | cut b = true}

theorem boxKept_subset_infinite (cut : PhysicalBond d → Bool) (V : Finset (Site d)) :
    keptBonds V (cutSet cut) ⊆ infiniteKept cut := by
  rintro b ⟨⟨a, rfl⟩, h, _⟩
  simp only [physicalBond_mem_infiniteKept, cutSet, Set.mem_ofPred_eq] at h ⊢
  cases he : cut (physicalBond a) <;> simp_all

/-- The first positive cut after an incoming cut, together with the
outward state there. Zero-time entry is checked separately. -/
noncomputable def terminalReadout (ω : Environment d) (kept : Set (PhysicalBond d))
    (a : State d) : Option (ℕ × State d) := by
  classical
  exact if h : ∃ n, TerminalTraversal ω kept a n then
    some (h.choose, stateAt ω a h.choose) else none

theorem terminalReadout_eq_some_iff {ω : Environment d} {kept : Set (PhysicalBond d)}
    {a b : State d} {n : ℕ} :
    terminalReadout ω kept a = some (n, b) ↔
      TerminalTraversal ω kept a n ∧ stateAt ω a n = b := by
  classical
  unfold terminalReadout
  split
  · rename_i h
    constructor
    · intro he
      obtain ⟨hn, hb⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨hn ▸ h.choose_spec, hn ▸ hb⟩
    · rintro ⟨hn, hb⟩
      rw [h.choose_spec.length_unique hn, hb]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hn => h ⟨n, hn.1⟩

/-- Existence of a cut traversal from a physically cut incoming state
only uses a positive cut on that state's true frozen orbit. -/
theorem infinite_traversal_exists (ω : Environment d) (cut : PhysicalBond d → Bool)
    (a : State d) (ha : cut (physicalBond a) = true)
    (he : ∃ n, 0 < n ∧ cut (physicalBond (stateAt ω a n)) = true) :
    ∃ n, TerminalTraversal ω (infiniteKept cut) a n := by
  classical
  refine ⟨Nat.find he, ?_, (Nat.find_spec he).1, ?_, ?_⟩
  · simp [ha]
  · simp [(Nat.find_spec he).2]
  · intro k hk hkn
    rw [physicalBond_mem_infiniteKept]
    cases h : cut (physicalBond (stateAt ω a k))
    · rfl
    · exact ((Nat.find_min' he ⟨hk, h⟩).not_gt hkn).elim

/-- Every cut incoming half-bond has a finite second terminal at positive
rate, simultaneously over all starting states of the fixed frozen field.
For a returning path the return time itself is a positive cut witness. -/
theorem all_cut_terminals_have_traversal_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ a : State d, c (physicalBond a) = true →
      ∃ n, TerminalTraversal ω (infiniteKept c) a n := by
  classical
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hpos] with c hc a ha
  apply infinite_traversal_exists ω c a ha
  by_cases hn : Nonreturning ω a
  · obtain ⟨n, hm, ht⟩ := (hc a hn).1 1
    exact ⟨n, hm, ht⟩
  · simp only [Nonreturning, not_forall, not_not] at hn
    obtain ⟨n, hp, he⟩ := hn
    exact ⟨n, hp, by rw [he, ha]⟩

/-- The whole witnessed segment survives in sufficiently large boxes on
the same matching field and cut sample. Its first return to a labelled
terminal is then exactly the infinite-lattice one. -/
theorem eventually_box_traversal (ω : Environment d) (cut : PhysicalBond d → Bool)
    {a : State d} {n : ℕ} (h : TerminalTraversal ω (infiniteKept cut) a n)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    ∀ᶠ j in atTop, TerminalTraversal ω (keptBonds (boxes j) (cutSet cut)) a n := by
  have hk (i : Fin n) : ∀ᶠ j in atTop,
      (stateAt ω a i.val).1 ∈ boxes j ∧ (reverseState (stateAt ω a i.val)).1 ∈ boxes j :=
    (hex _).and (hex _)
  filter_upwards [eventually_all.mpr hk] with j hj
  have hsub := boxKept_subset_infinite cut (boxes j)
  refine ⟨fun ht => h.entry (hsub ht), h.positive, fun ht => h.exit (hsub ht), ?_⟩
  intro k hk hkn
  have hsites := hj ⟨k, hkn⟩
  have hcut := (physicalBond_mem_infiniteKept _ _).mp (h.interior k hk hkn)
  exact physicalBond_mem_keptBonds.mpr ⟨by simp [cutSet, hcut], hsites.1, hsites.2⟩

/-- Exact stabilized coupling of the finite and infinite readouts at
physical cut terminals. This excludes exterior box terminals by requiring
the root flag itself to be cut. -/
theorem eventually_box_terminalReadout_eq (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x : Site d, ∀ᶠ j in atTop, x ∈ boxes j) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ a : State d, c (physicalBond a) = true →
      ∀ᶠ j in atTop, terminalReadout ω (keptBonds (boxes j) (cutSet c)) a =
        terminalReadout ω (infiniteKept c) a := by
  filter_upwards [all_cut_terminals_have_traversal_ae ω rate hpos] with c hc a ha
  obtain ⟨n, hn⟩ := hc a ha
  have hinf := terminalReadout_eq_some_iff.mpr ⟨hn, rfl⟩
  filter_upwards [eventually_box_traversal ω c hn boxes hex] with j hj
  rw [hinf]
  exact terminalReadout_eq_some_iff.mpr ⟨hj, rfl⟩

end LorentzMirror.Homogenization
