import LorentzMirror.Foundation.Law
import LorentzMirror.Foundation.Orbit

open MeasureTheory
open scoped ENNReal BigOperators

namespace LorentzMirror.Escape.Coefficient

/-- Sites at which the prescribed trace consults a matching. Time zero need
not be among these sites. It is included if the trace returns to it. -/
def arrivalSites (s : ℕ → State d) (N : ℕ) : Finset (Site d) :=
  (Finset.range N).image fun j => (s (j + 1)).1

/-- All connections prescribed at a given site by the finite trace. A crossing
therefore imposes two constraints on one matching. -/
def localConnections (s : ℕ → State d) (N : ℕ) (x : Site d) : Set (Matching d) :=
  {m | ∀ j < N, (s (j + 1)).1 = x → m (s j).2.opposite = (s (j + 1)).2}

/-- The set of environments producing all the specified directed states. -/
def traceEvent (s : ℕ → State d) (N : ℕ) : Set (Environment d) :=
  {ω | ∀ j ≤ N, stateAt ω (s 0) j = s j}

theorem traceEvent_eq_pi (s : ℕ → State d) (N : ℕ)
    (hpos : ∀ j < N, (s (j + 1)).1 = (s j).1 + (s j).2.displacement) :
    traceEvent s N = Set.pi (arrivalSites s N : Set (Site d)) (localConnections s N) := by
  ext ω
  constructor
  · intro h x hx
    intro j hj hsite
    have he : step ω (s j) = s (j + 1) := by
      rw [← h j hj.le, ← stateAt_succ]
      exact h (j + 1) hj
    simpa [step, ← hpos j hj, hsite] using congrArg Prod.snd he
  · intro h j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < N := hj
      rw [stateAt_succ, ih hj'.le]
      have hm : ω (s (j + 1)).1 ∈ localConnections s N (s (j + 1)).1 :=
        h _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj', rfl⟩)
      exact Prod.ext (hpos j hj').symm (by
        simpa [step, ← hpos j hj'] using hm j hj' rfl)

/-- Probability of a prescribed compatible prefix under the actual frozen iid
environment law, with each physical site counted once. -/
theorem traceEvent_measure (p : ℝ) (s : ℕ → State d) (N : ℕ)
    (hpos : ∀ j < N, (s (j + 1)).1 = (s j).1 + (s j).2.displacement) :
    environmentLaw d p (traceEvent s N) =
      ∏ x ∈ arrivalSites s N, siteLaw d p (localConnections s N x) := by
  rw [traceEvent_eq_pi s N hpos, environmentLaw]
  exact Measure.infinitePi_pi _ (fun _ _ => trivial)

/-- Distinct prescribed prefixes of equal length give disjoint events. -/
theorem disjoint_traceEvent {s r : ℕ → State d} {N j : ℕ} (hroot : s 0 = r 0)
    (hj : j ≤ N) (hne : s j ≠ r j) : Disjoint (traceEvent s N) (traceEvent r N) := by
  rw [Set.disjoint_left]
  intro ω hs hr
  exact hne ((hs j hj).symm.trans (hroot ▸ hr j hj))

/-- The observed local constraints guarantee the period of a trace with no
earlier directed return to its initial state. -/
theorem traceEvent_firstReturn {ω : Environment d} {s : ℕ → State d} {N : ℕ}
    (hω : ω ∈ traceEvent s N) (hN : 0 < N) (hclose : s N = s 0)
    (hearlier : ∀ j, 0 < j → j < N → s j ≠ s 0) :
    firstReturn ω (s 0) = (N : ℕ∞) := by
  have hNret : N ∈ returnTimes ω (s 0) := ⟨hN, (hω N le_rfl).trans hclose⟩
  unfold firstReturn
  apply le_antisymm
  · exact iInf_le (fun n : {j : ℕ // j ∈ returnTimes ω (s 0)} => (n.1 : ℕ∞)) ⟨N, hNret⟩
  · apply le_iInf
    rintro ⟨j, hret⟩
    change (N : ℕ∞) ≤ (j : ℕ∞)
    have hj : N ≤ j := by
      by_contra! hlt
      exact hearlier j hret.1 hlt ((hω j hlt.le).symm.trans hret.2)
    exact_mod_cast hj

end LorentzMirror.Escape.Coefficient
