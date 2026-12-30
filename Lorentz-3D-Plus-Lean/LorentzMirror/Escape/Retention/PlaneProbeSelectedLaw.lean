import LorentzMirror.Escape.Retention.PlaneProbePhysicalClock
import LorentzMirror.Escape.Retention.PlaneProbeClassWeights

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators Matrix

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

abbrev UnionVelocity (width : I → Fin d → ℕ) := (Σ j, ClippedGrid (width j)) × Port d

/-- The actual surviving submass at a deterministic clock, with
selection read from the observed departure word. Words failing
selection or killed by the exterior have no contribution. -/
noncomputable def selectedArrivalMass
    (report : ClippedUnionExterior (width := width) lower positive) (p : ℝ) {k : ℕ}
    (desired : Fin (k+1) ↪ Fin d) (N R : ℕ) (x y : UnionVelocity width) : ℝ :=
  ∑ w : ProbeWords d R, if selectedProbeWord x.2 w.ports N desired then
    report.exteriorLinks.wordPayoff p (fun z => if z = y then 1 else 0) w.ports x else 0

private theorem wordPayoff_target_le_site (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (y : UnionVelocity width) (w : List (Port d))
    (x : UnionVelocity width) :
    L.wordPayoff p (fun z => if z = y then 1 else 0) w x ≤
    L.wordPayoff p (fun z => if unionPhysicalSite (lower := lower) (positive := positive) z.1 =
        unionPhysicalSite (lower := lower) (positive := positive) y.1 then 1 else 0) w x := by
  induction w generalizing x with
  | nil =>
    by_cases h : x = y
    · simp [wordPayoff,h]
    · simp [wordPayoff,h]
      split <;> norm_num
  | cons b w ih =>
    simp only [wordPayoff]
    apply mul_le_mul_of_nonneg_left _ (freshScatter_nonneg hp _ _)
    cases L.move (x.1,b) with
    | none => exact le_rfl
    | some y => exact ih _

/-- The atom of the actual selected killed law is dominated by the
unrestricted selected physical position law at the same clock.
This does not normalize by the probability of passing selection. -/
theorem selectedArrivalMass_le_free
    (report : ClippedUnionExterior (width := width) lower positive)
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {k : ℕ} (desired : Fin (k+1) ↪ Fin d) (N R : ℕ) (hR : R ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : I) (x y : UnionVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0) :
    report.selectedArrivalMass p desired N R x y ≤
      ∑ w : ProbeWords d R, if selectedProbeWord x.2 w.ports N desired ∧
        unionPhysicalSite (lower := lower) (positive := positive) x.1 +
          (w.ports.map fun b => (clippedPort (positive j) b).displacement).sum =
            unionPhysicalSite (lower := lower) (positive := positive) y.1 then
        freeWordWeight p w.ports x.2 else 0 := by
  classical
  have hlen (n : ℕ) (w : ProbeWords d n) : w.ports.length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨a,w⟩ := w
      simp [ProbeWords.ports,ih]
  unfold selectedArrivalMass
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hs : selectedProbeWord x.2 w.ports N desired
  · rw [ite_eq_left hs]
    simp only [hs,true_and]
    exact (wordPayoff_target_le_site (lower := lower) (positive := positive) report.exteriorLinks hp y
      w.ports x).trans (report.wordPayoff_early_le_free origin B hface hp j
        (unionPhysicalSite (lower := lower) (positive := positive) y.1) w.ports x
        0 (by simpa only [zero_add,hlen] using hR) hx)
  · simp [hs]

/-- After the clock, all later atoms of the selected killed mass
inherit any bound on its time-clock atom without renormalization. -/
theorem selectedArrivalMass_later_le
    (report : ClippedUnionExterior (width := width) lower positive)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {k : ℕ} (desired : Fin (k+1) ↪ Fin d)
    (N R : ℕ) (start : UnionVelocity width → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hclock : ∀ y, (∑ x, start x * report.selectedArrivalMass p desired N R x y) ≤ c)
    (s : ℕ) (y : UnionVelocity width) :
    (propagateMass (report.exteriorLinks.forwardMatrix p))^[s]
      (fun y => ∑ x, start x * report.selectedArrivalMass p desired N R x y) y ≤ c :=
  averaged_atom_le_iterate _ (fun _ _ => report.exteriorLinks.kernel_nonneg hp _ _)
    report.exteriorLinks.forwardMatrix_col_le _ c hc hclock s y

end LorentzMirror.Retention.ClippedUnionExterior
