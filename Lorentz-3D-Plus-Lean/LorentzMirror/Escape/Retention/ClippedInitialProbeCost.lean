import LorentzMirror.Escape.Retention.ClippedFlightIncidence
import LorentzMirror.Escape.Retention.PlaneProbeEarlyFlight
import LorentzMirror.Escape.Retention.ProbeStartingPlane

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Every row in the initial hypothetical stock of a short early
flight is on the initial physical line. -/
theorem earlyFlightRowStock_contains_start
    (origin : I → Site d) (B C : ℕ) (hCB : C ≤ B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (x : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (row : ClippedProbeRow (d := d) width) (hr : row ∈ report.flightRowStock C x) :
    row.axis = x.2.1 ∧
      (row.physicalLine (lower := lower) (positive := positive)).Contains
        (unionPhysicalSite (lower := lower) (positive := positive) x.1) := by
  obtain ⟨n,hn,hr⟩ := Finset.mem_biUnion.mp hr
  have hnb : 0+n ≤ B := by have h := Finset.mem_range.mp hn; omega
  cases hy : report.flightTrace x n with
  | none => simp [hy] at hr
  | some y =>
      simp only [hy,Option.elim_some,Finset.mem_singleton] at hr
      obtain ⟨_,hvel,hdisp⟩ := report.flightTrace_early_displacement origin B hface j 0 n hnb x y hx hy
      subst row
      refine ⟨congrArg Prod.fst hvel,?_⟩
      intro i hi
      have ha : i ≠ x.2.1 := by simpa [ClippedProbeRow.physicalLine,ClippedProbeRow.canonicalOfPort,
        ClippedProbeRow.normalize,ClippedProbeRow.ofPort,hvel] using hi
      have hzero : (clippedPort (positive j) x.2).displacement i = 0 := by
        simp [clippedPort,Port.displacement,ha]
      have he : unionPhysicalSite (lower := lower) (positive := positive) y.1 i =
          unionPhysicalSite (lower := lower) (positive := positive) x.1 i := by
        simpa [Pi.smul_apply,hzero] using congrFun hdisp i
      rw [← he]
      exact canonicalPhysicalLine_contains y i hi

/-- The initial row guard's failure mass is at most the old row
count divided by the side of the uniform starting plane. -/
theorem physicalInitialRowFailure_mass_le {B k : ℕ}
    (origin : I → Site d) (C : ℕ) (hCB : C ≤ B) (hB : 0 < B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (frame : Fin k ⊕ Bool ≃ Fin d) (offset : Site d)
    (start : Fin B × Fin B → FlightVelocity width)
    (henv : ∀ u, (start u).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ u, unionPhysicalSite (lower := lower) (positive := positive) (start u).1 =
      probePlaneStart frame offset u)
    (haxis : ∀ u, (start u).2.1 = frame (.inr true))
    (old : Finset (ClippedProbeRow (d := d) width)) :
    (∑ u : Fin B × Fin B, (1/(B : ℝ)^2) *
      (if Disjoint (report.flightRowStock C (start u)) old then (0 : ℝ) else 1)) ≤
        (old.card : ℝ)/B := by
  let listed := (old.filter fun row => row.axis = frame (.inr true)).image
    (ClippedProbeRow.physicalLine (lower := lower) (positive := positive))
  have hl (line : ProbeLine d) (hline : line ∈ listed) : line.axis = frame (.inr true) := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hline
    exact (Finset.mem_filter.mp hr).2
  have hsub (u : Fin B × Fin B) (h : ¬Disjoint (report.flightRowStock C (start u)) old) :
      ∃ line ∈ listed, line.Contains (probePlaneStart frame offset u) := by
    obtain ⟨r,hr⟩ := Finset.not_disjoint_iff_nonempty_inter.mp h
    obtain ⟨hs,ho⟩ := Finset.mem_inter.mp hr
    obtain ⟨ha,hcontains⟩ := report.earlyFlightRowStock_contains_start origin B C hCB hface j
      (start u) (henv u) r hs
    refine ⟨_,Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨ho,ha.trans (haxis u)⟩,rfl⟩,?_⟩
    exact hsite u ▸ hcontains
  refine (Finset.sum_le_sum (g := fun u => if ∃ line ∈ listed,
    line.Contains (probePlaneStart frame offset u) then 1/(B : ℝ)^2 else 0) fun u _ => ?_).trans ?_
  · by_cases hu : Disjoint (report.flightRowStock C (start u)) old
    · simp only [if_pos hu,mul_zero]
      split <;> positivity
    · simp [hu,hsub u hu]
  · rw [← Finset.sum_filter]
    have h := probePlaneStart_old_rows_mass_le frame offset listed hl hB
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le old _))

end LorentzMirror.Retention.ClippedUnionExterior
