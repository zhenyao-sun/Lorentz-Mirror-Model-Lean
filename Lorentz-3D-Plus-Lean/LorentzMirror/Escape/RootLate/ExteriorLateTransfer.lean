import LorentzMirror.Escape.RootLate.FixedExteriorLateRoot
import LorentzMirror.Escape.Retention.MarkedLaw

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

def keptLateRoot (s : State d) (keep : Set (Site d)) (p : ℝ) : Set (MarkedEnvironment d) :=
  {η | let ω := matchingField η
    ∃ N, cutoff p < N ∧ stateAt ω s N = s ∧
      (∀ t, 0 < t → t < N → stateAt ω s t ≠ s) ∧
      ∀ t ≤ N, (stateAt ω s t).1 ∈ keep}

/-- Physical prefixes in a fixed domain only inspect matchings at
their visited sites. -/
theorem keptLateRoot_congr {η ξ : MarkedEnvironment d} (s : State d)
    (keep : Set (Site d)) (p : ℝ) (h : ∀ z ∈ keep, (η z).2 = (ξ z).2) :
    η ∈ keptLateRoot s keep p ↔ ξ ∈ keptLateRoot s keep p := by
  have transfer {a b : MarkedEnvironment d}
      (he : ∀ z ∈ keep, (a z).2 = (b z).2) (ha : a ∈ keptLateRoot s keep p) :
      b ∈ keptLateRoot s keep p := by
    obtain ⟨N,hN,hr,hf,hk⟩ := ha
    have eq (t : ℕ) (ht : t ≤ N) : stateAt (matchingField a) s t = stateAt (matchingField b) s t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [stateAt_succ,stateAt_succ,← ih (by omega)]
        have hsite := hk (t+1) ht
        rw [stateAt_succ] at hsite
        exact Prod.ext rfl (congrArg (fun m : Matching d => m (stateAt (matchingField a) s t).2.opposite)
          (he _ hsite))
    exact ⟨N,hN,(eq N le_rfl).symm.trans hr,
      fun t ht htN he => hf t ht htN ((eq t htN.le).trans he),
      fun t ht => congrArg Prod.fst (eq t ht) ▸ hk t ht⟩
  exact ⟨transfer h,transfer fun z hz => (h z hz).symm⟩

theorem fixedExteriorLateRoot_depends_inside (Q : LongRootBox d B) (p : ℝ)
    (η ξ : MarkedEnvironment d)
    (h : ∀ z ∈ gridRegion Q.low Q.sign B, η z = ξ z) :
    η ∈ fixedExteriorLateRoot Q p ↔ ξ ∈ fixedExteriorLateRoot Q p := by
  change rootExteriorSplice Q η ∈ keptLateRoot Q.root Q.keep p ↔
    rootExteriorSplice Q ξ ∈ keptLateRoot Q.root Q.keep p
  apply keptLateRoot_congr
  intro z _
  by_cases hz : z ∈ gridRegion Q.low Q.sign B
  · simp [rootExteriorSplice,hz,h z hz]
  · simp [rootExteriorSplice,hz]

/-- Conditioning on the original exterior matching report identifies
the kept physical late circuit with the fixed-exterior event used in
the linked estimate. The observer records a deterministic finite set
disjoint from the central cell. -/
theorem keptLateRoot_cond_exterior (Q : LongRootBox d B) (p : ℝ)
    (outside : Finset (Site d)) (hdis : Disjoint (gridRegion Q.low Q.sign B) outside)
    (hcover : ∀ z ∈ Q.keep, z ∈ gridRegion Q.low Q.sign B ∨ z ∈ outside)
    (report : outside → Matching d) (hagrees : ∀ z : outside, Q.exterior z.val = report z)
    (hpos : Coefficient.markedEnvironmentLaw d p
      ((fun η : MarkedEnvironment d => outside.restrict (matchingField η)) ⁻¹' {report}) ≠ 0) :
    (Coefficient.markedEnvironmentLaw d p)[keptLateRoot Q.root Q.keep p |
      (fun η : MarkedEnvironment d => outside.restrict (matchingField η)) ⁻¹' {report}] =
      Coefficient.markedEnvironmentLaw d p (fixedExteriorLateRoot Q p) := by
  let inside := gridRegion Q.low Q.sign B
  let μ := Coefficient.markedEnvironmentLaw d p
  let A := (fun η : MarkedEnvironment d => outside.restrict (matchingField η)) ⁻¹' {report}
  let X := {r : outside → MarkedSite d | ∀ z, (r z).2 = report z}
  let E := {r : inside → MarkedSite d |
    (fun z => if h : z ∈ inside then r ⟨z,h⟩ else (true,Q.exterior z)) ∈ fixedExteriorLateRoot Q p}
  have hE : MeasurableSet E := Set.toFinite E |>.measurableSet
  have hX : MeasurableSet X := Set.toFinite X |>.measurableSet
  have hA : A = outside.restrict ⁻¹' X := by
    ext η
    exact ⟨fun h z => congrFun h z,fun h => funext h⟩
  have hpre : fixedExteriorLateRoot Q p = inside.restrict ⁻¹' E := by
    ext η
    apply fixedExteriorLateRoot_depends_inside Q p
    intro z hz
    have hi : z ∈ inside := hz
    simp [hi,Finset.restrict]
  have hreplace : A ∩ keptLateRoot Q.root Q.keep p = A ∩ fixedExteriorLateRoot Q p := by
    ext η
    apply and_congr_right
    intro hη
    change η ∈ keptLateRoot Q.root Q.keep p ↔
      rootExteriorSplice Q η ∈ keptLateRoot Q.root Q.keep p
    apply keptLateRoot_congr
    intro z hz
    by_cases hi : z ∈ inside
    · simp [rootExteriorSplice,show z ∈ gridRegion Q.low Q.sign B from hi]
    · have ho : z ∈ outside := (hcover z hz).resolve_left hi
      have he : (η z).2 = report ⟨z,ho⟩ := congrFun hη ⟨z,ho⟩
      rw [show (rootExteriorSplice Q η z).2 = Q.exterior z by
        simp [rootExteriorSplice,show z ∉ gridRegion Q.low Q.sign B from hi]]
      exact he.trans (hagrees ⟨z,ho⟩).symm
  have hAm : MeasurableSet A := hA ▸ outside.measurable_restrict hX
  have hc := markedEnvironmentLaw_cond_exterior d p inside outside hdis X hX
    (show Retention.markedEnvironmentLaw d p _ ≠ 0 by
      change μ (outside.restrict ⁻¹' X) ≠ 0
      exact hA ▸ hpos)
  change (cond μ (outside.restrict ⁻¹' X)).map inside.restrict =
    Measure.pi (fun _ : inside => Coefficient.markedSiteLaw d p) at hc
  have hmap : μ.map inside.restrict = Measure.pi (fun _ : inside => Coefficient.markedSiteLaw d p) :=
    Measure.infinitePi_map_restrict _
  change μ[keptLateRoot Q.root Q.keep p | A] = μ (fixedExteriorLateRoot Q p)
  rw [cond_apply hAm,hreplace,← cond_apply hAm,hpre,
    ← Measure.map_apply inside.measurable_restrict hE,← Measure.map_apply inside.measurable_restrict hE,
    hA,hc,hmap]

end LorentzMirror.Escape.RootLate
