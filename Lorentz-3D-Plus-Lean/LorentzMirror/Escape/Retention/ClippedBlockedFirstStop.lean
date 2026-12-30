import LorentzMirror.Escape.Retention.ClippedBlockedSource
import LorentzMirror.Escape.Retention.ClippedPhysicalPrefixCover

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Row failure on the actual live word while its separate long-run
and turn-count tests still pass. -/
def clippedPaidRowFault (C F : ℕ) (x : FlightVelocity width)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j))) (h : List (Port d)) : Prop :=
  ∃ complete trailing y,
    report.LiveFlightTape x h.reverse complete trailing y ∧ complete.length ≤ F ∧
    (∀ r ∈ complete, r.straightLength < C ∧ r.departure.1 ≠ r.arrival.2.1) ∧
    report.ProtectedRowFault C rows sites none x h.reverse

theorem probePayoff_mono_nonnegative {A : Type*} [Fintype A]
    {K K' : List A → A → ℝ} (hK : ∀ h a, 0 ≤ K h a)
    (hle : ∀ h a, K h a ≤ K' h a)
    {reward : List A → ℝ} (hr : ∀ h, 0 ≤ reward h)
    (n : ℕ) (h : List A) : probePayoff K reward n h ≤ probePayoff K' reward n h := by
  have hK' (h) (a) := (hK h a).trans (hle h a)
  have hnonnegative (n : ℕ) (h : List A) : 0 ≤ probePayoff K reward n h := by
    induction n generalizing h with
    | zero => exact hr h
    | succ n ih => exact Finset.sum_nonneg fun a _ => mul_nonneg (hK _ _) (ih _)
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
      exact Finset.sum_le_sum fun a _ => mul_le_mul (hle _ _) (ih _) (hnonnegative n _) (hK' _ _)

/-- All first-unsafe row failures passing the separate count tests
are paid at their earlier blocked departures, under the actual
physical fresh kernel. The estimate remains valid when any
additional tests can stop the probe earlier. -/
theorem comparisonFirstStop_paid_row_le
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F M : ℕ) (hC : ∀ j i, C+1 ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j)))
    (hinit : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites))
    (stop : List (Port d) → Prop)
    (hstop : ∀ h, report.clippedPaidRowFault C F x rows sites h → stop h) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let K := probeSafeKernel P stop
    (∑ j ∈ Finset.range M, probePayoff K (fun h =>
      @ite ℝ (report.clippedPaidRowFault C F x rows sites h) (Classical.propDecidable _) 1 0) j []) ≤
      (F : ℝ)*(6*((((rows ∪ markedCanonicalRows sites).card)+(F+1)*(d+2) : ℕ) : ℝ)*
        freshTransverseProb d p) := by
  intro physical start P K
  let rowStop := report.clippedPaidRowFault C F x rows sites
  let S := (Finset.range F).biUnion (report.physicalBlockedFamily C (C+1) F M x
    (rows ∪ markedCanonicalRows sites))
  have hphys := report.comparisonFirstStop_le_physical_prefixCover physical hp x rowStop M S
  have hcover (w : List (Port d)) (hw : w.length < M) (_ : 0 < probePrefixMass P [] w)
      (hbad : rowStop w.reverse) : ∃ u ∈ S, u <+: w := by
    obtain ⟨complete,trailing,y,ht,hcount,hc,hbad⟩ := hbad
    rw [List.reverse_reverse] at ht hbad
    exact LiveFlightTape.blocked_prefix_mem report C F M ht hw.le
      (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2) hcount rows sites hinit hbad
  have hlive (w : List (Port d)) (hw : w ∈ S) : ∃ y, report.exteriorLinks.wordArrival w x = some y := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨wit⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨_,PhysicalBlockedWord.live report wit⟩
  have hmono (h : List (Port d)) (a : Port d) : K h a ≤ probeSafeKernel P rowStop h a := by
    by_cases hs : stop h
    · have hnon := physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
      by_cases hr : rowStop h <;> simp [K,probeSafeKernel,hs,hr,hnon,P]
    · have hr : ¬rowStop h := fun h => hs (hstop _ h)
      simp [K,probeSafeKernel,hs,hr]
  have hnon (h : List (Port d)) (a : Port d) : 0 ≤ K h a := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
  refine (Finset.sum_le_sum (fun j _ =>
    probePayoff_mono_nonnegative hnon hmono (fun h => by split <;> norm_num) j [])).trans ?_
  exact (hphys hlive hcover).trans
    (report.physicalBlockedFamily_union_mass_le hd hp C (C+1) F M
      (fun j i => (Nat.le_succ C).trans (hC j i)) hC hrev x _)

end LorentzMirror.Retention.ClippedUnionExterior
