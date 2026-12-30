import LorentzMirror.Escape.Retention.ClippedSelectionStop
import LorentzMirror.Escape.Retention.ClippedLateFaultSource

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory
open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

noncomputable def clippedOneProbeExtra {k : ℕ}
    (C F N R : ℕ) (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d)
    (known : Finset (Site d)) (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j))) :
    List (Port d) → Prop :=
  let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
  report.clippedProbeRecordStop C (F+1) x known prior rows fun h =>
    report.protectedProbeReject C F x rows sites h ∨ report.clippedPaidRowFault C F x rows sites h ∨
      report.clippedSelectionReward physical desired N R x h = 1

noncomputable def clippedOneProbeResidual
    (x : FlightVelocity width) (known : Finset (Site d)) (record : known → Matching d)
    (prior : Finset (FlightVelocity width)) (h : List (Port d)) : Prop :=
  let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
  let start := some (x.1,x.2.opposite)
  physicalProbeUnsafeCost report.exteriorLinks physical start known record h = 1 ∨
    ∃ a, (physicalProbeReplay report.exteriorLinks physical start h).2 = some a ∧
      physical a.1 ∈ known ∧ ¬∃ u ∈ prior, physical u.1 = physical a.1

private theorem probePayoff_pointwise_le {A : Type*} [Fintype A]
    (K : List A → A → ℝ) (hK : ∀ h a, 0 ≤ K h a) (f g : List A → ℝ)
    (hfg : ∀ h, f h ≤ g h) (n : ℕ) (h : List A) :
    probePayoff K f n h ≤ probePayoff K g n h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih => exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hK _ _)

/-- After the protected tape, row and clock bounds, only the
physical old-site and past-turn residual remains in the actual
conditional probe comparison. The selection uses the original
clock and the normalized survivor transfer can be applied. -/
theorem clippedConditionalOneProbe_le
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F M : ℕ) (hC0 : 0 < C) (hC : ∀ j i, C+1 ≤ width j i)
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (x : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    {k : ℕ} (desired : Fin (k+1) ↪ Fin d) (N R : ℕ) (hR : R ≤ B)
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (hold : ∀ u ∈ prior, ClippedProbeRow.canonicalOfPort u ∈ rows)
    (hinit : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites)) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p (some start)
    let extra := report.clippedOneProbeExtra C F (N+1) R x desired known prior rows sites
    let stop h := physicalProbeUnsafeCost report.exteriorLinks physical (some start) known record h = 1 ∨ extra h
    let K := probeSafeKernel P stop
    let reward h := if (physicalProbeReplay report.exteriorLinks physical (some start) h).2 ≠ none then (1 : ℝ) else 0
    let t := freshTransverseProb d p
    let L := (rows ∪ markedCanonicalRows sites).card
    (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives report.exteriorLinks physical ω M start}).toReal ≤
      probePayoff K reward M [] +
      (M : ℝ)*(Real.exp (t*(M : ℝ))/(2 : ℝ)^(F+1) + (M : ℝ)*(1-t)^C) +
      2*((F : ℝ)*(6*((L+(F+1)*(d+2) : ℕ) : ℝ)*t)) +
      ((2 : ℝ)^(N+1) * Real.exp (-(t*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N) +
      p*((2*(F+1)*(rows.card+2*(F+1))+1 : ℕ) : ℝ) +
      ∑ n ∈ Finset.range M, probePayoff K (fun h =>
        @ite ℝ (report.clippedOneProbeResidual x known record prior h ∧
          ¬report.protectedProbeReject C F x rows sites h) (Classical.propDecidable _) 1 0) n [] := by
  intro physical start P extra stop K reward t L
  let other h := report.protectedProbeReject C F x rows sites h ∨
    report.clippedPaidRowFault C F x rows sites h ∨
    report.clippedSelectionReward physical desired (N+1) R x h = 1
  let reject h := if report.protectedProbeReject C F x rows sites h then (1 : ℝ) else 0
  let row h := if report.clippedPaidRowFault C F x rows sites h then (1 : ℝ) else 0
  let sel := report.clippedSelectionReward physical desired (N+1) R x
  let resid h := @ite ℝ (report.clippedOneProbeResidual x known record prior h ∧
    ¬report.protectedProbeReject C F x rows sites h) (Classical.propDecidable _) 1 0
  have hstop (h : List (Port d)) (hr : report.clippedPaidRowFault C F x rows sites h) : stop h :=
    Or.inr (Or.inl (Or.inr (Or.inl hr)))
  have hK (h : List (Port d)) (b : Port d) : 0 ≤ K h b := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp (some start) h b
  have hclass (h : List (Port d)) : (@ite ℝ (stop h) (Classical.propDecidable _) 1 0) ≤
      reject h+row h+sel h+resid h := by
    have hn₁ : 0 ≤ reject h := by unfold reject; split <;> norm_num
    have hn₂ : 0 ≤ row h := by unfold row; split <;> norm_num
    have hn₃ : 0 ≤ sel h := by unfold sel clippedSelectionReward; split <;> norm_num
    have hn₄ : 0 ≤ resid h := by unfold resid; split <;> norm_num
    by_cases hs : stop h
    · have hf : report.protectedProbeReject C F x rows sites h ∨
          report.clippedPaidRowFault C F x rows sites h ∨ sel h = 1 ∨
          report.clippedOneProbeResidual x known record prior h := by
        rcases hs with hbad | hex
        · exact Or.inr (Or.inr (Or.inr (Or.inl hbad)))
        · rcases hex with htest | ⟨a,ha,hnoguard | huncovered⟩
          · rcases htest with hr | ht | hw
            · exact Or.inl hr
            · exact Or.inr (Or.inl ht)
            · exact Or.inr (Or.inr (Or.inl hw))
          · left
            let y := (a.1,a.2.opposite)
            have hy : report.exteriorLinks.wordArrival h.reverse x = some y := by
              have hre := (report.comparisonReplay_eq_wordVisits physical x h).1
              change (physicalProbeReplay report.exteriorLinks physical (some start) h).2.map _ = _ at hre
              rw [ha,Option.map_some] at hre
              exact hre.symm
            refine ⟨y,hy,?_⟩
            rintro ⟨complete,f,hf,ht⟩
            exact hnoguard ⟨f,hf,TurnProtectedTape.guarded report ht⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,ha,huncovered⟩)))
      rw [ite_eq_left hs]
      rcases hf with hr | hr | hr | hr
      · have he : reject h = 1 := by simp [reject,hr]
        linarith
      · have he : row h = 1 := by simp [row,hr]
        linarith
      · linarith
      · by_cases hp : report.protectedProbeReject C F x rows sites h
        · have he : reject h = 1 := by simp [reject,hp]
          linarith
        · have he : resid h = 1 := by simp [resid,hr,hp]
          linarith
    · rw [ite_eq_right hs]
      positivity
  have hadd (f g : List (Port d) → ℝ) (n : ℕ) (h : List (Port d)) :
      probePayoff K (fun h => f h+g h) n h = probePayoff K f n h+probePayoff K g n h := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih => simp [probePayoff,ih,mul_add,Finset.sum_add_distrib]
  have hsplit : (∑ n ∈ Finset.range M, probePayoff K (fun h =>
      @ite ℝ (stop h) (Classical.propDecidable _) 1 0) n []) ≤
      (∑ n ∈ Finset.range M, probePayoff K reject n []) +
      (∑ n ∈ Finset.range M, probePayoff K row n []) +
      (∑ n ∈ Finset.range M, probePayoff K sel n []) +
      ∑ n ∈ Finset.range M, probePayoff K resid n [] := by
    have hb := Finset.sum_le_sum (s := Finset.range M) fun n _ =>
      probePayoff_pointwise_le K hK (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 1 0)
        (fun h => reject h+row h+sel h+resid h) hclass n []
    simpa only [hadd,Finset.sum_add_distrib] using hb
  have hpr := report.comparisonProtectedReject_prefix_cost_le hd hp C F M hC0 hC hrev x rows sites hinit stop hstop
  have hrow := report.comparisonFirstStop_paid_row_le hd hp C F M hC hrev x rows sites hinit stop hstop
  have hsel := report.comparisonSelection_prefix_cost_le physical origin B hface hd hp j x hx
    desired N R M hR stop
  have hf := report.clippedConditionalSurvival_le_first_record_failure hgeom hlink C
    (fun j i => (Nat.le_succ C).trans (hC j i)) (F+1) hp x known record hpos prior rows hold other M
  change _ ≤ probePayoff K reward M [] +
      (∑ n ∈ Finset.range M, probePayoff K (fun h =>
        @ite ℝ (stop h) (Classical.propDecidable _) 1 0) n []) +
      p*((2*(F+1)*(rows.card+2*(F+1))+1 : ℕ) : ℝ) at hf
  change (∑ n ∈ Finset.range M, probePayoff K reject n []) ≤ _ at hpr
  change (∑ n ∈ Finset.range M, probePayoff K row n []) ≤ _ at hrow
  change (∑ n ∈ Finset.range M, probePayoff K sel n []) ≤ _ at hsel
  change _ ≤ _ + (∑ n ∈ Finset.range M, probePayoff K resid n [])
  linarith only [hf,hsplit,hpr,hrow,hsel]

end LorentzMirror.Retention.ClippedUnionExterior
