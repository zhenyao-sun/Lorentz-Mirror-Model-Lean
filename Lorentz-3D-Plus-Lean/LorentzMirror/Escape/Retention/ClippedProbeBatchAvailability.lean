import LorentzMirror.Escape.Retention.ClippedProbeBatchRecord
import LorentzMirror.Escape.Retention.ClippedProbeAvailabilityScale

namespace LorentzMirror.Retention.ClippedUnionExterior

open LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem batchRows_eq_fiber (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) {M : ℕ} (hM : 0 < M)
    (tape : ↥starts → PriorProbeRun report (report.batchMarks η starts M) (M-1))
    (htape : ∀ x (t : Fin (M-1+1)),
      (report.clippedQueryStep (fun z => (η z).2))^[t.val] (some x.val) = some ((tape x).arrival t))
    (j : I) :
    report.batchRows η starts M j =
      (Finset.univ.biUnion fun x : ↥starts => (tape x).usedRows report).filter fun r => r.box = j := by
  ext r
  simp only [batchRows,batchPrior,Finset.mem_filter,Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,
    true_and,PriorProbeRun.usedRows]
  constructor
  · rintro ⟨a,⟨ha,hj⟩,hr⟩
    obtain ⟨x,hx,t,ht,he⟩ := (report.mem_batchArrivals η starts M a).mp ha
    let v : Fin (M-1+1) := ⟨t,by omega⟩
    have hh : (tape ⟨x,hx⟩).arrival v = a := Option.some.inj ((htape ⟨x,hx⟩ v).symm.trans he)
    refine ⟨⟨⟨x,hx⟩,v,?_⟩,?_⟩
    · rwa [hh]
    · rw [← hr]
      exact hj
  · rintro ⟨⟨x,t,hr⟩,hj⟩
    refine ⟨(tape x).arrival t,⟨?_,?_⟩,hr⟩
    · refine (report.mem_batchArrivals η starts M _).mpr ⟨x.val,x.property,t.val,?_,htape x t⟩
      have := t.isLt
      omega
    · rw [← hr] at hj
      exact hj

/-- On every successful-record state below the marked-abort threshold,
the actual next probe has at least half of the boxes available. -/
theorem batchAvailable_card (η : MarkedEnvironment d)
    (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (starts : Finset (FlightVelocity width)) {M W L : ℕ} (hM : 0 < M) (hWpos : 0 < W)
    (hW : ∀ j i, W ≤ width j i)
    (hlive : ∀ x ∈ starts, (report.clippedQueryStep (fun z => (η z).2))^[M-1] (some x) ≠ none)
    (hbudget : 2*(( (report.batchMarks η starts M).card*(2*d)+2*starts.card)*W+starts.card*M) ≤
      L*Fintype.card I*W) :
    Fintype.card I ≤ 2*(report.batchAvailable η starts M L).card := by
  let marks := report.batchMarks η starts M
  have hoff (x : ↥starts) (t : ℕ) (ht : t < M-1) (a : FlightVelocity width)
      (ha : (report.clippedQueryStep (fun z => (η z).2))^[t] (some x.val) = some a)
      (hm : a.1 ∉ marks) : (η (boundaryPhysicalState lower positive a).1).2 = Matching.straight d := by
    apply hblank
    cases hf : (η (boundaryPhysicalState lower positive a).1).1
    · rfl
    · exfalso
      apply hm
      have hq : a ∈ report.batchArrivals η starts M :=
        (report.mem_batchArrivals η starts M a).mpr ⟨x.val,x.property,t,by omega,ha⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,hq,rfl⟩,hf⟩
  have htape (x : ↥starts) := report.priorProbeRun_of_actual_queries
    (fun z => (η z).2) marks x.val (M-1) (hoff x) (hlive x.val x.property)
  choose tape htrace using htape
  let all : Finset ↥starts := Finset.univ
  have hb :
      2*((marks.card*(2*d)+2*all.card)*W+∑ i ∈ all,(M-1+1)) ≤ L*Fintype.card I*W := by
    have hclock : M-1+1 = M := by omega
    simpa [all,marks,hclock,mul_comm] using hbudget
  have hhalf := PriorProbeRun.combined_available_boxes report marks all (fun _ => M-1)
    tape W L hWpos hW hb
  refine hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro j hj
  have hh := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [report.batchRows_eq_fiber η starts hM tape htrace]
  exact hh

end LorentzMirror.Retention.ClippedUnionExterior
