module

public import Lorentz.Transport.ContactSourceFiber
public import Lorentz.Transport.ChosenCircuitDrift

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j
local notation "Exposure" => ExposureOutcome I

/-- Recombine source scores that additionally inspect the two physical
clock vectors. The padded field, clocks and physical active mask all
come from the same full exposure outcome. -/
theorem chosenCompleted_clocks_lintegral_insertionAtoms (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (f : (input.sites → Pairing) × SquareSample (square input.anchor (energyRadius n j)) × (I ⊕ I → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    let inside := square input.anchor (energyRadius n j)
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j)
      (startTime q hq n j) s (alpha q hq n j)
    (∫⁻ o, f (o.1,sample o,o.2.2) ∂μ) = ∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), f (a.field,chosenInsertionAtomSample input s a t,t)
          ∂clockLaw (Center q hq n j) := by
  intro inside μ sample
  let read (o : Exposure input.sites) := (o.1,sample o,o.2.2)
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hM) (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j)
  have hread : Measurable read := measurable_fst.prodMk (hsample.prodMk (measurable_snd.comp measurable_snd))
  have hlaw := insertionSampledLaw_completedOutputJoint input hs hM
  change (μ.map (insertionSampledOutcome (startTime q hq n j))).map read = μ.map read at hlaw
  change (∫⁻ o, f (read o) ∂μ) = _
  rw [← lintegral_map hf hread,← hlaw,lintegral_map hf hread]
  exact lintegral_insertionSampledLaw_atoms input.sites input.exterior input.tile q hq input.mass
    input.cap (startTime q hq n j) (f ∘ read) (hf.comp hread)

/-- The part of the actual in-band cost paid by retained returns.
The exceptional part is charged separately to local resampling boxes. -/
noncomputable def goodContactCircuitCharge (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ)
    (field : input.sites → Pairing) (sample : SquareSample (square input.anchor (energyRadius n j)))
    (clock : I ⊕ I → ℝ) : ℝ :=
  let ω := fill input.sites input.exterior field
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (moderate q hq n j)
  let inside := square input.anchor (energyRadius n j)
  ∑ tag ∈ (transportCircuits code inside sample.active ω cap).filter (fun tag ↦
    circuitInBin (circuitTrace ω tag) v ∧
      ¬ circuitHasBadContactBox input code s v count (field,fun _ ↦ none,clock) (circuitTrace ω tag)),
    circuitStarCharge (inside := inside) (active := sample.active) geo ω tag

/-- The exceptional-box selection depends on the original physical
field and clocks. The nomination is already accounted for by the
physical active mask when the charge is read. -/
theorem circuitHasBadContactBox_nomination_irrel (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (field : input.sites → Pairing) (nom nom' : I → Option Vertex)
    (clock : I ⊕ I → ℝ) (trace : List Dart) :
    circuitHasBadContactBox input code s v count (field,nom,clock) trace ↔
      circuitHasBadContactBox input code s v count (field,nom',clock) trace := by
  simp only [circuitHasBadContactBox,chosenContactException,Set.mem_union,Set.mem_ofPred_eq,Set.mem_iUnion]

/-- The actual good-circuit cost is measurable in the finite field and
energy record together with both clocks. -/
theorem measurable_goodContactCircuitCharge (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) :
    Measurable (fun p : (input.sites → Pairing) × SquareSample (square input.anchor (energyRadius n j)) ×
      (I ⊕ I → ℝ) ↦ goodContactCircuitCharge input code s v count p.1 p.2.1 p.2.2) := by
  let Cut := square input.anchor (energyRadius n j)
  let Keys := (input.sites → Pairing) × SquareSample Cut
  let Obs := (input.sites → Pairing) × SquareSample Cut × (I ⊕ I → ℝ)
  let key (p : Obs) : Keys := (p.1,p.2.1)
  let cost (x : Keys) (t : I ⊕ I → ℝ) := goodContactCircuitCharge input code s v count x.1 x.2 t
  have hKey : Measurable key := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hClock : Measurable (fun p : Obs ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hc (x : Keys) : Measurable (cost x) := by
    let ω := fill input.sites input.exterior x.1
    let active := x.2.active
    let cap := depthScoreCap (moderate q hq n j)
    let geo := energyGeometry q hq n input.anchor j
    let F := transportCircuits code Cut active ω cap
    let a : InsertionLawAtom input.tile input.sites := ⟨x.1,fun _ ↦ none,∅,fun _ _ ↦ rfl⟩
    let good (tag : Dart) (t : I ⊕ I → ℝ) := circuitInBin (circuitTrace ω tag) v ∧
      ¬ circuitHasBadContactBox input code s v count (a.chart t) (circuitTrace ω tag)
    have hg (tag : Dart) : MeasurableSet {t | good tag t} := by
      by_cases hBin : circuitInBin (circuitTrace ω tag) v
      · have hc : MeasurableSet {t | ¬ circuitHasBadContactBox input code s v count (a.chart t) (circuitTrace ω tag)} :=
          (measurableSet_circuitHasBadContactBox_atom input code s v count a (circuitTrace ω tag)).compl
        simpa only [good,hBin,true_and] using hc
      · simp [good,hBin]
    have hEq : cost x = fun t ↦ ∑ tag ∈ F,
        if good tag t then circuitStarCharge (inside := Cut) (active := active) geo ω tag else 0 := by
      funext t
      unfold cost goodContactCircuitCharge
      simp only [Finset.sum_filter]
      rfl
    rw [hEq]
    exact Finset.measurable_sum _ (fun tag _ ↦ measurable_const.ite (hg tag) measurable_const)
  have hEq : (fun p : Obs ↦ cost (key p) p.2.2) = fun p ↦
      ∑ x : Keys, if key p = x then cost x p.2.2 else 0 := by
    funext p
    rw [Finset.sum_eq_single (key p)]
    · rw [if_pos rfl]
    · intro x _ hx
      rw [if_neg hx.symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  change Measurable (fun p : Obs ↦ cost (key p) p.2.2)
  rw [hEq]
  exact Finset.measurable_sum _ (fun x _ ↦ (hc x).comp hClock |>.ite (hKey (measurableSet_singleton x)) measurable_const)

/-- The good part of the actual bin is the source-atom expectation of
its physical accumulating circuit charge. -/
theorem chosenGoodCircuit_lintegral_insertionAtoms (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (hs : startTime q hq n j ≤ s)
    (hM : 0 < moderate q hq n j) :
    let inside := square input.anchor (energyRadius n j)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j)
      (startTime q hq n j) s (alpha q hq n j)
    (∫⁻ o, ENNReal.ofReal (goodContactCircuitCharge input code s v count o.1 (sample o) o.2.2)
        ∂finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap) =
      ∑ a : InsertionLawAtom input.tile input.sites,
        insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
          ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal
            (goodContactCircuitCharge input code s v count a.field (chosenInsertionAtomSample input s a t) t)
              ∂clockLaw I :=
  chosenCompleted_clocks_lintegral_insertionAtoms input hs hM _ (Measurable.ennreal_ofReal
    (measurable_goodContactCircuitCharge input code s v count))

set_option maxHeartbeats 600000 in
/-- Exact decomposition of the bin integrand on the actual exposure.
Both terms charge the same physical graph and the same active mask. -/
theorem chosenCircuitBin_integrand_eq_good_add_bad (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (o : Exposure input.sites) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let ω := fill input.sites input.exterior o.1
    let cap := depthScoreCap (moderate q hq n j)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j) o
    (∑ tag ∈ (transportCircuits code inside sample.active ω cap).filter (fun tag ↦ circuitInBin (circuitTrace ω tag) v),
      circuitStarCharge (inside := inside) (active := sample.active) geo ω tag) =
      goodContactCircuitCharge input code s v count o.1 sample o.2.2 +
        badContactCircuitCharge input code s v count o := by
  classical
  intro inside geo ω cap sample
  let tags := transportCircuits code inside sample.active ω cap
  let scale (tag : Dart) := circuitInBin (circuitTrace ω tag) v
  let bin := tags.filter scale
  let Bad (tag : Dart) := circuitHasBadContactBox input code s v count o (circuitTrace ω tag)
  let score (tag : Dart) := circuitStarCharge (inside := inside) (active := sample.active) geo ω tag
  have hg : goodContactCircuitCharge input code s v count o.1 sample o.2.2 =
      ∑ tag ∈ bin.filter (fun tag ↦ ¬ Bad tag), score tag := by
    change (∑ tag ∈ tags.filter (fun tag ↦ scale tag ∧
      ¬ circuitHasBadContactBox input code s v count (o.1,fun _ ↦ none,o.2.2) (circuitTrace ω tag)), score tag) = _
    rw [Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    apply Finset.filter_congr
    intro tag _
    exact and_congr_right fun _ ↦
      (circuitHasBadContactBox_nomination_irrel input code s v count o.1 _ o.2.1 o.2.2 _).not
  have hb : badContactCircuitCharge input code s v count o =
      ∑ tag ∈ bin.filter Bad, score tag := by
    let η := sample.field input.exterior
    have hEq (x : Vertex) (hx : x ∈ inside) : ω x = η x :=
      (SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ o hx).symm
    have hTags : transportCircuits code inside sample.active η cap = tags :=
      transportCircuits_eq_of_inside_agree hEq code cap
    have hTrace (d : Dart) (hd : d ∈ tags) : circuitTrace η d = circuitTrace ω d :=
      (circuitTrace_eq_of_inside_agree hEq (Finset.mem_filter.mp hd).2.1.1 (Finset.mem_filter.mp hd).2.2.1).2
    change (∑ tag ∈ (transportCircuits code inside sample.active η cap).filter (fun tag ↦
      circuitInBin (circuitTrace η tag) v ∧ circuitHasBadContactBox input code s v count o (circuitTrace η tag)),
      ∑ y ∈ (Finset.univ : Finset (Active inside sample.active)).filter
        (fun y ↦ y.val ∈ circuitActiveHeads sample.active (circuitTrace η tag)), H geo η y) =
      ∑ tag ∈ (tags.filter scale).filter Bad, score tag
    rw [hTags,Finset.filter_filter]
    apply Finset.sum_congr (Finset.filter_congr (fun tag ht ↦ by rw [hTrace tag ht]))
    intro tag ht
    rw [hTrace tag (Finset.mem_filter.mp ht).1,Finset.sum_filter]
    unfold score circuitStarCharge
    apply Finset.sum_congr rfl
    intro y _
    rw [outputEnergy_H_eq_of_visible (fun x hx ↦ hEq x (Finset.mem_sdiff.mp hx).1) geo y]
  change (∑ tag ∈ bin, score tag) = _
  rw [hg,hb,add_comm]
  exact (Finset.sum_filter_add_sum_filter_not bin Bad score).symm

end Lorentz.Transport
