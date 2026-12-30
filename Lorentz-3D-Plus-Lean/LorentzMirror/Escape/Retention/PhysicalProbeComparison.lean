import LorentzMirror.Escape.Retention.PhysicalFrozenProbeWords
import LorentzMirror.Escape.Retention.ProbeFirstUnsafe

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory BigOperators

variable {d : ℕ} {ι : Type*}

/-- Replay a history in reverse chronological storage order, keeping
both the live labeled arrival and its physical departure pins. -/
noncomputable def physicalProbeReplay (L : ExteriorLinks ι d) (physical : ι → Site d)
    (start : Option (ι × Port d)) :
    List (Port d) → List (ProbeAnswer d) × Option (ι × Port d)
  | [] => ([],start)
  | b::h =>
      let prev := physicalProbeReplay L physical start h
      prev.2.elim prev fun a =>
        ((((physical a.1,a.2),b)::prev.1),L.move (a.1,b))

noncomputable def physicalProbeFreshKernel (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (h : List (Port d)) (b : Port d) : ℝ :=
  (physicalProbeReplay L physical start h).2.elim 0 fun a => freshScatter p a.2 b

noncomputable def physicalProbeFrozenKernel (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (h : List (Port d)) (b : Port d) : ℝ :=
  let prev := physicalProbeReplay L physical start h
  prev.2.elim 0 fun a =>
    let posterior := ((environmentLaw d p)[|probePriorEvent known record prev.1]).map
      (fun ω : Environment d => ω (physical a.1))
    probeDepartureVector posterior a.2 b

def unsafeProbeSite (known : Finset (Site d)) (record : known → Matching d)
    (answers : List (ProbeAnswer d)) (x : Site d) : Prop :=
  (∃ hx : x ∈ known, record ⟨x,hx⟩ ≠ Matching.straight d) ∨
    ∃ q ∈ answers, q.1.1 = x ∧ q.2 ≠ q.1.2.opposite

/-- Charge an already disclosed nonblank site or a previously
observed transverse turn when the actual next query reaches it. -/
noncomputable def physicalProbeUnsafeCost (L : ExteriorLinks ι d) (physical : ι → Site d)
    (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (h : List (Port d)) : ℝ :=
  let prev := physicalProbeReplay L physical start h
  prev.2.elim 0 fun a => if unsafeProbeSite known record prev.1 (physical a.1) then 1 else 0

/-- Safe repeated straight or known blank queries pay a single p
charge. Untouched queries have equal frozen and fresh weights. -/
noncomputable def physicalProbeRepeatCost (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (h : List (Port d)) : ℝ :=
  let prev := physicalProbeReplay L physical start h
  prev.2.elim 0 fun a =>
    let x := physical a.1
    if ¬unsafeProbeSite known record prev.1 x ∧ (x ∈ known ∨ ∃ q ∈ prev.1, q.1.1 = x)
    then p else 0

private theorem physicalReplay_posterior_sum_le (p : ℝ) (known : Finset (Site d))
    (record : known → Matching d) (answers : List (ProbeAnswer d)) (x : Site d) (a : Port d) :
    let posterior := ((environmentLaw d p)[|probePriorEvent known record answers]).map
      (fun ω : Environment d => ω x)
    (∑ b, probeDepartureVector posterior a b) ≤ 1 := by
  intro posterior
  by_cases hp : environmentLaw d p (probePriorEvent known record answers) = 0
  · have hz : posterior = 0 := by
      simp only [posterior,cond_eq_zero_of_meas_eq_zero hp,Measure.map_zero]
    simp [hz,probeDepartureVector]
  · let μ := (environmentLaw d p)[|probePriorEvent known record answers]
    haveI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp
    haveI : IsProbabilityMeasure posterior := ⟨by
      change (μ.map (fun ω : Environment d => ω x)) Set.univ = 1
      rw [Measure.map_apply (measurable_pi_apply x) MeasurableSet.univ]
      simp⟩
    exact (probeDepartureVector_sum posterior a).le

/-- Actual pointwise discrepancy for the replayed physical query.
Unsafe and safe-repeat prefix charges have their original weights. -/
theorem physicalProbeKernel_discrepancy_le (L : ExteriorLinks ι d) (physical : ι → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (start : Option (ι × Port d))
    (known : Finset (Site d)) (record : known → Matching d) (h : List (Port d)) :
    (∑ b, max (physicalProbeFrozenKernel L physical p start known record h b -
      physicalProbeFreshKernel L physical p start h b) 0) ≤
      physicalProbeRepeatCost L physical p start known record h +
        physicalProbeUnsafeCost L physical start known record h := by
  unfold physicalProbeFrozenKernel physicalProbeFreshKernel physicalProbeRepeatCost physicalProbeUnsafeCost
  let prev := physicalProbeReplay L physical start h
  change (∑ b, max (_ : ℝ) 0) ≤ _
  cases he : prev.2 with
  | none => simp [prev] at he; simp [he]
  | some a =>
      have he' : (physicalProbeReplay L physical start h).2 = some a := he
      simp only [he',Option.elim_some]
      let x := physical a.1
      let posterior := ((environmentLaw d p)[|probePriorEvent known record prev.1]).map
        (fun ω : Environment d => ω x)
      change (∑ b, max (probeDepartureVector posterior a.2 b - freshScatter p a.2 b) 0) ≤ _
      by_cases hu : unsafeProbeSite known record prev.1 x
      · have hu' : unsafeProbeSite known record (physicalProbeReplay L physical start h).1 (physical a.1) := hu
        simp only [hu',not_true_eq_false,false_and,ite_false,ite_true,zero_add]
        refine (Finset.sum_le_sum (g := probeDepartureVector posterior a.2) fun b _ => ?_).trans
          (physicalReplay_posterior_sum_le p known record prev.1 x a.2)
        exact max_le (sub_le_self _ (freshScatter_nonneg hp _ _)) ENNReal.toReal_nonneg
      · have hu' : ¬unsafeProbeSite known record (physicalProbeReplay L physical start h).1 (physical a.1) := hu
        simp only [hu',not_false_eq_true,true_and,ite_false,add_zero]
        by_cases hm : environmentLaw d p (probePriorEvent known record prev.1) = 0
        · have hz : posterior = 0 := by simp [posterior,cond_eq_zero_of_meas_eq_zero hm]
          have hmax (b : Port d) : max (probeDepartureVector posterior a.2 b - freshScatter p a.2 b) 0 = 0 := by
            simp only [hz,probeDepartureVector,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero,zero_sub]
            exact max_eq_right (neg_nonpos.mpr (freshScatter_nonneg hp _ _))
          simp only [hmax,Finset.sum_const_zero]
          split
          · exact hp.1
          · exact le_rfl
        · exact probePriorEvent_safe_discrepancy_le hp known record prev.1 x a.2
            (fun hx => Classical.not_not.mp (fun hn => hu (Or.inl ⟨hx,hn⟩)))
            (fun q hq heq => Classical.not_not.mp (fun hn => hu (Or.inr ⟨q,hq,heq,hn⟩))) hm

theorem physicalProbeFrozenKernel_nonneg (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (h : List (Port d)) (b : Port d) :
    0 ≤ physicalProbeFrozenKernel L physical p start known record h b := by
  unfold physicalProbeFrozenKernel
  cases he : (physicalProbeReplay L physical start h).2 with
  | none => simp [he]
  | some a =>
      simp only [he,Option.elim_some]
      exact ENNReal.toReal_nonneg

theorem physicalProbeFrozenKernel_sum_le (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (h : List (Port d)) :
    (∑ b, physicalProbeFrozenKernel L physical p start known record h b) ≤ 1 := by
  unfold physicalProbeFrozenKernel
  cases he : (physicalProbeReplay L physical start h).2 with
  | none => simp [he]
  | some a =>
      simp only [he,Option.elim_some]
      exact physicalReplay_posterior_sum_le p known record
        (physicalProbeReplay L physical start h).1 (physical a.1) a.2

theorem physicalProbeFreshKernel_nonneg (L : ExteriorLinks ι d) (physical : ι → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (start : Option (ι × Port d)) (h : List (Port d)) (b : Port d) :
    0 ≤ physicalProbeFreshKernel L physical p start h b := by
  unfold physicalProbeFreshKernel
  cases he : (physicalProbeReplay L physical start h).2 with
  | none => simp [he]
  | some a => exact freshScatter_nonneg hp _ _

/-- Actual physical fixed-exterior comparison. The two sums are
unconditioned prefix costs under the fresh kernel, including
paths that would already have disagreed with the frozen probe. -/
theorem physicalProbePayoff_le_fresh_add_charges (L : ExteriorLinks ι d) (physical : ι → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (start : Option (ι × Port d))
    (known : Finset (Site d)) (record : known → Matching d)
    (reward : List (Port d) → ℝ) (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let F := physicalProbeFrozenKernel L physical p start known record
    let P := physicalProbeFreshKernel L physical p start
    let repeatCost := physicalProbeRepeatCost L physical p start known record
    let unsafeCost := physicalProbeUnsafeCost L physical start known record
    probePayoff F reward n [] ≤ probePayoff P reward n [] +
      ∑ j ∈ Finset.range n, probePayoff P (fun h => repeatCost h + unsafeCost h) j [] := by
  intro F P repeatCost unsafeCost
  have h := probePayoff_le_fresh_add_charge F P reward (fun h => repeatCost h + unsafeCost h)
    (physicalProbeFrozenKernel_nonneg L physical p start known record)
    (physicalProbeFrozenKernel_sum_le L physical p start known record)
    (physicalProbeFreshKernel_nonneg L physical hp start) hr
    (physicalProbeKernel_discrepancy_le L physical hp start known record) n []
  rwa [probeCharge_eq_sum_prefix] at h

/-- Charge the first unsafe query under the actual fresh physical
kernel. The extra test covers geometric or clock exclusions. Safe
prefixes still pay only for known blank or straight-only repeats. -/
theorem physicalProbePayoff_le_firstUnsafe (L : ExteriorLinks ι d) (physical : ι → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (start : Option (ι × Port d))
    (known : Finset (Site d)) (record : known → Matching d)
    (extra : List (Port d) → Prop) (reward : List (Port d) → ℝ)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let F := physicalProbeFrozenKernel L physical p start known record
    let P := physicalProbeFreshKernel L physical p start
    let repeatCost := physicalProbeRepeatCost L physical p start known record
    let stop h := physicalProbeUnsafeCost L physical start known record h = 1 ∨ extra h
    let S := probeSafeKernel P stop
    probePayoff F reward n [] ≤ probePayoff S reward n [] +
      (∑ j ∈ Finset.range n, probePayoff S (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 1 0) j []) +
      ∑ j ∈ Finset.range n, probePayoff S (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 0 (repeatCost h)) j [] := by
  intro F P repeatCost stop S
  apply probePayoff_le_fresh_firstUnsafe F P stop reward repeatCost
    (physicalProbeFrozenKernel_nonneg L physical p start known record)
    (physicalProbeFrozenKernel_sum_le L physical p start known record)
    (physicalProbeFreshKernel_nonneg L physical hp start) hr
  intro h hh
  have he : physicalProbeUnsafeCost L physical start known record h = 0 := by
    unfold physicalProbeUnsafeCost
    cases hx : (physicalProbeReplay L physical start h).2 with
    | none => simp [hx]
    | some a =>
        simp only [hx,Option.elim_some]
        split
        · rename_i hu
          exfalso
          apply hh
          left
          simp [physicalProbeUnsafeCost,hx,hu]
        · rfl
  simpa only [he,add_zero] using physicalProbeKernel_discrepancy_le L physical hp start known record h

/-- The actual frozen kernel payoff is the finite sum over the
observed words, with stopped prefixes handled by the physical replay. -/
theorem physicalProbeFrozenPayoff_eq_word_sum (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (reward : List (Port d) → ℝ) (n : ℕ) (h : List (Port d)) :
    let prev := physicalProbeReplay L physical start h
    probePayoff (physicalProbeFrozenKernel L physical p start known record) reward n h =
      ∑ w : ProbeWords d n, frozenProbeWordWeight L physical p known record w.ports prev.1 prev.2 *
        reward (w.ports.reverse ++ h) := by
  intro prev
  induction n generalizing h with
  | zero =>
      simp only [probePayoff,ProbeWords.ports,frozenProbeWordWeight,List.reverse_nil,
        List.nil_append,one_mul]
      change reward h = ∑ _ : Unit, reward h
      simp
  | succ n ih =>
      change (∑ b : Port d, physicalProbeFrozenKernel L physical p start known record h b *
          probePayoff (physicalProbeFrozenKernel L physical p start known record) reward n (b::h)) =
        ∑ z : Port d × ProbeWords d n,
          frozenProbeWordWeight L physical p known record (z.1::z.2.ports)
            prev.1 prev.2 * reward ((z.1::z.2.ports).reverse ++ h)
      rw [Fintype.sum_prod_type (α₁ := Port d) (α₂ := ProbeWords d n)]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases he : prev.2 with
      | none =>
          unfold physicalProbeFrozenKernel
          change prev.2.elim _ _ * _ = _
          rw [he]
          simp [frozenProbeWordWeight]
      | some a =>
          have hre : physicalProbeReplay L physical start (b::h) =
              ((((physical a.1,a.2),b)::prev.1),L.move (a.1,b)) := by
            unfold physicalProbeReplay
            change prev.2.elim prev _ = _
            simp [he]
            rfl
          rw [ih]
          simp only [physicalProbeFrozenKernel,show (physicalProbeReplay L physical start h).2 = some a from he,
            Option.elim_some,hre,he,frozenProbeWordWeight,List.reverse_cons,List.append_assoc,
            List.singleton_append,Finset.mul_sum,mul_assoc]
          rfl

/-- Payoff of the frozen physical comparison kernel against the
original probability measure, with the full preceding record
accounted for as a joint event. -/
theorem physicalProbeFrozenPayoff_joint_mass (L : ExteriorLinks ι d) (physical : ι → Site d)
    (p : ℝ) (start : Option (ι × Port d)) (known : Finset (Site d)) (record : known → Matching d)
    (reward : List (Port d) → ℝ) (n : ℕ) :
    ((environmentLaw d p) (probePriorEvent known record [])).toReal *
      probePayoff (physicalProbeFrozenKernel L physical p start known record) reward n [] =
      ∑ w : ProbeWords d n,
        ((environmentLaw d p) (probePriorEvent known record [] ∩
          frozenProbeWordEvent L physical w.ports start)).toReal * reward w.ports.reverse := by
  rw [physicalProbeFrozenPayoff_eq_word_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [physicalProbeReplay,List.append_nil,← mul_assoc,frozenProbeWordWeight_joint_mass]

end LorentzMirror.Retention
