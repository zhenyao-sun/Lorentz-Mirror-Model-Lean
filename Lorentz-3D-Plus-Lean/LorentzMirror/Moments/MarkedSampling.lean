import LorentzMirror.Moments.Sampling
import LorentzMirror.Escape.Retention.MarkedLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {d : ℕ}

abbrev MarkedSample (sites : Finset (Site d)) := (x : sites) → Bool × Matching d

def markedBoxLaw (sites : Finset (Site d)) (p : ℝ) : Measure (MarkedSample sites) :=
  Measure.pi fun _ => Retention.markedSiteLaw d p

instance (sites : Finset (Site d)) (p : ℝ) : IsProbabilityMeasure (markedBoxLaw sites p) := by
  unfold markedBoxLaw
  infer_instance

def markedFiniteLaw (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    Measure (MarkedSample sites × CutSample sites) :=
  (markedBoxLaw sites p).prod (cutLaw sites rate)

/-- The finite marked law uses exactly the pinned site law after forgetting
marks, with the same independent cut field. -/
theorem markedFiniteLaw_map_forget (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    (markedFiniteLaw sites p rate).map
      (Prod.map (fun z : MarkedSample sites => fun x => (z x).2) id) =
      finiteLaw sites p rate := by
  have hm : Measurable (fun z : MarkedSample sites => fun x => (z x).2) :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  rw [markedFiniteLaw, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id,
    markedBoxLaw, Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
  simp [finiteLaw]

/-- Conditional on fixed cuts of positive mass, the full marked site field
still has its original finite product law. -/
theorem markedFiniteLaw_cond_cuts (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (report : Set (CutSample sites)) (hm : MeasurableSet report)
    (hp : cutLaw sites rate report ≠ 0) :
    (cond (markedFiniteLaw sites p rate) (Prod.snd ⁻¹' report)).map Prod.fst =
      markedBoxLaw sites p := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, cond_apply (measurable_snd hm)]
  have hs : (Prod.snd : MarkedSample sites × CutSample sites → CutSample sites) ⁻¹' report =
      Set.univ ×ˢ report := by ext z; simp
  have ha : (Prod.snd : MarkedSample sites × CutSample sites → CutSample sites) ⁻¹' report ∩
      Prod.fst ⁻¹' A = A ×ˢ report := by ext z; simp [and_comm]
  rw [ha, hs, markedFiniteLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  rw [mul_comm ((cutLaw sites rate) report)⁻¹, mul_assoc,
    ENNReal.mul_inv_cancel hp (measure_ne_top _ _), mul_one]

/-- Given a fixed matching at each site, flags at distinct sites remain
independent with their site-specific conditional laws. The proof conditions
the finite site product on a rectangle, without revealing core geometry. -/
theorem markedBoxLaw_cond_matchings (sites : Finset (Site d)) (p : ℝ)
    (ω : FrozenSample sites) :
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x} =
      Measure.pi (fun x : sites => cond (Retention.markedSiteLaw d p) (Prod.snd ⁻¹' {ω x})) := by
  classical
  let s : sites → Set (Bool × Matching d) := fun x => Prod.snd ⁻¹' {ω x}
  have hms (x : sites) : MeasurableSet (s x) := measurable_snd (measurableSet_singleton _)
  have he : {z : MarkedSample sites | ∀ x, (z x).2 = ω x} = Set.univ.pi s := by
    ext z
    simp [s]
  rw [he]
  change cond (markedBoxLaw sites p) (Set.univ.pi s) =
    Measure.pi (fun x : sites => cond (Retention.markedSiteLaw d p) (s x))
  apply Eq.symm
  apply Measure.pi_eq
  intro a ha
  rw [cond_apply (MeasurableSet.univ_pi hms), ← Set.pi_inter_distrib,
    markedBoxLaw, Measure.pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  · simp only [cond_apply (hms _)]
  · exact fun _ _ x _ _ => Or.inr (measure_ne_top _ _)

/-- Under the pinned marked law, every blank in the finite volume really
has the straight matching, simultaneously across all sites. -/
theorem markedBoxLaw_ae_blank_straight (sites : Finset (Site d)) (p : ℝ) :
    ∀ᵐ z ∂markedBoxLaw sites p, ∀ x : sites,
      (z x).1 = false → (z x).2 = Matching.straight d := by
  classical
  let bad : Set (Bool × Matching d) := {z | z.1 = false ∧ z.2 ≠ Matching.straight d}
  have hbad : MeasurableSet bad :=
    (measurable_fst (measurableSet_singleton false)).inter
      (measurable_snd (measurableSet_singleton (Matching.straight d))).compl
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  have hsite : Retention.markedSiteLaw d p bad = 0 := by
    rw [Retention.markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hbad, Measure.map_apply hm hbad]
    have he : (fun m : Matching d => (true, m)) ⁻¹' bad = ∅ := by ext m; simp [bad]
    simp [bad, he]
  rw [ae_all_iff]
  intro x
  have hmap := Measure.pi_map_eval (fun _ : sites => Retention.markedSiteLaw d p) x
  have hnull : markedBoxLaw sites p ((fun z : MarkedSample sites => z x) ⁻¹' bad) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply x) hbad, markedBoxLaw, hmap]
    simpa using hsite
  have hb : ∀ᵐ z ∂markedBoxLaw sites p, z x ∉ bad := by
    rw [ae_iff]
    change markedBoxLaw sites p {z | ¬ (z x ∉ bad)} = 0
    simp_rw [not_not]
    exact hnull
  filter_upwards [hb] with z hz hfalse
  by_contra hn
  exact hz ⟨hfalse, hn⟩

end

end LorentzMirror.Moments
