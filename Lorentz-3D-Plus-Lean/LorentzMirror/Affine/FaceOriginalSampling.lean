import LorentzMirror.Affine.FaceFailureAverage
import LorentzMirror.Affine.JointWindowLaw
import LorentzMirror.Affine.KineticRawFailure

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ}

/-- The raw and fictitious flags, the independent latent matchings,
and the physical cut field used by the same two-window experiment. -/
abbrev FaceExperiment (sites : Finset (Site d)) :=
  ((Site d ⊕ ℕ → Bool) × (Site d → Matching d)) × CutSample sites

noncomputable def faceExperimentLaw (sites : Finset (Site d)) (p rate : I) :
    Measure (FaceExperiment sites) :=
  ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
    (Measure.infinitePi (fun _ : Site d => uniformMatching d))).prod (cutLaw sites rate)

instance (sites : Finset (Site d)) (p rate : I) : IsProbabilityMeasure (faceExperimentLaw sites p rate) := by
  unfold faceExperimentLaw
  infer_instance

def faceExperimentPhysical {sites : Finset (Site d)} (z : FaceExperiment sites) :
    (Site d → Bool × Matching d) × CutSample sites :=
  (fun x => realizeMarkedSite (z.1.1 (.inl x), z.1.2 x),z.2)

theorem faceExperimentPhysical_measurable (sites : Finset (Site d)) :
    Measurable (faceExperimentPhysical (sites := sites)) :=
  ((measurable_pi_iff.2 fun x =>
    (measurable_of_countable (realizeMarkedSite (d := d))).comp
      ((((measurable_pi_apply (Sum.inl x : Site d ⊕ ℕ)).comp measurable_fst).comp measurable_fst).prodMk
        (((measurable_pi_apply x).comp measurable_snd).comp measurable_fst)))).prodMk measurable_snd

/-- No physical coordinates are resampled when adding the fictitious
flags. The cut law is the original independent cut product law. -/
theorem faceExperimentPhysical_map (sites : Finset (Site d)) (p rate : I) :
    (faceExperimentLaw sites p rate).map faceExperimentPhysical =
      (markedEnvironmentLaw d (p : ℝ)).prod (cutLaw sites rate) := by
  let F (z : (Site d ⊕ ℕ → Bool) × (Site d → Matching d)) (x : Site d) :=
    realizeMarkedSite (z.1 (.inl x), z.2 x)
  have hF : Measurable F := measurable_pi_iff.2 fun x =>
    (measurable_of_countable (realizeMarkedSite (d := d))).comp
      (((measurable_pi_apply (Sum.inl x : Site d ⊕ ℕ)).comp measurable_fst).prodMk
        ((measurable_pi_apply x).comp measurable_snd))
  change (_ : Measure (FaceExperiment sites)).map (Prod.map F id) = _
  rw [faceExperimentLaw, ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  rw [realizeAdaptiveMarkedField_law]

/-- The joint law seen by the exterior witness and by the two sampled
face roots, with the physical cuts kept alongside the marked field. -/
theorem faceExperiment_map_global_pairs {R : Type*} [MeasurableSpace R]
    (sites : Finset (Site d)) (p rate : I) (ν : Measure R) [SFinite ν] :
    ((faceExperimentLaw sites p rate).prod ν).map (Prod.map faceExperimentPhysical id) =
      ((markedEnvironmentLaw d (p : ℝ)).prod (cutLaw sites rate)).prod ν := by
  rw [← Measure.map_prod_map _ _ (faceExperimentPhysical_measurable sites) measurable_id,
    Measure.map_id,faceExperimentPhysical_map]

/-- The projection used for the original finite marked law and its
physical scores, with the actual pair of uniform roots still present. -/
theorem faceExperiment_map_finite_pairs {R : Type*} [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (sites : Finset (Site d)) (p rate : I) :
    ((faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))).map
      (fun z => ((sites.restrict (faceExperimentPhysical z.1).1, z.1.2), z.2)) =
        (markedFiniteLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R))) := by
  let project (z : FaceExperiment sites) :=
    (sites.restrict (faceExperimentPhysical z).1, z.2)
  have hp : Measurable project := (sites.measurable_restrict.comp
    (measurable_fst.comp (faceExperimentPhysical_measurable sites))).prodMk measurable_snd
  change (_ : Measure (FaceExperiment sites × (R × R))).map (Prod.map project id) = _
  rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
  change ((faceExperimentLaw sites p rate).map
    ((Prod.map sites.restrict id) ∘ faceExperimentPhysical)).prod _ = _
  rw [← Measure.map_map (sites.measurable_restrict.prodMap measurable_id)
    (faceExperimentPhysical_measurable sites), faceExperimentPhysical_map,
    ← Measure.map_prod_map _ _ sites.measurable_restrict measurable_id, Measure.map_id,
    markedEnvironmentLaw_map_profile, markedFiniteLaw]
  rfl

/-- The directly observable failures before erasing exterior
matchings: repeated face bond, raw scan failure, or a cut in the
finite inspection envelope. -/
def faceBaseFailure {sites : Finset (Site d)} {R : Type*} (root : R → Site d)
    (normal : Fin d) (K cutoff : ℕ) : Set (FaceExperiment sites × (R × R)) :=
  {z | z.2.1 = z.2.2 ∨
    z.1.1.1 ∈ geometricBad cutoff (root z.2.1) (root z.2.2) normal K ∨
    ¬ Intact (sampleVolume sites z.1.2)
      (inspectionRegion (root z.2.1) (root z.2.2) ((K+1)*cutoff+1))}

private theorem faceInspectionRegion_card (a b : Site d) (L : ℕ) :
    (inspectionRegion a b L).card ≤ 2*(2*L+1)^d := by
  unfold inspectionRegion
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (inspectionBox_card _ _) (inspectionBox_card _ _)).trans_eq
    (Nat.two_mul _).symm)

/-- The actual base failure mass at the quarter-box cutoff on the
original joint experiment. The cut cost is uniform in the roots,
and the diagonal has exactly one inverse face count. -/
theorem faceBaseFailure_quarter_le {R : Type*} [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (sites : Finset (Site d))
    (p rate : I) (hp : 0 < (p : ℝ)) (hp8 : (p : ℝ) ≤ 1/8)
    (hH : 3 ≤ ClippedProbeScale.logDensity (p : ℝ))
    (root : R → Site d) (normal : Fin d) (plane : ℤ) (hinj : Function.Injective root)
    (hplane : ∀ r, root r normal = plane) (K : ℕ)
    (hs : ∀ u v, HasShell sites (inspectionRegion (root u) (root v)
      ((K+1)*(ClippedProbeScale.box (p : ℝ)/4)+1))) :
    let cutoff := ClippedProbeScale.box (p : ℝ)/4
    let μ := faceExperimentLaw sites p rate
    (μ.prod (uniformOn (Set.univ : Set (R × R)))) (faceBaseFailure root normal K cutoff) ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal ((40+32*(d : ℝ)) * (2*(d : ℝ)+1)^(2*K) * (p : ℝ)) +
      ((2*(2*((K+1)*cutoff+1)+1)^d : ℕ) : ℝ≥0∞) * (2*d : ℕ) * ENNReal.ofReal (rate : ℝ) := by
  intro cutoff μ
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (faceExperimentLaw sites p rate))
  let L := (K+1)*cutoff+1
  let cr := ENNReal.ofReal ((40+32*(d : ℝ))*(2*(d : ℝ)+1)^(2*K)*(p : ℝ))
  let cc := ((2*(2*L+1)^d : ℕ) : ℝ≥0∞)*(2*d : ℕ)*ENNReal.ofReal (rate : ℝ)
  let S (s : R × R) : Set (FaceExperiment sites) := if s.1 = s.2 then ∅ else
    {z | z.1.1 ∈ geometricBad cutoff (root s.1) (root s.2) normal K}
  let T (s : R × R) : Set (FaceExperiment sites) :=
    {z | ¬ Intact (sampleVolume sites z.2) (inspectionRegion (root s.1) (root s.2) L)}
  have hraw (s : R × R) : μ (S s) ≤ cr := by
    by_cases he : s.1 = s.2
    · simp [S,he]
    have ht : ∃ t, t ≠ normal ∧ root s.1 t ≠ root s.2 t := by
      by_contra! hn
      apply he
      apply hinj
      funext t
      by_cases h : t = normal
      · subst t
        exact (hplane _).trans (hplane _).symm
      · exact hn t h
    obtain ⟨t,ht,hd⟩ := ht
    have htail := kinetic_timeout_tail hp hp8 hH
    have hk := (kinetic_quarter_bounds hp hp8 (by linarith)).1
    have hbad := two_window_geometric_dilution_of_tail cutoff hk (root s.1) (root s.2) normal t ht hd K p hp htail
    let raw := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    let latent := Measure.infinitePi (fun _ : Site d => uniformMatching d)
    let A := geometricBad cutoff (root s.1) (root s.2) normal K
    have hrect : S s = (A ×ˢ Set.univ) ×ˢ Set.univ := by ext z; simp [S,he,A]
    rw [hrect]
    change ((raw.prod latent).prod (cutLaw sites rate)) ((A ×ˢ Set.univ) ×ˢ Set.univ) ≤ cr
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,mul_one]
    rw [← ENNReal.ofReal_toReal (measure_ne_top raw A)]
    exact ENNReal.ofReal_le_ofReal hbad
  have hcut (s : R × R) : μ (T s) ≤ cc := by
    have hrect : T s = Set.univ ×ˢ {c | ¬ Intact (sampleVolume sites c)
        (inspectionRegion (root s.1) (root s.2) L)} := by ext z; simp [T]
    rw [hrect]
    dsimp only [μ,faceExperimentLaw]
    rw [Measure.prod_prod,measure_univ,one_mul]
    apply (local_cut_failure_le _ _ (hs s.1 s.2) rate).trans
    change _ ≤ ((2*(2*L+1)^d : ℕ) : ℝ≥0∞) * (2*d : ℕ) * ENNReal.ofReal (rate : ℝ)
    exact mul_le_mul' (mul_le_mul' (Nat.cast_le.mpr (faceInspectionRegion_card _ _ _)) le_rfl) le_rfl
  let ν := uniformOn (Set.univ : Set (R × R))
  have hsum (F : R × R → Set (FaceExperiment sites)) (m : ℝ≥0∞) (h : ∀ s, μ (F s) ≤ m) :
      (μ.prod ν) {z | z.1 ∈ F z.2} ≤ m := by
    refine (product_uniform_sections_le μ F).trans ?_
    apply (ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ => h s) _).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hn : (Fintype.card (R × R) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (R × R) ≠ 0)
    rw [mul_comm, ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _)]
  let E : Set (FaceExperiment sites × (R × R)) := Set.univ ×ˢ {rt : R × R | rt.1 = rt.2}
  have hdiag : (μ.prod ν) E = (Fintype.card R : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_prod,measure_univ,one_mul,uniformFace_pair_diagonal]
  have hsub : faceBaseFailure (sites := sites) root normal K cutoff ⊆
      E ∪ {z | z.1 ∈ S z.2} ∪ {z | z.1 ∈ T z.2} := by
    intro z hz
    rcases hz with h | h | h
    · exact Or.inl (Or.inl ⟨trivial,h⟩)
    · by_cases hh : z.2.1 = z.2.2
      · exact Or.inl (Or.inl ⟨trivial,hh⟩)
      · exact Or.inl (Or.inr (by simpa [S,hh] using h))
    · exact Or.inr h
  calc
    _ ≤ (μ.prod ν) E + (μ.prod ν) {z | z.1 ∈ S z.2} + (μ.prod ν) {z | z.1 ∈ T z.2} :=
      (measure_mono hsub).trans (measure_union_le _ _ |>.trans (add_le_add_left (measure_union_le _ _) _))
    _ ≤ _ := by rw [hdiag]; exact add_le_add (add_le_add le_rfl (hsum S cr hraw)) (hsum T cc hcut)

/-- Add original-law physical failure tests and auxiliary coupling
failures on the same experiment as the actual sampled scores. -/
theorem faceFailure_union_le {R : Type*} [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (sites : Finset (Site d))
    (p rate : I) (root : R → Site d) (normal : Fin d) (K cutoff : ℕ)
    (S : Set (((Site d → Bool × Matching d) × CutSample sites) × (R × R)))
    (A : Set (FaceExperiment sites × (R × R))) :
    let ν := uniformOn (Set.univ : Set (R × R))
    let μ := (faceExperimentLaw sites p rate).prod ν
    let phys := ((markedEnvironmentLaw d (p : ℝ)).prod (cutLaw sites rate)).prod ν
    μ (faceBaseFailure root normal K cutoff ∪ (Prod.map faceExperimentPhysical id ⁻¹' S) ∪ A) ≤
      μ (faceBaseFailure root normal K cutoff) + phys S + μ A := by
  intro ν μ phys
  have hmap : μ.map (Prod.map faceExperimentPhysical id) = phys :=
    faceExperiment_map_global_pairs sites p rate ν
  have hm : Measurable (Prod.map (faceExperimentPhysical (sites := sites)) (id : R × R → R × R)) :=
    (faceExperimentPhysical_measurable sites).prodMap measurable_id
  have hS : μ (Prod.map faceExperimentPhysical id ⁻¹' S) ≤ phys S := by
    rw [← hmap]
    exact Measure.le_map_apply hm.aemeasurable S
  exact (measure_union_le _ _).trans
    (add_le_add_left ((measure_union_le _ _).trans (add_le_add_right hS _)) _)

end LorentzMirror.Affine.Raw
