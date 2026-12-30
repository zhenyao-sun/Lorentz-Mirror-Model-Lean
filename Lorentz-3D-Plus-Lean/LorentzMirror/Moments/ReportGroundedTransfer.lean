import LorentzMirror.Moments.ReportDurationBudget
import LorentzMirror.Moments.UnsignedHeatTransport

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure
open Moments DirectedNetwork
open scoped Classical BigOperators Matrix

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core) (O : V.Orientation η core)

include H in
/-- The grounded all-ones potential is transported by the unsigned
physical graph, so its total is constant on each actual report. -/
theorem sum_grounded_ones_eq (u : V.Interior ω core → ℝ) (v : V.Interior η core → ℝ)
    (hu : (V.directed ω core R).grounded u = (fun _ => 1))
    (hv : (V.directed η core O).grounded v = (fun _ => 1)) :
    (∑ x, u x) = ∑ y, v y := by
  let G := V.directed ω core R
  let G' := V.directed η core O
  let K := H.interiorEquiv
  have ht : G'.grounded (u ∘ K.symm) = (fun _ => 1) := by
    rw [← G'.groundedMatrix_mulVec, ← H.groundedMatrix_transport R O, H.reindex_mulVec,
      G.groundedMatrix_mulVec, hu]
    rfl
  have he := (G'.grounded_existsUnique (V.reachesGround η core O) (fun _ => 1)).unique hv ht
  rw [he]
  exact (K.symm.sum_comp u).symm

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments.CutVolume
open Homogenization Retention Affine.Raw
open scoped Classical BigOperators

noncomputable section
variable {d : ℕ} (V : CutVolume d)
  (selectCore : BoxFlags V → BoxBits V → Finset (Site d))

def fairProfileOnesTotal (u : FairProfile V.sites V.cuts) : ℝ :=
  let ω := profileEnvironment V.sites u.1
  let core := selectCore (fun x => (u.1 x).1) (observedActiveBits V u)
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω u.2)
  let G := V.directed ω core O
  ∑ i, (G.grounded_existsUnique (V.reachesGround ω core O) (fun _ => 1)).exists.choose i

/-- The all-ones total is constant on each positive finite report even
when its hidden matchings differ from the selected representative. -/
theorem fairProfileOnesTotal_eq_of_report {a b : FairProfile V.sites V.cuts}
    (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore b) :
    V.fairProfileOnesTotal selectCore a = V.fairProfileOnesTotal selectCore b := by
  obtain ⟨hB,hf,hcore,hknown⟩ := finiteObservedGrid_data_eq V selectCore ha hb h
  let ω := profileEnvironment V.sites a.1
  let η := profileEnvironment V.sites b.1
  let c := selectCore (fun x => (a.1 x).1) (observedActiveBits V a)
  have hh : unsignedReport V c a = unsignedReport V c b := by
    refine Prod.ext hf (Prod.ext ?_ (congrArg BoxOrientation.active hB))
    change V.exposureKnown ω c = V.exposureKnown η c
    exact hknown.trans (congrArg (V.exposureKnown η) hcore.symm)
  let H := unsignedReport_common V c a b hh
  let F (k : Finset (Site d)) : ℝ :=
    let O := V.orientationFromSigns η k (V.pathSignsOfHalfSigns η b.2)
    let G := V.directed η k O
    ∑ i, (G.grounded_existsUnique (V.reachesGround η k O) (fun _ => 1)).exists.choose i
  have he := congrArg F hcore.symm
  unfold fairProfileOnesTotal
  refine Eq.trans ?_ he.symm
  let R := V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω a.2)
  let O := V.orientationFromSigns η c (V.pathSignsOfHalfSigns η b.2)
  exact H.sum_grounded_ones_eq R O _ _
    (((V.directed ω c R).grounded_existsUnique (V.reachesGround ω c R) (fun _ => 1)).exists.choose_spec)
    (((V.directed η c O).grounded_existsUnique (V.reachesGround η c O) (fun _ => 1)).exists.choose_spec)

/-- The all-ones total is also unchanged by the fair path signs when the
marked matching field is fixed. This permits returning to the product
marked-and-cut law for the grounding estimate. -/
theorem fairProfileOnesTotal_eq_of_same_matching (w : MarkedProfile V.sites d)
    (s t : HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) :
    V.fairProfileOnesTotal selectCore ⟨w,s⟩ = V.fairProfileOnesTotal selectCore ⟨w,t⟩ := by
  let ω := profileEnvironment V.sites w
  let c := selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,s⟩)
  have hbits : observedActiveBits V ⟨w,s⟩ = observedActiveBits V ⟨w,t⟩ := by
    funext x a
    rfl
  let F (S : HalfSigns ω V.sites V.cuts) (k : Finset (Site d)) : ℝ :=
    let O := V.orientationFromSigns ω k (V.pathSignsOfHalfSigns ω S)
    let G := V.directed ω k O
    ∑ i, (G.grounded_existsUnique (V.reachesGround ω k O) (fun _ => 1)).exists.choose i
  change F s c = F t (selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,t⟩))
  rw [← hbits]
  let H : Affine.CutVolume.SameUnsignedExposure V ω ω c :=
    ⟨fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  let R := V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω s)
  let O := V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω t)
  exact H.sum_grounded_ones_eq R O _ _
    (((V.directed ω c R).grounded_existsUnique (V.reachesGround ω c R) (fun _ => 1)).exists.choose_spec)
    (((V.directed ω c O).grounded_existsUnique (V.reachesGround ω c O) (fun _ => 1)).exists.choose_spec)

def markedProfileReferenceSigns (w : MarkedProfile V.sites d) :
    HalfSigns (profileEnvironment V.sites w) V.sites V.cuts :=
  let h : 0 < Fintype.card (HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) := by
    rw [HalfSigns.card_eq_pow]; positivity
  (Fintype.card_pos_iff.mp h).some

/-- The representative used for the marked field can be taken before the
path coins, since the underlying grounded operator is unsigned. -/
def markedProfileOnesTotal (w : MarkedProfile V.sites d) : ℝ :=
  V.fairProfileOnesTotal selectCore ⟨w,V.markedProfileReferenceSigns w⟩

end
end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.PositiveMomentReport

open MeasureTheory ProbabilityTheory Retention Homogenization
open scoped Classical BigOperators unitInterval

variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

/-- Integrate an observable that is constant on the positive physical
report fibres using their exact original cut and fair weights. -/
theorem annealed_observable_eq_fairProfile
    (g : ∀ c : CutSample sites, FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts → ℝ)
    (hconst : ∀ (c : CutSample sites) (a b : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts),
      validMarkedProfile (sampleVolume sites c) a → validMarkedProfile (sampleVolume sites c) b →
      finiteObservedGrid (sampleVolume sites c) (selectCore c) a =
        finiteObservedGrid (sampleVolume sites c) (selectCore c) b → g c a = g c b) :
    (∑ z : PositiveMomentReport sites p selectCore, z.mass rate * g z.cut z.sample) =
      ∫ c : CutSample sites, ∫ u, g c u ∂momentReportLaw sites p c ∂cutLaw sites rate := by
  let q (c : CutSample sites) := ∫ u, g c u ∂momentReportLaw sites p c
  have hq : Integrable q (cutLaw sites rate) := (SimpleFunc.ofFinite q).integrable_of_isFiniteMeasure
  change _ = ∫ c, q c ∂cutLaw sites rate
  rw [sum_mass_mul, integral_fintype hq]
  apply Finset.sum_congr rfl
  intro c _
  rw [smul_eq_mul]
  congr 1
  let V := sampleVolume sites c
  let μ := momentReportLaw sites p c
  let r := finiteObservedGrid V (selectCore c)
  letI : MeasurableSpace (MomentReport sites c) := ⊤
  letI : IsProbabilityMeasure μ := by unfold μ momentReportLaw; infer_instance
  let F (b : MomentReport sites c) := momentReportFibre sites selectCore c b
  have hpart : ∑ b, μ (F b) • cond μ (F b) = μ := sum_meas_smul_cond_fiber
    (show Measurable r by exact Measurable.of_discrete) μ
  have hi (b : MomentReport sites c) : Integrable (g c) (μ (F b) • cond μ (F b)) :=
    ((SimpleFunc.ofFinite (g c)).integrable_of_isFiniteMeasure (μ := cond μ (F b))).smul_measure
      (measure_ne_top _ _)
  have hQ : q c = ∑ b, μ.real (F b) * ∫ u, g c u ∂cond μ (F b) := by
    change (∫ u, g c u ∂μ) = _
    conv_lhs => rw [← hpart, integral_finsetSum_measure (fun b _ => hi b)]
    simp only [integral_smul_measure, smul_eq_mul, measureReal_def]
  rw [hQ]
  apply Finset.sum_congr rfl
  intro b _
  change μ.real (F b) * (if hb : μ (F b) ≠ 0 then
    g c (momentReportRepresentative sites p selectCore c b hb) else 0) =
      μ.real (F b) * ∫ u, g c u ∂cond μ (F b)
  split_ifs with hb
  · congr 1
    let u := momentReportRepresentative sites p selectCore c b hb
    have hu := momentReportRepresentative_valid sites p selectCore c b hb
    have hru := momentReportRepresentative_report sites p selectCore c b hb
    change g c u = ∫ v, g c v ∂cond μ (F b)
    letI := cond_isProbabilityMeasure hb
    have hf : ∀ᵐ v ∂cond μ (F b), v ∈ F b := ae_cond_mem (F b).toFinite.measurableSet
    have hv : ∀ᵐ v ∂cond μ (F b), validMarkedProfile V v :=
      (cond_absolutelyContinuous (μ := μ) (s := F b)).ae_le (V.validMarkedProfile_ae p)
    have hg : (g c) =ᵐ[cond μ (F b)] fun _ => g c u := by
      filter_upwards [hf,hv] with v hv hvalid
      change r v = b at hv
      exact hconst c v u hvalid hu (hv.trans hru.symm)
    rw [integral_congr_ae hg]
    simp
  · simp [measureReal_def, not_ne_iff.mp hb]

/-- The report all-ones budget is the original finite fair-profile
expectation of the same physical total. -/
theorem annealed_ones_eq_fairProfile :
    (∑ z : PositiveMomentReport sites p selectCore, z.mass rate * ∑ x, z.onesPotential x) =
      ∫ c : CutSample sites, ∫ u,
        (sampleVolume sites c).fairProfileOnesTotal (selectCore c) u
          ∂momentReportLaw sites p c ∂cutLaw sites rate :=
  annealed_observable_eq_fairProfile sites p rate selectCore
    (fun c => (sampleVolume sites c).fairProfileOnesTotal (selectCore c))
    (fun c _ _ => (sampleVolume sites c).fairProfileOnesTotal_eq_of_report (selectCore c))

/-- The same report all-ones sum equals the expectation under the original
independent marked and cut fields. -/
theorem annealed_ones_eq_markedFiniteLaw :
    (∑ z : PositiveMomentReport sites p selectCore, z.mass rate * ∑ x, z.onesPotential x) =
      ∫ u : MarkedSample sites × CutSample sites,
        (sampleVolume sites u.2).markedProfileOnesTotal (selectCore u.2) u.1
          ∂markedFiniteLaw sites p rate := by
  rw [annealed_ones_eq_fairProfile]
  let g (u : MarkedSample sites × CutSample sites) :=
    (sampleVolume sites u.2).markedProfileOnesTotal (selectCore u.2) u.1
  change _ = ∫ u, g u ∂markedFiniteLaw sites p rate
  have hi : Integrable g (markedFiniteLaw sites p rate) := by
    unfold markedFiniteLaw
    exact (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
  unfold markedFiniteLaw at hi ⊢
  rw [integral_prod_symm g hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  let V := sampleVolume sites c
  let f (u : MarkedSample sites) := V.markedProfileOnesTotal (selectCore c) u
  let μ := momentReportLaw sites p c
  let fst (u : FairProfile V.sites V.cuts) : MarkedSample sites := u.1
  have hmap : μ.map fst = markedBoxLaw sites p := fairProfileLaw_map_fst V.sites V.cuts p
  change (∫ u, V.fairProfileOnesTotal (selectCore c) u ∂μ) = ∫ u, f u ∂markedBoxLaw sites p
  calc
    _ = ∫ u, f (fst u) ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      exact V.fairProfileOnesTotal_eq_of_same_matching (selectCore c) u.1 u.2
        (V.markedProfileReferenceSigns u.1)
    _ = ∫ u, f u ∂μ.map fst :=
      (integral_map (measurable_of_countable fst).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable).symm
    _ = _ := congrArg (fun ν => ∫ u, f u ∂ν) hmap

end LorentzMirror.Moments.PositiveMomentReport
