import LorentzMirror.Affine.MarkedFailureMeasurable

open MeasureTheory ProbabilityTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)}

/-- The original cut sample, augmented with chronological matching,
path signs and unused tree coordinates for one fixed scan schedule. -/
abbrev SignedStageSection (sites : Finset (Site d)) (s : SearchState d) (K : ℕ) :=
  CutSample sites × (MidpointRawDraw s × StageForestTape s K)

def signedStageSectionLaw (sites : Finset (Site d)) (s : SearchState d) (K : ℕ)
    (p rate : I) : Measure (SignedStageSection sites s K) :=
  (cutLaw sites rate).prod ((midpointRawLaw s p).prod (stageForestTapeLaw s p K))

instance (s : SearchState d) (K : ℕ) (p rate : I) :
    IsProbabilityMeasure (signedStageSectionLaw sites s K p rate) := by
  unfold signedStageSectionLaw
  infer_instance

def signedStageBase {s : SearchState d} {K : ℕ}
    (z : SignedStageSection sites s K) : FaceExperiment sites :=
  ((z.2.1.1.1,z.2.1.1.2.1),z.1)

abbrev MarkedSignedSection (sites : Finset (Site d)) (root : Site d) (K : ℕ) :=
  SignedStageSection sites (initialMarked root K) K

abbrev markedSignedSectionLaw (sites : Finset (Site d)) (root : Site d) (K : ℕ)
    (p rate : I) : Measure (MarkedSignedSection sites root K) :=
  signedStageSectionLaw sites (initialMarked root K) K p rate

abbrev markedSignedBase {root : Site d} {K : ℕ}
    (z : MarkedSignedSection sites root K) : FaceExperiment sites := signedStageBase z

def markedSignedTree {root : Site d} {K : ℕ} (cutoff n : ℕ)
    (rank : StagePort (initialMarked root K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (z : MarkedSignedSection sites root K) : IdealDecoratedTree d (K+1) :=
  actualMarkedTree (sampleVolume sites z.1) cutoff n root K K rank (embed z.1)
    (markedStage_address_length_le root K) z.2

/-- Conditional on every original cut table the signed experiment
produces the whole ideal tree law. Keeping the cut table yields an
exact independent marginal; no successful-replay conditioning is used. -/
theorem markedSignedTree_withCuts_measurePreserving (root : Site d) (K cutoff n : ℕ)
    (p rate : I) (hp : p ≠ 0) (rank : StagePort (initialMarked root K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    MeasurePreserving (fun z : MarkedSignedSection sites root K =>
      (z.1,markedSignedTree cutoff n rank embed z))
      (markedSignedSectionLaw sites root K p rate)
      ((cutLaw sites rate).prod (idealDecoratedLaw d p (K+1))) := by
  have h (c : CutSample sites) := actualMarkedTree_measurePreserving (sampleVolume sites c) cutoff n root
    K K p hp rank (embed c) (markedStage_address_length_le root K)
  exact (MeasurePreserving.id (cutLaw sites rate)).skew_product
    (measurable_from_prod_countable_right (fun c => (h c).measurable))
    (ae_of_all _ (fun c => (h c).map_eq))

theorem markedSignedTree_measurePreserving (root : Site d) (K cutoff n : ℕ)
    (p rate : I) (hp : p ≠ 0) (rank : StagePort (initialMarked root K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    MeasurePreserving (markedSignedTree cutoff n rank embed)
      (markedSignedSectionLaw sites root K p rate)
      (idealDecoratedLaw d p (K+1)) :=
  measurePreserving_snd.comp (markedSignedTree_withCuts_measurePreserving root K cutoff n p rate hp rank embed)

/-- The same tape carries the original independent physical path coins
conditional on the environment and cuts. -/
theorem stageLocalSource_physicalCoins_measurePreserving {V : CutVolume d} (ω : Environment d)
    (s : SearchState d) (embed : V.Dart ↪ ℕ) :
    MeasurePreserving (fun z : StageLocalSource s =>
      fun q : V.PathRepresentative ω => z.1 (.inl (embed q.val.val.val)))
      (stageLocalSourceLaw s) (V.pathCoinLaw ω) := by
  let read (z : ℕ ⊕ StagePort s → Bool) (q : V.PathRepresentative ω) :=
    z (.inl (embed q.val.val.val))
  have h : MeasurePreserving read (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin))
      (V.pathCoinLaw ω) := by
    refine ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),?_⟩
    apply iid_restrict_map
    intro a b he
    exact Subtype.ext (Subtype.ext (Subtype.ext (embed.injective (Sum.inl.inj he))))
  exact h.comp measurePreserving_fst

/-- The base and the ambient physical coin field are independent
marginals of a signed section, even though the ideal tree uses both. -/
theorem signedStageBase_withCoins_measurePreserving (s : SearchState d) (K : ℕ) (p rate : I) :
    MeasurePreserving (fun z : SignedStageSection sites s K =>
      (signedStageBase z, fun j : ℕ => z.2.1.2.1 (.inl j)))
      (signedStageSectionLaw sites s K p rate)
      ((faceExperimentLaw sites p rate).prod (Measure.infinitePi (fun _ : ℕ => fairCoin))) := by
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
  let ν := Measure.infinitePi (fun _ : Site d => uniformMatching d)
  let aux := idealMatchingLaw d (Fin s.idealSize)
  haveI : IsProbabilityMeasure aux := by unfold aux idealMatchingLaw; infer_instance
  let cut := cutLaw sites rate
  let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have h₁ : MeasurePreserving (Prod.map id Prod.fst) (μ.prod (ν.prod aux)) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := ν) (ν := aux))
  have h₂ : MeasurePreserving (fun z : StageLocalSource s => fun j : ℕ => z.1 (.inl j))
      (stageLocalSourceLaw s) coins := by
    have h : MeasurePreserving (fun (z : ℕ ⊕ StagePort s → Bool) (j : ℕ) => z (.inl j))
        (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)) coins :=
      ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective⟩
    exact h.comp measurePreserving_fst
  have h₃ := (MeasurePreserving.id cut).prod
    ((h₁.prod h₂).comp (measurePreserving_fst (μ := midpointRawLaw s p) (ν := stageForestTapeLaw s p K)))
  have h₄ := ((Measure.measurePreserving_swap (μ := cut) (ν := μ.prod ν)).prod
    (MeasurePreserving.id coins)).comp (measurePreserving_prodAssoc cut (μ.prod ν) coins).symm
  exact h₄.comp h₃


theorem markedSignedBase_withCoins_measurePreserving (root : Site d) (K : ℕ) (p rate : I) :
    MeasurePreserving (fun z : MarkedSignedSection sites root K =>
      (markedSignedBase z, fun j : ℕ => z.2.1.2.1 (.inl j)))
      (markedSignedSectionLaw sites root K p rate)
      ((faceExperimentLaw sites p rate).prod (Measure.infinitePi (fun _ : ℕ => fairCoin))) :=
  signedStageBase_withCoins_measurePreserving (initialMarked root K) K p rate

/-- The original raw experiment is the first marginal of the full
signed stage tape. -/
theorem markedSignedBase_measurePreserving (root : Site d) (K : ℕ) (p rate : I) :
    MeasurePreserving (markedSignedBase (sites := sites) (root := root) (K := K))
      (markedSignedSectionLaw sites root K p rate) (faceExperimentLaw sites p rate) :=
  measurePreserving_fst.comp (markedSignedBase_withCoins_measurePreserving root K p rate)

/-- Adding the ideal tape preserves integrability of a physical
finite-report payoff with an integrable conditional coin section. -/
theorem markedSigned_payoff_integrable (p rate : I) (K : ℕ) (a : sites)
    (f : MarkedRootSample sites → (ℕ → Bool) → ℝ)
    (hm : ∀ w, Measurable (f w))
    (hi : ∀ w, Integrable (f w) (Measure.infinitePi (fun _ : ℕ => fairCoin))) :
    Integrable (fun z : MarkedSignedSection sites a.val K =>
      f (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j)))
      (markedSignedSectionLaw sites a.val K p rate) := by
  let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
  let P (z : FaceExperiment sites) := markedExperimentProject (z,a)
  let F := Function.uncurry f
  have hP : Measurable P := markedExperimentProject_measurable.comp (measurable_id.prodMk measurable_const)
  have hF : Measurable F := measurable_from_prod_countable_right hm
  have hfi : Integrable F (((faceExperimentLaw sites p rate).map P).prod coins) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    exact ⟨ae_of_all _ hi, Integrable.of_finite⟩
  have hmp : MeasurePreserving P (faceExperimentLaw sites p rate) ((faceExperimentLaw sites p rate).map P) :=
    ⟨hP,rfl⟩
  have h := (hmp.prod (MeasurePreserving.id coins)).comp
    (markedSignedBase_withCoins_measurePreserving (sites := sites) a.val K p rate)
  exact (h.integrable_comp hF.aestronglyMeasurable).2 hfi

/-- Integrating an original signed physical observable on the stage
sections keeps the exact original mark-conditioned normalization. -/
theorem integral_markedRoot_from_signedSections [Nonempty sites] (p rate : I)
    (hp : 0 < (p : ℝ)) (K : ℕ) (f : MarkedRootSample sites → (ℕ → Bool) → ℝ)
    (hm : ∀ w, Measurable (f w))
    (hi : ∀ w, Integrable (f w) (Measure.infinitePi (fun _ : ℕ => fairCoin)))
    (hs : ∀ w, w ∉ finiteRootMarked sites → f w = 0) :
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    (∫ w, ∫ u, f w u ∂coins ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) =
      (∑ a : sites, ∫ z : MarkedSignedSection sites a.val K,
        f (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))
          ∂markedSignedSectionLaw sites a.val K p rate) / sites.card := by
  intro coins
  rw [integral_markedRoot_from_raw p rate hp _ (fun w hw => by simp [hs w hw])]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let P (z : FaceExperiment sites) := markedExperimentProject (z,a)
  let F (z : FaceExperiment sites × (ℕ → Bool)) := f (P z.1) z.2
  have hP : Measurable P := markedExperimentProject_measurable.comp
    (measurable_id.prodMk measurable_const)
  have hf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hm
  have hF : Measurable F := hf.comp (hP.prodMap measurable_id)
  have hfi : Integrable (Function.uncurry f)
      (((faceExperimentLaw sites p rate).map P).prod coins) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    exact ⟨ae_of_all _ hi, Integrable.of_finite⟩
  have hFi : Integrable F ((faceExperimentLaw sites p rate).prod coins) := by
    have hmp : MeasurePreserving P (faceExperimentLaw sites p rate) ((faceExperimentLaw sites p rate).map P) :=
      ⟨hP,rfl⟩
    exact ((hmp.prod (MeasurePreserving.id coins)).integrable_comp hf.aestronglyMeasurable).2 hfi
  have h := markedSignedBase_withCoins_measurePreserving (sites := sites) a.val K p rate
  have he : (∫ z, F (markedSignedBase z, fun j => z.2.1.2.1 (.inl j)) ∂markedSignedSectionLaw sites a.val K p rate) =
      ∫ z, F z ∂(faceExperimentLaw sites p rate).prod coins := by
    rw [← h.map_eq,integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  rw [integral_prod _ hFi] at he
  exact he.symm

variable {B : ℕ} [NeZero B]

/-- The failure set on each signed section is the preimage of the
original five-gate event. Its average mass is exactly the measured
marked experiment probability, including the boundary and cuts. -/
theorem markedSignedReplayFailure_average [Nonempty sites]
    (p rate : I) (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (cutoff K : ℕ) :
    let A := markedReplayFailure corners inside cells cutoff K
    (∑ a : sites, (markedSignedSectionLaw sites a.val K p rate).real
      {z | (markedSignedBase z,a) ∈ A}) / sites.card = (markedExperimentLaw sites p rate).real A := by
  intro A
  let F (a : sites) := {z : FaceExperiment sites | (z,a) ∈ A}
  have hA := markedReplayFailure_measurable corners inside cells cutoff K
  have hF (a : sites) : MeasurableSet (F a) :=
    (measurable_id.prodMk measurable_const) hA
  have ht (a : sites) : (markedSignedSectionLaw sites a.val K p rate).real {z | (markedSignedBase z,a) ∈ A} =
      (faceExperimentLaw sites p rate).real (F a) := by
    have hp := markedSignedBase_measurePreserving (sites := sites) a.val K p rate
    simp only [Measure.real]
    rw [← hp.map_eq,Measure.map_apply hp.measurable (hF a)]
    rfl
  simp_rw [ht]
  have he : A = {z : MarkedExperiment sites | z.1 ∈ F z.2} := rfl
  conv_rhs => rw [he,markedExperimentLaw,Measure.real,product_uniform_sections_eq_sum _ F hF]
  simp [Measure.real,ENNReal.toReal_div,ENNReal.toReal_sum,measure_ne_top,Fintype.card_coe]

end
end LorentzMirror.Affine.Raw
