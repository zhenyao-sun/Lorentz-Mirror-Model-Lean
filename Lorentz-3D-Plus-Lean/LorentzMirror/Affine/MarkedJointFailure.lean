import LorentzMirror.Affine.MarkedBoundaryShell
import LorentzMirror.Affine.FullBoxFaceFailures
import LorentzMirror.Affine.ChronologicalPaddedMarkedScore
import LorentzMirror.Affine.MarkedExteriorAtSourceScale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators ENNReal unitInterval Topology

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

abbrev MarkedExperiment (sites : Finset (Site d)) := FaceExperiment sites × sites

/-- The same raw product law as the face experiment, with a single uniformly
sampled vertex. Only the physical realization of the tagged mark is forced. -/
def markedExperimentLaw (sites : Finset (Site d)) (p rate : I) : Measure (MarkedExperiment sites) :=
  (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set sites))

instance [Nonempty sites] (p rate : I) : IsProbabilityMeasure (markedExperimentLaw sites p rate) := by
  unfold markedExperimentLaw
  infer_instance

def markedExperimentProject (z : MarkedExperiment sites) : MarkedRootSample sites :=
  ((sites.restrict (markedPhysicalDraw z.2.val z.1.1.1 z.1.1.2),z.1.2),z.2)

theorem markedExperimentProject_marked (z : MarkedExperiment sites) :
    markedExperimentProject z ∈ finiteRootMarked sites := by
  change (markedPhysicalDraw z.2.val z.1.1.1 z.1.1.2 z.2.val).1 = true
  simp [markedPhysicalDraw,realizeMarkedSite,markedRootField]

private theorem uniform_section_real_le [Nonempty sites] (p rate : I)
    (S : sites → Set (FaceExperiment sites)) :
    (markedExperimentLaw sites p rate).real {z | z.1 ∈ S z.2} ≤
      (∑ a : sites, (faceExperimentLaw sites p rate).real (S a)) / sites.card := by
  let ν := faceExperimentLaw sites p rate
  have h := product_uniform_sections_le ν S
  have hfin : (∑ a : sites, ν (S a)) ≠ ⊤ :=
    (ENNReal.sum_ne_top.mpr (fun a _ => measure_ne_top ν (S a)))
  have hn : (Fintype.card sites : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card sites ≠ 0)
  have hh := ENNReal.toReal_mono (ENNReal.div_ne_top hfin hn) h
  simpa [markedExperimentLaw,Measure.real,ENNReal.toReal_div,ENNReal.toReal_sum,
    measure_ne_top,ν,Fintype.card_coe] using hh

/-- A physical event supported on marked vertices keeps its original
conditioned mass on the live product coupling. -/
theorem markedExperiment_physical_le [Nonempty sites] (p rate : I) (hp : 0 < (p : ℝ))
    (A : Set (MarkedRootSample sites)) (hA : A ⊆ finiteRootMarked sites) :
    (markedExperimentLaw sites p rate).real (markedExperimentProject ⁻¹' A) ≤
      ∫ w, A.indicator (1 : MarkedRootSample sites → ℝ) w
        ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites) := by
  let f := A.indicator (1 : MarkedRootSample sites → ℝ)
  let S (a : sites) : Set (FaceExperiment sites) := {z | markedExperimentProject (z,a) ∈ A}
  have hs (a : sites) : MeasurableSet (S a) := by
    let g (z : FaceExperiment sites) : MarkedRootSample sites := markedExperimentProject (z,a)
    have hg : Measurable g := ((sites.measurable_restrict.comp
      ((measurable_markedPhysicalDraw a.val).comp measurable_fst)).prodMk measurable_snd).prodMk measurable_const
    exact hg (Set.toFinite _).measurableSet
  rw [integral_markedRoot_from_raw p rate hp f (fun z hz => indicator_of_notMem (fun h => hz (hA h)) _)]
  change (markedExperimentLaw sites p rate).real {z | z.1 ∈ S z.2} ≤ _
  refine (uniform_section_real_le p rate S).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact (integral_indicator_one (hs a)).symm

/-- The raw, boundary and cut exclusions are tested before the original
defect and exterior gates. A single live draw carries all five events. -/
def markedReplayFailure (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (cutoff K : ℕ) : Set (MarkedExperiment sites) :=
  {z | z.1.1.1 ∈ idealFails cutoff (initialMarked z.2.val K) ∪
        activeDisagrees cutoff (initialMarked z.2.val K) ∨
      ¬Intact (sampleVolume sites z.1.2) (inspectionBox z.2.val ((K+1)*cutoff+1)) ∨
      markedExperimentProject z ∈ originalMarkedGapHit corners inside cells (K+1) ∨
      markedExperimentProject z ∈ originalMarkedExteriorFailure cutoff K}

/-- Quantitative marked-root base and physical-gate union on the actual
live law. The only volume term is the physical boundary fraction. -/
theorem markedReplayFailure_le [Nonempty sites] (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (cutoff K : ℕ) (rawError : ℝ)
    (hraw : ∀ a : sites,
      (Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).real
        (idealFails cutoff (initialMarked a.val K) ∪ activeDisagrees cutoff (initialMarked a.val K)) ≤ rawError) :
    let radius := (K+1)*cutoff+1
    let D := originalMarkedGapHit corners inside cells (K+1)
    let E := originalMarkedExteriorFailure (sites := sites) cutoff K
    let μ := cond (finiteRootLaw sites p rate) (finiteRootMarked sites)
    (markedExperimentLaw sites p rate).real (markedReplayFailure corners inside cells cutoff K) ≤
      rawError + ((2*radius+1)^d : ℕ)*(2*d : ℕ)*(rate : ℝ) +
      (sites.filter (fun a => ¬HasShell sites (inspectionBox a radius))).card/(sites.card : ℝ) +
      (∫ w, D.indicator (1 : MarkedRootSample sites → ℝ) w ∂μ) +
      (∫ w, E.indicator (1 : MarkedRootSample sites → ℝ) w ∂μ) := by
  intro radius D E μ
  let ν := markedExperimentLaw sites p rate
  let S (a : sites) := ((idealFails cutoff (initialMarked a.val K) ∪
    activeDisagrees cutoff (initialMarked a.val K)) ×ˢ (Set.univ : Set (Site d → Matching d))) ×ˢ
      (Set.univ : Set (CutSample sites))
  let T (a : sites) : Set (FaceExperiment sites) := if HasShell sites (inspectionBox a.val radius)
    then Set.univ ×ˢ {c | ¬Intact (sampleVolume sites c) (inspectionBox a.val radius)} else ∅
  let X := {z : MarkedExperiment sites | z.1 ∈ S z.2}
  let Y := {z : MarkedExperiment sites | z.1 ∈ T z.2}
  let Z := (Set.univ : Set (FaceExperiment sites)) ×ˢ {a : sites | ¬HasShell sites (inspectionBox a.val radius)}
  let U := markedExperimentProject ⁻¹' D
  let W := markedExperimentProject ⁻¹' E
  have hs : markedReplayFailure corners inside cells cutoff K ⊆ (((X ∪ Y) ∪ Z) ∪ U) ∪ W := by
    intro z hz
    rcases hz with hs | hs | hs | hs
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hs,trivial⟩,trivial⟩)))
    · by_cases h : HasShell sites (inspectionBox z.2.val radius)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa [Y,T,h] using hs))))
      · exact Or.inl (Or.inl (Or.inr ⟨trivial,h⟩))
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  let cutError : ℝ := ((2*radius+1)^d : ℕ)*(2*d : ℕ)*(rate : ℝ)
  have avg_le (A : sites → Set (FaceExperiment sites)) (r : ℝ)
      (h : ∀ a, (faceExperimentLaw sites p rate).real (A a) ≤ r) :
      ν.real {z | z.1 ∈ A z.2} ≤ r := by
    refine (uniform_section_real_le p rate A).trans ?_
    have hn : (0 : ℝ) < sites.card := by
      exact_mod_cast (show 0 < sites.card by simpa only [Fintype.card_coe] using (Fintype.card_pos : 0 < Fintype.card sites))
    apply (div_le_iff₀ hn).mpr
    simpa [Finset.sum_const,Fintype.card_coe,nsmul_eq_mul,mul_comm r] using
      (Finset.sum_le_sum (fun a _ => h a) : (∑ a : sites, _) ≤ ∑ _a : sites, r)
  have hx : ν.real X ≤ rawError := avg_le S rawError fun a => by
    simp only [S,faceExperimentLaw,measureReal_prod_prod]
    have h := hraw a
    simpa [Measure.real] using h
  have hy : ν.real Y ≤ cutError := avg_le T cutError fun a => by
    by_cases h : HasShell sites (inspectionBox a.val radius)
    · have he := local_cut_failure_le sites (inspectionBox a.val radius) h rate
      have hc : (inspectionBox a.val radius).card ≤ (2*radius+1)^d := inspectionBox_card _ _
      have hf : ((inspectionBox a.val radius).card : ℝ≥0∞)*(2*d : ℕ)*ENNReal.ofReal (rate : ℝ) ≠ ⊤ := by finiteness
      have hb := ENNReal.toReal_mono hf he
      simp only [T,if_pos h,faceExperimentLaw,measureReal_prod_prod]
      have hl : (((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
        (Measure.infinitePi (fun _ : Site d => uniformMatching d)))).real Set.univ = 1 := by simp [Measure.real]
      rw [hl,one_mul]
      simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal rate.property.1] at hb
      exact hb.trans (by dsimp [cutError]; gcongr <;> exact rate.property.1)
    · simp only [T,if_neg h,measureReal_empty]; dsimp [cutError]; exact mul_nonneg (by positivity) rate.property.1
  have hz : ν.real Z = (sites.filter (fun a => ¬HasShell sites (inspectionBox a radius))).card /
      (sites.card : ℝ) := by
    rw [show ν.real Z = (faceExperimentLaw sites p rate).real Set.univ *
      (uniformOn (Set.univ : Set sites)).real {a | ¬HasShell sites (inspectionBox a.val radius)} from
      measureReal_prod_prod _ _]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_mul]
    let D' := sites.filter (fun a => ¬HasShell sites (inspectionBox a radius))
    have hfin : {a : sites | ¬HasShell sites (inspectionBox a.val radius)} =
        ↑(Finset.univ.filter (fun a : sites => a.val ∈ D')) := by
      ext a
      simp [D',a.property]
    have hcard : (Finset.univ.filter (fun a : sites => a.val ∈ D')).card = D'.card := by
      rw [show Finset.univ.filter (fun a : sites => a.val ∈ D') = D'.subtype (· ∈ sites) by ext a; simp,
        Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem fun _ ha => (Finset.mem_filter.mp ha).1
    rw [hfin,uniformOn_univ,Measure.count_apply_finset,hcard]
    simp [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul,Fintype.card_coe,D']
  have hu := markedExperiment_physical_le p rate hp D (fun _ h => h.1)
  have hw := markedExperiment_physical_le p rate hp E (fun _ h => originalMarkedExteriorFailure_marked cutoff K h)
  calc
    _ ≤ ν.real ((((X ∪ Y) ∪ Z) ∪ U) ∪ W) := measureReal_mono hs
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add hx hy)) hz.le)) hu)) hw)

/-- The padded score identity on the complement of the very same
failure event whose annealed mass is bounded above. -/
theorem markedExperiment_padded_scores
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (z : MarkedExperiment sites) (hgood : z ∉ markedReplayFailure corners inside cells cutoff K)
    (fresh : Fin (initialMarked z.2.val K).idealSize → Matching d)
    (axis : Fin d) (p : I) (m : ℕ) (hm : m+1 ≤ K) (k : ℕ) (hk : k ≤ m+1)
    (rank : StagePort (initialMarked z.2.val K) ↪ ℕ)
    (embed : (sampleVolume sites z.1.2).Dart ↪ ℕ)
    (source : StageLocalSource (initialMarked z.2.val K))
    (unused : StageForestTape (initialMarked z.2.val K) K)
    (fallback : StageScans (initialMarked z.2.val K)) :
    let w := markedExperimentProject z
    let V := sampleVolume sites z.1.2
    let ω := fun x => (extendMarkedTable w.1.1 x).2
    let core := V.retainedCore (profileEnvironment sites w.1.1) (finiteMarkField w.1.1) (corners w.1) (inside w.1)
    let S := V.signsOfCoins ω (fun q => source.1 (.inl (embed q.val.val.val)))
    let G := V.directed ω core (V.orientationFromSigns ω core S)
    let t := actualMarkedTree V cutoff n z.2.val K K rank embed (markedStage_address_length_le z.2.val K)
      (((z.1.1.1,(z.1.1.2,fresh)),source),unused)
    ∃ x : V.Interior ω core, x.val = z.2 ∧
      Affine.CutVolume.bulkTrialAt V ω core S axis (p : ℝ) k z.2 = idealDecoratedEnergy p axis K k (by omega) t ∧
      Affine.remaining G (Affine.CutVolume.increment V ω core S axis (p : ℝ)) k x =
        (d : ℝ)*idealRootScore p axis k (IdealDecoratedTree.level (K+1) k (by omega) t) := by
  intro w V ω core S G t
  have hi : Intact V (inspectionBox z.2.val ((K+1)*cutoff+1)) :=
    not_not.mp (fun h => hgood (Or.inr (Or.inl h)))
  exact originalMarked_padded_scores corners inside cells hcover cutoff n K hc hn w
    (markedExperimentProject_marked z) z.1.1.1 (z.1.1.2,fresh) rfl
    (fun h => hgood (Or.inl (Or.inr h))) (fun h => hgood (Or.inl (Or.inl h)))
    (fun h => hgood (Or.inr (Or.inr (Or.inl h)))) (fun h => hgood (Or.inr (Or.inr (Or.inr h))))
    axis p m hm k hk embed rank source unused fallback
    (fun x hx => hi x (markedStopped_footprint_subset cutoff z.2.val K hc (finiteMarkField w.1.1) hx))

end
end LorentzMirror.Affine.Raw
