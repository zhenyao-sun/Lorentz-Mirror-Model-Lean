import LorentzMirror.Affine.FaceSignedExperiment
import LorentzMirror.Affine.PhysicalFaceLocality

open MeasureTheory ProbabilityTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}

abbrev FacePhysicalCoins (sites : Finset (Site d)) :=
  (MarkedSample sites × CutSample sites) × (ℕ → Bool)

def facePhysicalCoinsLaw (sites : Finset (Site d)) (p rate : I) : Measure (FacePhysicalCoins sites) :=
  (markedFiniteLaw sites p rate).prod (Measure.infinitePi fun _ : ℕ => fairCoin)

instance (p rate : I) : IsProbabilityMeasure (facePhysicalCoinsLaw sites p rate) := by
  unfold facePhysicalCoinsLaw markedFiniteLaw
  infer_instance

def faceSignedFiniteProject {s : SearchState d} {K : ℕ} (z : SignedStageSection sites s K) :
    FacePhysicalCoins sites :=
  ((sites.restrict (faceExperimentPhysical (signedStageBase z)).1,z.1),fun j => z.2.1.2.1 (.inl j))

theorem faceSignedFiniteProject_measurePreserving (s : SearchState d) (K : ℕ) (p rate : I) :
    MeasurePreserving (faceSignedFiniteProject (sites := sites) (s := s) (K := K))
      (signedStageSectionLaw sites s K p rate) (facePhysicalCoinsLaw sites p rate) := by
  let μ := markedEnvironmentLaw d (p : ℝ)
  let : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  have h : MeasurePreserving (Prod.map sites.restrict id) (μ.prod (cutLaw sites rate))
      (markedFiniteLaw sites p rate) :=
    (MeasurePreserving.mk sites.measurable_restrict (markedEnvironmentLaw_map_profile _ _)).prod
      (MeasurePreserving.id _)
  exact (h.prod (MeasurePreserving.id _)).comp (faceSignedOriginal_measurePreserving (sites := sites) s K p rate)

variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

def physicalFaceScore
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p : ℝ) (k : ℕ) (x : sites) (z : FacePhysicalCoins sites) : ℝ :=
  let V := sampleVolume sites z.1.2
  let ω := profileEnvironment sites z.1.1
  let core := markedBulkCore corners inside z.1
  let S := V.signsOfCoins ω (fun q => z.2 (embed z.1.2 q.val.val.val))
  let O := V.orientationFromSigns ω core S
  let G := V.directed ω core O
  let a := increment V ω core S axis p
  bondScore V ω core O (G.fluxWeight a (trial G a k)) (x,(normal,true))

private theorem faceTrialScore_centered_measurable
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p : ℝ) (k : ℕ) (x y : sites) (f : ℝ × ℝ → ℝ) :
    Measurable (fun z => f (physicalFaceScore corners inside embed axis normal p k x z,
      physicalFaceScore corners inside embed axis normal p k y z)) := by
  apply measurable_from_prod_countable_right
  intro w
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let core := markedBulkCore corners inside w
  let g (x : sites) (u : V.PathCoins ω) :=
    let S := V.signsOfCoins ω u
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let a := increment V ω core S axis p
    bondScore V ω core O (G.fluxWeight a (trial G a k)) (x,(normal,true))
  let pick (u : ℕ → Bool) (q : V.PathRepresentative ω) := u (embed w.2 q.val.val.val)
  have hp : Measurable pick := by
    refine measurable_pi_iff.mpr fun q => ?_
    exact measurable_pi_apply (embed w.2 q.val.val.val)
  exact (measurable_of_countable (fun u => f (g x u,g y u))).comp hp

theorem physicalFaceScore_payoff (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p rate : I) (k : ℕ) (x y : sites) (f : ℝ × ℝ → ℝ) :
    let g (z : FacePhysicalCoins sites) := f (physicalFaceScore corners inside embed axis normal p k x z,
      physicalFaceScore corners inside embed axis normal p k y z)
    Measurable g ∧ Integrable g (facePhysicalCoinsLaw sites p rate) := by
  intro g
  have hm : Measurable g := faceTrialScore_centered_measurable corners inside embed axis normal p k x y f
  refine ⟨hm,?_⟩
  rw [facePhysicalCoinsLaw,integrable_prod_iff hm.aestronglyMeasurable]
  have : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  refine ⟨ae_of_all _ (fun w => ?_),Integrable.of_finite⟩
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let core := markedBulkCore corners inside w
  let h (x : sites) (u : V.PathCoins ω) :=
    let S := V.signsOfCoins ω u
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let a := increment V ω core S axis (p : ℝ)
    bondScore V ω core O (G.fluxWeight a (trial G a k)) (x,(normal,true))
  let f' (u : V.PathCoins ω) := f (h x u,h y u)
  let pick (u : ℕ → Bool) (q : V.PathRepresentative ω) := u (embed w.2 q.val.val.val)
  have ht : MeasurePreserving pick (Measure.infinitePi fun _ : ℕ => fairCoin) (V.pathCoinLaw ω) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),ambient_physical_coins_law V ω (embed w.2)⟩
  exact ((ht.integrable_comp (measurable_of_countable f').aestronglyMeasurable).2
    (Integrable.of_finite : Integrable f' _))

variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The four failures tested on the same unpadded original draw on
which the two physical bonds are sampled with replacement. -/
def faceReplayFailure (cells : Finset (Site d)) (root : R → sites) (normal : Fin d) (cutoff K : ℕ)
    (hc : 1 < cutoff) : Set (FaceExperiment sites × (R × R)) :=
  let r (j : R) := (root j).val
  let project (z : FaceExperiment sites × (R × R)) :=
    ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
  faceBaseFailure r normal K cutoff ∪
    (project ⁻¹' originalCellGapHit corners inside cells r normal K) ∪
    originalFaceSameRoot r cutoff normal K hc (faceInspectionRegion r ((K+1)*cutoff+1)) ∪
    {z | selectedAdaptiveCross (sampleVolume sites z.1.2)
      (markedBulkCore corners inside (project z).1) r z.2.1 z.2.2 cutoff normal K hc
      (faceExperimentPhysical z.1).1}

/-- Group the actual two local failures before charging the exterior
pair. All three masses are on the same law as the chronological score. -/
theorem faceReplayFailure_real_le
    (p rate : I) (cells : Finset (Site d)) (root : R → sites) (normal : Fin d)
    (cutoff K : ℕ) (hc : 1 < cutoff) :
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let r (j : R) := (root j).val
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    let A := faceBaseFailure r normal K cutoff
    let D := project ⁻¹' originalCellGapHit corners inside cells r normal K
    let S := originalFaceSameRoot r cutoff normal K hc (faceInspectionRegion r ((K+1)*cutoff+1))
    let C := {z | selectedAdaptiveCross (sampleVolume sites z.1.2)
      (markedBulkCore corners inside (project z).1) r z.2.1 z.2.2 cutoff normal K hc
      (faceExperimentPhysical z.1).1}
    μ.real (faceReplayFailure corners inside cells root normal cutoff K hc) ≤
      μ.real A + μ.real (D ∪ S) + μ.real C := by
  intro μ r project A D S C
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have he : faceReplayFailure corners inside cells root normal cutoff K hc = A ∪ (D ∪ S) ∪ C :=
    union_assoc A D S ▸ rfl
  rw [he]
  exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)

/-- Each sample of the live physical pair has its fixed-slot ideal
score on success. Both scores use the same ambient path sign tape. -/
theorem physicalFaceScore_signed_match
    (cells : Finset (Site d)) (root : R → sites) (normal axis : Fin d) (cutoff n K k : ℕ)
    (hc : 1 < cutoff) (hn : cutoff * (4 * searchBudget d K) ≤ n)
    (hk : k ≤ K) (hK : 0 < K) (p : I) (rt : R × R)
    (hcover : ∀ x ∈ faceInspectionRegion (fun j => (root j).val) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (rank : StagePort (initial (root rt.1).val (root rt.2).val normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (z : SignedStageSection sites (initial (root rt.1).val (root rt.2).val normal K) K)
    (hgood : (signedStageBase z,rt) ∉ faceReplayFailure corners inside cells root normal cutoff K hc)
    (second : Bool) :
    let x := if second then root rt.2 else root rt.1
    let F := faceSignedForest cutoff n rank embed z
    physicalFaceScore corners inside embed axis normal (p : ℝ) k x (faceSignedFiniteProject z) =
      idealFaceMidpointScore p axis normal K k (by omega)
        (F (midpointRootSlot (root rt.1).val (root rt.2).val normal K second false))
        (F (midpointRootSlot (root rt.1).val (root rt.2).val normal K second true)) := by
  intro x F
  obtain ⟨h,q,b,l,r,hl,hr,hq,hq',_,hscore⟩ := faceExperiment_chronological_score corners inside cells
    (fun j => (root j).val) cutoff n normal K hc hn (signedStageBase z,rt) hcover axis p k hk hK second
    (fun h => hgood (Or.inl (Or.inl (Or.inl h))))
    (fun h => hgood (Or.inl (Or.inl (Or.inr h))))
    (fun h => hgood (Or.inl (Or.inr h)))
    (fun h => hgood (Or.inr h)) z.2.1.1.2.2 rank (embed z.1) z.2.1.2 z.2.2
  let V := sampleVolume sites z.1
  let w := (faceSignedFiniteProject z).1
  let ξ := profileEnvironment sites w.1
  let ω := fun y => ((faceExperimentPhysical (signedStageBase z)).1 y).2
  let core := markedBulkCore corners inside w
  have hs : V.scatter ξ = V.scatter ω := by
    funext y
    cases y with
    | inl a =>
      change V.scatter ξ (.inl a) = V.scatter ω (.inl a)
      have he : ξ a.1.val = ω a.1.val := by
        change (if hz : a.1.val ∈ sites then
          ((faceExperimentPhysical (signedStageBase z)).1 a.1.val).2
          else Matching.straight d) = ω a.1.val
        exact if_pos (show a.1.val ∈ sites from a.1.property)
      simp [Moments.CutVolume.scatter,he]
    | inr a => rfl
  have hq₀ : (positiveBond V ω core _ q) = (x,(normal,true)) := by
    apply Prod.ext
    · apply Subtype.ext
      cases second <;> exact hq
    · exact hq'
  have h := ambientBondTrialScore_scatter_congr V hs core
    (fun a => z.2.1.2.1 (.inl (embed z.1 a))) axis (p : ℝ) k (x,(normal,true))
  erw [hq₀] at hscore
  exact h.trans hscore

end
end LorentzMirror.Affine.Raw
