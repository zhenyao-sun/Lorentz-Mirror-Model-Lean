import LorentzMirror.Homogenization.SignedErgodicity.RootedBlockCollision

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw
open Moments.CutVolume

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Actual physical pair count at the given ambient observation root. -/
noncomputable def ambientBlockCollision (top L K M : ℕ) (slope : ℝ) (R : ℕ)
    (c : AmbientCell d (b^top)) (field : Site d → Bool × Matching d) : ℕ :=
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let V := sampleVolume sites (fun _ => false)
  let core := fullBoxKineticCore anchor (NeZero.pos b) L K M slope
    (sites.restrict field,fun _ => false)
  (selectedSamePathPairs V (fun y => (field y).2) core (cellSites (ambientCellCorner B c) (B*R))).card

theorem measurable_ambientBlockCollision (top L K M : ℕ) (slope : ℝ) (R : ℕ) :
    Measurable (fun z : AmbientCell d (b^top) × (Site d → Bool × Matching d) =>
      ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R z.1 z.2) := by
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let cut : CutSample sites := fun _ => false
  let V := sampleVolume sites cut
  let F (z : AmbientCell d (b^top) × MarkedSample sites) : ℕ :=
    (selectedSamePathPairs V (profileEnvironment sites z.2)
      (fullBoxKineticCore anchor (NeZero.pos b) L K M slope (z.2,cut))
      (cellSites (ambientCellCorner B z.1) (B*R))).card
  have hm : Measurable F := measurable_of_countable _
  have he : (fun z : AmbientCell d (b^top) × (Site d → Bool × Matching d) =>
      ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R z.1 z.2) =
      F ∘ (fun z => (z.1,sites.restrict z.2)) := by
    funext z
    exact fullBox_originalPairCount_loc anchor (NeZero.pos b) L K M slope cut _ z.2
  rw [he]
  exact hm.comp (measurable_fst.prodMk (sites.measurable_restrict.comp measurable_snd))

theorem ambientBlockCollision_le (top L K M : ℕ) (slope : ℝ) (R : ℕ)
    (c : AmbientCell d (b^top)) (field : Site d → Bool × Matching d) :
    ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c field ≤
      ((cellSites (ambientCellCorner B c) (B*R)).card*(2*d))^2 := by
  unfold ambientBlockCollision selectedSamePathPairs
  dsimp only
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_coe]
  rw [← pow_two]
  exact Nat.pow_le_pow_left (selectedFaceJumps_card _) _

theorem integrable_ambientBlockCollision (p : ℝ) (top L K M : ℕ) (slope : ℝ) (R : ℕ)
    (c : AmbientCell d (b^top)) :
    Integrable (fun ξ => (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c ξ : ℝ))
      (markedEnvironmentLaw d p) := by
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let cut : CutSample sites := fun _ => false
  let V := sampleVolume sites cut
  let region := cellSites (ambientCellCorner B c) (B*R)
  let F (w : MarkedSample sites) : ℝ :=
    ((selectedSamePathPairs V (profileEnvironment sites w)
      (fullBoxKineticCore anchor (NeZero.pos b) L K M slope (w,cut)) region).card : ℝ)
  let μ := markedEnvironmentLaw d p
  let : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let ν := μ.map sites.restrict
  let : IsFiniteMeasure ν := μ.isFiniteMeasure_map sites.restrict
  have hi : Integrable F ν := Integrable.of_finite
  have hm : Measurable F := measurable_of_countable _
  have hrest := Integrable.comp_measurable (μ := μ) (g := F) (f := sites.restrict) hi sites.measurable_restrict
  have heq : (fun ξ : Site d → Bool × Matching d =>
      (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c ξ : ℝ)) =
      (fun ξ => F (sites.restrict ξ)) := by
    funext ξ
    exact congrArg (fun k : ℕ => (k : ℝ))
      (fullBox_originalPairCount_loc anchor (NeZero.pos b) L K M slope cut region ξ)
  rw [heq]
  simpa only [Function.comp_def] using hrest

private theorem measurable_ambientCollisionENN (top L K M : ℕ) (slope : ℝ) (R : ℕ) :
    Measurable (fun z : AmbientCell d (b^top) × (Site d → Bool × Matching d) =>
      (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R z.1 z.2 : ℝ≥0∞)) :=
  (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
    (measurable_ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R)

theorem measurable_rootedBlockCollision (top L K M : ℕ) (slope : ℝ) (R : ℕ) :
    Measurable (fun z : RootedZeroCutSample b d =>
      let c := digitAmbientRoot (fun j k => z.1 (j,k)) top
      let x := ambientCellCorner B c
      (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c (fun y => z.2 (-x+y)) : ℝ≥0∞)) := by
  let T (z : RootedZeroCutSample b d) : AmbientCell d (b^top) × (Site d → Bool × Matching d) :=
    let c := digitAmbientRoot (fun j k => z.1 (j,k)) top
    (c,fun y => z.2 (-ambientCellCorner B c+y))
  let g (z : AmbientCell d (b^top) × (Site d → Bool × Matching d)) : ℝ≥0∞ :=
    ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R z.1 z.2
  have hT : Measurable T := (uncenterMarkedEnvironment_preserves (b := b) (d := d) B top 0).measurable
  have hg : Measurable g := measurable_ambientCollisionENN (d := d) (B := B) (b := b) top L K M slope R
  change Measurable (g ∘ T)
  exact hg.comp hT

/-- Integrating a finite collision count with the exact rooted chart
uses the original marked law in every digit fibre. -/
theorem rootedBlockCollision_lintegral_le (p : ℝ) (top L K M : ℕ) (slope : ℝ) (R : ℕ)
    (C : ℝ≥0∞)
    (hC : ∀ c : AmbientCell d (b^top),
      (∫⁻ ξ, (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c ξ : ℝ≥0∞)
        ∂markedEnvironmentLaw d p) ≤ C) :
    (∫⁻ z : RootedZeroCutSample b d,
      let c := digitAmbientRoot (fun j k => z.1 (j,k)) top
      let x := ambientCellCorner B c
      (ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R c (fun y => z.2 (-x+y)) : ℝ≥0∞)
      ∂unsignedZeroLaw b d p) ≤ C := by
  let ν := uniformOn (Set.univ : Set (AmbientCell d (b^top)))
  let μ := markedEnvironmentLaw d p
  let g (z : AmbientCell d (b^top) × (Site d → Bool × Matching d)) : ℝ≥0∞ :=
    ambientBlockCollision (d := d) (B := B) (b := b) top L K M slope R z.1 z.2
  have hg : Measurable g :=
    measurable_ambientCollisionENN (d := d) (B := B) (b := b) top L K M slope R
  have hP := uncenterMarkedEnvironment_preserves (b := b) (d := d) B top p
  let : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  calc
    _ = ∫⁻ z, g z ∂ν.prod μ := hP.lintegral_comp hg
    _ = ∫⁻ c, ∫⁻ ξ, g (c,ξ) ∂μ ∂ν := lintegral_prod g hg.aemeasurable
    _ ≤ ∫⁻ _c : AmbientCell d (b^top), C ∂ν := lintegral_mono hC
    _ = C := by simp

end LorentzMirror.Homogenization
