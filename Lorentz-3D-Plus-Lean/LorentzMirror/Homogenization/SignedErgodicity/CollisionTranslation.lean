import LorentzMirror.Homogenization.SignedErgodicity.InfiniteCollisionBudget
import LorentzMirror.Homogenization.ZeroOrbitCellTranslation

open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- The real two-sided trajectory equality predicate is equivariant
under a common physical translation of the two named incidences. -/
theorem sameTrajectory_translate_iff (ω : Environment d) (x : Site d) (a b' : State d) :
    trajectoryBonds (translate x ω) a = trajectoryBonds (translate x ω) b' ↔
      trajectoryBonds ω (shiftState x a) = trajectoryBonds ω (shiftState x b') := by
  rw [← trajectoryBonds_shiftState,← trajectoryBonds_shiftState]
  exact ⟨congrArg (fun s => shiftBond x '' s),fun h => Set.image_injective.mpr (shiftBond x).injective h⟩

/-- Exact covariance of the rooted core collision count. A block
shift changes names by the physical state bijection and preserves its
ordered multiplicities. -/
theorem ae_zeroCoreCollisionCount_translate (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (S : Finset (State d)) (q : Site d) :
    ∀ᵐ z ∂unsignedZeroLaw b d p,
      let z' := translateZeroGeometry (B := B) q z
      zeroCoreCollisionCount (fun y => (z'.2 y).2) (zeroSampleCore (B := B) L M K slope z') S =
        zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z)
          (S.map (shiftStateEquiv (cellOffset B q)).toEmbedding) := by
  filter_upwards [ae_zeroSampleCore_translate (B := B) (b := b) (d := d) L M K slope p hb] with z hz
  let z' := translateZeroGeometry (B := B) q z
  let x := cellOffset B q
  let ω : Environment d := fun y => (z.2 y).2
  let K₀ := zeroSampleCore (B := B) L M K slope z
  let K₁ := zeroSampleCore (B := B) L M K slope z'
  let E := (shiftStateEquiv x).toEmbedding
  let F := E.prodMap E
  change zeroCoreCollisionCount (translate x ω) K₁ S = zeroCoreCollisionCount ω K₀ (S.map E)
  unfold zeroCoreCollisionCount
  have he : (S.map E ×ˢ S.map E) = (S ×ˢ S).map F := by
    ext xy
    simp only [Finset.mem_product,Finset.mem_map]
    constructor
    · rintro ⟨⟨a,ha,h₁⟩,⟨b',hb',h₂⟩⟩
      exact ⟨(a,b'),⟨ha,hb'⟩,Prod.ext h₁ h₂⟩
    · rintro ⟨⟨a,b'⟩,⟨ha,hb'⟩,h⟩
      exact ⟨⟨a,ha,congrArg Prod.fst h⟩,⟨b',hb',congrArg Prod.snd h⟩⟩
  rw [he,Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro xy _
  change (xy.1.1 ∈ K₁ ∧ xy.2.1 ∈ K₁ ∧
    Nonreturning (translate x ω) xy.1 ∧ Nonreturning (translate x ω) xy.2 ∧
      trajectoryBonds (translate x ω) xy.1 = trajectoryBonds (translate x ω) xy.2) ↔
    ((x+xy.1.1) ∈ K₀ ∧ (x+xy.2.1) ∈ K₀ ∧ Nonreturning ω (shiftState x xy.1) ∧
      Nonreturning ω (shiftState x xy.2) ∧
        trajectoryBonds ω (shiftState x xy.1) = trajectoryBonds ω (shiftState x xy.2))
  rw [show xy.1.1 ∈ K₁ ↔ x+xy.1.1 ∈ K₀ from hz q xy.1.1,
    show xy.2.1 ∈ K₁ ↔ x+xy.2.1 ∈ K₀ from hz q xy.2.1,
    nonreturning_translate_iff,nonreturning_translate_iff,sameTrajectory_translate_iff]

/-- Every translated physical observation region has exactly the
same annealed collision count as its original region. -/
theorem integral_zeroCoreCollision_shift (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (S : Finset (State d)) (q : Site d) :
    (∫ z : RootedZeroCutSample b d, (zeroCoreCollisionCount (fun y => (z.2 y).2)
      (zeroSampleCore (B := B) L M K slope z)
      (S.map (shiftStateEquiv (cellOffset B q)).toEmbedding) : ℝ) ∂unsignedZeroLaw b d p) =
    ∫ z : RootedZeroCutSample b d, (zeroCoreCollisionCount (fun y => (z.2 y).2)
      (zeroSampleCore (B := B) L M K slope z) S : ℝ) ∂unsignedZeroLaw b d p := by
  let f (z : RootedZeroCutSample b d) : ℝ :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z) S
  have hf : Measurable f := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_zeroCoreCollisionCount (B := B) L K M slope S)
  let T := translateZeroGeometry (B := B) (b := b) q
  have hT : MeasurePreserving T (unsignedZeroLaw b d p) (unsignedZeroLaw b d p) :=
    translateZeroGeometry_preserves (B := B) (b := b) p q
  calc
    _ = ∫ z, f (T z) ∂unsignedZeroLaw b d p := by
      apply integral_congr_ae
      exact (ae_zeroCoreCollisionCount_translate (B := B) hb p L K M slope S q).mono
        fun z hz => congrArg (fun n : ℕ => (n : ℝ)) hz.symm
    _ = _ := by
      rw [← integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable,hT.map_eq]

theorem zeroCoreCollisionCount_mono (ω : Environment d) (K : Set (Site d))
    {S T : Finset (State d)} (h : S ⊆ T) :
    zeroCoreCollisionCount ω K S ≤ zeroCoreCollisionCount ω K T := by
  unfold zeroCoreCollisionCount
  apply Finset.card_le_card
  intro ab hab
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h ha,h hb⟩,hc⟩

theorem stateBlock_map_shift (x : Site d) (R : ℕ) :
    ((Moments.CutVolume.cellSites 0 R) ×ˢ (Finset.univ : Finset (Port d))).map
      (shiftStateEquiv x).toEmbedding =
      Moments.CutVolume.cellSites x R ×ˢ (Finset.univ : Finset (Port d)) := by
  ext a
  simp only [Finset.mem_map,Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨s,hs,rfl⟩
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp hs i
    change x i ≤ x i+s.1 i ∧ x i+s.1 i < x i + (R : ℤ)
    simp only [Pi.zero_apply,zero_add] at hi
    omega
  · intro ha
    let s := shiftState (-x) a
    refine ⟨s,?_ ,(shiftStateEquiv x).right_inv a⟩
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp ha i
    change (0 : ℤ) ≤ -x i+a.1 i ∧ -x i+a.1 i < (0 : ℤ)+R
    omega

set_option maxHeartbeats 600000 in
/-- A fixed cell enlargement of an expanding observation block preserves
vanishing normalized core-collision probability. -/
theorem tendsto_zeroCoreCollision_enlargement {n : ℕ} (p slope : ℝ) (a : Fin (n+3))
    (hb : 3 ≤ b) (L K M J : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    Tendsto (fun k =>
      (∫ z : RootedZeroCutSample b (n+3), (zeroCoreCollisionCount (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z)
        (Moments.CutVolume.cellSites (fun _ => -(B : ℤ)*(J : ℤ)) (B*(b^k+2*J)) ×ˢ
          (Finset.univ : Finset (Port (n+3)))) : ℝ) ∂unsignedZeroLaw b (n+3) p) /
      (((B : ℝ)*(b : ℝ)^k)^(n+3))^2) atTop (𝓝 0) := by
  let d := n+3
  let N (k : ℕ) := ((B : ℝ)*(b : ℝ)^k)^d
  let q : Site d := fun _ => -(J : ℤ)
  let x := cellOffset B q
  let μ := unsignedZeroLaw b d p
  let A (r : ℕ) := Moments.CutVolume.cellSites x (B*r) ×ˢ (Finset.univ : Finset (Port d))
  let Z (r : ℕ) := Moments.CutVolume.cellSites (0 : Site d) (B*r) ×ˢ (Finset.univ : Finset (Port d))
  let X (S : Finset (State d)) (z : RootedZeroCutSample b d) : ℝ :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z) S
  have hx : x = fun _ => -(B : ℤ)*(J : ℤ) := by
    funext i
    simp [x,cellOffset,q]
  rw [← hx]
  change Tendsto (fun k => (∫ z, X (A (b^k+2*J)) z ∂μ)/(N k)^2) atTop (𝓝 0)
  have ht := tendsto_zeroBlockCollision_normalized (B := B) (b := b) p slope a hb
    L K M hK hs hP hη transverse hne
  have hn (k : ℕ) : 0 < N k := by
    dsimp [N]
    exact pow_pos (mul_pos (by exact_mod_cast NeZero.pos B)
      (pow_pos (by exact_mod_cast NeZero.pos b) _)) _
  have hsmall : ∀ᶠ k : ℕ in atTop, b^k+2*J ≤ b^(k+1) := by
    have ht' := tendsto_pow_atTop_atTop_of_one_lt (show 1 < b by omega)
    filter_upwards [(tendsto_atTop.mp ht') J] with k hk
    rw [pow_succ]
    nlinarith only [hk,hb]
  have hnormalize (k : ℕ) :
      (N (k+1))^2 = (N k)^2 * ((b : ℝ)^d)^2 := by
    dsimp [N]
    have he : (B : ℝ)*(b : ℝ)^(k+1) = ((B : ℝ)*(b : ℝ)^k)*(b : ℝ) := by
      rw [pow_succ,mul_assoc]
    rw [he,mul_pow,mul_pow]
  have hlim := (tendsto_const_nhds.mul (ht.comp (tendsto_add_atTop_nat 1))
    (f := fun _ : ℕ => ((b : ℝ)^d)^2))
  simp only [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (sq_nonneg _)) ?_ hlim
  filter_upwards [hsmall] with k hk
  have hsub : A (b^k+2*J) ⊆ A (b^(k+1)) := by
    intro s hs'
    have hm := (Finset.mem_product.mp hs').1
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp hm i
    have hh : (↑(B*(b^k+2*J)) : ℤ) ≤ ↑(B*b^(k+1)) := by
      exact_mod_cast Nat.mul_le_mul_left B hk
    exact ⟨hi.1,hi.2.trans_le (by omega)⟩
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hi (S : Finset (State d)) : Integrable (X S) μ := by
    have he : Measurable (X S) := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_zeroCoreCollisionCount (B := B) L K M slope S)
    apply (integrable_const ((S ×ˢ S).card : ℝ)).mono' he.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hbnd := integral_mono (hi (A (b^k+2*J))) (hi (A (b^(k+1))))
    (fun z => Nat.cast_le.mpr (zeroCoreCollisionCount_mono _ _ hsub))
  have heq : (∫ z, X (A (b^(k+1))) z ∂μ) = ∫ z, X (Z (b^(k+1))) z ∂μ := by
    have he := integral_zeroCoreCollision_shift (B := B) (b := b) (d := d)
      (by omega) p L K M slope (Z (b^(k+1))) q
    rwa [show (Z (b^(k+1))).map (shiftStateEquiv x).toEmbedding = A (b^(k+1)) from
      stateBlock_map_shift x _] at he
  rw [heq] at hbnd
  refine (div_le_div_of_nonneg_right hbnd (sq_nonneg _)).trans ?_
  change _ ≤ ((b : ℝ)^d)^2 * ((∫ z, X (Z (b^(k+1))) z ∂μ)/(N (k+1))^2)
  rw [hnormalize]
  have hbd : (0 : ℝ) < (b : ℝ)^d := pow_pos (by exact_mod_cast (NeZero.pos b)) _
  field_simp [(hn k).ne',hbd.ne'] <;> exact le_rfl

end LorentzMirror.Homogenization
