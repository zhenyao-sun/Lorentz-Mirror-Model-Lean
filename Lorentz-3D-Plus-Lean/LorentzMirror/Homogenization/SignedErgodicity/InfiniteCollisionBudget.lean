import LorentzMirror.Homogenization.SignedErgodicity.OriginalBlockCollision
import LorentzMirror.Homogenization.SignedErgodicity.AmbientCollisionIntegral
import LorentzMirror.Homogenization.SignedErgodicity.CollisionCountLimit

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw
open Moments.CutVolume

set_option maxHeartbeats 1200000 in
/-- The normalized expected count of actual infinite trajectories in
a rooted observation block has a vanishing local term and a decaying
ancestor term, on the same original unsigned law. -/
theorem zeroBlockCollision_le {n B b : ℕ} [NeZero B] [NeZero b]
    (p slope : ℝ) (a : Fin (n+3)) (hb : 3 ≤ b)
    (L sliceCap M k : ℕ) (hK : sliceCap < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(sliceCap*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    let d := n+3
    let N := ((B : ℝ)*(b : ℝ)^k)^d
    let P := B^(d-1)-2*(sliceCap*B^(d-2))
    let D : ℝ := (4*d : ℕ)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := 8*(L : ℝ)*(L+1)+128*(d : ℝ)^2*L*(L+1)^3/slope^2
    let F := 8*(L : ℝ)+128*(d : ℝ)^2*L*(L+1)^2/slope^2
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2*((10*F+20)/(P : ℝ))
    (∫⁻ z : RootedZeroCutSample b d,
      (zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M sliceCap slope z)
        (cellSites 0 (B*b^k) ×ˢ (Finset.univ : Finset (Port d))) : ℝ≥0∞)
      ∂unsignedZeroLaw b d p) ≤
      ENNReal.ofReal (((8*D+32*D^2*A)/N + 32*(D*2^d)^2*G*η^k)*N^2) := by
  intro d N P D η A F G
  let E := (8*D+32*D^2*A)/N + 32*(D*2^d)^2*G*η^k
  let f (z : RootedZeroCutSample b d) : ℝ≥0∞ :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M sliceCap slope z)
      (cellSites 0 (B*b^k) ×ˢ (Finset.univ : Finset (Port d)))
  let g (top : ℕ) (z : RootedZeroCutSample b d) : ℝ≥0∞ :=
    let c := digitAmbientRoot (fun j j' => z.1 (j,j')) top
    let x := ambientCellCorner B c
    ambientBlockCollision (d := d) (B := B) (b := b) top L sliceCap M slope (b^k) c (fun y => z.2 (-x+y))
  let C := ENNReal.ofReal (E*N^2)
  have hN : 0 < N := by
    dsimp [N]
    exact pow_pos (mul_pos (by exact_mod_cast (NeZero.pos B))
      (pow_pos (by exact_mod_cast (NeZero.pos b)) _)) _
  have hg (top : ℕ) : Measurable (g top) :=
    measurable_rootedBlockCollision (d := d) (B := B) (b := b) top L sliceCap M slope (b^k)
  have hae : ∀ᵐ z ∂unsignedZeroLaw b d p, ∀ᶠ top in atTop, f z ≤ g top z :=
    (ae_zeroBlockCollision_eventually_le (B := B) (b := b) (d := d)
      (by omega) p L sliceCap M slope (b^k)).mono fun z hz =>
        hz.mono fun top ht => by
          dsimp only [f,g]
          exact Nat.cast_le.mpr ht
  refine lintegral_le_of_eventual_dominators (μ := unsignedZeroLaw b d p) f g C hg hae ?_
  filter_upwards [eventually_ge_atTop k] with top ht
  apply rootedBlockCollision_lintegral_le (d := d) (B := B) (b := b) p top L sliceCap M slope (b^k) C
  intro c
  let x := ambientCellCorner B c
  let j : Site d := fun i => (c i : ℤ)
  let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let cut : CutSample sites := fun _ => false
  have hcorner : x = scaledCellCorner anchor B j := by
    funext i
    simp [x,ambientCellCorner,scaledCellCorner,anchor,j,sub_eq_add_neg,add_comm]
  let u (ξ : Site d → Bool × Matching d) : ℝ :=
    (ambientBlockCollision (d := d) (B := B) (b := b) top L sliceCap M slope (b^k) c ξ : ℝ)
  have hui : Integrable u (markedEnvironmentLaw d p) :=
    integrable_ambientBlockCollision (d := d) (B := B) (b := b) p top L sliceCap M slope (b^k) c
  have heq (ξ : Site d → Bool × Matching d) :
      u ξ = ((selectedSamePathPairs (sampleVolume sites cut) (fun y => (ξ y).2)
        (fullBoxKineticCore anchor (NeZero.pos b) L sliceCap M slope (sites.restrict ξ,cut))
        (cellSites (scaledCellCorner anchor B j) (B*b^k))).card : ℝ) := by
    change ((selectedSamePathPairs (sampleVolume sites cut) (fun y => (ξ y).2)
      (fullBoxKineticCore anchor (NeZero.pos b) L sliceCap M slope (sites.restrict ξ,cut))
      (cellSites x (B*b^k))).card : ℝ) = _
    rw [hcorner]
  have hactual : (∫ ξ, u ξ ∂markedEnvironmentLaw d p)/N^2 ≤ E := by
    simp_rw [heq]
    exact originalBlockCollision_le anchor j p slope a hb L sliceCap M k k ht le_rfl
      hK hs hP hη transverse hne cut
  have hr := (div_le_iff₀ (pow_pos hN 2)).mp hactual
  have he := ofReal_integral_eq_lintegral_ofReal hui
    (Eventually.of_forall (fun ξ => Nat.cast_nonneg (ambientBlockCollision (d := d) (B := B) (b := b) top L sliceCap M slope (b^k) c ξ)))
  simp only [u,ENNReal.ofReal_natCast] at he
  rw [← he]
  exact ENNReal.ofReal_le_ofReal hr

private theorem tendsto_reciprocal_blockVolume {b B d : ℕ} (hb : 1 < b)
    (hB : 0 < B) (hd : 0 < d) :
    Tendsto (fun k : ℕ => (((B : ℝ)*(b : ℝ)^k)^d)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hbase : (1 : ℝ) < (b : ℝ)^d := one_lt_pow₀ hb' hd.ne'
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (by positivity : 0 ≤ (b : ℝ)^d)) (inv_lt_one_of_one_lt₀ hbase)
  have h := tendsto_const_nhds.mul hpow (f := fun _ : ℕ => (((B : ℝ)^d)⁻¹))
  simp only [mul_zero] at h
  convert h using 1
  funext k
  simp only [mul_pow, mul_inv, ← inv_pow]
  rw [← pow_mul, Nat.mul_comm k d, pow_mul]

set_option maxHeartbeats 1000000 in
/-- Two independently sampled incidences in expanding kinetic blocks
have vanishing expected probability of belonging to the same retained
infinite trajectory. The integrand counts ordered pairs and divides
by the deterministic square of the physical volume. -/
theorem tendsto_zeroBlockCollision_normalized {n B b : ℕ} [NeZero B] [NeZero b]
    (p slope : ℝ) (a : Fin (n+3)) (hb : 3 ≤ b)
    (L sliceCap M : ℕ) (hK : sliceCap < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(sliceCap*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    Tendsto (fun k : ℕ =>
      (∫ z : RootedZeroCutSample b (n+3),
        (zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M sliceCap slope z)
          (cellSites 0 (B*b^k) ×ˢ (Finset.univ : Finset (Port (n+3)))) : ℝ)
        ∂unsignedZeroLaw b (n+3) p)/(((B : ℝ)*(b : ℝ)^k)^(n+3))^2)
      atTop (𝓝 0) := by
  let d := n+3
  let N (k : ℕ) := ((B : ℝ)*(b : ℝ)^k)^d
  let P := B^(d-1)-2*(sliceCap*B^(d-2))
  let D : ℝ := (4*d : ℕ)
  let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
  let A := 8*(L : ℝ)*(L+1)+128*(d : ℝ)^2*L*(L+1)^3/slope^2
  let F := 8*(L : ℝ)+128*(d : ℝ)^2*L*(L+1)^2/slope^2
  let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2*((10*F+20)/(P : ℝ))
  let E (k : ℕ) := (8*D+32*D^2*A)/N k + 32*(D*2^d)^2*G*η^k
  let μ := unsignedZeroLaw b d p
  let S (k : ℕ) := cellSites (0 : Site d) (B*b^k) ×ˢ (Finset.univ : Finset (Port d))
  let count (k : ℕ) (z : RootedZeroCutSample b d) :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M sliceCap slope z) (S k)
  let Q (k : ℕ) := (∫ z, (count k z : ℝ) ∂μ)/(N k)^2
  change Tendsto Q atTop (𝓝 0)
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hl : Tendsto (fun k => (N k)⁻¹) atTop (𝓝 0) :=
    tendsto_reciprocal_blockVolume (by omega : 1 < b) (NeZero.pos B) (by dsimp [d]; omega)
  have hpw := tendsto_pow_atTop_nhds_zero_of_lt_one hη₀ hη
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.mul hl (f := fun _ : ℕ => 8*D+32*D^2*A)).add
      (tendsto_const_nhds.mul hpw (f := fun _ : ℕ => 32*(D*2^d)^2*G))
    simpa only [E,div_eq_mul_inv,mul_zero,add_zero] using h
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hc (k : ℕ) : Integrable (fun z => (count k z : ℝ)) μ := by
    have hh : Measurable (count k) := measurable_zeroCoreCollisionCount (B := B) L sliceCap M slope (S k)
    apply (integrable_const ((S k ×ˢ S k).card : ℝ)).mono'
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hh).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (show count k z ≤ (S k ×ˢ S k).card from Finset.card_filter_le _ _)
  have hQ (k : ℕ) : Q k ≤ E k := by
    have hbound := zeroBlockCollision_le (B := B) (b := b) p slope a hb L sliceCap M k hK hs hP hη transverse hne
    have hcast := ofReal_integral_eq_lintegral_ofReal (hc k)
      (Eventually.of_forall fun z => Nat.cast_nonneg (count k z))
    simp only [ENNReal.ofReal_natCast] at hcast
    have hcomp : ENNReal.ofReal (∫ z, (count k z : ℝ) ∂μ) ≤ ENNReal.ofReal (E k*(N k)^2) :=
      hcast.trans_le hbound
    have hN : 0 < N k := by dsimp [N]; exact pow_pos (mul_pos
      (by exact_mod_cast (NeZero.pos B)) (pow_pos (by exact_mod_cast (NeZero.pos b)) _)) _
    have hG : 0 ≤ G := by dsimp [G,F]; positivity
    have hE₀ : 0 ≤ E k := by dsimp [E,A,D]; positivity
    have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => Nat.cast_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg hE₀ (sq_nonneg _))] at hi
    exact (div_le_iff₀ (pow_pos hN 2)).mpr hi
  exact squeeze_zero (fun _ => div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (sq_nonneg _)) hQ hE

end LorentzMirror.Homogenization
