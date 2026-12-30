import LorentzMirror.Homogenization.ZeroWalkJumpTail
import LorentzMirror.Homogenization.RareRoot.OriginalRouteWindowEnergy
import LorentzMirror.Homogenization.RareRoot.CubeExclusion
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Original uncut named jump coordinate tails in every integer
power order, directly from the checked full-box long-jump witness. -/
theorem zeroGeometryDisplacement_powerTail_of_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hwitness : ∀ top, FullBoxWitnessBound (d := d)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))))
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : State d) (i : Fin d) (R : ℕ), 0 < R →
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        {z | (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z|} ≤
        ENNReal.ofReal (C/(R : ℝ)^m) := by
  have hb' : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
    omega
  obtain ⟨C,hC,hT⟩ := rootedZeroCutLongJump_le_of_witness p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost m
  refine ⟨C, hC, fun a i R hR => ?_⟩
  exact zeroGeometryDisplacement_tail_le L M K slope p hb'
    (rootedZeroCutMiss_measure_zero_of_witness p hp hB hb hd transverse hne
      L K M N hbudget slope c κ hc hκ hsmall hcost hwitness)
    a i R _ (Eventually.of_forall fun top => hT top a R hR (hwitness top))

/-- Uniform power tails give control of all named jump spans in
dyadic windows of polynomial cardinality. The power order can be
chosen to match any fixed dyadic dilation of the physical windows. -/
theorem originalRoutePalm_ae_displacementWindow
    (L M K slope p : ℝ) (root : State d)
    (slots : ℕ → Finset (State d × Fin d)) (A m : ℕ)
    (hcard : ∀ k, (slots k).card ≤ A * 2^(m*k)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (a : State d) (i : Fin d) (R : ℕ), 0 < R →
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        {z | (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z|} ≤
        ENNReal.ofReal (C/(R : ℝ)^(m+1))) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root, ∀ᶠ k in atTop, ∀ v ∈ slots k,
      |zeroGeometryDisplacement (B := B) L M K slope v.1 v.2 z| < (2 : ℝ)^k + 1 := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let event (k : ℕ) (v : State d × Fin d) := {z : AnchorGeometrySample b d |
    (2 : ℝ)^k + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope v.1 v.2 z|}
  let bad (k : ℕ) := ⋃ v ∈ slots k, event k v
  have hbad (k : ℕ) :
      μ (bad k) ≤ ENNReal.ofReal ((A : ℝ)*C) * ((1:ℝ≥0∞)/2)^k := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hv (v : State d × Fin d) :
        μ (event k v) ≤ ENNReal.ofReal (C / ((2:ℝ)^k)^(m+1)) := by
      simpa only [event, Nat.cast_pow, Nat.cast_ofNat] using hbound v.1 v.2 (2^k) (by positivity)
    calc
      _ ≤ ∑ _ ∈ slots k, ENNReal.ofReal (C / ((2:ℝ)^k)^(m+1)) :=
        Finset.sum_le_sum fun v _ => hv v
      _ ≤ ((A * 2^(m*k) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C / ((2:ℝ)^k)^(m+1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hcard k) le_rfl
      _ = _ := by
        have hhalf : ENNReal.ofReal ((1:ℝ)/2) = (1:ℝ≥0∞)/2 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [← hhalf, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [pow_succ, ← pow_mul, Nat.mul_comm k m, div_pow, one_pow]
        field_simp
  have hsum : (∑' k, μ (bad k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((tsum_geometric_lt_top.mpr (by norm_num)).ne)
  refine ProbabilityTheory.cond_absolutelyContinuous.ae_le ?_
  filter_upwards [ae_eventually_notMem hsum] with z hz
  filter_upwards [hz] with k hk v hv
  exact lt_of_not_ge (fun h => hk (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, h⟩⟩))

/-- Every physical site of a coarse cube, every named port, and every
coordinate tested for a possible large jump. -/
def dyadicJumpSlots (B d : ℕ) (q : Site d) (R : ℕ) : Finset (State d × Fin d) :=
  Finset.product
    ((CutVolume.cellSites (fun i => (B : ℤ) * (q i - R)) (B*(2*R+1))).product
      (Finset.univ : Finset (Port d))) Finset.univ

theorem dyadicJumpSlots_card (q : Site d) (R : ℕ) :
    (dyadicJumpSlots B d q R).card ≤ (2*d*d) * (B*(2*R+1))^d := by
  have hsites : (CutVolume.cellSites (fun i => (B : ℤ) * (q i - R)) (B*(2*R+1))).card ≤
      (B*(2*R+1))^d := by
    unfold CutVolume.cellSites
    exact Finset.card_image_le.trans (by simp)
  let S := CutVolume.cellSites (fun i => (B : ℤ) * (q i - R)) (B*(2*R+1))
  have hprod₁ : (S.product (Finset.univ : Finset (Port d))).card =
      S.card * (Finset.univ : Finset (Port d)).card := Finset.card_product _ _
  have hprod₂ : (dyadicJumpSlots B d q R).card =
      (S.product (Finset.univ : Finset (Port d))).card * (Finset.univ : Finset (Fin d)).card :=
    Finset.card_product _ _
  rw [hprod₂, hprod₁]
  simp only [Finset.card_univ, Port, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ (B*(2*R+1))^d * (d*2) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsites)
    _ = (2*d*d) * (B*(2*R+1))^d := by ring

/-- In a physical coarse cube of radius three times a dyadic radius,
all actual incident named jump coordinate spans are eventually at most
`2^k`. The dilation exponent is arbitrary. -/
theorem originalRoutePalm_ae_dyadic_jumpSpans
    (L M K slope p : ℝ) (root : State d) (q : Site d) (Q : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (a : State d) (i : Fin d) (R : ℕ), 0 < R →
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        {z | (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z|} ≤
        ENNReal.ofReal (C/(R : ℝ)^(Q*d+1))) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root, ∀ᶠ k in atTop,
      ∀ a : State d, cellWithin (3*2^(Q*k)) (gridCellIndex B a.1) q →
        ∀ i, |zeroGeometryDisplacement (B := B) L M K slope a i z| < (2 : ℝ)^k + 1 := by
  have hcard (k : ℕ) :
      (dyadicJumpSlots B d q (3*2^(Q*k))).card ≤ (2*d*d*(7*B)^d) * 2^((Q*d)*k) := by
    have hR : 0 < 2^(Q*k) := by positivity
    calc
      _ ≤ (2*d*d) * (B*(2*(3*2^(Q*k))+1))^d := dyadicJumpSlots_card q _
      _ ≤ (2*d*d) * ((7*B)*2^(Q*k))^d := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have hle : 2*(3*2^(Q*k))+1 ≤ 7*2^(Q*k) := by omega
        exact (Nat.mul_le_mul_left B hle).trans (le_of_eq (by ac_rfl))
      _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, show Q*k*d = Q*d*k by ac_rfl]
  have h := originalRoutePalm_ae_displacementWindow L M K slope p root
    (fun k => dyadicJumpSlots B d q (3*2^(Q*k))) (2*d*d*(7*B)^d) (Q*d) hcard C hC hbound
  filter_upwards [h] with z hz
  filter_upwards [hz] with k hk a ha i
  exact hk (a,i) (Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨gridCellIndex_mem_physicalWindow q a.1 _ ha, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩)

private theorem gridCellQuotient_sub_le (x y : ℤ) (R : ℕ) (hx : x-y ≤ (R:ℤ)) :
    x / (B:ℤ) - y / (B:ℤ) ≤ (R:ℤ) + 1 := by
  have hb : (0:ℤ) < B := by exact_mod_cast NeZero.pos B
  have hx' := Int.emod_add_mul_ediv x (B:ℤ)
  have hy' := Int.emod_add_mul_ediv y (B:ℤ)
  have hx₀ := Int.emod_nonneg x hb.ne'
  have hy₁ := Int.emod_lt_of_pos y hb
  by_contra! hh
  have hd := mul_le_mul_of_nonneg_left (show (R:ℤ)+2 ≤ x/(B:ℤ)-y/(B:ℤ) by omega) hb.le
  have hmul := mul_nonneg (show 0 ≤ (B:ℤ)-1 by omega) (show 0 ≤ (R:ℤ)+1 by positivity)
  nlinarith

/-- Quotienting physical positions into coarse cells adds at most one
unit to the conservative jump-span bound. -/
theorem gridCellIndex_within_of_span {x y : Site d} {R : ℕ} (h : cellWithin R x y) :
    cellWithin (R+1) (gridCellIndex B x) (gridCellIndex B y) := by
  intro i
  have hxy := abs_le.mp (h i)
  have huv := gridCellQuotient_sub_le (B := B) (x i) (y i) R hxy.2
  have hvu := gridCellQuotient_sub_le (B := B) (y i) (x i) R (by omega)
  change |x i / (B:ℤ) - y i / (B:ℤ)| ≤ (R:ℤ) + 1
  exact abs_le.mpr ⟨by omega, huv⟩

/-- The actual named jump displacement is exactly the real cast of
the difference of its two retained physical sites. -/
theorem zeroGeometryDisplacement_eq_namedJump
    (L M K h : ℝ) (z : AnchorGeometrySample b d) (a a' : State d) (j : ℕ) (i : Fin d)
    (hcore : a.1 ∈ zeroSampleCore (B := B) L M K h z)
    (hpath : Nonreturning (fun a => (z.2 a).2) a)
    (hret : namedReturn (fun a => (z.2 a).2) (fun _ => false)
      (zeroSampleCore (B := B) L M K h z) (.inl a) = some (j,.inl a')) :
    zeroGeometryDisplacement (B := B) L M K h a i z = ((a'.1 i - a.1 i : ℤ) : ℝ) := by
  have hm : a.2 ∈ zeroCurrentPorts (fun a => (z.2 a).2) (zeroSampleCore (B := B) L M K h z) a.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcore, hpath⟩
  simp [zeroGeometryDisplacement, hm, zeroCurrentEndpoint, hret, rootedDartPosition, realSite]

theorem namedJump_cellRadius_le_of_displacement
    (L M K h : ℝ) (z : AnchorGeometrySample b d) (a a' : State d) (j R : ℕ)
    (hcore : a.1 ∈ zeroSampleCore (B := B) L M K h z)
    (hpath : Nonreturning (fun a => (z.2 a).2) a)
    (hret : namedReturn (fun a => (z.2 a).2) (fun _ => false)
      (zeroSampleCore (B := B) L M K h z) (.inl a) = some (j,.inl a'))
    (hsmall : ∀ i, |zeroGeometryDisplacement (B := B) L M K h a i z| < (R : ℝ)+1) :
    exclusionCellRadius (gridCellIndex B a'.1) ≤
      exclusionCellRadius (gridCellIndex B a.1) + (R+1) := by
  apply exclusionCellRadius_le_add
  apply gridCellIndex_within_of_span
  intro i
  have hi := hsmall i
  rw [zeroGeometryDisplacement_eq_namedJump L M K h z a a' j i hcore hpath hret] at hi
  have hh : (|(a'.1 i - a.1 i : ℤ)| : ℤ) < (R : ℤ)+1 := by exact_mod_cast hi
  omega

end LorentzMirror.Homogenization
