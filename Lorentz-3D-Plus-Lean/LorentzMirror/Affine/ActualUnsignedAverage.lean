import LorentzMirror.Affine.UnsignedReferenceTransport

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V)

set_option quotPrecheck false in
local notation "ω₀" => profileEnvironment V.sites a.1

noncomputable def commonLoad {η : Environment d}
    (H : SameUnsignedExposure V ω₀ η core) (O : V.Orientation η core)
    (R : V.Orientation ω₀ core) (w : V.Arrow ω₀ core R → ℝ) : V.Arrow ω₀ core R → ℝ :=
  fun e => w e * Moments.CutVolume.realSign (O.forward (H.jump e.val))

noncomputable def commonMass {η : Environment d} (H : SameUnsignedExposure V ω₀ η core)
    (R : V.Orientation ω₀ core) (load : V.Arrow ω₀ core R → ℝ) : ℝ :=
  ∑ q : V.PathRepresentative η,
    (∑ e, if fullPathLabel V η core (H.jump e.val) = q then load e else 0)^2

noncomputable def commonDual (R : V.Orientation ω₀ core) (load : V.Arrow ω₀ core R → ℝ) : ℝ :=
  let G := V.directed ω₀ core R
  dualEnergy G (V.reachesGround ω₀ core R) (loadedCharge (incidenceCharge G LinearMap.id) load)

noncomputable def unsignedSplitResidual (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (x : VolumeFairProfile V) : ℝ :=
  let η := profileEnvironment V.sites x.1
  if H : SameUnsignedExposure V ω₀ η core then
    let O := V.orientationFromSigns η core (V.pathSignsOfHalfSigns η x.2)
    let load := commonLoad V core a H O R w
    commonMass V core a H R load - (∑ e, (w e)^2) - commonDual V core a R load
  else 0

/-- Averaging the physical split over the actual unsigned fibre, with
one fixed coefficient vector and reference graph for all orientations.
The sum is weighted by the original joint fair-profile atom masses. -/
theorem actual_unsigned_split_sum (p : ℝ) (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (hcore : ∀ x : V.sites, x.val ∈ core → fairProfileFlags V a x = true) :
    (∑ x ∈ unsignedFibre V core a, (fairProfileLaw V.sites V.cuts p {x}).toReal *
      unsignedSplitResidual V core a R w x) ≤ 0 := by
  apply unsignedFibre_sum_le_of_oriented
  intro b hb hpos
  obtain ⟨hbblank, hU⟩ := (Finset.mem_filter.mp hb).2
  let η := profileEnvironment V.sites b.1
  let s := V.pathSignsOfHalfSigns η b.2
  let O := V.orientationFromSigns η core s
  let H : SameUnsignedExposure V ω₀ η core := unsignedReport_common V core a b hU.symm
  let flags := fairProfileFlags V b
  let B := V.exposureBoxOrientation η s
  let known := V.exposureKnown η core
  have hblank (x : V.sites) (hx : flags x = false) : η x.val = Matching.straight d :=
    (profileEnvironment_at V b x).trans (hbblank x hx)
  have hflags : flags = fairProfileFlags V a := congrArg Prod.fst hU
  have hcore' (x : V.sites) (hx : x.val ∈ core) : flags x = true := by rw [hflags, hcore x hx]
  let W := V.exposure_feasible η s core flags hblank
  let decoder := B.compressedFairProfile flags known W
  have hfibre : orientedFibre V core b = Finset.univ.map decoder :=
    orientedFibre_eq_posterior V core b hbblank W
  rw [hfibre] at hpos ⊢
  rw [Finset.sum_map]
  let load := commonLoad V core a H O R w
  let D := (∑ e, (w e)^2) + commonDual V core a R load
  let Index := (B.physicalCompression flags known W).graph.AcyclicAssignments × B.InactiveCompletions flags known
  let m (X : Index) := (B.fairJointAtom flags known W p X).toReal
  let f (X : Index) :=
    commonMass V core a (H.trans (decodedFair_sameUnsigned V η s core flags hblank X)) R load
  have hbound : (∑ X, m X * f X) ≤ D :=
    decodedFair_fixedReference_split V ω₀ η s core H flags hblank hcore' p hpos R w
  have hm : (∑ X, m X) = 1 := by
    have hne : Fintype.card Index ≠ 0 := by
      intro hz
      have he : Finset.univ.map decoder = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_map, Finset.card_univ]
        exact hz
      rw [he] at hpos
      exact hpos (by simp)
    have hnonzero : (Fintype.card Index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    dsimp only [m]
    simp_rw [B.fairJointAtom_toReal flags known W p hpos]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    exact div_self hnonzero
  have hres (X : Index) : unsignedSplitResidual V core a R w (decoder X) = f X - D := by
    let K := decodedFair_sameUnsigned V η s core flags hblank X
    let t := decodedFairSigns V η s core flags hblank X
    obtain ⟨hB, _, _⟩ := decodedFair_reports V η s core flags hblank X
    have hO := K.pullOrientation_eq_of_report s t hB
    have hload :
        commonLoad V core a (H.trans K) (V.orientationFromSigns _ core t) R w = load := by
      funext e
      unfold commonLoad load
      rw [SameUnsignedExposure.jump_trans H K]
      have he := congrArg (fun o : V.Orientation η core => o.forward (H.jump e.val)) hO
      exact congrArg (fun z => w e * Moments.CutVolume.realSign z) he
    let ζ := decodedFairEnvironment V η s core flags hblank X
    let P := V.orientationFromSigns ζ core t
    change (if U : SameUnsignedExposure V ω₀ ζ core then
      commonMass V core a U R (commonLoad V core a U P R w) -
        (∑ e, (w e)^2) - commonDual V core a R (commonLoad V core a U P R w)
      else 0) = f X - D
    rw [dite_eq_left (H.trans K), hload]
    dsimp only [f, D]
    ring
  have hAtom (X : Index) : (cond (fairProfileLaw V.sites V.cuts p)
      (Finset.univ.map decoder : Set (VolumeFairProfile V)) {decoder X}).toReal = m X := by
    change _ = (B.fairJointAtom flags known W p X).toReal
    unfold BoxOrientation.fairJointAtom
    simp only [Finset.map_singleton, Finset.coe_singleton]
    rfl
  simp_rw [hres, hAtom]
  change (∑ X : Index, m X * (f X - D)) ≤ 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hm, one_mul]
  exact sub_nonpos.mpr hbound

noncomputable def unsignedReferenceSign (R : V.Orientation ω₀ core)
    (x : VolumeFairProfile V) (e : V.Arrow ω₀ core R) : ℝ :=
  let η := profileEnvironment V.sites x.1
  if H : SameUnsignedExposure V ω₀ η core then
    Moments.CutVolume.realSign ((V.orientationFromSigns η core (V.pathSignsOfHalfSigns η x.2)).forward
      (H.jump e.val))
  else 1

theorem unsignedReferenceSign_sq (R : V.Orientation ω₀ core)
    (x : VolumeFairProfile V) (e : V.Arrow ω₀ core R) :
    (unsignedReferenceSign V core a R x e)^2 = 1 := by
  dsimp only [unsignedReferenceSign]
  split
  · cases (V.orientationFromSigns _ core (V.pathSignsOfHalfSigns _ x.2)).forward
      (by rename_i H; exact H.jump e.val) <;> norm_num [Moments.CutVolume.realSign]
  · norm_num

noncomputable def unsignedPathMass (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (x : VolumeFairProfile V) : ℝ :=
  let η := profileEnvironment V.sites x.1
  if H : SameUnsignedExposure V ω₀ η core then
    commonMass V core a H R (fun e => w e * unsignedReferenceSign V core a R x e)
  else 0

theorem unsignedSplitResidual_eq (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (x : VolumeFairProfile V)
    (hx : x ∈ unsignedFibre V core a) :
    unsignedSplitResidual V core a R w x =
      unsignedPathMass V core a R w x - (∑ e, (w e)^2) -
        commonDual V core a R (fun e => w e * unsignedReferenceSign V core a R x e) := by
  have H := unsignedReport_common V core a x ((Finset.mem_filter.mp hx).2.2.symm)
  simp only [unsignedSplitResidual, unsignedPathMass, unsignedReferenceSign, dite_eq_left H]
  rfl

private theorem integral_cond_finset (p : ℝ) (U : Finset (VolumeFairProfile V))
    (F : VolumeFairProfile V → ℝ) :
    (∫ x, F x ∂cond (fairProfileLaw V.sites V.cuts p) (U : Set (VolumeFairProfile V))) =
      ((fairProfileLaw V.sites V.cuts p U).toReal)⁻¹ *
        ∑ x ∈ U, (fairProfileLaw V.sites V.cuts p {x}).toReal * F x := by
  let μ := fairProfileLaw V.sites V.cuts p
  let ν := cond μ (U : Set (VolumeFairProfile V))
  have hi : Integrable F ν := (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  rw [integral_fintype hi, Finset.mul_sum]
  have he (x : VolumeFairProfile V) : ν {x} =
      if x ∈ U then (μ U)⁻¹ * μ {x} else 0 := by
    rw [ProbabilityTheory.cond_apply' (measurableSet_singleton x)]
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)]
    · have hz : (U : Set (VolumeFairProfile V)) ∩ {x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro y ⟨hy, rfl⟩
        exact hx hy
      rw [ite_eq_right hx, hz, measure_empty, mul_zero]
  have he' (x : VolumeFairProfile V) : (ν {x}).toReal * F x =
      if x ∈ U then (μ U).toReal⁻¹ * ((μ {x}).toReal * F x) else 0 := by
    rw [he]
    split <;> simp only [ENNReal.toReal_zero, zero_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      mul_assoc]
  simp only [measureReal_def, smul_eq_mul, he', ← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- Comparison with the exact conditional measure on the unsigned fibre.
Both the grouped square and grounded dual use the same reference signs. -/
theorem actual_unsigned_split_integral (p : ℝ) (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (hcore : ∀ x : V.sites, x.val ∈ core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V core a) ≠ 0) :
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
    (∫ x, unsignedPathMass V core a R w x ∂μ) ≤ (∑ e, (w e)^2) +
      ∫ x, commonDual V core a R (fun e => w e * unsignedReferenceSign V core a R x e) ∂μ := by
  intro μ
  let U := unsignedFibre V core a
  let F := unsignedSplitResidual V core a R w
  let g (x : VolumeFairProfile V) := unsignedPathMass V core a R w x
  let h (x : VolumeFairProfile V) :=
    commonDual V core a R (fun e => w e * unsignedReferenceSign V core a R x e)
  let D := ∑ e, (w e)^2
  have hI : (∫ x, F x ∂μ) ≤ 0 := by
    rw [integral_cond_finset]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (actual_unsigned_split_sum V core a p R w hcore)
  have hE : (∫ x, F x ∂μ) = ∫ x, g x - D - h x ∂μ := by
    rw [integral_cond_finset, integral_cond_finset]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [show F x = g x - D - h x from unsignedSplitResidual_eq V core a R w x hx]
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  have hi (F : VolumeFairProfile V → ℝ) : Integrable F μ :=
    (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  rw [hE, integral_sub (hi _) (hi _), integral_sub (hi _) (hi _), integral_const,
    probReal_univ, one_smul] at hI
  change (∫ x, g x ∂μ) ≤ D + ∫ x, h x ∂μ
  linarith

private theorem unsignedFibre_coin_irrel (w : MarkedProfile V.sites d)
    (s t : HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) :
    (⟨w,s⟩ : VolumeFairProfile V) ∈ unsignedFibre V core a ↔
      (⟨w,t⟩ : VolumeFairProfile V) ∈ unsignedFibre V core a := by
  simp only [unsignedFibre, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem integral_indicator_unsignedFibre (p : ℝ) (F : VolumeFairProfile V → ℝ) :
    (∫ x, (if x ∈ unsignedFibre V core a then F x else 0) ∂fairProfileLaw V.sites V.cuts p) =
      ∑ x ∈ unsignedFibre V core a, (fairProfileLaw V.sites V.cuts p {x}).toReal * F x := by
  have hi : Integrable (fun x => if x ∈ unsignedFibre V core a then F x else 0)
      (fairProfileLaw V.sites V.cuts p) := (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  rw [integral_fintype hi]
  simp only [measureReal_def, smul_eq_mul, mul_ite, mul_zero, ← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- Conditioning on the unsigned report does not alter the physical
whole-path coin averaging at a fixed marked matching field. -/
theorem actual_unsigned_signed_square_eq_mass (p : ℝ) (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) :
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
    (∫ x, (∑ e, w e * unsignedReferenceSign V core a R x e)^2 ∂μ) =
      ∫ x, unsignedPathMass V core a R w x ∂μ := by
  intro μ
  rw [integral_cond_finset, integral_cond_finset]
  congr 1
  rw [← integral_indicator_unsignedFibre, ← integral_indicator_unsignedFibre,
    V.integral_fairProfile_eq_marked_coin, V.integral_fairProfile_eq_marked_coin]
  apply Finset.sum_congr rfl
  intro field _
  congr 1
  let η := profileEnvironment V.sites field
  let coin (c : V.PathCoins η) : VolumeFairProfile V :=
    ⟨field, V.pathCoinsEquivHalfSigns η c⟩
  let c₀ : V.PathCoins η := fun _ => false
  have hmem (c : V.PathCoins η) : coin c ∈ unsignedFibre V core a ↔ coin c₀ ∈ unsignedFibre V core a :=
    unsignedFibre_coin_irrel V core a field _ _
  by_cases hU : coin c₀ ∈ unsignedFibre V core a
  · have H : SameUnsignedExposure V ω₀ η core :=
      unsignedReport_common V core a (coin c₀) ((Finset.mem_filter.mp hU).2.2.symm)
    let j (e : V.Arrow ω₀ core R) : V.Jump η core := H.jump e.val
    have hsign (c : V.PathCoins η) (e : V.Arrow ω₀ core R) :
        unsignedReferenceSign V core a R (coin c) e = incidenceSign V η core (j e) c := by
      unfold unsignedReferenceSign
      change (if K : SameUnsignedExposure V ω₀ η core then
        Moments.CutVolume.realSign ((V.orientationFromSigns η core
          (V.pathSignsOfHalfSigns η (V.pathCoinsEquivHalfSigns η c))).forward (K.jump e.val)) else 1) = _
      rw [dite_eq_left H]
      change Moments.CutVolume.realSign ((V.orientationFromSigns η core
        (V.pathSignsOfHalfSigns η (V.physicalHalfSigns η (V.signsOfCoins η c)))).forward (j e)) = _
      rw [V.pathSignsOfHalfSigns_physicalHalfSigns]
      rfl
    have hmass (c : V.PathCoins η) :
        unsignedPathMass V core a R w (coin c) =
          ∑ q : V.PathRepresentative η,
            (∑ e, if fullPathLabel V η core (j e) = q then w e * incidenceSign V η core (j e) c else 0)^2 := by
      unfold unsignedPathMass
      change (if K : SameUnsignedExposure V ω₀ η core then
        commonMass V core a K R (fun e => w e * unsignedReferenceSign V core a R (coin c) e)
        else 0) = _
      simp only [dite_eq_left H, commonMass, hsign, j]
    change (∫ c, (if coin c ∈ unsignedFibre V core a then
          (∑ e, w e * unsignedReferenceSign V core a R (coin c) e)^2 else 0) ∂V.pathCoinLaw η) =
      ∫ c, (if coin c ∈ unsignedFibre V core a then
        unsignedPathMass V core a R w (coin c) else 0) ∂V.pathCoinLaw η
    simp only [show ∀ c, coin c ∈ unsignedFibre V core a from fun c => (hmem c).mpr hU,
      ite_true, hsign, hmass]
    apply Eq.symm
    calc
      _ = ∫ c : V.PathCoins η, (∫ z, (∑ e, w e * incidenceSign V η core (j e) z)^2 ∂V.pathCoinLaw η)
            ∂V.pathCoinLaw η := by
        apply integral_congr_ae
        exact ae_of_all _ fun c => (integral_incidenceSign_sq_eq_realized_pathMass V η core j w c).symm
      _ = _ := by simp
  · have hn (c : V.PathCoins η) : coin c ∉ unsignedFibre V core a := fun h => hU ((hmem c).mp h)
    change (∫ c, (if coin c ∈ unsignedFibre V core a then
          (∑ e, w e * unsignedReferenceSign V core a R (coin c) e)^2 else 0) ∂V.pathCoinLaw η) =
      ∫ c, (if coin c ∈ unsignedFibre V core a then
        unsignedPathMass V core a R w (coin c) else 0) ∂V.pathCoinLaw η
    simp only [hn, ite_false]

/-- The physical covariance input (12), on the actual finite unsigned
fibre, with the exact unsigned diagonal and the grounded incidence dual. -/
theorem actual_unsigned_first_split (p : ℝ) (R : V.Orientation ω₀ core)
    (w : V.Arrow ω₀ core R → ℝ) (hcore : ∀ x : V.sites, x.val ∈ core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V core a) ≠ 0) :
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
    (∫ x, (∑ e, w e * unsignedReferenceSign V core a R x e)^2 ∂μ) ≤ (∑ e, (w e)^2) +
      ∫ x, commonDual V core a R (fun e => w e * unsignedReferenceSign V core a R x e) ∂μ := by
  intro μ
  rw [actual_unsigned_signed_square_eq_mass]
  exact actual_unsigned_split_integral V core a p R w hcore hpos

end LorentzMirror.Affine.Raw
