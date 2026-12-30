import LorentzMirror.Homogenization.PhysicalFluxHeadStationarity
import LorentzMirror.Homogenization.PhysicalFluxCompactSupport
import LorentzMirror.Homogenization.PhysicalFluxCylinderDisplacement
import LorentzMirror.Homogenization.PhysicalFluxAffineMesh

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

/-- The truncated current-times-displacement error has inverse-radius
decay by Cauchy--Schwarz and the fourth displacement moment. -/
theorem lintegral_headProduct_long_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J D : Ω → ℝ) (hJ : Measurable J) (hD : Measurable D)
    (R : ℝ) (hR : 0 < R) :
    (∫⁻ z in {w | R < |D w|}, ENNReal.ofReal |J z| * ENNReal.ofReal |D z| ∂μ) ≤
      (∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ)^(1/2 : ℝ) *
        ((ENNReal.ofReal (R^2))⁻¹ * ∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ)^(1/2 : ℝ) := by
  let E := {w | R < |D w|}
  let f (z : Ω) := ENNReal.ofReal |J z|
  let g (z : Ω) := ENNReal.ofReal |D z|
  have hf : Measurable f := (continuous_abs.measurable.comp hJ).ennreal_ofReal
  have hg : Measurable g := (continuous_abs.measurable.comp hD).ennreal_ofReal
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_ofNat] at hh
  have hleft :
      (∫⁻ z in E, f z^2 ∂μ) ≤ ∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ := by
    refine (lintegral_mono_set (Set.subset_univ E)).trans_eq ?_
    rw [Measure.restrict_univ]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hright :
      (∫⁻ z in E, g z^2 ∂μ) ≤ (ENNReal.ofReal (R^2))⁻¹ * ∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ := by
    have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp hD)
    have hm : Measurable (fun z => ENNReal.ofReal (|D z|^4)) :=
      ((continuous_abs.measurable.comp hD).pow_const 4).ennreal_ofReal
    rw [← lintegral_indicator hE,← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      change (ENNReal.ofReal |D z|)^2 ≤ (ENNReal.ofReal (R^2))⁻¹ * ENNReal.ofReal (|D z|^4)
      rw [← ENNReal.ofReal_pow (abs_nonneg _),
        mul_comm ((ENNReal.ofReal (R^2))⁻¹), ← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos (pow_pos hR 2)]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (pow_pos hR 2)).mpr
      have hz' : R ≤ |D z| := le_of_lt hz
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hz' 2) (sq_nonneg _)).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hleft (by norm_num))
    (ENNReal.rpow_le_rpow hright (by norm_num)))

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The vector displacement of a physical outgoing core slot,
zero at vacant slots. -/
noncomputable def rootedCoreDepartureVector (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (z : RootedSignedSample b d) : Space d :=
  WithLp.toLp 2 (fun i => rootedCoreDepartureDisplacement (B := B) L M K h rank a i z)

theorem measurable_rootedCoreDepartureVector (L M K h : ℝ) (rank : State d → ℕ) (a : State d) :
    Measurable (rootedCoreDepartureVector (B := B) (b := b) L M K h rank a) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr
    fun i => measurable_rootedCoreDepartureDisplacement (B := B) L M K h rank a i)

theorem rootedCoreDepartureVector_fourth_le (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (z : RootedSignedSample b d) :
    ‖rootedCoreDepartureVector (B := B) L M K h rank a z‖^4 ≤
      (d : ℝ) * ∑ i, rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
  let v := rootedCoreDepartureVector (B := B) L M K h rank a z
  change ‖v‖^4 ≤ _
  rw [show ‖v‖^4 = (‖v‖^2)^2 by ring,EuclideanSpace.real_norm_sq_eq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin d => (1 : ℝ)) (fun i => (v i)^2)
  have he (i : Fin d) : ((v i)^2)^2 =
      rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
    change ((v i)^2)^2 = _
    have h := sq_abs (v i)
    rw [← pow_mul,show (2*2 : ℕ)=4 by decide,← show |v i|^4 = (v i)^4 by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,h]]
    unfold v rootedCoreDepartureVector rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rfl
    · norm_num
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one,he] using hCS

/-- The actual selected head can only be outside the fixed relative
window when its physical displacement is large. The product
coefficient then pays a uniform inverse-radius cut-off cost. -/
theorem rootedCoreHeadProduct_long_le (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ) (hJ : Measurable J)
    (R : ℝ) (hR : 0 < R) (A : ℝ≥0∞)
    (hA : ∀ j, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl a) j 4 z) ∂rootedSignedLaw b d p rate) ≤ A) :
    let μ := rootedSignedLaw b d p rate
    let v := rootedCoreDepartureVector (B := B) L M K h rank a
    (∫⁻ z in {w | R < ‖v w‖}, ENNReal.ofReal |J z| *
      ENNReal.ofReal |rootedCoreDepartureDisplacement (B := B) L M K h rank a i z| ∂μ) ≤
      (∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ)^(1/2 : ℝ) *
        ((ENNReal.ofReal (R^2))⁻¹ * ((d : ℝ≥0∞) * (d : ℝ≥0∞) * A))^(1/2 : ℝ) := by
  intro μ v
  have hv : Measurable v := measurable_rootedCoreDepartureVector L M K h rank a
  have hfour : (∫⁻ z, ENNReal.ofReal (‖v z‖^4) ∂μ) ≤ (d : ℝ≥0∞) * (d : ℝ≥0∞) * A := by
    calc
      _ ≤ ∫⁻ z, (d : ℝ≥0∞) * ∑ j, ENNReal.ofReal (rootedInfiniteFluxSlotMoment
          (B := B) L M K h rank (.inl a) j 4 z) ∂μ := by
        apply lintegral_mono
        intro z
        have he := ENNReal.ofReal_le_ofReal (rootedCoreDepartureVector_fourth_le (B := B) L M K h rank a z)
        have hnn (j : Fin d) : 0 ≤ rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) j 4 z := by
          unfold rootedInfiniteFluxSlotMoment
          split <;> positivity
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg d),ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)] at he
        exact he
      _ ≤ _ := by
        have hm (j : Fin d) := (measurable_rootedInfiniteFluxSlotMoment (B := B) (b := b)
          L M K h rank (.inl a) j 4).ennreal_ofReal
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j),
          lintegral_finsetSum _ (fun j _ => hm j),mul_assoc]
        exact mul_le_mul' le_rfl ((Finset.sum_le_sum fun j _ => hA j).trans_eq (by simp [nsmul_eq_mul]))
  have hh := lintegral_headProduct_long_le μ J (fun z => ‖v z‖) hJ hv.norm R hR
  simp only [abs_of_nonneg (norm_nonneg _)] at hh
  refine le_trans ?_ (hh.trans ?_)
  · apply lintegral_mono
    intro z
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    change |v z i| ≤ ‖v z‖
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (v z) i
  · exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hfour) (by norm_num))


/-- Every bounded genuine core-to-core jump has its head in a
fixed translated window and the head is an occupied physical
site. No finite-volume surrogate is used to choose this window. -/
theorem exists_physicalCoreHeadWindow (a : State d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ S : Finset (Site d), ∀ (q : Site d) (L M K h : ℝ) (rank : State d → ℕ)
      (z : RootedSignedSample b d) (P : RootedFluxPairing (B := B) L M K h rank z)
      (e : RootedFluxArrow (B := B) L M K h rank z) (t : State d),
      e.val.val = .inl (shiftState (cellOffset B q) a) → P.inDart e = .inl t →
      ‖rootedCoreDepartureVector (B := B) L M K h rank (shiftState (cellOffset B q) a) z‖ ≤ R →
      ∃ x ∈ S, t.1 = cellOffset B q+x ∧ t.1 ∈ rootedInfiniteCore (B := B) L M K h z := by
  obtain ⟨S,hS,_⟩ := exists_fluxCompactWindow (d := d) (ε := 1) (R := ‖realSite a.1‖+R)
    zero_lt_one le_rfl (add_nonneg (norm_nonneg _) hR)
  refine ⟨S,?_⟩
  intro q L M K h rank z P e t ht hh hv
  let x := cellOffset B q
  let y := t.1 - x
  have he : P.network.head e = .inl t.1 := by
    change namedCurrentVertex (P.inDart e) = _
    rw [hh]
    rfl
  have ha : P.network.tail e = .inl (x+a.1) := by
    change namedCurrentVertex e.val.val = _
    rw [ht]
    rfl
  have hΔ : rootedCoreDepartureVector (B := B) L M K h rank (shiftState x a) z =
      realSite t.1 - realSite (x+a.1) := by
    ext i
    have h := P.coreDepartureAffineCoefficient_eq e (shiftState x a) ht i (fun _ => 0)
    have hj : P.edgeCurrent (fun _ => 0) e = 0 := by unfold RootedFluxPairing.edgeCurrent; rw [ht]
    rw [hj,add_zero,add_zero,RootedFluxPairing.displacement,he,ha] at h
    exact h.symm
  have hy : realSite y = (realSite t.1 - realSite (x+a.1)) + realSite a.1 := by
    ext i
    change ((t.1 i - x i : ℤ) : ℝ) =
      (t.1 i : ℝ) - ((x i + a.1 i : ℤ) : ℝ) + (a.1 i : ℝ)
    push_cast
    ring
  have hY : ‖realSite y‖ ≤ ‖realSite a.1‖+R := by
    rw [hy,← hΔ]
    exact (norm_add_le _ _).trans (by rw [add_comm]; exact add_le_add_right hv _)
  have hmem : y ∈ S := by
    have hh := hS (.inl y) (by
      change ‖(1 : ℝ) • realSite y‖ ≤ _
      simpa only [one_smul] using hY)
    simpa [fluxVertexWindow] using hh
  have hcore := (P.pair e.val).property
  change rootedFluxDart (B := B) L M K h z (P.inDart e) at hcore
  rw [hh] at hcore
  exact ⟨y,hmem,by dsimp only [y,x]; abel,hcore.1⟩


end LorentzMirror.Homogenization
