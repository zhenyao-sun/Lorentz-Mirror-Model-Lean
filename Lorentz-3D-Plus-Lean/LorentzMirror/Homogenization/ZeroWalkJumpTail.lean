import LorentzMirror.Homogenization.RootedZeroCurrentLaw
import LorentzMirror.Homogenization.NamedChartMeasurable
import LorentzMirror.Homogenization.RootedZeroCutLongJumpLaw
import Mathlib.Analysis.PSeries

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem finite_jump_long_of_endpoint_gap (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (e : V.Jump ω K) (i : Fin d) (R : ℝ)
    (h : R + 1 ≤ |(V.dartSite (V.reverseJump ω K e).val.val i : ℝ) -
        (V.dartSite e.val.val i : ℝ)|) :
    V.LongJumpThrough ω K e.val.val R := by
  let A := V.alternating ω K
  let j : Fin (A.length e) := ⟨A.length e - 1, by have := A.length_pos e; omega⟩
  let k : Fin (A.length e) := ⟨0,A.length_pos e⟩
  let start := V.dartSite (V.route ω K e k) i
  let last := V.dartSite (V.route ω K e j) i
  let finish := V.dartSite (V.reverseJump ω K e).val.val i
  have hstart : V.route ω K e k = e.val.val := by simp [route,k]
  have hfinal : |(finish : ℝ) - (last : ℝ)| ≤ 1 := by
    have he := V.jumpSite_step_bounds ω K e i j
    change last - 1 ≤ V.dartSite (A.step^[j.val+1] e.val).val i ∧ _ at he
    have hj : j.val + 1 = A.length e := by
      dsimp [j]
      have := A.length_pos e
      omega
    rw [hj] at he
    change last - 1 ≤ finish ∧ finish ≤ last + 1 at he
    rw [abs_le]
    exact ⟨by exact_mod_cast (show -1 ≤ finish - last by omega),
      by exact_mod_cast (show finish - last ≤ 1 by omega)⟩
  have hgap : R ≤ |(last : ℝ) - (start : ℝ)| := by
    have ht := abs_add_le ((finish : ℝ) - last) ((last : ℝ) - start)
    rw [show ((finish : ℝ) - last) + ((last : ℝ) - start) = (finish : ℝ) - start by ring] at ht
    have hh : R + 1 ≤ |(finish : ℝ) - start| := by simpa only [start,hstart] using h
    linarith
  by_cases hordered : (start : ℝ) ≤ last
  · exact ⟨e,k,hstart,k,j,i,by rwa [abs_of_nonneg (sub_nonneg.mpr hordered)] at hgap⟩
  · exact ⟨e,k,hstart,j,k,i,by
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hordered)),neg_sub] at hgap
      exact hgap⟩

private theorem finiteDartName_inl_site (V : CutVolume d) (q : V.Dart) (a : State d)
    (h : finiteDartName V q = .inl a) : V.dartSite q = a.1 := by
  cases q with
  | inl q => exact congrArg Prod.fst (Sum.inl.inj h)
  | inr q => exact False.elim (Sum.inr_ne_inl h)

noncomputable def zeroGeometryDisplacement (L M K slope : ℝ) (a : State d) (i : Fin d)
    (z : RootedZeroCutSample b d) : ℝ :=
  let ω : Environment d := fun y => (z.2 y).2
  let core := zeroSampleCore (B := B) L M K slope z
  if a.2 ∈ zeroCurrentPorts ω core a.1 then
    ((zeroCurrentEndpoint ω core a).map (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0
  else 0

/-- Any large displacement at a true retained incidence appears in the
finite long-jump event at all sufficiently high zero-cut charts. Only the
last lattice crossing is absent from the route diameter. -/
theorem ae_zeroGeometryDisplacement_eventually_longJump (L M K slope : ℝ)
    (p : ℝ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (R : ℕ) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z| →
        ∀ᶠ n in atTop, z ∈ rootedZeroCutLongJump (B := B) L M K slope a R n := by
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
    (ν := markedEnvironmentLaw d p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  filter_upwards [hbox,ae_zeroCore_firstHit_of_miss_null (B := B) L M K slope p hmiss]
    with z hex hhit
  intro hdisp
  let ω : Environment d := fun y => (z.2 y).2
  let marks : Site d → Bool := fun y => (z.2 y).1
  let digits : Fin d → ℕ → Fin b := fun j k => z.1 (j,k)
  let core := zeroCutMarkedGridCore (B := B) L M K slope marks ω digits
  have hcore : zeroSampleCore (B := B) L M K slope z = core :=
    zeroSampleCore_eq_of_exhaustion (B := B) L M K slope z hex
  have ha : a.2 ∈ zeroCurrentPorts ω core a.1 := by
    by_contra hn
    simp only [zeroGeometryDisplacement,hcore,ω,hn,ite_false,abs_zero] at hdisp
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have ha' : a.1 ∈ core ∧ Nonreturning ω a := by
    simpa [zeroCurrentPorts] using ha
  obtain ⟨m,hm,hm'⟩ := hhit a ha'.2
  let t := reverseState (stateAt ω a m)
  have hret : namedReturn ω (fun _ => false) core (.inl a) = some (m+1,.inl t) :=
    namedReturn_of_frozen_firstHit ω (fun _ => false) core a m (by simp) hm' hm
  have hd : zeroGeometryDisplacement (B := B) L M K slope a i z = (t.1 i : ℝ) - (a.1 i : ℝ) := by
    simp [zeroGeometryDisplacement,hcore,zeroCurrentEndpoint,show (fun y => (z.2 y).2) = ω from rfl,
      ha,hret,rootedDartPosition,realSite]
  filter_upwards [hex a.1, zeroCutPhysicalJump_eventually_eq (B := B) (NeZero.pos b)
    L M K slope marks ω digits (fun _ _ => false) hex (fun _ => Eventually.of_forall fun _ => rfl)
    a ha'.2 m ha'.1 hm' hm] with n han hn
  obtain ⟨e,he,_,he'⟩ := hn
  refine ⟨han,?_⟩
  let V := CutVolume.mk (digitRootBox B digits n) (fun _ => false)
  let K := finiteMarkedGridCore (B := B) L M K slope marks ω digits (fun _ => false) n
  have hedart : e.val.val = .inl (⟨a.1,han⟩,a.2) :=
    finiteDartName_injective V (he.trans rfl)
  change V.LongJumpThrough ω K (.inl (⟨a.1,han⟩,a.2)) R
  rw [← hedart]
  apply finite_jump_long_of_endpoint_gap V ω K e i
  rw [finiteDartName_inl_site V _ _ he,finiteDartName_inl_site V _ _ he',← hd]
  exact hdisp

theorem zeroGeometryDisplacement_tail_le (L M K slope : ℝ) (p : ℝ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (R : ℕ) (bound : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutLongJump (B := B) L M K slope a R n) ≤ bound) :
    ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      {z | (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z|} ≤ bound := by
  let E := rootedZeroCutLongJump (b := b) (B := B) L M K slope a R
  let F (m : ℕ) := ⋂ n : ℕ, ⋂ _ : m ≤ n, E n
  have hsub : ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      z ∈ {z | (R : ℝ) + 1 ≤ |zeroGeometryDisplacement (B := B) L M K slope a i z|} →
      z ∈ ⋃ m : ℕ, F m := by
    filter_upwards [ae_zeroGeometryDisplacement_eventually_longJump (B := B) L M K slope p hb hmiss a i R]
      with z hz h
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hz h)
    exact Set.mem_iUnion.mpr ⟨m,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => hm n hn⟩
  have hmono : Monotone F := by
    intro m k hmk z hz
    exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hkn =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hz n) (hmk.trans hkn)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hbound
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun m => (measure_mono ?_).trans (hk (max m k) (le_max_right _ _))
  exact fun _ hz => Set.mem_iInter.mp (Set.mem_iInter.mp hz (max m k)) (le_max_left _ _)

local instance jumpTailReturnMeasurable : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance jumpTailDartMeasurable : MeasurableSpace (PhysicalDart d) := ⊤
local instance jumpTailEndpointMeasurable : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance jumpTailEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

theorem measurable_zeroGeometryDisplacement (L M K slope : ℝ) (a : State d) (i : Fin d) :
    Measurable (zeroGeometryDisplacement (B := B) (b := b) L M K slope a i) := by
  let ω : RootedZeroCutSample b d → Environment d := fun z y => (z.2 y).2
  have hω : Measurable ω :=
    measurable_pi_iff.mpr fun y => measurable_snd.comp ((measurable_pi_apply y).comp measurable_snd)
  have hactive : MeasurableSet {z : RootedZeroCutSample b d |
    a.2 ∈ zeroCurrentPorts (ω z) (zeroSampleCore (B := B) L M K slope z) a.1} := by
    convert (measurableSet_zeroSampleCore (b := b) (B := B) L M K slope a.1).inter
      (hω (measurableSet_nonreturning a)) using 1
    ext z
    simp [zeroCurrentPorts,ω]
  have hret := measurable_namedReturn hω (cut := fun _ _ => false) measurable_const
    (measurableSet_zeroSampleCore (B := B) (b := b) L M K slope)
    (a := fun _ => (.inl a : PhysicalDart d)) measurable_const
  have hEnd := (measurable_of_countable (Option.map Prod.snd)).comp hret
  exact ((measurable_of_countable (fun e : Option (PhysicalDart d) =>
    (e.map fun t => rootedDartPosition t i - realSite a.1 i).getD 0)).comp hEnd).ite
      hactive measurable_const

/-- The finite witness bound at exponent five gives a finite second
moment on each actual uncut physical incidence. -/
theorem zeroGeometryDisplacement_square_lt_top (L M K slope : ℝ) (p : ℝ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ R : ℕ, 0 < R → ∀ᶠ n in atTop, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutLongJump (B := B) L M K slope a R n) ≤ ENNReal.ofReal (C/(R : ℝ)^5)) :
    (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
      ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞ := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let X (z : RootedZeroCutSample b d) := |zeroGeometryDisplacement (B := B) L M K slope a i z|
  let E (n : ℕ) := {z | (↑(n+1 : ℕ) : ℝ)+1 ≤ X z}
  let c (n : ℕ) := ENNReal.ofReal ((↑(n+1 : ℕ) + 2 : ℝ)^2)
  let g n := (E n).indicator (fun _ => c n)
  let f (n : ℕ) := 9*C * (1 / (↑(n+1 : ℕ) : ℝ)^3)
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hX : Measurable X := by
    simpa only [X,Real.norm_eq_abs] using (measurable_zeroGeometryDisplacement (B := B) (b := b) L M K slope a i).norm
  have hE n : MeasurableSet (E n) := measurableSet_le measurable_const hX
  have hg n : Measurable (g n) := measurable_const.indicator (hE n)
  have hfg : Summable f := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3 : ℕ)))).mul_left _
  have hff n : 0 ≤ f n := by dsimp [f]; positivity
  have hpoint z : ENNReal.ofReal (X z ^ 2) ≤ 4 + ∑' n, g n z := by
    by_cases hx : X z < 2
    · calc
        _ ≤ ENNReal.ofReal (2^2) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hx.le _)
        _ ≤ _ := by norm_num
    · let n := ⌊X z⌋₊ - 2
      have htwo : 2 ≤ ⌊X z⌋₊ := (Nat.le_floor_iff (abs_nonneg _)).mpr (le_of_not_gt hx)
      have hn : n+2 = ⌊X z⌋₊ := Nat.sub_add_cancel htwo
      have he : z ∈ E n := by
        change (↑(n+1 : ℕ) : ℝ)+1 ≤ X z
        rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,hn]
        exact Nat.floor_le (abs_nonneg _)
      have hhi : X z ≤ (↑(n+1 : ℕ) : ℝ)+2 := by
        have hlt := Nat.lt_floor_add_one (X z)
        rw [← hn,Nat.cast_add] at hlt
        push_cast at hlt ⊢
        linarith
      have hgs : ENNReal.ofReal (X z ^ 2) ≤ g n z := by
        rw [show g n z = c n from Set.indicator_of_mem he _]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hhi _)
      exact hgs.trans ((ENNReal.le_tsum (f := fun k => g k z) n).trans (le_add_self))
  have hterm n : ∫⁻ z, g n z ∂μ ≤ ENNReal.ofReal (f n) := by
    rw [show g n = (E n).indicator (fun _ => c n) from rfl,
      lintegral_indicator (hE n)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    apply (mul_le_mul_right (zeroGeometryDisplacement_tail_le (B := B) L M K slope p hb hmiss
      a i (n+1) _ (hbound (n+1) (by omega))) _).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let t := (↑(n+1 : ℕ) : ℝ)
    have ht : 1 ≤ t := by dsimp [t]; exact_mod_cast Nat.succ_pos n
    have ht' : 0 < t := zero_lt_one.trans_le ht
    change (t+2)^2 * (C/t^5) ≤ 9*C*(1/t^3)
    have hq : (t+2)^2 ≤ 9*t^2 := by
      nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ 2*t+1 by linarith)]
    calc
      _ ≤ (9*t^2) * (C/t^5) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∫⁻ z, 4 + ∑' n, g n z ∂μ := lintegral_mono hpoint
    _ = 4 + ∑' n, ∫⁻ z, g n z ∂μ := by
      rw [lintegral_add_left measurable_const,lintegral_tsum (fun n => (hg n).aemeasurable)]
      simp [μ]
    _ ≤ 4 + ∑' n, ENNReal.ofReal (f n) := add_le_add_right (ENNReal.tsum_le_tsum hterm) _
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hff hfg]
      simp

theorem zeroGeometryDisplacement_square_lt_top_of_fullBoxWitness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hwitness : ∀ top, FullBoxWitnessBound (d := d)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))))
    (a : State d) (i : Fin d) :
    (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
      ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞ := by
  have hb' : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
    omega
  obtain ⟨C,hC,hT⟩ := rootedZeroCutLongJump_le_of_witness p hp hB hb hd transverse hne
    L K M N hbudget slope c κ hc hκ hsmall hcost 5
  exact zeroGeometryDisplacement_square_lt_top L M K slope p hb'
    (rootedZeroCutMiss_measure_zero_of_witness p hp hB hb hd transverse hne
      L K M N hbudget slope c κ hc hκ hsmall hcost hwitness)
    a i C hC (fun R hR => Eventually.of_forall fun top => hT top a R hR (hwitness top))

end LorentzMirror.Homogenization
