import LorentzMirror.Moments.ActualJumpTail
import LorentzMirror.Moments.ProjectionWeightMoment
import Mathlib.Data.Nat.Log

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators
variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Maximum site-coordinate difference along a compressed route. -/
noncomputable def jumpSiteDiameter (e : V.Jump ω core) : ℕ :=
  Finset.univ.sup fun t : Fin ((V.alternating ω core).length e) ×
      Fin ((V.alternating ω core).length e) × Fin d =>
    (V.dartSite (V.route ω core e t.2.1) t.2.2 -
      V.dartSite (V.route ω core e t.1) t.2.2).toNat

/-- A maximum over routes containing the prescribed elementary dart. -/
noncomputable def dartJumpDiameter (a : V.Dart) : ℕ :=
  (Finset.univ.filter fun e : V.Jump ω core => ∃ i, V.route ω core e i = a).sup
    (V.jumpSiteDiameter ω core)

theorem jumpSiteDiameter_le_dart (e : V.Jump ω core) (i : Fin ((V.alternating ω core).length e)) :
    V.jumpSiteDiameter ω core e ≤ V.dartJumpDiameter ω core (V.route ω core e i) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i,rfl⟩⟩)

theorem dartJumpDiameter_tail (a : V.Dart) {t : ℕ} (ht : 0 < t) :
    t ≤ V.dartJumpDiameter ω core a ↔ V.LongJumpThrough ω core a (t : ℝ) := by
  rw [dartJumpDiameter, Finset.le_sup_iff (show ⊥ < t from ht)]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨⟨j,k,axis⟩, _, hj⟩ := (Finset.le_sup_iff (show ⊥ < t from ht)).mp h
    refine ⟨e, i, hi, j, k, axis, ?_⟩
    have hj' : (t : ℤ) ≤ V.dartSite (V.route ω core e k) axis -
        V.dartSite (V.route ω core e j) axis := by
      dsimp only at hj
      omega
    exact_mod_cast hj'
  · rintro ⟨e, i, hi, j, k, axis, h⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩, ?_⟩
    apply (Finset.le_sup_iff (show ⊥ < t from ht)).mpr
    refine ⟨(j,k,axis), Finset.mem_univ _, ?_⟩
    have h' : (t : ℤ) ≤ V.dartSite (V.route ω core e k) axis -
        V.dartSite (V.route ω core e j) axis := by exact_mod_cast h
    dsimp only
    omega

/-- Encode an outgoing route terminal tag on the same number of
labels for every cut field. A missing terminal uses its site dart. -/
noncomputable def sampleDartLabel (a : V.PortAt × Bool) : V.Dart :=
  if a.2 then
    if h : V.IsTerminated a.1 then .inr ⟨a.1,h⟩ else .inl a.1
  else .inl a.1

def dartLabel (a : V.Dart) : V.PortAt × Bool :=
  match a with
  | .inl x => (x,false)
  | .inr x => (x.val,true)

theorem sampleDartLabel_dartLabel (a : V.Dart) :
    V.sampleDartLabel (V.dartLabel a) = a := by
  cases a with
  | inl x => simp [sampleDartLabel, dartLabel]
  | inr x => simp [sampleDartLabel, dartLabel, x.property]

/-- Charge each chosen oriented jump once, to its first elementary
dart, in a cut-independent set of at most `4*d*V` physical labels. -/
theorem sum_jumpSiteDiameter_pow_le (O : V.Orientation ω core) (r : ℕ) :
    (∑ e : V.Arrow ω core O, ((V.jumpSiteDiameter ω core e.val + 1 : ℕ) : ℝ)^r) ≤
      ∑ a : V.PortAt × Bool, ((V.dartJumpDiameter ω core (V.sampleDartLabel a) + 1 : ℕ) : ℝ)^r := by
  classical
  let initial (e : V.Arrow ω core O) := (⟨0,(V.alternating ω core).length_pos e.val⟩ :
    Fin ((V.alternating ω core).length e.val))
  let chosen (e : V.Arrow ω core O) := V.dartLabel (V.route ω core e.val (initial e))
  have hinj : Function.Injective chosen := by
    intro e f h
    have h' := congrArg V.sampleDartLabel h
    simp only [chosen, sampleDartLabel_dartLabel] at h'
    exact Subtype.ext (congrArg Sigma.fst (V.route_all_injective ω core
      (a₁ := ⟨e.val,initial e⟩) (a₂ := ⟨f.val,initial f⟩) h'))
  let emb : V.Arrow ω core O ↪ V.PortAt × Bool := ⟨chosen,hinj⟩
  let f (a : V.PortAt × Bool) := ((V.dartJumpDiameter ω core (V.sampleDartLabel a) + 1 : ℕ) : ℝ)^r
  calc
    _ ≤ ∑ e : V.Arrow ω core O, f (emb e) := by
      apply Finset.sum_le_sum
      intro e _
      have hd := V.jumpSiteDiameter_le_dart ω core e.val (initial e)
      change _ ≤ f (chosen e)
      simp only [chosen, f, sampleDartLabel_dartLabel]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.succ_le_succ hd
    _ = ∑ a ∈ Finset.univ.map emb, f a := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro a _ _
      dsimp [f]
      positivity)

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments

open MeasureTheory CutVolume LorentzMirror.Retention
open scoped Classical ENNReal unitInterval

/-- A uniform double-exponential probability at branching thresholds
gives a uniform finite moment of every fixed integer order. -/
theorem integral_nat_pow_of_branching_tail {b C r : ℕ} (hb : 1 < b) (hC : 0 < C)
    {q A : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A) :
    ∃ K : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℕ),
      (∀ j : ℕ, 0 < j → μ.real {z | C * b^j ≤ D z} ≤ A * q^(2^j)) →
      (∫ z, ((D z + 1 : ℕ) : ℝ)^r ∂μ) ≤ K := by
  let factor := (b : ℝ)^r
  have hf : 1 ≤ factor := one_le_pow₀ (by exact_mod_cast hb.le)
  obtain ⟨K, hK⟩ := boundedLevel_weight_of_doubleExponential hf hq.le hq₁
    (show 0 ≤ max A q⁻¹ from hA.trans (le_max_left _ _))
  refine ⟨((C * b : ℕ) : ℝ)^r * K, ?_⟩
  intro Ω _ _ _ μ _ D htail
  let level (z : Ω) := Nat.log b (D z / C)
  let top := (Finset.univ : Finset Ω).sup level
  have ht (z : Ω) : level z ≤ top := Finset.le_sup (Finset.mem_univ _)
  have htail' (j : ℕ) : μ.real {z | j ≤ level z} ≤ max A q⁻¹ * q^(2^j) := by
    cases j with
    | zero =>
      simp only [Nat.zero_le, Set.ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one, pow_zero, pow_one]
      calc
        1 = q⁻¹ * q := (inv_mul_cancel₀ hq.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    | succ j =>
      have he : {z | j + 1 ≤ level z} = {z | C * b^(j+1) ≤ D z} := by
        ext z
        change j + 1 ≤ Nat.log b (D z / C) ↔ C * b^(j+1) ≤ D z
        constructor
        · intro hl
          have hpos : D z / C ≠ 0 := by
            intro h
            rw [h, Nat.log_zero_right] at hl
            omega
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hC).mp ((Nat.le_log_iff_pow_le hb hpos).mp hl)
        · intro hl
          apply Nat.le_log_of_pow_le hb
          rw [Nat.le_div_iff_mul_le hC, mul_comm]
          exact hl
      rw [he]
      exact (htail (j + 1) (Nat.succ_pos _)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hm := hK μ level (Measurable.of_discrete) top ht htail'
  have hpoint (z : Ω) : ((D z + 1 : ℕ) : ℝ)^r ≤ ((C * b : ℕ) : ℝ)^r * factor^(level z) := by
    have hlt := Nat.lt_pow_succ_log_self hb (D z / C)
    have hd : D z + 1 ≤ C * b ^ (level z + 1) := by
      rw [mul_comm]
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hC).mp hlt)
    calc
      _ ≤ ((C * b ^ (level z + 1) : ℕ) : ℝ)^r :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
      _ = _ := by
        push_cast
        rw [pow_succ, show (C : ℝ) * ((b : ℝ)^level z * b) = ((C : ℝ) * b) * (b : ℝ)^level z by ring,
          mul_pow]
        dsimp only [factor]
        rw [pow_right_comm]
  calc
    _ ≤ ∫ z, ((C * b : ℕ) : ℝ)^r * factor^(level z) ∂μ :=
      integral_mono (Integrable.of_finite) (Integrable.of_finite) hpoint
    _ = ((C * b : ℕ) : ℝ)^r * ∫ z, factor^(level z) ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The branching thresholds used to integrate the stretched tail
give exactly the binary witness scale in the report exponential. -/
theorem jump_branching_power {b : ℕ} (hb : 1 < b) (j : ℕ) :
    (((2 * (b : ℝ) * (b : ℝ)^j) / (2 * (b : ℝ))) ^
      (Real.log 2 / Real.log b)) = ((2 ^ j : ℕ) : ℝ) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hpos := zero_lt_one.trans hb'
  let α := Real.log 2 / Real.log b
  have hroot : (b : ℝ) ^ α = 2 := by
    rw [Real.rpow_def_of_pos hpos]
    have he : (b : ℝ).log * α = Real.log 2 := by
      dsimp [α]
      field_simp [Real.log_pos hb' |>.ne']
    rw [he, Real.exp_log (by norm_num)]
  rw [mul_div_cancel_left₀ _ (by positivity : (2 * (b : ℝ)) ≠ 0)]
  change ((b : ℝ)^j)^α = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_comm,
    Real.rpow_mul hpos.le, hroot, Real.rpow_natCast]
  push_cast
  rfl

/-- The quantitative tail at a fixed labelled physical dart, before
integrating over jump moments. -/
theorem markedFiniteLaw_branching_longJump_of_goodGap {d B b : ℕ} [NeZero B]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (K M N : ℕ)
    (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (c κ A : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N) :
    ∀ (sites : Finset (Site d)) (rate : I)
      (anchor boxCorner : Site d) (top : ℕ)
      (box : ∀ x ∈ sites, ∀ k, boxCorner k ≤ x k ∧
        x k < boxCorner k + ((B * b ^ top : ℕ) : ℤ))
      (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
      (corners : MarkedSample sites × CutSample sites → Finset (Site d))
      (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites),
      let μ := markedFiniteLaw sites p rate
      let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
      let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
      let core := fun z => (vol z).retainedCore (env z) (sampleMark z.1) (corners z) (inside z)
      let branches := fun j : ℕ => jumpScale B b top (2 * (b : ℝ) * (b : ℝ)^j)
      (∀ (a : (({x : Site d // x ∈ sites} × Port d) × Bool)) (j : ℕ), 0 < j →
        2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top →
        μ {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top (branches j)
          (base z) roots (corners z) (inside z) transverse K M ((vol z).sampleDartLabel a)} ≤
          ENNReal.ofReal (A * Real.exp (-κ * (2 ^ j : ℕ)))) →
      ∀ (a : (sites × Port d) × Bool) (j : ℕ), 0 < j →
        μ.real {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a)
          ((2 * b * B * b^j : ℕ) : ℝ)} ≤ (A + 2) * (Real.exp (-min c κ))^(2^j) := by
  classical
  intro sites rate anchor boxCorner top box base roots corners inside μ vol env core branches hgap a j hj
  have hb' : 1 < b := by
    have hpos : 0 < 3 ^ d := by positivity
    omega
  let C := 2 * b * B
  let δ := min c κ
  let q := Real.exp (-δ)
  have hqp : 0 < q := Real.exp_pos _
  have : IsProbabilityMeasure μ := by dsimp [μ, markedFiniteLaw]; infer_instance
  let u := 2 * (b : ℝ) * (b : ℝ)^j
  have hb₀ : (2 : ℝ) ≤ b := by exact_mod_cast hb'
  have hu : 4 ≤ u := by
    have hbpow : 1 ≤ (b : ℝ)^j := one_le_pow₀ (by linarith)
    dsimp [u]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb₀) (sub_nonneg.mpr hbpow)]
  have hthreshold : ((C * b^j : ℕ) : ℝ) = u * B := by
    dsimp [C,u]
    push_cast
    ring
  by_cases hfit : u < (b : ℝ)^top
  swap
  · have hno : {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a)
        ((C*b^j : ℕ) : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hs := CutVolume.LongJumpThrough.lt_box hz boxCorner box
      have hpB : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
      apply hfit
      apply (mul_lt_mul_iff_right₀ hpB).mp
      rw [hthreshold] at hs
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_comm (B : ℝ)] using hs
    rw [hno, measureReal_empty]
    positivity
  have ht := markedFiniteLaw_longJumpThrough_le sites p hp rate anchor boxCorner hB hb top u hu hd
    box base roots corners inside
    transverse K M N hbudget c hc.le hcost (fun cuts => (sampleVolume sites cuts).sampleDartLabel a)
  have htail : μ {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)} ≤
      ENNReal.ofReal (A * Real.exp (-κ * (2 ^ j : ℕ))) +
        2 * ENNReal.ofReal (Real.exp (-c * (2 ^ j : ℕ))) := by
    rw [hthreshold]
    exact ht.trans (add_le_add (hgap a j hj hfit) (by rw [jump_branching_power hb']))
  have hδκ : Real.exp (-κ * (2 ^ j : ℕ)) ≤ q^(2^j) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c κ) (show 0 ≤ ((2 ^ j : ℕ) : ℝ) by positivity)]
  have hδc : Real.exp (-c * (2 ^ j : ℕ)) ≤ q^(2^j) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c κ) (show 0 ≤ ((2 ^ j : ℕ) : ℝ) by positivity)]
  have htail' : μ {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)} ≤ ENNReal.ofReal ((A + 2) * q^(2^j)) := by
    refine htail.trans ?_
    have htwo : ENNReal.ofReal (2 * q^(2^j)) = 2 * ENNReal.ofReal (q^(2^j)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hA (pow_nonneg hqp.le _)) (by positivity), htwo]
    exact add_le_add (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left hδκ hA))
      (mul_le_mul_right (ENNReal.ofReal_mono hδc) _)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htail'

/-- The actual aggregate jump moment, with the sole probabilistic
input being the exact gap event of the local retention tests at the
branching thresholds. The orientation can be chosen from the entire
sample, so the conclusion also applies after adding independent path signs. -/
theorem markedFiniteLaw_jumpMoment_of_goodGap {d B b : ℕ} [NeZero B]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (K M N : ℕ)
    (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (c κ A : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N)
    (r : ℕ) :
    ∃ R : ℝ, ∀ (sites : Finset (Site d)) (rate : I)
      (anchor boxCorner : Site d) (top : ℕ)
      (box : ∀ x ∈ sites, ∀ k, boxCorner k ≤ x k ∧
        x k < boxCorner k + ((B * b ^ top : ℕ) : ℤ))
      (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
      (corners : MarkedSample sites × CutSample sites → Finset (Site d))
      (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites),
      let μ := markedFiniteLaw sites p rate
      let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
      let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
      let core := fun z => (vol z).retainedCore (env z) (sampleMark z.1) (corners z) (inside z)
      let branches := fun j : ℕ => jumpScale B b top (2 * (b : ℝ) * (b : ℝ)^j)
      (∀ (a : (({x : Site d // x ∈ sites} × Port d) × Bool)) (j : ℕ), 0 < j →
        2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top →
        μ {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top (branches j)
          (base z) roots (corners z) (inside z) transverse K M ((vol z).sampleDartLabel a)} ≤
          ENNReal.ofReal (A * Real.exp (-κ * (2 ^ j : ℕ)))) →
      ∀ O : ∀ z, (vol z).Orientation (env z) (core z),
        (∫ z, ∑ e : (vol z).Arrow (env z) (core z) (O z),
          (((vol z).jumpSiteDiameter (env z) (core z) e.val + 1 : ℕ) : ℝ)^r ∂μ) ≤
          R * (sites.card : ℝ) := by
  classical
  have hb' : 1 < b := by
    have hpos : 0 < 3 ^ d := by positivity
    omega
  let δ := min c κ
  have hδ : 0 < δ := lt_min hc hκ
  let q := Real.exp (-δ)
  have hqp : 0 < q := Real.exp_pos _
  have hql : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  let C := 2 * b * B
  have hC : 0 < C := by
    have hbpos : 0 < b := by omega
    have hBpos : 0 < B := by omega
    positivity
  obtain ⟨J, hJ⟩ := integral_nat_pow_of_branching_tail (r := r) hb' hC hqp hql
    (show 0 ≤ A + 2 by positivity)
  refine ⟨4 * d * J, ?_⟩
  intro sites rate anchor boxCorner top box base roots corners inside μ vol env core branches hgap O
  let Label := ({x : Site d // x ∈ sites} × Port d) × Bool
  let D (a : Label) z := (vol z).dartJumpDiameter (env z) (core z) ((vol z).sampleDartLabel a)
  have : IsProbabilityMeasure μ := by
    dsimp [μ, markedFiniteLaw]
    infer_instance
  have hbound (a : Label) : (∫ z, ((D a z + 1 : ℕ) : ℝ)^r ∂μ) ≤ J := by
    apply hJ
    intro j hj
    have he : {z | C * b^j ≤ D a z} =
        {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)} := by
      ext z
      exact (vol z).dartJumpDiameter_tail (env z) (core z) ((vol z).sampleDartLabel a)
        (show 0 < C*b^j by positivity)
    rw [he]
    exact markedFiniteLaw_branching_longJump_of_goodGap p hp hB hb hd transverse K M N
      hbudget c κ A hc hκ hA hcost sites rate anchor boxCorner top box base roots corners inside hgap a j hj
  have hlabel : Fintype.card Label = sites.card * (d * 2) * 2 := by simp [Label, Port]
  calc
    _ ≤ ∫ z, ∑ a : Label, ((D a z + 1 : ℕ) : ℝ)^r ∂μ := by
      apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
      intro z
      exact (vol z).sum_jumpSiteDiameter_pow_le (env z) (core z) (O z) r
    _ = ∑ a : Label, ∫ z, ((D a z + 1 : ℕ) : ℝ)^r ∂μ := by
      rw [integral_finsetSum]
      exact fun _ _ => Integrable.of_finite
    _ ≤ ∑ _ : Label, J := Finset.sum_le_sum fun a _ => hbound a
    _ = _ := by simp [hlabel]; ring

end LorentzMirror.Moments
