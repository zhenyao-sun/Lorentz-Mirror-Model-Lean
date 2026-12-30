module

public import Lorentz.ExposureAnchorAbundance
public import Lorentz.ExposureMeasuredStep
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory ArmCollisionSums
open scoped ENNReal BigOperators

theorem clockLaw_lifetime_tail {ι : Type*} [Fintype ι] (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    clockLaw ι {v | s < v (.inl i)} = ENNReal.ofReal (Real.exp (-s)) := by
  let _ : ∀ j : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : (clockLaw ι).map (Function.eval (.inl i)) = expMeasure 1 :=
    (measurePreserving_eval (fun j : ι ⊕ ι ↦ expMeasure (exposureClockRate j)) (.inl i)).map_eq
  change clockLaw ι ((Function.eval (.inl i)) ⁻¹' Set.Ioi s) = _
  rw [← Measure.map_apply (measurable_pi_apply (Sum.inl i : ι ⊕ ι)) measurableSet_Ioi, hm]
  have ht := expMeasure_tail one_pos hs
  rw [one_mul] at ht
  rw [← ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem clockLaw_two_lifetimes {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    clockLaw ι {v | s < v (.inl i) ∧ t < v (.inl j)} =
      ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp (-t)) := by
  let _ : ∀ k : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (by cases k <;> norm_num [exposureClockRate])
  have hi : iIndepFun (fun k : ι ⊕ ι ↦ Function.eval k) (clockLaw ι) :=
    iIndepFun_pi (X := fun _ : ι ⊕ ι ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hindep := hi.indepFun (fun h : Sum.inl i = Sum.inl j ↦ hij (Sum.inl.inj h))
  have hp := hindep.measure_inter_preimage_eq_mul (Set.Ioi s) (Set.Ioi t) measurableSet_Ioi measurableSet_Ioi
  exact hp.trans (congrArg₂ (· * ·) (clockLaw_lifetime_tail i hs) (clockLaw_lifetime_tail j ht))

/-- A finite clock-window cover gives the loss probability for an
actually surviving center. Each window uses the lifetime at its left
endpoint and a deterministic upper bound on the search radius. -/
theorem clockLaw_eligibility_loss_le {ι W : Type*} [Fintype ι] [Fintype W]
    (D : ClockTest ι) (i : ι) (hs : 0 ≤ D.time)
    (hthreshold : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (earliest radius : W → ℝ) (hzero : ∀ w, 0 ≤ earliest w)
    (hcover : ∀ t ∈ Set.Icc D.start D.time, ∃ w, earliest w ≤ t ∧ D.threshold t ≤ radius w) :
    clockLaw ι {v | Potential (fun j ↦ v (.inl j)) D.time i ∧
        ¬ Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i} ≤
      ENNReal.ofReal (Real.exp (-D.time)) * ∑ w : W,
        ((Finset.univ.filter (fun j : ι ↦ j ≠ i ∧ D.distance i j ≤ radius w)).card : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(earliest w))) := by
  classical
  let near (w : W) := Finset.univ.filter (fun j : ι ↦ j ≠ i ∧ D.distance i j ≤ radius w)
  let E (w : W) (j : ι) := {v : ι ⊕ ι → ℝ | D.time < v (.inl i) ∧ earliest w < v (.inl j)}
  have hsub : {v | Potential (fun j ↦ v (.inl j)) D.time i ∧
      ¬ Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i}
      ≤ᵐ[clockLaw ι] ⋃ w : W, ⋃ j ∈ near w, E w j := by
    filter_upwards [clockLaw_ae_nonnegative (ι := ι)] with v hv hv'
    obtain ⟨hpot, hbad⟩ := hv'
    unfold Eligible at hbad
    simp only [hpot, true_and] at hbad
    push Not at hbad
    obtain ⟨t, ht, j, hji, hj, hclose⟩ := hbad
    obtain ⟨w, hw, hr⟩ := hcover t ht
    have hle : D.threshold t * Real.exp (-v (.inr i)) ≤ D.threshold t := by
      have hExp : Real.exp (-v (.inr i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv (.inr i)])
      exact (mul_le_mul_of_nonneg_left hExp (hthreshold t ht)).trans_eq (mul_one _)
    exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, (hclose.trans hle).trans hr⟩,
        ⟨hpot, hw.trans_lt hj⟩⟩⟩⟩
  calc
    _ ≤ clockLaw ι (⋃ w : W, ⋃ j ∈ near w, E w j) := measure_mono_ae hsub
    _ ≤ ∑ w : W, clockLaw ι (⋃ j ∈ near w, E w j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ w : W, ∑ j ∈ near w, clockLaw ι (E w j) :=
      Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      have he (j : ι) (hj : j ∈ near w) : clockLaw ι (E w j) =
          ENNReal.ofReal (Real.exp (-D.time)) * ENNReal.ofReal (Real.exp (-(earliest w))) :=
        clockLaw_two_lifetimes (Finset.mem_filter.mp hj).2.1.symm hs (hzero w)
      rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
      ac_rfl

/-- The fixed part of the proximity threshold needs one window.
Its monotone moving part needs one window for each elapsed unit of time. -/
theorem history_proximity_unit_cover (S s fixed : ℝ) (moving : ℝ → ℝ) (hm : Monotone moving) :
    ∀ t ∈ Set.Icc S s,
      ∃ w : Option (Fin (⌈s - S⌉₊ + 1)),
        (match w with | none => S | some k => S + (k.val : ℝ)) ≤ t ∧
          max fixed (moving t) ≤ (match w with | none => fixed | some k => moving (S + (k.val : ℝ) + 1)) := by
  intro t ht
  by_cases h : moving t ≤ fixed
  · exact ⟨none, ht.1, max_le le_rfl h⟩
  let k := ⌊t - S⌋₊
  have hk : (k : ℝ) ≤ t - S := Nat.floor_le (sub_nonneg.mpr ht.1)
  have hk' : t - S < (k : ℝ) + 1 := Nat.lt_floor_add_one (t - S)
  have hceil : t - S ≤ (⌈s - S⌉₊ : ℝ) := (sub_le_sub_right ht.2 S).trans (Nat.le_ceil _)
  have hkBound : k < ⌈s - S⌉₊ + 1 := by
    have hh : k ≤ ⌈s - S⌉₊ := by exact_mod_cast hk.trans hceil
    omega
  refine ⟨some ⟨k, hkBound⟩, ?_, ?_⟩
  · linarith only [hk]
  · have hmove := hm (show t ≤ S + (k : ℝ) + 1 by linarith only [hk'])
    exact max_le ((le_of_not_ge h).trans hmove) hmove

theorem tileCenter_dist_eq (anchor : Vertex) (b : ℕ) (i j : Vertex) :
    dist (ArmCollisionSums.tileCenter anchor b i).toPoint (ArmCollisionSums.tileCenter anchor b j).toPoint =
      (ArmCollisionSums.tileSeparation b i j : ℝ) := by
  have h (x y : Vertex) : dist x.toPoint y.toPoint = (ArmCollisionSums.latticeSeparation x y : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ArmCollisionSums.latticeSeparation, Nat.cast_max]
    have habs (a b : ℤ) : ((a - b).natAbs : ℝ) = |(a : ℝ) - b| := by
      calc
        _ = (((a - b).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ = (|a - b| : ℤ) := congrArg (fun x : ℤ ↦ (x : ℝ)) (Int.natCast_natAbs (a - b))
        _ = _ := by push_cast; rfl
    simp only [Vertex.toPoint, habs, abs_sub_comm]
  rw [h, ArmCollisionSums.tileSeparation_eq]

/-- Distinct centers in the physical radius ball have a purely quadratic
bound. The exclusion of the central tile removes the constant at small
radii. -/
theorem card_tile_neighbors_real_radius (tiles : Finset Vertex) (anchor i : Vertex) (b : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    ((tiles.filter fun j ↦ j ≠ i ∧
      dist (ArmCollisionSums.tileCenter anchor b i).toPoint
        (ArmCollisionSums.tileCenter anchor b j).toPoint ≤ r).card : ℝ) ≤
      9 * (r / (2 : ℝ)^b)^2 := by
  classical
  let near := tiles.filter fun j ↦ j ≠ i ∧
    dist (ArmCollisionSums.tileCenter anchor b i).toPoint (ArmCollisionSums.tileCenter anchor b j).toPoint ≤ r
  let p : ℝ := (2 : ℝ)^b
  let u := ⌊r / (20 * p)⌋₊
  have hp : 0 < p := by dsimp [p]; positivity
  have hpos : 0 < 20 * p := by positivity
  have hratio : 0 ≤ r / (20 * p) := div_nonneg hr hpos.le
  have hu : (u : ℝ) ≤ r / (20 * p) := Nat.floor_le hratio
  have hsep (j : Vertex) (hj : j ∈ near) : ArmCollisionSums.latticeSeparation i j ≤ u := by
    have h := (Finset.mem_filter.mp hj).2.2
    rw [tileCenter_dist_eq, ArmCollisionSums.tileSeparation] at h
    push_cast at h
    exact (Nat.le_floor_iff hratio).mpr ((le_div_iff₀ hpos).mpr (by simpa only [p, mul_comm] using h))
  by_cases hn : near.Nonempty
  · obtain ⟨j, hj⟩ := hn
    have hne := (Finset.mem_filter.mp hj).2.1
    have hsepPos : 0 < ArmCollisionSums.latticeSeparation i j := by
      by_contra! h
      have hx := (max_le_iff.mp h).1
      have hy := (max_le_iff.mp h).2
      apply hne
      apply Prod.ext <;> omega
    have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast (hsepPos.trans_le (hsep j hj))
    have hsub : near ⊆ square i u := by
      intro v hv
      have hv' := max_le_iff.mp (hsep v hv)
      have hx : |v.1 - i.1| ≤ (u : ℤ) := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.2 hv'.1
      have hy : |v.2 - i.2| ≤ (u : ℤ) := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.2 hv'.2
      obtain ⟨h₁, h₂⟩ := abs_le.mp hx
      obtain ⟨h₃, h₄⟩ := abs_le.mp hy
      exact (mem_square _ _ _).mpr ⟨by omega, by omega, by omega, by omega⟩
    have hcard : (square i u).card = (2 * u + 1)^2 := by
      unfold square
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have hx : (i.1 + (u : ℤ) + 1 - (i.1 - u)).toNat = 2 * u + 1 := by omega
      have hy : (i.2 + (u : ℤ) + 1 - (i.2 - u)).toNat = 2 * u + 1 := by omega
      simp [hx, hy, pow_two]
    have hcount := Finset.card_le_card hsub
    rw [hcard] at hcount
    have hrComp : r / (20 * p) ≤ r / p := div_le_div_of_nonneg_left hr hp (by linarith)
    calc
      (near.card : ℝ) ≤ (2 * (u : ℝ) + 1)^2 := by exact_mod_cast hcount
      _ ≤ (3 * (r / p))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [hu, hu₁, hrComp]
      _ = _ := by ring
  · have he : near = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (near.card : ℝ) ≤ _
    simp [he, sq_nonneg]

/-- The source clock threshold and physical grid give the historical
eligibility loss bound for one surviving center. The fixed radius costs
the squared startup factor. Each of the elapsed unit windows costs a
constant times the inverse square of the scale parameter. -/
theorem clockLaw_grid_eligibility_loss_le (tiles : Finset Vertex) (anchor : Vertex) (b : ℕ)
    (D : ClockTest tiles) (i : tiles) (M alpha : ℝ) (hM : 0 < M) (ha : 0 ≤ alpha)
    (hstart : 0 ≤ D.start)
    (hDist : ∀ i j, D.distance i j = dist (ArmCollisionSums.tileCenter anchor b i).toPoint
      (ArmCollisionSums.tileCenter anchor b j).toPoint)
    (hThreshold : ∀ t, D.threshold t = max (((2 : ℝ)^b * Real.exp (D.start / 2)) * alpha)
      (((2 : ℝ)^b * Real.exp (t / 2)) / M)) (hTime : D.start ≤ D.time) :
    clockLaw tiles {v | Potential (fun j ↦ v (.inl j)) D.time i ∧
        ¬ Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i} ≤
      ENNReal.ofReal (Real.exp (-D.time) *
        (9 * alpha^2 + 9 * Real.exp 1 * (⌈D.time - D.start⌉₊ + 1 : ℕ) / M^2)) := by
  classical
  let p : ℝ := (2 : ℝ)^b
  let S := D.start
  let s := D.time
  let n := ⌈s-S⌉₊ + 1
  let fixed := p * Real.exp (S/2) * alpha
  let moving (t : ℝ) := p * Real.exp (t/2) / M
  let earliest (w : Option (Fin n)) : ℝ := match w with | none => S | some k => S + k.val
  let radius (w : Option (Fin n)) : ℝ := match w with | none => fixed | some k => moving (S + k.val + 1)
  let near (w : Option (Fin n)) :=
    (Finset.univ : Finset tiles).filter fun j ↦ j ≠ i ∧ D.distance i j ≤ radius w
  have hp : 0 < p := by dsimp [p]; positivity
  have hmove : Monotone moving := by
    intro t u h
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hp.le) hM.le
  have hr (w : Option (Fin n)) : 0 ≤ radius w := by cases w <;> dsimp [radius, fixed, moving] <;> positivity
  have he (w : Option (Fin n)) : 0 ≤ earliest w := by cases w <;> simp only [earliest, S] <;> positivity
  have hc : ∀ t ∈ Set.Icc D.start D.time, ∃ w, earliest w ≤ t ∧ D.threshold t ≤ radius w := by
    intro t ht
    obtain ⟨w, hearly, hrad⟩ := history_proximity_unit_cover S s fixed moving hmove t ht
    refine ⟨w, ?_, ?_⟩
    · cases w <;> exact hearly
    · rw [hThreshold]
      cases w <;> exact hrad
  have hloss := clockLaw_eligibility_loss_le D i (hstart.trans hTime)
    (fun t _ ↦ by rw [hThreshold]; positivity) earliest radius he hc
  refine hloss.trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  have hcount (w : Option (Fin n)) : ((near w).card : ℝ) ≤ 9 * (radius w / p)^2 := by
    have hei : (near w).card =
        (tiles.filter fun j ↦ j ≠ i.val ∧ dist (ArmCollisionSums.tileCenter anchor b i.val).toPoint
          (ArmCollisionSums.tileCenter anchor b j).toPoint ≤ radius w).card := by
      apply Finset.card_bij (fun j _ ↦ j.val)
      · intro j hj
        obtain ⟨hne, hd⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨j.property, (fun he ↦ hne (Subtype.ext he)), (hDist i j) ▸ hd⟩
      · intro j _ k _ h
        exact Subtype.ext h
      · intro j hj
        obtain ⟨hm, hne, hd⟩ := Finset.mem_filter.mp hj
        refine ⟨⟨j, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · exact fun he ↦ hne (congrArg Subtype.val he)
        · simpa only [hDist] using hd
    rw [hei]
    exact card_tile_neighbors_real_radius tiles anchor i.val b (hr w)
  have hterm (w : Option (Fin n)) :
      (near w).card * ENNReal.ofReal (Real.exp (-(earliest w))) ≤
        ENNReal.ofReal (9 * (radius w / p)^2 * Real.exp (-(earliest w))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcount w) (Real.exp_pos _).le)
  have hfixed : 9 * (fixed / p)^2 * Real.exp (-S) = 9 * alpha^2 := by
    have heq : fixed / p = Real.exp (S/2) * alpha := by dsimp [fixed]; field_simp
    rw [heq, mul_pow, ← Real.exp_nat_mul]
    have he : (2 : ℝ) * (S/2) = S := by ring
    rw [Nat.cast_ofNat, he]
    calc
      _ = 9 * alpha^2 * (Real.exp S * Real.exp (-S)) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hMoving (k : Fin n) :
      9 * (moving (S + (k.val : ℝ) + 1) / p)^2 * Real.exp (-(S + (k.val : ℝ))) =
        9 * Real.exp 1 / M^2 := by
    let t := S + (k.val : ℝ)
    have heq : moving (t + 1) / p = Real.exp ((t + 1)/2) / M := by dsimp [moving]; field_simp
    change 9 * (moving (t+1)/p)^2 * Real.exp (-t) = _
    rw [heq, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * ((t + 1)/2) = t+1 by ring]
    calc
      _ = 9 * (Real.exp (t+1) * Real.exp (-t)) / M^2 := by ring
      _ = _ := by rw [← Real.exp_add, show t + 1 + -t = 1 by ring]
  calc
    _ = ∑ w : Option (Fin n), (near w).card * ENNReal.ofReal (Real.exp (-(earliest w))) := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      simp only [near]
      have hCards (P : tiles → Prop) (d₁ d₂ : DecidablePred P) :
          ((@Finset.filter tiles P d₁ Finset.univ).card : ℝ≥0∞) =
            ((@Finset.filter tiles P d₂ Finset.univ).card : ℝ≥0∞) := by
        rw [show d₁ = d₂ from Subsingleton.elim _ _]
      exact hCards _ _ _
    _ ≤ ∑ w : Option (Fin n), ENNReal.ofReal (9 * (radius w / p)^2 * Real.exp (-(earliest w))) :=
      Finset.sum_le_sum fun w _ ↦ hterm w
    _ = ENNReal.ofReal (9 * alpha^2 + 9 * Real.exp 1 * n / M^2) := by
      rw [Fintype.sum_option]
      simp only [radius, earliest, hfixed, hMoving, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem lintegral_finite_indicator_card {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (s : Finset ι) (P : ι → Set Ω) (hP : ∀ i, MeasurableSet (P i)) :
    (∫⁻ z, ((s.filter fun i ↦ z ∈ P i).card : ℝ≥0∞) ∂μ) = ∑ i ∈ s, μ (P i) := by
  classical
  have he (z : Ω) : ((s.filter fun i ↦ z ∈ P i).card : ℝ≥0∞) =
      ∑ i ∈ s, (P i).indicator (1 : Ω → ℝ≥0∞) z := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z ∈ P i <;> simp [hi]
  simp_rw [he]
  have hm (i : ι) : Measurable ((P i).indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator (hP i)
  rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hP i)

/-- Eligibility is independent of the physical seed record. A uniform
conditional clock loss bound therefore charges only that fraction of the
expected actual seed-anchor count, without replacing it by the number of
all tiles. -/
theorem finiteExposureLaw_anchorEligibilityLoss_mean_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tiles : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hs : 0 ≤ D.time)
    (center : Vertex) (step seed : ℕ) (ε : ℝ≥0∞)
    (hLoss : ∀ i, clockLaw ι {v | Potential (fun j ↦ v (.inl j)) D.time i ∧
        ¬ Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i} ≤
      ENNReal.ofReal (Real.exp (-D.time)) * ε) :
    let μ := finiteExposureLaw sites exterior tiles q hq c hcap
    let raw := entranceSampleTest (sites := sites) D exterior
    (∫⁻ z, ((anchorEligibilityLoss center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤
      ε * (∫⁻ z, ((potentialSeedAnchors center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) := by
  classical
  let Ω := ExposureOutcome ι sites
  let F := (sites → Pairing) × (ι → Option Vertex)
  let e : (F × (ι ⊕ ι → ℝ)) ≃ᵐ Ω := MeasurableEquiv.prodAssoc
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let ν := fieldNominationLaw sites exterior tiles q hq c hcap
  let raw := entranceSampleTest (sites := sites) D exterior
  let P (i : ι) : Set F :=
    {z | ∃ x ∈ entranceAnchorCore center step, z.2 i = some x ∧
      ¬ blankReturn (fill sites exterior z.1) x seed}
  let T (i : ι) : Set (ι ⊕ ι → ℝ) := {v | Potential (fun j ↦ v (.inl j)) D.time i}
  let L (i : ι) : Set (ι ⊕ ι → ℝ) :=
    {v | Potential (fun j ↦ v (.inl j)) D.time i ∧
      ¬ Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i}
  let seedEvent (i : ι) := e.symm ⁻¹' (P i ×ˢ T i)
  let lossEvent (i : ι) := e.symm ⁻¹' (P i ×ˢ L i)
  have hP (i : ι) : MeasurableSet (P i) := (P i).to_countable.measurableSet
  have hT (i : ι) : MeasurableSet (T i) :=
    measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl i : ι ⊕ ι))
  have hL (i : ι) : MeasurableSet (L i) :=
    (hT i).inter (measurableSet_entrance_eligible D hTime hmono i).compl
  have hμ (i : ι) (U : Set (ι ⊕ ι → ℝ)) (hU : MeasurableSet U) :
      μ (e.symm ⁻¹' (P i ×ˢ U)) = ν (P i) * clockLaw ι U := by
    rw [← Measure.map_apply e.symm.measurable ((hP i).prod hU)]
    change (μ.map MeasurableEquiv.prodAssoc.symm) (P i ×ˢ U) = _
    rw [finiteExposureLaw_clock_first, Measure.prod_prod]
  have hseedEq (z : Ω) :
      potentialSeedAnchors center step seed (raw z) z.2.2 = Finset.univ.filter fun i ↦ z ∈ seedEvent i := by
    ext i
    simp only [potentialSeedAnchors, Finset.mem_filter, Finset.mem_univ, true_and, raw, entranceSampleTest,
      potentialAnchorMask, decide_eq_true_eq, seedEvent, Set.mem_preimage, Set.mem_prod, e, P, T, Set.mem_ofPred_eq]
    exact and_comm
  have hlossEq (z : Ω) :
      anchorEligibilityLoss center step seed (raw z) z.2.2 = Finset.univ.filter fun i ↦ z ∈ lossEvent i := by
    ext i
    rw [anchorEligibilityLoss, Finset.mem_sdiff, hseedEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, seedEvent, lossEvent, Set.mem_preimage,
      Set.mem_prod, T, L, e, Set.mem_ofPred_eq, entranceEligibleCenters, raw, entranceSampleTest, and_assoc]
    rfl
  change (∫⁻ z, ((anchorEligibilityLoss center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤
    ε * (∫⁻ z, ((potentialSeedAnchors center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ)
  simp_rw [hlossEq, hseedEq]
  rw [lintegral_finite_indicator_card μ _ lossEvent (fun i ↦ e.symm.measurable ((hP i).prod (hL i))),
    lintegral_finite_indicator_card μ _ seedEvent (fun i ↦ e.symm.measurable ((hP i).prod (hT i))), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hμ i _ (hL i), hμ i _ (hT i)]
  have ht : clockLaw ι (T i) = ENNReal.ofReal (Real.exp (-D.time)) := clockLaw_lifetime_tail i hs
  rw [ht]
  calc
    _ ≤ ν (P i) * (ENNReal.ofReal (Real.exp (-D.time)) * ε) := by
      gcongr
      exact hLoss i
    _ = _ := by ac_rfl

/-- The actual seed anchors lost to a return before the test scale can
be charged to their first blank return, with the independent lifetime
survival factor. -/
theorem finiteExposureLaw_anchorArmLoss_mean_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tiles : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hs : 0 ≤ D.time)
    (center : Vertex) (step seed large : ℕ) (candidates : Finset ι)
    (hcover : ∀ᵐ z ∂finiteExposureLaw sites exterior tiles q hq c hcap,
      potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 ⊆ candidates) :
    let μ := finiteExposureLaw sites exterior tiles q hq c hcap
    let raw := entranceSampleTest (sites := sites) D exterior
    (∫⁻ z, ((anchorArmLoss center step seed large (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-D.time)) * ∑ i ∈ candidates, ∑ v ∈ Finset.Ico seed large,
        μ (firstArmLoss exterior i v) := by
  classical
  let Ω := ExposureOutcome ι sites
  let F := (sites → Pairing) × (ι → Option Vertex)
  let e : (F × (ι ⊕ ι → ℝ)) ≃ᵐ Ω := MeasurableEquiv.prodAssoc
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let ν := fieldNominationLaw sites exterior tiles q hq c hcap
  let raw := entranceSampleTest (sites := sites) D exterior
  let P (i : ι) (v : ℕ) : Set F :=
    {z | ∃ x, z.2 i = some x ∧ ¬ blankReturn (fill sites exterior z.1) x v ∧
      blankReturn (fill sites exterior z.1) x (v+1)}
  let T (i : ι) : Set (ι ⊕ ι → ℝ) := {v | Potential (fun j ↦ v (.inl j)) D.time i}
  let pre (i : ι) (v : ℕ) := e.symm ⁻¹' (P i v ×ˢ T i)
  let U (i : ι) := ⋃ v ∈ Finset.Ico seed large, pre i v
  have hP (i : ι) (v : ℕ) : MeasurableSet (P i v) := (P i v).to_countable.measurableSet
  have hT (i : ι) : MeasurableSet (T i) :=
    measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl i : ι ⊕ ι))
  have hμ (i : ι) (v : ℕ) (B : Set (ι ⊕ ι → ℝ)) (hB : MeasurableSet B) :
      μ (e.symm ⁻¹' (P i v ×ˢ B)) = ν (P i v) * clockLaw ι B := by
    rw [← Measure.map_apply e.symm.measurable ((hP i v).prod hB)]
    change (μ.map MeasurableEquiv.prodAssoc.symm) (P i v ×ˢ B) = _
    rw [finiteExposureLaw_clock_first, Measure.prod_prod]
  have hFirst (i : ι) (v : ℕ) : μ (firstArmLoss exterior i v) = ν (P i v) := by
    rw [show firstArmLoss exterior i v = e.symm ⁻¹' (P i v ×ˢ Set.univ) by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      rfl,
      hμ i v _ MeasurableSet.univ, measure_univ, mul_one]
  have hPre (i : ι) (v : ℕ) :
      μ (pre i v) = ENNReal.ofReal (Real.exp (-D.time)) * μ (firstArmLoss exterior i v) := by
    rw [show pre i v = _ from rfl, hμ i v _ (hT i), hFirst]
    have ht : clockLaw ι (T i) = ENNReal.ofReal (Real.exp (-D.time)) := clockLaw_lifetime_tail i hs
    rw [ht, mul_comm]
  have hsub (z : Ω) (hc : potentialSeedAnchors center step seed (raw z) z.2.2 ⊆ candidates) :
      anchorArmLoss center step seed large (raw z) z.2.2 ⊆ candidates.filter fun i ↦ z ∈ U i := by
    intro i hi
    obtain ⟨hseed, x, hnom, hlarge⟩ := Finset.mem_filter.mp hi
    obtain ⟨hpot, y, _, hy, hno⟩ := (Finset.mem_filter.mp hseed).2
    have he : x = y := Option.some.inj (hnom.symm.trans hy)
    subst y
    have hex : ∃ v, blankReturn (fill sites exterior z.1) x v := ⟨large, hlarge⟩
    let k := Nat.find hex
    have hk : k ≤ large := Nat.find_min' hex hlarge
    have hseedLt : seed < k := by
      by_contra! hh
      exact hno (blankReturn_mono _ _ hh (Nat.find_spec hex))
    have hprev : ¬ blankReturn (fill sites exterior z.1) x (k - 1) :=
      Nat.find_min hex (by omega)
    have hfirst : blankReturn (fill sites exterior z.1) x (k - 1 + 1) := by
      rw [show k - 1 + 1 = k by omega]
      exact Nat.find_spec hex
    have hpot' : z.2.2 ∈ T i := by simpa [raw, entranceSampleTest, potentialAnchorMask, T] using hpot
    exact Finset.mem_filter.mpr ⟨hc hseed, Set.mem_iUnion.mpr ⟨k-1, Set.mem_iUnion.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨⟨x, hnom, hprev, hfirst⟩, hpot'⟩⟩⟩⟩
  have hU (i : ι) : MeasurableSet (U i) :=
    (Finset.Ico seed large).measurableSet_biUnion fun v _ ↦ e.symm.measurable ((hP i v).prod (hT i))
  change (∫⁻ z, ((anchorArmLoss center step seed large (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ z, ((candidates.filter fun i ↦ z ∈ U i).card : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with z hc
      exact Nat.cast_le.mpr (Finset.card_le_card (hsub z hc))
    _ = ∑ i ∈ candidates, μ (U i) := lintegral_finite_indicator_card μ candidates U hU
    _ ≤ ∑ i ∈ candidates, ∑ v ∈ Finset.Ico seed large, μ (pre i v) :=
      Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _
    _ = _ := by simp only [hPre, Finset.mul_sum, μ]

/-- Expected seed-anchor count under the actual law. The lifetime
factor multiplies the sum of physical seed probabilities. -/
theorem finiteExposureLaw_potentialSeedAnchors_mean {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tiles : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hs : 0 ≤ D.time) (center : Vertex) (step seed : ℕ) :
    let μ := finiteExposureLaw sites exterior tiles q hq c hcap
    let raw := entranceSampleTest (sites := sites) D exterior
    (∫⁻ z, ((potentialSeedAnchors center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (Real.exp (-D.time)) * ∑ i : ι, μ {z |
        ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧
          ¬ blankReturn (fill sites exterior z.1) x seed} := by
  classical
  let Ω := ExposureOutcome ι sites
  let F := (sites → Pairing) × (ι → Option Vertex)
  let e : (F × (ι ⊕ ι → ℝ)) ≃ᵐ Ω := MeasurableEquiv.prodAssoc
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let ν := fieldNominationLaw sites exterior tiles q hq c hcap
  let raw := entranceSampleTest (sites := sites) D exterior
  let P (i : ι) : Set F :=
    {z | ∃ x ∈ entranceAnchorCore center step, z.2 i = some x ∧ ¬ blankReturn (fill sites exterior z.1) x seed}
  let T (i : ι) : Set (ι ⊕ ι → ℝ) := {v | Potential (fun j ↦ v (.inl j)) D.time i}
  let event (i : ι) := e.symm ⁻¹' (P i ×ˢ T i)
  have hP (i : ι) : MeasurableSet (P i) := (P i).to_countable.measurableSet
  have hT (i : ι) : MeasurableSet (T i) :=
    measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl i : ι ⊕ ι))
  have hμ (i : ι) (U : Set (ι ⊕ ι → ℝ)) (hU : MeasurableSet U) :
      μ (e.symm ⁻¹' (P i ×ˢ U)) = ν (P i) * clockLaw ι U := by
    rw [← Measure.map_apply e.symm.measurable ((hP i).prod hU)]
    change (μ.map MeasurableEquiv.prodAssoc.symm) (P i ×ˢ U) = _
    rw [finiteExposureLaw_clock_first, Measure.prod_prod]
  have he (z : Ω) : potentialSeedAnchors center step seed (raw z) z.2.2 =
      Finset.univ.filter fun i ↦ z ∈ event i := by
    ext i
    simp only [potentialSeedAnchors, Finset.mem_filter, Finset.mem_univ, true_and, raw, entranceSampleTest,
      potentialAnchorMask, decide_eq_true_eq, event, Set.mem_preimage, Set.mem_prod, e, P, T, Set.mem_ofPred_eq]
    exact and_comm
  change (∫⁻ z, ((potentialSeedAnchors center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) = _
  simp_rw [he]
  rw [lintegral_finite_indicator_card μ _ event (fun i ↦ e.symm.measurable ((hP i).prod (hT i))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hraw : μ {z | ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧
      ¬ blankReturn (fill sites exterior z.1) x seed} = ν (P i) := by
    rw [show {z : Ω | ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧
      ¬ blankReturn (fill sites exterior z.1) x seed} = e.symm ⁻¹' (P i ×ˢ Set.univ) by
        ext z
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
        rfl, hμ i _ MeasurableSet.univ, measure_univ, mul_one]
  change μ (event i) = _
  rw [show event i = _ from rfl, hμ i _ (hT i), hraw]
  exact (congrArg (ν (P i) * ·) (clockLaw_lifetime_tail i hs)).trans (mul_comm _ _)

/-- Seed anchors are supported on the actual finite set of tiles with
centers within one tile radius of the cell core. -/
theorem finiteExposureLaw_ae_seedAnchors_near {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (center : Vertex) (step seed : ℕ) {d : ℝ}
    (hd : ∀ i, (Q i).size / 2 ≤ d) :
    ∀ᵐ z ∂finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (capNom i)) q hq c hcap,
      potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 ⊆
        Finset.univ.filter (fun i ↦ dist center.toPoint (Q i).center ≤ ((step / 2 : ℕ) : ℝ) + d) := by
  classical
  filter_upwards [finiteExposureLaw_ae_nomination_in_tile sites exterior Q capNom q hq c hcap] with z hz i hi
  obtain ⟨_, x, hx, hn, _⟩ := (Finset.mem_filter.mp hi).2
  have hx' := dist_toPoint_le_of_mem_square hx
  have hn' := ((Q i).dist_center_to_nominationTile_site (capNom i) (hz i x hn)).trans (hd i)
  rw [dist_comm] at hn'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (dist_triangle center.toPoint x.toPoint (Q i).center).trans (add_le_add hx' hn')⟩

end Lorentz.Exposure
