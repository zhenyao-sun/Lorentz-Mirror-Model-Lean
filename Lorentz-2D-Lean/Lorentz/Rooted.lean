module

public import Lorentz.LongCountCover
public import Lorentz.ForwardPacking
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.PSeries
public import Mathlib.Basic.Denumerable
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Rooted exits and the packing alternative

The probabilistic input is the measured loss across a single annulus.
The argument below separates this input from the summation over annuli.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Lorentz

/-- The deficit between consecutive terms of a nonnegative antitone sequence is summable. -/
theorem summable_adjacentLoss {P : ℕ → ℝ} (hP : Antitone P) (hnonneg : ∀ n, 0 ≤ P n) :
    Summable (fun n ↦ P n - P (n + 1)) := by
  apply summable_of_sum_range_le (c := P 0)
  · exact fun n ↦ sub_nonneg.mpr (hP (Nat.le_succ n))
  · intro n
    have ht : ∑ i ∈ Finset.range n, (P i - P (i + 1)) = P 0 - P n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [ht]
    linarith [hnonneg n]

/-- Positive limiting exit and a reciprocal-scale loss imply bounded packing.
The adjacent growth bound is used only at transitions from below to above
the loss threshold. All three scale estimates may start at a fixed index. -/
theorem boundedPacking_of_eventual_exitLoss {P k : ℕ → ℝ} {θ A c K : ℝ}
    (hP : Antitone P) (hθ : 0 < θ) (hθP : ∀ n, θ ≤ P n)
    (hk : ∀ n, 0 < k n) (hA : 0 < A) (hc : 0 < c) (hK : 0 < K)
    (hgrowth : ∀ᶠ n in atTop, k (n + 1) ≤ A * k n)
    (hreciprocal : ¬ Summable fun n ↦ (k n)⁻¹)
    (hloss : ∀ᶠ n in atTop, K ≤ k (n + 1) → c / k (n + 1) ≤ P n - P (n + 1)) :
    ∃ B : ℝ, ∀ n, k n ≤ B := by
  have hnonneg : ∀ n, 0 ≤ P n := fun n ↦ hθ.le.trans (hθP n)
  have hsum := summable_adjacentLoss hP hnonneg
  have htiny : ∀ᶠ n in atTop, P n - P (n + 1) < c / (A * K) := by
    have hpos : 0 < c / (A * K) := div_pos hc (mul_pos hA hK)
    exact hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hgrowth.and (hloss.and htiny))
  have hnoUpcross (n : ℕ) (hn : N ≤ n) (hsmall : k n < K) : k (n + 1) < K := by
    by_contra! hlarge
    obtain ⟨hg, hl, ht⟩ := hN n hn
    have hk' : k (n + 1) ≤ A * K := hg.trans (mul_le_mul_of_nonneg_left hsmall.le hA.le)
    have hdiv : c / (A * K) ≤ c / k (n + 1) :=
      div_le_div_of_nonneg_left hc.le (hk (n + 1)) hk'
    exact (not_lt_of_ge (hdiv.trans (hl hlarge))) ht
  have hsmall : ∃ n, N ≤ n ∧ k n < K := by
    by_contra! hall
    have hdom : ∀ j : ℕ, (k (j + (N + 1)))⁻¹ ≤
        c⁻¹ * (P (j + N) - P (j + N + 1)) := by
      intro j
      have hj : N ≤ j + N := by omega
      have hbound := (hN (j + N) hj).2.1 (hall (j + N + 1) (by omega))
      rw [div_eq_mul_inv] at hbound
      rw [show j + (N + 1) = j + N + 1 by omega]
      apply (le_inv_mul_iff₀ hc).2
      exact hbound
    have hshift : Summable (fun j : ℕ ↦ P (j + N) - P (j + N + 1)) :=
      (summable_nat_add_iff N).2 hsum
    exact hreciprocal ((summable_nat_add_iff (N + 1)).1
      (Summable.of_nonneg_of_le (fun j ↦ inv_nonneg.mpr (hk _).le) hdom
        (hshift.mul_left c⁻¹)))
  obtain ⟨n, hn, hsmall⟩ := hsmall
  have htail (m : ℕ) (hm : n ≤ m) : k m < K := by
    induction m, hm using Nat.le_induction with
    | base => exact hsmall
    | succ m hm ih => exact hnoUpcross m (hn.trans hm) ih
  refine ⟨K + ∑ i ∈ Finset.range n, k i, fun m ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, k i :=
    Finset.sum_nonneg fun i _ ↦ (hk i).le
  by_cases hm : n ≤ m
  · linarith [htail m hm]
  · have hmem : m ∈ Finset.range n := Finset.mem_range.mpr (lt_of_not_ge hm)
    have hterm := Finset.single_le_sum (f := k)
      (fun i _ ↦ (hk i).le) hmem
    linarith

/-- The origin bond leaves the cut square in at least one of its two directions. -/
def rootedExitEvent (i : ℕ) : Set Config :=
  let e : Dart := ⟨0, .east⟩
  exitEvent e 0 (2^i - 1) ∪ exitEvent e.reverse 0 (2^i - 1)

theorem measurableSet_rootedExitEvent (i : ℕ) : MeasurableSet (rootedExitEvent i) :=
  (measurableSet_exitEvent _ _ _).union (measurableSet_exitEvent _ _ _)

theorem rootedExitEvent_antitone : Antitone rootedExitEvent := by
  intro i j hij
  apply Set.union_subset_union
  all_goals
    apply exitEvent_antitone
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hij) 1

/-- Real probability of the two-sided exit at the dyadic cut. -/
noncomputable def rootedExitProb (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) : ℝ :=
  (iidLaw q hq).real (rootedExitEvent i)

theorem rootedExitProb_le_one (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) :
    rootedExitProb q hq i ≤ 1 := measureReal_le_one

/-- The event of a nonperiodic origin bond is the intersection of its dyadic exits. -/
theorem iInter_rootedExitEvent :
    (⋂ i : ℕ, rootedExitEvent i) = {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)} := by
  let e : Dart := ⟨0, .east⟩
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hall hp
    obtain ⟨r, hr⟩ := (periodic_iff_confined ω e 0).1 hp
    obtain ⟨s, hs⟩ := (periodic_iff_confined ω e.reverse 0).1
      ((periodic_reverse ω e).2 hp)
    let i := max r s + 1
    have hpow : i < 2^i := i.lt_two_pow_self
    have hrmax : r ≤ i := (le_max_left r s).trans (Nat.le_succ _)
    have hsmax : s ≤ i := (le_max_right r s).trans (Nat.le_succ _)
    have hri : r ≤ 2^i - 1 := by omega
    have hsi : s ≤ 2^i - 1 := by omega
    have hi := hall i
    change ω ∈ exitEvent e 0 _ ∪ exitEvent e.reverse 0 _ at hi
    rcases hi with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact hn (square_mono 0 hri (hr n))
    · exact hn (square_mono 0 hsi (hs n))
  · intro h i
    apply Or.inl
    by_contra! hc
    exact h ((periodic_iff_confined ω e 0).2 ⟨2^i - 1, fun n ↦
      not_not.mp (fun hn ↦ hc ⟨n, hn⟩)⟩)

/-- Probability that the origin bond lies on an infinite trajectory. -/
noncomputable def rootedInfiniteProb (q : ℝ) (hq : 0 < q ∧ q < 1) : ℝ :=
  (iidLaw q hq).real {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)}

theorem rootedInfiniteProb_le_exitProb (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) :
    rootedInfiniteProb q hq ≤ rootedExitProb q hq i := by
  unfold rootedInfiniteProb rootedExitProb
  rw [← iInter_rootedExitEvent]
  exact measureReal_mono (Set.iInter_subset _ i)

theorem tendsto_rootedExitProb (q : ℝ) (hq : 0 < q ∧ q < 1) :
    Tendsto (rootedExitProb q hq) atTop (𝓝 (rootedInfiniteProb q hq)) := by
  have hl := tendsto_measure_iInter_atTop (μ := iidLaw q hq)
    (fun i ↦ (measurableSet_rootedExitEvent i).nullMeasurableSet)
    rootedExitEvent_antitone ⟨0, measure_ne_top _ _⟩
  rw [iInter_rootedExitEvent] at hl
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl

theorem localization_of_rootedInfiniteProb_zero (q : ℝ) (hq : 0 < q ∧ q < 1)
    (h : rootedInfiniteProb q hq = 0) : Localization q hq := by
  apply localization_of_ae_originEast
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)

/-- Convert the exponential exceptional term in the rooted loss estimate
into a fixed positive fraction of the limiting exit probability. -/
theorem boundedPacking_of_rootedLoss (q : ℝ) (hq : 0 < q ∧ q < 1)
    {A c C a : ℝ} (hA : 0 < A) (hc : 0 < c) (ha : 0 < a)
    (hθ : 0 < rootedInfiniteProb q hq)
    (hgrowth : ∀ᶠ n in atTop, κ q hq (n + 1) ≤ A * κ q hq n)
    (hreciprocal : ¬ Summable fun n ↦ (κ q hq n)⁻¹)
    (hloss : ∀ᶠ n in atTop,
      c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) ≤
        rootedExitProb q hq n - rootedExitProb q hq (n + 1)) :
    ∃ B : ℝ, ∀ n, κ q hq n ≤ B := by
  let θ := rootedInfiniteProb q hq
  have ht : Tendsto (fun x : ℝ ↦ C * Real.exp (-a * x)) atTop (𝓝 0) := by
    have hn : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).2 tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hn).const_mul C
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hθ)))
  have hk (n : ℕ) : 0 < κ q hq n := zero_lt_one.trans_le (one_le_κ q hq n)
  apply boundedPacking_of_eventual_exitLoss
    (P := rootedExitProb q hq) (θ := θ) (c := c * (θ / 2)) (K := max 1 K)
    (fun i j hij ↦ measureReal_mono (rootedExitEvent_antitone hij))
    hθ (rootedInfiniteProb_le_exitProb q hq) hk hA (mul_pos hc (half_pos hθ))
    (zero_lt_one.trans_le (le_max_left _ _)) hgrowth hreciprocal
  filter_upwards [hloss] with n hn hlarge
  have hex := hK _ ((le_max_right _ _).trans hlarge)
  calc
    _ = c / κ q hq (n + 1) * (θ / 2) := by ring
    _ ≤ c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hc.le (hk _).le)
      linarith [rootedInfiniteProb_le_exitProb q hq (n + 1)]
    _ ≤ _ := hn

/-- Cauchy condensation gives the required divergence at the logarithmic
packing bound. The offset keeps every denominator positive. -/
theorem not_summable_inv_mul_log :
    ¬ Summable fun n : ℕ ↦ ((n + 2 : ℝ) * Real.log (n + 2))⁻¹ := by
  let f (n : ℕ) := ((n + 2 : ℝ) * Real.log (n + 2))⁻¹
  have hlog (n : ℕ) : 0 < Real.log (n + 2 : ℝ) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmono : Antitone f := by
    intro m n hmn
    have hmn' : (m : ℝ) + 2 ≤ n + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    apply inv_anti₀ (mul_pos (show 0 < (m + 2 : ℝ) by positivity) (hlog m))
    exact mul_le_mul hmn' (Real.log_le_log (by positivity) hmn') (hlog m).le (by positivity)
  intro hs
  have hc := (summable_condensed_iff_of_nonneg
    (fun n ↦ inv_nonneg.mpr (mul_nonneg (by positivity) (hlog n).le))
    (fun _ _ _ hmn ↦ hmono hmn)).2 hs
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdom (n : ℕ) :
      1 / (n + 2 : ℝ) ≤ (4 * Real.log 2) * ((2 : ℝ)^n * f (2^n)) := by
    have hp : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    have hpow : (2 : ℝ)^n + 2 ≤ (2 : ℝ)^(n + 2) := by
      rw [pow_add]
      norm_num
      linarith
    have hlogb := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlogb
    have hprod : ((2 : ℝ)^n + 2) * Real.log ((2 : ℝ)^n + 2) ≤
        (4 * (2 : ℝ)^n) * ((n + 2 : ℝ) * Real.log 2) := by
      refine mul_le_mul ?_ hlogb (Real.log_nonneg (by linarith)) (by positivity)
      linarith
    dsimp [f]
    push_cast
    have hd : 0 < ((2 : ℝ)^n + 2) * Real.log ((2 : ℝ)^n + 2) := by
      exact mul_pos (by positivity) (Real.log_pos (by linarith))
    rw [inv_eq_one_div, ← mul_assoc, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) hd).2
    convert hprod using 1 <;> ring
  have hharm := Summable.of_nonneg_of_le (fun n ↦ by positivity) hdom
    (hc.mul_left (4 * Real.log 2))
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 2).1 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hharm)

/-- The transport growth bound suffices for divergence of reciprocal packing. -/
theorem not_summable_inv_κ_of_transport (q : ℝ) (hq : 0 < q ∧ q < 1)
    {C : ℝ} (hC : 0 < C)
    (htransport : ∀ n : ℕ, κ q hq n ≤ C * (1 + n * Real.log (2 + n))) :
    ¬ Summable fun n ↦ (κ q hq n)⁻¹ := by
  let B := C * (1 + (Real.log 2)⁻¹)
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  intro hs
  apply not_summable_inv_mul_log
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hs.mul_left B)
  · exact inv_nonneg.mpr (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog : Real.log 2 ≤ Real.log (n + 2 : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    have hlogn : 0 < Real.log (n + 2 : ℝ) := hl.trans_le hlog
    have hterm : 1 ≤ (Real.log 2)⁻¹ * Real.log (n + 2 : ℝ) :=
      (le_inv_mul_iff₀ hl).2 (by simpa using hlog)
    have hbound : κ q hq n ≤ B * ((n + 2 : ℝ) * Real.log (n + 2)) := by
      calc
        κ q hq n ≤ C * (1 + n * Real.log (2 + n)) := htransport n
        _ ≤ B * ((n + 2 : ℝ) * Real.log (n + 2)) := by
          unfold B
          rw [add_comm (2 : ℝ) n, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC.le
          have hbig : 1 ≤ (Real.log 2)⁻¹ * ((n + 2 : ℝ) * Real.log (n + 2)) := by
            calc
              1 ≤ (Real.log 2)⁻¹ * Real.log (n + 2 : ℝ) := hterm
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hl.le)
                exact le_mul_of_one_le_left hlogn.le (by linarith)
          have hsmall : (n : ℝ) * Real.log (n + 2) ≤ (n + 2 : ℝ) * Real.log (n + 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hlogn.le
          rw [add_mul, one_mul]
          simpa only [add_comm] using add_le_add hsmall hbig
    have hd : 0 < (n + 2 : ℝ) * Real.log (n + 2) := mul_pos (by positivity) hlogn
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div]
    apply (div_le_div_iff₀ hd (zero_lt_one.trans_le (one_le_κ q hq n))).2
    simpa using hbound

/-- Changing finitely many pairings preserves the event that all trajectories
are finite. The old finite trajectories rooted at affected outgoing darts,
together with the trajectory of the test dart, contain its entire new orbit. -/
theorem allCircuits_iff_of_agree_off (changes : Finset Vertex) {ω ω' : Config}
    (hagree : ∀ x ∉ changes, ω x = ω' x) : AllCircuits ω ↔ AllCircuits ω' := by
  have forward (a b : Config) (hab : ∀ x ∉ changes, a x = b x)
      (ha : AllCircuits a) (e : Dart) : Periodic b e := by
    let J := insert e {d : Dart | d.tail ∈ changes}
    let O (d : Dart) := Set.range fun n : ℕ ↦ (successor a)^[n] d
    let S := ⋃ d ∈ J, O d
    have hJ : J.Finite := (finite_darts_of_tails changes).insert e
    have hS : S.Finite := hJ.biUnion (fun d _ ↦ (periodic_iff_finite_forwardOrbit a d).1 (ha d))
    have hbase (d : Dart) (hd : d ∈ J) : d ∈ S :=
      Set.mem_iUnion₂.mpr ⟨d, hd, 0, rfl⟩
    have hstep {d : Dart} (hd : d ∈ S) : successor b d ∈ S := by
      by_cases h : d.head ∈ changes
      · apply hbase
        apply Set.mem_insert_of_mem
        change (successor b d).tail ∈ changes
        rwa [successor_tail]
      · obtain ⟨z, hz, n, hn⟩ := Set.mem_iUnion₂.mp hd
        have hsame : successor b d = successor a d := by
          change pairAtTail b d.reverse = pairAtTail a d.reverse
          unfold pairAtTail
          change Dart.mk d.reverse.tail ((b d.head).mate d.reverse.direction) =
            Dart.mk d.reverse.tail ((a d.head).mate d.reverse.direction)
          rw [hab d.head h]
        refine Set.mem_iUnion₂.mpr ⟨z, hz, n + 1, ?_⟩
        change (successor a)^[n + 1] z = successor b d
        change (successor a)^[n] z = d at hn
        rw [Function.iterate_succ_apply', hn, hsame]
    have hiter (n : ℕ) : (successor b)^[n] e ∈ S := by
      induction n with
      | zero => exact hbase e (Set.mem_insert _ _)
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hstep ih
    exact (periodic_iff_finite_forwardOrbit b e).2
      (hS.subset (by rintro _ ⟨n, rfl⟩; exact hiter n))
  exact ⟨forward ω ω' hagree, forward ω' ω (fun x hx ↦ (hagree x hx).symm)⟩

/-- Whether at least one double ray exists is a tail event of the iid
pairings, since deleting any finite initial block of sites preserves it. -/
theorem measure_allCircuits_zero_or_one (q : ℝ) (hq : 0 < q ∧ q < 1) :
    iidLaw q hq {ω | AllCircuits ω} = 0 ∨ iidLaw q hq {ω | AllCircuits ω} = 1 := by
  classical
  let e := Denumerable.eqv Vertex
  let m (n : ℕ) : MeasurableSpace Config :=
    .comap (fun ω ↦ ω (e.symm n)) inferInstance
  have hm (n : ℕ) : m n ≤ (inferInstance : MeasurableSpace Config) :=
    (measurable_pi_apply (e.symm n)).comap_le
  have hindep : ProbabilityTheory.iIndep m (iidLaw q hq) :=
    ((iidLaw_independent q hq).precomp e.symm.injective).iIndep
  apply ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop hm hindep
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  let changeSites := (Finset.range n).image e.symm
  let fill (ω : Config) (x : Vertex) : Pairing :=
    if n ≤ e x then ω x else .straight
  have hfill : @Measurable Config Config (⨆ i ≥ n, m i) inferInstance fill := by
    refine @Measurable.of_eval Config Vertex (fun _ ↦ Pairing) (⨆ i ≥ n, m i) _ fill ?_
    intro x
    by_cases hx : n ≤ e x
    · have hcomp : @Measurable Config Pairing (m (e x)) inferInstance (fun ω ↦ ω x) := by
        have hj : e.symm (e x) = x := e.symm_apply_apply x
        rw [measurable_iff_comap_le]
        dsimp [m]
        rw [hj]
      simpa only [fill, ite_eq_left hx] using hcomp.mono
        (le_iSup₂ (f := fun i (_ : i ≥ n) ↦ m i) (e x) hx) le_rfl
    · simp only [fill, ite_eq_right hx]
      exact measurable_const
  have hs : @MeasurableSet Config (⨆ i ≥ n, m i) (fill ⁻¹' {ω | AllCircuits ω}) :=
    hfill measurableSet_allCircuits
  convert hs using 1
  ext ω
  change AllCircuits ω ↔ AllCircuits (fill ω)
  apply allCircuits_iff_of_agree_off changeSites
  intro x hx
  have hn : n ≤ e x := by
    by_contra! hn
    exact hx (Finset.mem_image.mpr ⟨e x, Finset.mem_range.mpr hn, e.symm_apply_apply x⟩)
  simp [fill, hn]

/-- Positive probability at one root implies almost-sure existence of a
nonperiodic trajectory somewhere in the configuration. -/
theorem ae_exists_nonperiodic_of_rootedInfiniteProb_pos
    (q : ℝ) (hq : 0 < q ∧ q < 1) (hθ : 0 < rootedInfiniteProb q hq) :
    ∀ᵐ ω ∂iidLaw q hq, ∃ d : Dart, ¬Periodic ω d := by
  have hpos : iidLaw q hq {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)} ≠ 0 := by
    intro hz
    unfold rootedInfiniteProb at hθ
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hθ
    exact (lt_irrefl 0) hθ
  rcases measure_allCircuits_zero_or_one q hq with hz | hone
  · apply ae_iff.mpr
    simpa only [not_exists, not_not, AllCircuits] using hz
  · have hn : iidLaw q hq {ω | ¬ AllCircuits ω} = 0 := by
      rw [← Set.compl_ofPred, measure_compl measurableSet_allCircuits (measure_ne_top _ _),
        measure_univ, hone, tsub_self]
    have hsub : {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)} ⊆ {ω | ¬AllCircuits ω} :=
      fun _ hω hall ↦ hω (hall _)
    exact (hpos (measure_mono_null hsub hn)).elim

/-- A periodic dart whose forward orbit reaches outside the given square. -/
def largeCircuitEvent (e : Dart) (center : Vertex) (r : ℕ) : Set Config :=
  {ω | Periodic ω e} ∩ exitEvent e center r

theorem measurableSet_largeCircuitEvent (e : Dart) (center : Vertex) (r : ℕ) :
    MeasurableSet (largeCircuitEvent e center r) :=
  (measurableSet_periodic e).inter (measurableSet_exitEvent e center r)

theorem tendsto_measure_largeCircuitEvent (μ : Measure Config) [IsFiniteMeasure μ]
    (e : Dart) (center : Vertex) :
    Tendsto (fun r ↦ μ (largeCircuitEvent e center r)) atTop (𝓝 0) := by
  have ha : Antitone (largeCircuitEvent e center) := fun _ _ hij ↦
    Set.inter_subset_inter_right _ (exitEvent_antitone e center hij)
  have hi : (⋂ r, largeCircuitEvent e center r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hall := Set.mem_iInter.mp hω
    have hperiod : Periodic ω e := (hall 0).1
    have hexit : ω ∈ ⋂ r, exitEvent e center r := Set.mem_iInter.mpr fun r ↦ (hall r).2
    rw [iInter_exitEvent] at hexit
    exact hexit hperiod
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun r ↦ (measurableSet_largeCircuitEvent e center r).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rwa [hi, measure_empty] at hlim

theorem measure_largeCircuitEvent_translate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (e : Dart) (center v : Vertex) (r : ℕ) :
    iidLaw q hq (largeCircuitEvent (e.translate v) (center + v) r) =
      iidLaw q hq (largeCircuitEvent e center r) := by
  have hm : Measurable (translateConfig v) := .of_eval fun x ↦ measurable_pi_apply (x + v)
  have htrans : Function.Injective (Dart.translate v) := by
    intro d f h
    apply Dart.ext
    · exact add_right_cancel (congrArg Dart.tail h)
    · simpa only [Dart.translate] using congrArg Dart.direction h
  have heq : largeCircuitEvent (e.translate v) (center + v) r =
      translateConfig v ⁻¹' largeCircuitEvent e center r := by
    ext ω
    have hi (n : ℕ) := (translate_successor v ω).iterate_right n e
    have hperiod : Periodic ω (e.translate v) ↔ Periodic (translateConfig v ω) e := by
      constructor <;> rintro ⟨n, hn, hr⟩ <;> refine ⟨n, hn, ?_⟩
      · exact htrans ((hi n).trans hr)
      · exact (hi n).symm.trans (congrArg (Dart.translate v) hr)
    have hvertex (d : Dart) : (d.translate v).tail ∈ square (center + v) r ↔
        d.tail ∈ square center r := by
      rcases d with ⟨⟨x, y⟩, dir⟩
      rcases center with ⟨cx, cy⟩
      rcases v with ⟨vx, vy⟩
      simp only [Dart.translate, mem_square, Prod.fst_add, Prod.snd_add]
      omega
    have hexit : ω ∈ exitEvent (e.translate v) (center + v) r ↔
        translateConfig v ω ∈ exitEvent e center r := by
      constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
      · rw [← hi n] at hn
        exact fun h ↦ hn ((hvertex _).2 h)
      · rw [← hi n]
        exact fun h ↦ hn ((hvertex _).1 h)
    exact and_congr hperiod hexit
  rw [heq, ← Measure.map_apply hm (measurableSet_largeCircuitEvent _ _ _),
    iidLaw_translate q hq v]

/-- At most one physical nonperiodic trajectory, identifying the two
orientations and every shift of the time origin. -/
def AtMostOneDoubleRay (ω : Config) : Prop :=
  ∀ e f : Dart, ¬Periodic ω e → ¬Periodic ω f →
    ∃ n : ℤ, orbit ω e n = f ∨ orbit ω e n = f.reverse

def UniqueDoubleRay (ω : Config) : Prop :=
  ∃ e : Dart, ¬Periodic ω e ∧ (∀ f : Dart, ¬Periodic ω f →
    ∃ n : ℤ, orbit ω e n = f ∨ orbit ω e n = f.reverse)

/-- The last-ray step needs an almost-sure unique physical ray. The
zero-one argument supplies its existence from a positive rooted exit limit. -/
theorem ae_uniqueDoubleRay_of_rootedInfiniteProb_pos
    (q : ℝ) (hq : 0 < q ∧ q < 1) (hθ : 0 < rootedInfiniteProb q hq)
    (hatmost : ∀ᵐ ω ∂iidLaw q hq, AtMostOneDoubleRay ω) :
    ∀ᵐ ω ∂iidLaw q hq, UniqueDoubleRay ω := by
  filter_upwards [ae_exists_nonperiodic_of_rootedInfiniteProb_pos q hq hθ, hatmost]
    with ω hex hone
  obtain ⟨e, he⟩ := hex
  exact ⟨e, he, fun f hf ↦ hone e f he hf⟩

/-- A finite square exit reads only pairings in that square. The first
outside tail is already determined by the preceding dart. -/
theorem exitEvent_congr_of_agree_inside {ω ω' : Config} (e : Dart) (center : Vertex) (r : ℕ)
    (hagree : ∀ x ∈ square center r, ω x = ω' x) :
    ω ∈ exitEvent e center r ↔ ω' ∈ exitEvent e center r := by
  have confined (a b : Config) (hab : ∀ x ∈ square center r, a x = b x)
      (ha : a ∉ exitEvent e center r) : b ∉ exitEvent e center r := by
    have hin (n : ℕ) : ((successor a)^[n] e).tail ∈ square center r :=
      not_not.mp (fun hn ↦ ha ⟨n, hn⟩)
    have hiter (n : ℕ) : (successor b)^[n] e = (successor a)^[n] e := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        let d := (successor a)^[n] e
        have hd : d.head ∈ square center r := by
          simpa only [Function.iterate_succ_apply', successor_tail] using hin (n + 1)
        change Dart.mk d.head ((b d.head).mate d.direction.opposite) =
          Dart.mk d.head ((a d.head).mate d.direction.opposite)
        rw [hab d.head hd]
    rintro ⟨n, hn⟩
    exact hn (hiter n ▸ hin n)
  exact not_iff_not.mp ⟨confined ω ω' hagree, confined ω' ω (fun x hx ↦ (hagree x hx).symm)⟩

private theorem follows_getElem_eq_iterate {ω : Config} (e : Dart) (l : List Dart)
    (h : TraceSegment.follows ω (e :: l)) (n : ℕ) (hn : n < (e :: l).length) :
    (e :: l)[n] = (successor ω)^[n] e := by
  unfold TraceSegment.follows at h
  rw [List.isChain_iff_getElem] at h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega)]
    exact (h n hn).symm

private theorem not_exit_of_closed_trace {ω : Config} (e : Dart) (l : List Dart)
    (center : Vertex) (r : ℕ) (hfollow : TraceSegment.follows ω (e :: (l ++ [e])))
    (hinside : ∀ d ∈ e :: (l ++ [e]), d.tail ∈ square center r) :
    ω ∉ exitEvent e center r := by
  have hret : (successor ω)^[l.length + 1] e = e := by
    rw [← follows_getElem_eq_iterate e (l ++ [e]) hfollow _ (by simp)]
    simp
  have hperiod : Function.IsPeriodicPt (successor ω) (l.length + 1) e := hret
  rintro ⟨n, hn⟩
  have hm : n % (l.length + 1) < (e :: (l ++ [e])).length := by
    exact (Nat.mod_lt n (Nat.succ_pos l.length)).trans_le (by simp)
  apply hn
  rw [← hperiod.iterate_mod_apply n, ← follows_getElem_eq_iterate e (l ++ [e]) hfollow _ hm]
  exact hinside _ (List.getElem_mem hm)

/-- Close an annular trajectory by joining two rooted pieces with one
intervening route. The input lists carry the oriented visits and the
avoidance hypotheses apply only to transition sources. -/
theorem rootedExit_sdiff_after_twoSwitches
    (ω : Config) (i : ℕ) (a b c d : Dart) (P Q R : List Dart) (p q : Pairing)
    (hsite : a.head ≠ c.head)
    (ha : b.tail = a.head) (hc : d.tail = c.head)
    (hma : p.mate a.direction.opposite = b.direction)
    (hmc : q.mate c.direction.opposite = d.direction)
    (hP : TraceSegment.follows ω (⟨0, .east⟩ :: (P ++ [a])))
    (hQ : TraceSegment.follows ω (b :: (Q ++ [c])))
    (hR : TraceSegment.follows ω (d :: (R ++ [⟨0, .east⟩])))
    (havoid : ∀ l ∈ [⟨0, .east⟩ :: (P ++ [a]), b :: (Q ++ [c]), d :: (R ++ [⟨0, .east⟩])],
      ∀ z ∈ l.dropLast, z.head ≠ a.head ∧ z.head ≠ c.head)
    (hout : ∀ z ∈ (⟨0, .east⟩ :: (P ++ a :: b :: (Q ++ c :: d :: (R ++ [⟨0, .east⟩])))),
      z.tail ∈ square 0 (2^(i + 1) - 1))
    (hex : ω ∈ rootedExitEvent i)
    (houterA : a.head ∉ square 0 (2^i - 1))
    (houterC : c.head ∉ square 0 (2^i - 1)) :
    Surgery.switch (Surgery.switch ω a.head p) c.head q ∈
      rootedExitEvent i \ rootedExitEvent (i + 1) := by
  let ω' := Surgery.switch (Surgery.switch ω a.head p) c.head q
  let e : Dart := ⟨0, .east⟩
  have hfollow (l : List Dart)
      (hl : l ∈ [e :: (P ++ [a]), b :: (Q ++ [c]), d :: (R ++ [e])])
      (hf : TraceSegment.follows ω l) : TraceSegment.follows ω' l := by
    apply Surgery.follows_switch_of_avoids _ _ _ _
      (Surgery.follows_switch_of_avoids _ _ _ _ hf fun z hz ↦ (havoid l hl z hz).1)
    exact fun z hz ↦ (havoid l hl z hz).2
  have hsA : successor ω' a = b := by
    rw [Surgery.successor_switch_eq_of_ne _ _ _ _ hsite]
    exact Surgery.successor_switch_at _ _ _ _ _ rfl ha hma
  have hsC : successor ω' c = d :=
    Surgery.successor_switch_at _ _ _ _ _ rfl hc hmc
  have hchain : TraceSegment.follows ω'
      (e :: (P ++ a :: b :: (Q ++ c :: d :: (R ++ [e])))) := by
    apply List.isChain_cons_append_cons_cons.mpr
    refine ⟨hfollow _ (by simp) hP, hsA, List.isChain_cons_append_cons_cons.mpr ?_⟩
    exact ⟨hfollow _ (by simp) hQ, hsC, hfollow _ (by simp) hR⟩
  have hagree : ∀ x ∈ square 0 (2^i - 1), ω x = ω' x := by
    intro x hx
    have hxa : x ≠ a.head := fun h ↦ houterA (h ▸ hx)
    have hxc : x ≠ c.head := fun h ↦ houterC (h ▸ hx)
    dsimp [ω']
    rw [Surgery.switch_eq_of_ne _ _ _ _ hxc, Surgery.switch_eq_of_ne _ _ _ _ hxa]
  have hforward : ω' ∉ exitEvent e 0 (2^(i + 1) - 1) := by
    apply not_exit_of_closed_trace e (P ++ a :: b :: (Q ++ c :: d :: R))
    · simpa only [List.append_assoc, List.cons_append] using hchain
    · simpa only [List.append_assoc, List.cons_append] using hout
  have hp : Periodic ω' e := (periodic_iff_confined _ _ 0).2
    ⟨2^(i + 1) - 1, fun n ↦ not_not.mp (fun h ↦ hforward ⟨n, h⟩)⟩
  have hreverse : ω' ∉ exitEvent e.reverse 0 (2^(i + 1) - 1) := by
    -- A periodic orbit consists of the same directed cycle in reverse.
    intro ⟨n, hn⟩
    obtain ⟨k, hk, hperiod⟩ := (periodic_reverse ω' e).2 hp
    have hback (m : ℕ) :
        ((successor ω')^[m] e.reverse).reverse = ((successor ω').symm)^[m] e := by
      induction m with
      | zero => exact Dart.reverse_reverse e
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          reverse_successor, ih]
    have horbit : ∀ m, (((successor ω')^[m] e.reverse).reverse).head ∈
        square 0 (2^(i + 1) - 1) := by
      intro m
      obtain ⟨j, hj⟩ : ∃ j : ℕ, ((successor ω')^[m] e.reverse).reverse =
          (successor ω')^[j] e := by
        let t := m % k
        have ht : t < k := Nat.mod_lt _ hk
        have hpk : Function.IsPeriodicPt (successor ω') k e.reverse := hperiod
        have hre : (((successor ω').symm)^[k] e) = e := by rw [← hback, hperiod, Dart.reverse_reverse]
        refine ⟨k - t, ?_⟩
        rw [← hpk.iterate_mod_apply m, hback]
        apply (successor ω').injective.iterate t
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le ht.le]
        have hret' : (successor ω')^[k] e = e := by
          have hri : Function.RightInverse (((successor ω').symm)^[k]) ((successor ω')^[k]) :=
            (successor ω').right_inv.iterate k
          simpa only [hre] using hri e
        rw [hret']
        exact (successor ω').right_inv.iterate t e
      rw [hj]
      change (successor ω' ((successor ω')^[j] e)).tail ∈ _
      rw [← Function.iterate_succ_apply' (f := successor ω')]
      exact not_not.mp (fun h ↦ hforward ⟨j + 1, h⟩)
    exact hn (by simpa only [Dart.head_reverse] using horbit n)
  refine ⟨?_, fun h ↦ h.elim hforward hreverse⟩
  exact hex.elim
    (fun h ↦ Or.inl ((exitEvent_congr_of_agree_inside _ _ _ hagree).1 h))
    (fun h ↦ Or.inr ((exitEvent_congr_of_agree_inside _ _ _ hagree).1 h))

/-- Agreement on the outer square fixes the output annulus event. -/
theorem rootedExitEvent_congr_of_agree_inside {ω ω' : Config} (i : ℕ)
    (hagree : ∀ x ∈ square 0 (2^i - 1), ω x = ω' x) :
    ω ∈ rootedExitEvent i ↔ ω' ∈ rootedExitEvent i :=
  or_congr (exitEvent_congr_of_agree_inside _ _ _ hagree)
    (exitEvent_congr_of_agree_inside _ _ _ hagree)

/-- A finite-energy comparison for the annular loss. Each good filling
has at least `choices` records. Distinct output cells are disjoint, and
every output is in the annular difference. The geometry supplies the
good set and the two multiplicities, which remain explicit inputs. -/
theorem measure_rootedLoss_ge_of_counted_twoSwitches
    {A B R : Type*} [DecidableEq A] [DecidableEq B]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) (sites : Finset Vertex)
    (good : Set Config) (ins : Finset A) (outs : Finset B) (records : Finset R)
    (src : R → A) (out : R → B) (old : A → Config) (new : B → Config)
    (changed : R → Finset Vertex) (choices cap : ℕ)
    (hcover : good ⊆ ⋃ a ∈ ins, patternCylinder sites (old a))
    (hs : ∀ r ∈ records, src r ∈ ins) (ho : ∀ r ∈ records, out r ∈ outs)
    (hchanges : ∀ r ∈ records, changed r ⊆ sites ∧ (changed r).card ≤ 2 ∧
      ∀ x ∉ changed r, old (src r) x = new (out r) x)
    (hchoices : ∀ a ∈ ins, choices ≤ (records.filter fun r ↦ src r = a).card)
    (hfiber : ∀ b ∈ outs, (records.filter fun r ↦ out r = b).card ≤ cap)
    (hdisjoint : Set.PairwiseDisjoint (↑outs) fun b ↦ patternCylinder sites (new b))
    (hloss : ∀ b ∈ outs,
      patternCylinder sites (new b) ⊆ rootedExitEvent i \ rootedExitEvent (i + 1)) :
    (choices : ℝ≥0∞) * iidLaw q hq good ≤
      (cap : ℝ≥0∞) * finiteEnergy q ^ 2 *
        iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i + 1)) := by
  let wOld a := iidLaw q hq (patternCylinder sites (old a))
  let wNew b := iidLaw q hq (patternCylinder sites (new b))
  have hin : iidLaw q hq good ≤ ∑ a ∈ ins, wOld a :=
    (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
  have hlow : (choices : ℝ≥0∞) * (∑ a ∈ ins, wOld a) ≤ ∑ r ∈ records, wOld (src r) := by
    rw [← Finset.sum_fiberwise_of_maps_to hs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    calc
      _ ≤ ((records.filter fun r ↦ src r = a).card : ℝ≥0∞) * wOld a :=
        mul_le_mul' (Nat.cast_le.mpr (hchoices a ha)) le_rfl
      _ = ∑ r ∈ records with src r = a, wOld (src r) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro r hr
        rw [(Finset.mem_filter.mp hr).2]
  have hup := Surgery.sum_patternCylinder_le_of_bounded_preimages q hq sites changed
    records outs out (old ∘ src) new 2 cap ho (fun r hr ↦ (hchanges r hr).1)
    (fun r hr ↦ (hchanges r hr).2.1) (fun r hr ↦ (hchanges r hr).2.2) hfiber
  have hout : (∑ b ∈ outs, wNew b) ≤
      iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i + 1)) := by
    have hμ : iidLaw q hq (⋃ b ∈ outs, patternCylinder sites (new b)) =
        ∑ b ∈ outs, wNew b :=
      measure_biUnion_finset hdisjoint (fun b _ ↦ measurableSet_patternCylinder sites (new b))
    rw [← hμ]
    exact measure_mono (Set.iUnion₂_subset hloss)
  exact (mul_le_mul' le_rfl hin).trans (hlow.trans (hup.trans (mul_le_mul' le_rfl hout)))

/-- Replacing the specified sites by a fixed pattern costs the
finite-energy factor even for an event depending on the whole field. -/
theorem measure_preimage_fill_le_finiteEnergy
    (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) (pattern : Config)
    (E : Set Config) (hE : MeasurableSet E) :
    iidLaw q hq ((fun ω : Config ↦ fun x ↦ if x ∈ sites then pattern x else ω x) ⁻¹' E) ≤
      finiteEnergy q ^ sites.card * iidLaw q hq E := by
  classical
  let S : Set Vertex := sites
  let reconstruct (u : ↥(Sᶜ) → Pairing) (x : Vertex) :=
    if hx : x ∈ S then pattern x else u ⟨x, hx⟩
  let check := reconstruct ⁻¹' E
  let inside : Set (S → Pairing) := {S.domRestrict pattern}
  let C := patternCylinder sites pattern
  let A := (fun ω : Config ↦ fun x ↦ if x ∈ sites then pattern x else ω x) ⁻¹' E
  have hm : Measurable reconstruct := .of_eval fun x ↦ by
    by_cases hx : x ∈ S
    · simp [reconstruct, hx]
    · simpa [reconstruct, hx] using
        (measurable_pi_apply (⟨x, hx⟩ : ↥(Sᶜ)) :
          Measurable fun f : ↥(Sᶜ) → Pairing ↦ f ⟨x, hx⟩)
  have hC : S.domRestrict ⁻¹' inside = C := by
    ext ω
    change S.domRestrict ω = S.domRestrict pattern ↔ ω ∈ patternCylinder sites pattern
    rw [funext_iff]
    exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x x.property⟩
  have hA : (Sᶜ : Set Vertex).domRestrict ⁻¹' check = A := by
    ext ω
    change reconstruct ((Sᶜ : Set Vertex).domRestrict ω) ∈ E ↔ (fun x ↦ if x ∈ sites then pattern x else ω x) ∈ E
    have hre : reconstruct ((Sᶜ : Set Vertex).domRestrict ω) =
        (fun x ↦ if x ∈ sites then pattern x else ω x) := by
      funext x
      by_cases hx : x ∈ sites <;> simp [S, reconstruct, hx, Set.domRestrict]
    rw [hre]
  have hμ := (iidLaw_indep_inside_outside q hq S).measure_inter_preimage_eq_mul
    inside check (measurableSet_singleton _) (hE.preimage hm)
  rw [hC, hA] at hμ
  have hsub : C ∩ A ⊆ E := by
    rintro ω ⟨hC, hA⟩
    have hr : (fun x ↦ if x ∈ sites then pattern x else ω x) = ω := by
      ext x
      by_cases hx : x ∈ sites
      · simpa only [ite_eq_left hx] using (hC x hx).symm
      · simp [hx]
    exact hr ▸ hA
  have hle : iidLaw q hq C * iidLaw q hq A ≤ iidLaw q hq E := hμ ▸ measure_mono hsub
  have hp : 1 ≤ finiteEnergy q ^ sites.card * iidLaw q hq C := by
    unfold C
    rw [iidLaw_patternCylinder, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.one_le_prod
    intro x _
    let p : ℝ≥0∞ := ENNReal.ofReal (min (1 - q) (q / 2))
    have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min (by linarith [hq.2]) (half_pos hq.1))).ne'
    have hpn : p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpp : p ≤ pairingWeight q (pattern x) := by
      cases pattern x
      · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      · exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc
      1 = p⁻¹ * p := (ENNReal.inv_mul_cancel hp0 hpn).symm
      _ ≤ _ := mul_le_mul' le_rfl hpp
  calc
    iidLaw q hq A ≤ (finiteEnergy q ^ sites.card * iidLaw q hq C) * iidLaw q hq A := by
      simpa only [one_mul] using mul_le_mul' hp (le_refl (iidLaw q hq A))
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hle

/-- The probability of producing an event by choosing arbitrary new values
at two prescribed sites is bounded by nine fixed-pattern comparisons. -/
theorem measure_exists_twoSwitches_le
    (q : ℝ) (hq : 0 < q ∧ q < 1) {x y : Vertex} (hxy : x ≠ y)
    (E : Set Config) (hE : MeasurableSet E) :
    iidLaw q hq {ω | ∃ p p' : Pairing, Surgery.switch (Surgery.switch ω x p) y p' ∈ E} ≤
      9 * finiteEnergy q ^ 2 * iidLaw q hq E := by
  classical
  let F (pp : Pairing × Pairing) (ω : Config) :=
    Surgery.switch (Surgery.switch ω x pp.1) y pp.2
  have heq : {ω | ∃ p p' : Pairing, Surgery.switch (Surgery.switch ω x p) y p' ∈ E} =
      ⋃ pp ∈ (Finset.univ : Finset (Pairing × Pairing)), F pp ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_const]
    exact ⟨fun ⟨p, p', h⟩ ↦ ⟨(p, p'), h⟩, fun ⟨⟨p, p'⟩, h⟩ ↦ ⟨p, p', h⟩⟩
  have hterm (pp : Pairing × Pairing) :
      iidLaw q hq (F pp ⁻¹' E) ≤ finiteEnergy q ^ 2 * iidLaw q hq E := by
    let sites : Finset Vertex := {x, y}
    let pattern : Config := fun z ↦ if z = y then pp.2 else pp.1
    have hc : sites.card = 2 := by simp [sites, hxy]
    have hs : F pp = fun (ω : Config) z ↦ if z ∈ sites then pattern z else ω z := by
      funext ω z
      by_cases hz : z = y
      · subst z
        simp [F, sites, pattern]
      · dsimp [F]
        rw [Surgery.switch_eq_of_ne _ _ _ _ hz]
        by_cases hz' : z = x
        · subst z
          simp [sites, pattern, hxy]
        · rw [Surgery.switch_eq_of_ne _ _ _ _ hz']
          simp [sites, hz, hz']
    rw [hs]
    simpa only [hc] using measure_preimage_fill_le_finiteEnergy q hq sites pattern E hE
  rw [heq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Pairing × Pairing)), finiteEnergy q ^ 2 * iidLaw q hq E :=
      Finset.sum_le_sum fun pp _ ↦ hterm pp
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hc : (Finset.univ : Finset (Pairing × Pairing)).card = 9 := by decide
      rw [hc]
      norm_num

/-- A large finite circuit through any of the four passages leaving a site. -/
def largeCircuitAt (x : Vertex) (r : ℕ) : Set Config :=
  ⋃ d : Direction, largeCircuitEvent ⟨x, d⟩ x r

theorem measurableSet_largeCircuitAt (x : Vertex) (r : ℕ) :
    MeasurableSet (largeCircuitAt x r) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_largeCircuitEvent _ _ _

/-- Sum the four directional large-circuit probabilities at the origin.
This bounds the event at every vertex with the same constant and decay. -/
noncomputable def largeCircuitBound (q : ℝ) (hq : 0 < q ∧ q < 1) (r : ℕ) : ℝ≥0∞ :=
  ∑ d : Direction, iidLaw q hq (largeCircuitEvent ⟨0, d⟩ 0 r)

theorem measure_largeCircuitAt_le_bound (q : ℝ) (hq : 0 < q ∧ q < 1) (x : Vertex) (r : ℕ) :
    iidLaw q hq (largeCircuitAt x r) ≤ largeCircuitBound q hq r := by
  rw [largeCircuitAt]
  have hle : iidLaw q hq (⋃ d : Direction, largeCircuitEvent ⟨x, d⟩ x r) ≤
      ∑ d : Direction, iidLaw q hq (largeCircuitEvent ⟨x, d⟩ x r) := by
    simpa using measure_biUnion_finset_le (μ := iidLaw q hq)
      (Finset.univ : Finset Direction) (fun d ↦ largeCircuitEvent ⟨x, d⟩ x r)
  refine hle.trans_eq ?_
  apply Finset.sum_congr rfl
  intro d _
  simpa [Dart.translate] using measure_largeCircuitEvent_translate q hq ⟨0, d⟩ 0 x r

theorem tendsto_largeCircuitBound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    Tendsto (largeCircuitBound q hq) atTop (𝓝 0) := by
  unfold largeCircuitBound
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset Direction)
      (fun d _ ↦ tendsto_measure_largeCircuitEvent (iidLaw q hq) ⟨0, d⟩ 0)

/-- The uniform probability upper bound for fixed distinct switch sites
used when summing over distant ordered contact pairs. -/
theorem measure_exists_twoSwitches_largeCircuitAt_le
    (q : ℝ) (hq : 0 < q ∧ q < 1) {x y : Vertex} (hxy : x ≠ y) (r : ℕ) :
    iidLaw q hq {ω | ∃ p p' : Pairing,
      Surgery.switch (Surgery.switch ω x p) y p' ∈ largeCircuitAt x r} ≤
      9 * finiteEnergy q ^ 2 * largeCircuitBound q hq r :=
  (measure_exists_twoSwitches_le q hq hxy _ (measurableSet_largeCircuitAt x r)).trans
    (mul_le_mul' le_rfl (measure_largeCircuitAt_le_bound q hq x r))

/-- Distant two-switch witnesses cannot have a uniformly positive average
probability across the candidate ordered pairs. The candidate sets can
grow with the scale. -/
theorem eventually_no_positive_density_twoSwitches
    (q : ℝ) (hq : 0 < q ∧ q < 1) (pairs : ℕ → Finset (Vertex × Vertex))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (witness : ℕ → (Vertex × Vertex) → Set Config) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hpair : ∀ n xy, xy ∈ pairs n → xy.1 ≠ xy.2)
    (hw : ∀ n xy, xy ∈ pairs n → witness n xy ⊆ {ω | ∃ p p' : Pairing,
      Surgery.switch (Surgery.switch ω xy.1 p) xy.2 p' ∈ largeCircuitAt xy.1 (r n)}) :
    ∀ᶠ n in atTop, (pairs n).Nonempty →
      (∑ xy ∈ pairs n, iidLaw q hq (witness n xy)) < ((pairs n).card : ℝ≥0∞) * ρ := by
  let C : ℝ≥0∞ := 9 * finiteEnergy q ^ 2
  have hFE : finiteEnergy q ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'
  have hC : C ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hFE)
  have hlim := ENNReal.Tendsto.const_mul ((tendsto_largeCircuitBound q hq).comp hr) (Or.inr hC)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with n hn hne
  calc
    _ ≤ ∑ _ ∈ pairs n, C * largeCircuitBound q hq (r n) := by
      exact Finset.sum_le_sum fun xy hxy ↦ (measure_mono (hw n xy hxy)).trans
        (measure_exists_twoSwitches_largeCircuitAt_le q hq (hpair n xy hxy) (r n))
    _ = ((pairs n).card : ℝ≥0∞) * (C * largeCircuitBound q hq (r n)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ < _ := (ENNReal.mul_lt_mul_iff_right
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)) (by finiteness)).2 hn

/-- The annular loss is the difference of the two rooted probabilities. -/
theorem measureReal_rootedLoss_eq (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) :
    (iidLaw q hq).real (rootedExitEvent i \ rootedExitEvent (i + 1)) =
      rootedExitProb q hq i - rootedExitProb q hq (i + 1) :=
  measureReal_sdiff (rootedExitEvent_antitone (Nat.le_succ i))
    (measurableSet_rootedExitEvent (i + 1))

/-- Linear forward choices and quadratic inverse multiplicity give the
reciprocal-packing factor in the annular loss. The accepted mass may
be smaller than the outer exit probability by the exceptional mass. -/
theorem rootedLoss_of_counted_mass
    (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) (good : Set Config)
    (choices cap : ℕ) {c C err : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hin : c * κ q hq (i + 1) ≤ choices)
    (hout : (cap : ℝ) * (finiteEnergy q).toReal^2 ≤ C * κ q hq (i + 1)^2)
    (hmass : (choices : ℝ≥0∞) * iidLaw q hq good ≤
      (cap : ℝ≥0∞) * finiteEnergy q ^ 2 *
        iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i + 1)))
    (hgood : rootedExitProb q hq (i + 1) - err ≤ (iidLaw q hq).real good) :
    (c / C) / κ q hq (i + 1) * (rootedExitProb q hq (i + 1) - err) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i + 1) := by
  let k := κ q hq (i + 1)
  let D := rootedExitProb q hq i - rootedExitProb q hq (i + 1)
  let E := rootedExitEvent i \ rootedExitEvent (i + 1)
  let G := (iidLaw q hq).real good
  have hFE : finiteEnergy q ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'
  have hW : (cap : ℝ≥0∞) * finiteEnergy q ^ 2 * iidLaw q hq E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top hFE))
      (measure_ne_top _ _)
  have hmass' : (choices : ℝ) * G ≤ (cap : ℝ) * (finiteEnergy q).toReal^2 * D := by
    have h := ENNReal.toReal_mono hW hmass
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
    change (choices : ℝ) * G ≤ (cap : ℝ) * (finiteEnergy q).toReal^2 *
      (iidLaw q hq).real (rootedExitEvent i \ rootedExitEvent (i + 1)) at h
    rwa [measureReal_rootedLoss_eq] at h
  have hD : 0 ≤ D := by
    unfold D
    rw [← measureReal_rootedLoss_eq]
    exact measureReal_nonneg
  have hG : 0 ≤ G := measureReal_nonneg
  have hk : 0 < k := zero_lt_one.trans_le (one_le_κ q hq _)
  have h := calc
    (c * k) * (rootedExitProb q hq (i + 1) - err) ≤ (c * k) * G :=
      mul_le_mul_of_nonneg_left hgood (mul_pos hc hk).le
    _ ≤ choices * G := mul_le_mul_of_nonneg_right hin hG
    _ ≤ (cap : ℝ) * (finiteEnergy q).toReal^2 * D := hmass'
    _ ≤ (C * k^2) * D := mul_le_mul_of_nonneg_right hout hD
  change (c / C) / k * (rootedExitProb q hq (i + 1) - err) ≤ D
  rw [div_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hC hk)).2
  apply le_of_mul_le_mul_left _ hk
  calc
    k * (c * (rootedExitProb q hq (i + 1) - err)) =
      (c * k) * (rootedExitProb q hq (i + 1) - err) := by ring
    _ ≤ C * k^2 * D := h
    _ = k * (D * (C * k)) := by ring

/-- Exact cardinality of the integer sites in a square. -/
theorem card_square (x : Vertex) (r : ℕ) : (square x r).card = (2 * r + 1)^2 := by
  unfold square
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, pow_two]
  congr 1 <;> omega

/-- Ordered pairs of contacts outside the square of radius `r` around
their first contact. -/
def farContactPairs (contacts : Finset Vertex) (r : ℕ) : Finset (Vertex × Vertex) :=
  (contacts ×ˢ contacts).filter fun xy ↦ xy.2 ∉ square xy.1 r

theorem farContactPairs_distinct (contacts : Finset Vertex) (r : ℕ) {xy : Vertex × Vertex}
    (h : xy ∈ farContactPairs contacts r) : xy.1 ≠ xy.2 := by
  intro heq
  apply (Finset.mem_filter.mp h).2
  rw [heq]
  simp only [mem_square]
  omega

/-- At most `(2r+1)^2` choices of the second contact are excluded for
each first contact. -/
theorem card_farContactPairs_ge (contacts : Finset Vertex) (r : ℕ) :
    contacts.card * (contacts.card - (2 * r + 1)^2) ≤ (farContactPairs contacts r).card := by
  let close := (contacts ×ˢ contacts).filter fun xy ↦ xy.2 ∈ square xy.1 r
  have hnear : close.card ≤ contacts.card * (2 * r + 1)^2 := by
    rw [← card_square 0 r, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun xy : Vertex × Vertex ↦ (xy.1, xy.2 - xy.1))
    · intro xy hxy
      have h := Finset.mem_filter.mp hxy
      apply Finset.mem_product.mpr
      refine ⟨(Finset.mem_product.mp h.1).1, ?_⟩
      have hmem := h.2
      simp only [mem_square, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at hmem ⊢
      omega
    · intro xy _ zw _ heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      change xy.2 - xy.1 = zw.2 - zw.1 at hy
      rw [← hx] at hy
      exact Prod.ext hx (by simpa only [sub_add_cancel] using congrArg (· + xy.1) hy)
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := contacts ×ˢ contacts) (fun xy ↦ xy.2 ∈ square xy.1 r)
  change close.card + (farContactPairs contacts r).card = _ at hpartition
  rw [Finset.card_product] at hpartition
  rw [Nat.mul_sub_left_distrib]
  omega

/-- A common positive incidence probability forces a positive fraction
of all candidate incidences to occur with positive probability.
Independence between the incidences is unnecessary. -/
theorem probability_many_contacts {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset I) (hne : S.Nonempty)
    (contact : I → Set Ω) (hm : ∀ x ∈ S, MeasurableSet (contact x))
    {p : ℝ} (hp : 0 ≤ p) (hcontact : ∀ x ∈ S, p ≤ μ.real (contact x)) :
    p / 2 ≤ μ.real {ω | p / 2 * S.card ≤
      ∑ x ∈ S, (contact x).indicator (fun _ ↦ (1 : ℝ)) ω} := by
  let a (x : I) := (contact x).indicator (fun _ ↦ (1 : ℝ))
  let X (ω : Ω) := ∑ x ∈ S, a x ω
  let N : ℝ := S.card
  let G : Set Ω := {ω | p / 2 * N ≤ X ω}
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hmeas (x : I) (hx : x ∈ S) : Measurable (a x) :=
    measurable_const.indicator (hm x hx)
  have hi (x : I) (hx : x ∈ S) : Integrable (a x) μ :=
    (integrable_const _).indicator (hm x hx)
  have hX : Measurable X := Finset.measurable_sum S hmeas
  have hG : MeasurableSet G := measurableSet_le measurable_const hX
  have hiX : Integrable X μ := integrable_finsetSum S hi
  have hmean : p * N ≤ ∫ ω, X ω ∂μ := by
    unfold X N
    rw [integral_finsetSum S hi, mul_comm p, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    simpa [a, integral_indicator_const _ (hm x hx)] using hcontact x hx
  have hub (ω : Ω) : X ω ≤ N := by
    calc
      X ω ≤ ∑ _ ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : ω ∈ contact x <;> simp [a, hx]
      _ = N := by simp [N]
  have hbound (ω : Ω) : X ω ≤ (p / 2) * N + G.indicator (fun _ ↦ N) ω := by
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      exact (hub ω).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hN.le))
    · have hsmall : X ω < p / 2 * N := lt_of_not_ge hω
      simpa [hω] using hsmall.le
  have hmean' := integral_mono hiX ((integrable_const _).add ((integrable_const _).indicator hG))
    hbound
  change (∫ ω, X ω ∂μ) ≤ ∫ ω, (p / 2) * N + G.indicator (fun _ ↦ N) ω ∂μ at hmean'
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hG),
    integral_indicator_const _ hG, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmean'
  change p / 2 ≤ μ.real G
  apply le_of_mul_le_mul_right _ hN
  simp only [smul_eq_mul] at hmean'
  nlinarith only [hmean, hmean']

private theorem backwardOrbit_reverse (ω : Config) (e : Dart) (n : ℕ) :
    ((successor ω).symm)^[n] e = ((successor ω)^[n] e.reverse).reverse := by
  induction n with
  | zero => exact (Dart.reverse_reverse e).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', reverse_successor, ih]

private theorem measurable_orbit_at (e : Dart) (n : ℤ) : Measurable (fun ω ↦ orbit ω e n) := by
  cases n with
  | ofNat n =>
    simpa only [orbit, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using
      measurable_forwardOrbit e n
  | negSucc n =>
    have hm : Measurable (fun d : Dart ↦ d.reverse) := measurable_of_countable _
    simpa only [orbit, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_inv,
      Equiv.Perm.coe_pow, backwardOrbit_reverse, Function.comp_def] using
      hm.comp (measurable_forwardOrbit e.reverse (n + 1))

private theorem orbit_translate (ω : Config) (e : Dart) (v : Vertex) (n : ℤ) :
    (orbit (translateConfig v ω) e n).translate v = orbit ω (e.translate v) n := by
  have hf := translate_successor v ω
  have hb : Function.Semiconj (Dart.translate v)
      (successor (translateConfig v ω)).symm (successor ω).symm := by
    intro d
    apply (successor ω).injective
    rw [Equiv.apply_symm_apply, ← hf ((successor (translateConfig v ω)).symm d),
      Equiv.apply_symm_apply]
  cases n with
  | ofNat n =>
    simpa only [orbit, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using
      hf.iterate_right n e
  | negSucc n =>
    simpa only [orbit, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_inv,
      Equiv.Perm.coe_pow] using hb.iterate_right (n + 1) e

theorem orbit_translate_commute (ω : Config) (e : Dart) (v : Vertex) (n : ℤ) :
    (orbit (translateConfig v ω) e n).translate v = orbit ω (e.translate v) n :=
  orbit_translate ω e v n

/-- Two distinct nonperiodic trajectories have outgoing visits at `x`.
The orbit criterion distinguishes different physical trajectories even
if the same ray visits the vertex twice. -/
def doubleRayContact (x : Vertex) : Set Config :=
  {ω | ∃ d f : Direction,
    ¬Periodic ω ⟨x, d⟩ ∧ ¬Periodic ω ⟨x, f⟩ ∧
      ¬∃ n : ℤ, orbit ω ⟨x, d⟩ n = (⟨x, f⟩ : Dart) ∨
        orbit ω ⟨x, d⟩ n = (⟨x, f⟩ : Dart).reverse}

theorem measurableSet_doubleRayContact (x : Vertex) :
    MeasurableSet (doubleRayContact x) := by
  have hm (d f : Dart) :
      MeasurableSet (⋃ n : ℤ, {ω | orbit ω d n = f} ∪ {ω | orbit ω d n = f.reverse}) :=
    MeasurableSet.iUnion fun n ↦
      ((measurable_orbit_at d n) (measurableSet_singleton f)).union
        ((measurable_orbit_at d n) (measurableSet_singleton f.reverse))
  have he : doubleRayContact x = ⋃ d : Direction, ⋃ f : Direction,
      ({ω | Periodic ω ⟨x, d⟩}ᶜ ∩ ({ω | Periodic ω ⟨x, f⟩}ᶜ ∩
      (⋃ n : ℤ, {ω | orbit ω ⟨x, d⟩ n = (⟨x, f⟩ : Dart)} ∪
        {ω | orbit ω ⟨x, d⟩ n = (⟨x, f⟩ : Dart).reverse})ᶜ)) := by
    ext ω
    simp [doubleRayContact]
  rw [he]
  exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun f ↦
    (measurableSet_periodic ⟨x, d⟩).compl.inter
      ((measurableSet_periodic ⟨x, f⟩).compl.inter ((hm _ _).compl))

theorem measure_doubleRayContact_translate (q : ℝ) (hq : 0 < q ∧ q < 1) (x v : Vertex) :
    iidLaw q hq (doubleRayContact (x + v)) = iidLaw q hq (doubleRayContact x) := by
  have hm : Measurable (translateConfig v) := .of_eval fun z ↦ measurable_pi_apply (z + v)
  have hinj : Function.Injective (Dart.translate v) := by
    intro a b h
    exact Dart.ext (add_right_cancel (congrArg Dart.tail h))
      (by simpa only [Dart.translate] using congrArg Dart.direction h)
  have hr (e : Dart) : e.reverse.translate v = (e.translate v).reverse := by
    cases e
    simp [Dart.translate, Dart.reverse, Dart.head, add_right_comm]
  have hperiod (ω : Config) (e : Dart) :
      Periodic ω (e.translate v) ↔ Periodic (translateConfig v ω) e := by
    constructor <;> rintro ⟨n, hn, hs⟩ <;> refine ⟨n, hn, ?_⟩
    · exact hinj (((translate_successor v ω).iterate_right n e).trans hs)
    · exact ((translate_successor v ω).iterate_right n e).symm.trans
        (congrArg (Dart.translate v) hs)
  have hsame (ω : Config) (a b : Dart) :
      (∃ n : ℤ, orbit ω (a.translate v) n = b.translate v ∨
        orbit ω (a.translate v) n = (b.translate v).reverse) ↔
      (∃ n : ℤ, orbit (translateConfig v ω) a n = b ∨
        orbit (translateConfig v ω) a n = b.reverse) := by
    constructor <;> rintro ⟨n, h | h⟩ <;> use n
    · exact Or.inl (hinj ((orbit_translate ω a v n).trans h))
    · exact Or.inr (hinj ((orbit_translate ω a v n).trans (h.trans (hr b).symm)))
    · exact Or.inl ((orbit_translate ω a v n).symm.trans (congrArg (Dart.translate v) h))
    · exact Or.inr ((orbit_translate ω a v n).symm.trans
        ((congrArg (Dart.translate v) h).trans (hr b)))
  have he : doubleRayContact (x + v) = translateConfig v ⁻¹' doubleRayContact x := by
    ext ω
    change (∃ d f : Direction, _) ↔ (∃ d f : Direction, _)
    exact exists_congr fun d ↦ exists_congr fun f ↦
      and_congr (not_congr (hperiod ω ⟨x, d⟩))
        (and_congr (not_congr (hperiod ω ⟨x, f⟩)) (not_congr (hsame ω ⟨x, d⟩ ⟨x, f⟩)))
  rw [he, ← Measure.map_apply hm (measurableSet_doubleRayContact x),
    iidLaw_translate q hq v]

/-- Joining the two directed path segments between contacted sites
produces a large circuit. The four distinguished darts specify the
passages unambiguously even when interior vertices are visited twice. -/
theorem exists_twoSwitches_largeCircuitAt_of_segments
    (ω : Config) {x y : Vertex} {r : ℕ} (hfar : y ∉ square x r)
    (a b c d : Dart) (P Q : List Dart)
    (ha : a.tail = x) (hb : b.head = y) (hc : c.tail = y) (hd : d.head = x)
    (hpx : d.direction.opposite ≠ a.direction) (hpy : b.direction.opposite ≠ c.direction)
    (hP : TraceSegment.follows ω (a :: (P ++ [b])))
    (hQ : TraceSegment.follows ω (c :: (Q ++ [d])))
    (havoid : ∀ l ∈ [a :: (P ++ [b]), c :: (Q ++ [d])],
      ∀ z ∈ l.dropLast, z.head ≠ x ∧ z.head ≠ y) :
    ∃ p p' : Pairing, Surgery.switch (Surgery.switch ω x p) y p' ∈ largeCircuitAt x r := by
  have hxy : x ≠ y := by
    intro heq
    apply hfar
    rw [← heq]
    simp only [mem_square]
    omega
  let p := Surgery.pairingFor d.direction.opposite a.direction
  let p' := Surgery.pairingFor b.direction.opposite c.direction
  let ω' := Surgery.switch (Surgery.switch ω x p) y p'
  refine ⟨p, p', ?_⟩
  have hfollow (l : List Dart) (hl : l ∈ [a :: (P ++ [b]), c :: (Q ++ [d])])
      (hf : TraceSegment.follows ω l) : TraceSegment.follows ω' l :=
    Surgery.follows_switch_of_avoids _ _ _ _
      (Surgery.follows_switch_of_avoids _ _ _ _ hf fun z hz ↦ (havoid l hl z hz).1)
      fun z hz ↦ (havoid l hl z hz).2
  have hstep₁ : successor ω' b = c :=
    Surgery.successor_switch_at _ _ _ _ _ hb hc (Surgery.pairingFor_mate hpy)
  have hstep₂ : successor ω' d = a := by
    rw [Surgery.successor_switch_eq_of_ne _ _ _ _ (hd.trans_ne hxy)]
    exact Surgery.successor_switch_at _ _ _ _ _ hd ha (Surgery.pairingFor_mate hpx)
  have hQ' : TraceSegment.follows ω' (c :: (Q ++ d :: [a])) :=
    List.isChain_cons_append_cons_cons.mpr
      ⟨hfollow _ (by simp) hQ, hstep₂, List.IsChain.singleton a⟩
  have hchain : TraceSegment.follows ω' (a :: (P ++ b :: c :: (Q ++ d :: [a]))) :=
    List.isChain_cons_append_cons_cons.mpr ⟨hfollow _ (by simp) hP, hstep₁, hQ'⟩
  let L := P ++ b :: c :: (Q ++ d :: [])
  have hclosed : TraceSegment.follows ω' (a :: (L ++ [a])) := by
    simpa only [L, List.append_assoc, List.cons_append, List.nil_append] using hchain
  have hret : (successor ω')^[L.length + 1] a = a := by
    rw [← follows_getElem_eq_iterate a (L ++ [a]) hclosed _ (by simp)]
    simp
  have hy : (successor ω')^[P.length + 2] a = c := by
    rw [← follows_getElem_eq_iterate _ _ hchain _ (by simp)]
    simp [List.getElem_append_right]
  have hda : Dart.mk x a.direction = a := Dart.ext ha.symm rfl
  refine Set.mem_iUnion.mpr ⟨a.direction, ?_⟩
  change ω' ∈ largeCircuitEvent (Dart.mk x a.direction) x r
  rw [hda]
  exact ⟨⟨L.length + 1, by omega, hret⟩, ⟨P.length + 2, by rwa [hy, hc]⟩⟩

/-- Positive contact probability at the origin implies uniformly positive
probability of many contacts in each nonempty finite region. -/
theorem probability_many_doubleRayContacts (q : ℝ) (hq : 0 < q ∧ q < 1)
    (S : Finset Vertex) (hne : S.Nonempty) :
    let p := (iidLaw q hq).real (doubleRayContact 0)
    p / 2 ≤ (iidLaw q hq).real {ω | p / 2 * S.card ≤
      ∑ x ∈ S, (doubleRayContact x).indicator (fun _ ↦ (1 : ℝ)) ω} := by
  dsimp
  apply probability_many_contacts (iidLaw q hq) S hne doubleRayContact
    (fun x _ ↦ measurableSet_doubleRayContact x) measureReal_nonneg
  intro x _
  exact le_of_eq (by
    simp only [measureReal_def]
    rw [show iidLaw q hq (doubleRayContact x) = iidLaw q hq (doubleRayContact 0) by
      simpa only [zero_add] using measure_doubleRayContact_translate q hq 0 x])

/-- Interface to the last-ray exclusion. The transport estimate, the
annular loss, and the at-most-one result enter as separate inputs. -/
theorem localization_or_boundedPacking_uniqueDoubleRay
    (q : ℝ) (hq : 0 < q ∧ q < 1) {A c C a D : ℝ}
    (hA : 0 < A) (hc : 0 < c) (ha : 0 < a) (hD : 0 < D)
    (hgrowth : ∀ᶠ n in atTop, κ q hq (n + 1) ≤ A * κ q hq n)
    (htransport : ∀ n : ℕ, κ q hq n ≤ D * (1 + n * Real.log (2 + n)))
    (hloss : ∀ᶠ n in atTop,
      c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) ≤
        rootedExitProb q hq n - rootedExitProb q hq (n + 1))
    (hatmost : (∃ B : ℝ, ∀ n, κ q hq n ≤ B) →
      ∀ᵐ ω ∂iidLaw q hq, AtMostOneDoubleRay ω) :
    Localization q hq ∨
      (∃ B : ℝ, ∀ n, κ q hq n ≤ B) ∧
        (∀ᵐ ω ∂iidLaw q hq, UniqueDoubleRay ω) ∧
        0 < iidLaw q hq {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)} := by
  rcases (measureReal_nonneg (μ := iidLaw q hq)
    (s := {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)})).eq_or_lt with hzero | hpos
  · exact Or.inl (localization_of_rootedInfiniteProb_zero q hq hzero.symm)
  · have hb := boundedPacking_of_rootedLoss q hq hA hc ha hpos hgrowth
      (not_summable_inv_κ_of_transport q hq hD htransport) hloss
    exact Or.inr ⟨hb, ae_uniqueDoubleRay_of_rootedInfiniteProb_pos q hq hpos (hatmost hb),
      ENNReal.toReal_pos_iff.mp hpos |>.1⟩

/-- If every configuration with two distinct rays can be made to have a
contact by a finite repair, zero contact probability forces almost-sure
uniqueness in the at-most-one sense. The repair is allowed to depend on
the input configuration. -/
theorem ae_atMostOne_of_null_contact_of_finite_repair
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hnull : iidLaw q hq (doubleRayContact 0) = 0)
    (hrepair : ∀ ω, ¬ AtMostOneDoubleRay ω →
      ∃ (s : Finset Vertex) (p : ↥s → Pairing) (x : Vertex),
        (fun z ↦ if hz : z ∈ s then p ⟨z, hz⟩ else ω z) ∈ doubleRayContact x) :
    ∀ᵐ ω ∂iidLaw q hq, AtMostOneDoubleRay ω := by
  classical
  let Cell := Σ s : Finset Vertex, ↥s → Pairing
  let repair (b : Cell) (ω : Config) (z : Vertex) : Pairing :=
    if hz : z ∈ b.1 then b.2 ⟨z, hz⟩ else ω z
  let E (b : Cell) (x : Vertex) := repair b ⁻¹' doubleRayContact x
  have hE (b : Cell) (x : Vertex) : iidLaw q hq (E b x) = 0 := by
    let p : Config := fun z ↦ if hz : z ∈ b.1 then b.2 ⟨z, hz⟩ else .straight
    have hr : repair b = fun (ω : Config) z ↦ if z ∈ b.1 then p z else ω z := by
      funext ω z
      by_cases hz : z ∈ b.1 <;> simp [repair, p, hz]
    have hx : iidLaw q hq (doubleRayContact x) = 0 := by
      simpa only [zero_add, hnull] using measure_doubleRayContact_translate q hq 0 x
    apply le_antisymm _ zero_le
    unfold E
    rw [hr]
    simpa only [hx, mul_zero] using measure_preimage_fill_le_finiteEnergy q hq
      b.1 p (doubleRayContact x) (measurableSet_doubleRayContact x)
  have hsub : {ω | ¬AtMostOneDoubleRay ω} ⊆ ⋃ b : Cell, ⋃ x : Vertex, E b x := by
    intro ω hω
    obtain ⟨s, p, x, hx⟩ := hrepair ω hω
    exact Set.mem_iUnion.mpr ⟨⟨s, p⟩, Set.mem_iUnion.mpr ⟨x, hx⟩⟩
  exact ae_iff.mpr (measure_mono_null hsub
    (measure_iUnion_null fun b ↦ measure_iUnion_null (hE b)))

/-- Group contacts by the ordered pair of local traces that meet there,
then discard the close ordered pairs within the largest contact class. -/
theorem exists_tracePair_many_distantContacts {inside : Finset Vertex}
    [DecidableEq (CutStub inside)]
    (contacts : Finset Vertex) (paths : Finset (CutStub inside)) (hp : paths.Nonempty)
    (tracePair : Vertex → CutStub inside × CutStub inside) {m r : ℕ}
    (htrace : ∀ x ∈ contacts, tracePair x ∈ paths ×ˢ paths)
    (hm : paths.card^2 * m ≤ contacts.card) :
    ∃ pair ∈ paths ×ˢ paths,
      let shared := contacts.filter fun x ↦ tracePair x = pair
      m ≤ shared.card ∧ m * (m - (2 * r + 1)^2) ≤ (farContactPairs shared r).card := by
  classical
  have hm' : (paths ×ˢ paths).card * m ≤ contacts.card := by
    simpa only [Finset.card_product, pow_two] using hm
  obtain ⟨pair, hp, hcount⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to htrace (hp.product hp) hm'
  refine ⟨pair, hp, hcount, ?_⟩
  exact (Nat.mul_le_mul hcount (Nat.sub_le_sub_right hcount _)).trans
    (card_farContactPairs_ge _ r)

/-- A finite path with distinct, non-reversing transitions can be imposed
by changing only the heads at which it specifies a turn. -/
theorem exists_finite_repair_follows (ω : Config) (path : List Dart)
    (hpath : ∀ n (hn : n + 1 < path.length),
      (path[n]'(by omega)).head = path[n+1].tail ∧
      (path[n]'(by omega)).direction.opposite ≠ path[n+1].direction)
    (huniq : ∀ i j (hi : i + 1 < path.length) (hj : j + 1 < path.length),
      (path[i]'(by omega)).head = (path[j]'(by omega)).head → i = j) :
    ∃ (sites : Finset Vertex) (ω' : Config),
      (∀ x ∉ sites, ω x = ω' x) ∧ TraceSegment.follows ω' path ∧
      ∀ x ∈ sites, ∃ (n : ℕ) (hn : n + 1 < path.length), x = (path[n]'(by omega)).head := by
  classical
  let I := Fin (path.length - 1)
  have hi (i : I) : i.val + 1 < path.length := by have := i.isLt; omega
  let key (i : I) := (path[i.val]'(by have := hi i; omega)).head
  let turn (i : I) := Surgery.pairingFor
    (path[i.val]'(by have := hi i; omega)).direction.opposite (path[i.val+1]'(hi i)).direction
  let sites := (Finset.univ : Finset I).image key
  let ω' (x : Vertex) := if h : ∃ i, key i = x then turn h.choose else ω x
  have hki : Function.Injective key := by
    intro i j h
    apply Fin.ext
    exact huniq i j (hi i) (hi j) h
  have hvalue (i : I) : ω' (key i) = turn i := by
    have h : ∃ j, key j = key i := ⟨i, rfl⟩
    have hh : h.choose = i := hki h.choose_spec
    dsimp [ω']
    rw [dite_eq_left h, hh]
  refine ⟨sites, ω', ?_, ?_, ?_⟩
  · intro x hx
    have h : ¬∃ i, key i = x := fun ⟨i, hi⟩ ↦ hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [ω', h]
  · unfold TraceSegment.follows
    rw [List.isChain_iff_getElem]
    intro n hn
    let i : I := ⟨n, by omega⟩
    apply Dart.ext
    · exact (hpath n hn).1
    · change (ω' (key i)).mate (path[n]'(by omega)).direction.opposite = path[n+1].direction
      rw [hvalue i]
      exact Surgery.pairingFor_mate (hpath n hn).2
  · intro x hx
    obtain ⟨i, _, hr⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi i, hr.symm⟩

/-- A trajectory whose forward transitions never read an edited site
is unchanged at every time under the finite repair. -/
theorem iterate_eq_of_reads_avoid_changes (changes : Finset Vertex) {ω ω' : Config}
    (hagree : ∀ x ∉ changes, ω x = ω' x) (e : Dart)
    (havoid : ∀ n : ℕ, ((successor ω)^[n] e).head ∉ changes) :
    ∀ n : ℕ, (successor ω)^[n] e = (successor ω')^[n] e := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    let d := (successor ω)^[n] e
    change Dart.mk d.head ((ω d.head).mate d.direction.opposite) =
      Dart.mk d.head ((ω' d.head).mate d.direction.opposite)
    rw [hagree d.head (havoid n)]

private theorem orbit_add_time (ω : Config) (e : Dart) (i j : ℤ) :
    orbit ω (orbit ω e i) j = orbit ω e (j + i) := by
  simp only [orbit, zpow_add, Equiv.Perm.mul_apply]

private theorem orbit_reverse_time (ω : Config) (e : Dart) (n : ℤ) :
    (orbit ω e n).reverse = orbit ω e.reverse (-n) := by
  let rev : Equiv.Perm Dart := ⟨Dart.reverse, Dart.reverse, Dart.reverse_reverse, Dart.reverse_reverse⟩
  have hc : SemiconjBy rev (successor ω) (successor ω)⁻¹ :=
    Equiv.ext fun d ↦ reverse_successor ω d
  have hp := hc.zpow_right n
  rw [inv_zpow'] at hp
  exact Equiv.congr_fun hp e

private theorem orbit_eq_of_reads_avoid_changes (changes : Finset Vertex) {ω ω' : Config}
    (hagree : ∀ x ∉ changes, ω x = ω' x) (e : Dart)
    (hforward : ∀ n : ℕ, ((successor ω)^[n] e).head ∉ changes)
    (hbackward : ∀ n : ℕ, ((successor ω)^[n] e.reverse).head ∉ changes) :
    ∀ n : ℤ, orbit ω e n = orbit ω' e n := by
  intro n
  cases n with
  | ofNat n =>
    simpa only [orbit, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using
      iterate_eq_of_reads_avoid_changes changes hagree e hforward n
  | negSucc n =>
    simpa only [orbit, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_inv, Equiv.Perm.coe_pow,
      backwardOrbit_reverse] using congrArg Dart.reverse
        (iterate_eq_of_reads_avoid_changes changes hagree e.reverse hbackward (n+1))

/-- If a finite bridge starts on a preserved backwards arm of one ray
and reaches a vertex on a second preserved ray, the repaired field has
two distinct rays at the destination. -/
theorem doubleRayContact_of_repaired_bridge (changes : Finset Vertex) {ω ω' : Config}
    (hagree : ∀ x ∉ changes, ω x = ω' x)
    (a b : Dart) (middle : List Dart) (second : Dart)
    (hfirst : ¬Periodic ω a) (hsecond : ¬Periodic ω second)
    (hdistinct : ∀ n : ℤ, orbit ω second n ≠ a ∧ orbit ω second n ≠ a.reverse)
    (hback : ∀ n : ℕ, ((successor ω)^[n] a.reverse).head ∉ changes)
    (hsecondF : ∀ n : ℕ, ((successor ω)^[n] second).head ∉ changes)
    (hsecondB : ∀ n : ℕ, ((successor ω)^[n] second.reverse).head ∉ changes)
    (hbridge : TraceSegment.follows ω' (a :: (middle ++ [b])))
    (hmeet : b.head = second.tail) :
    ω' ∈ doubleRayContact second.tail := by
  let d := successor ω' b
  have he : (successor ω')^[middle.length + 2] a = d := by
    rw [Function.iterate_succ_apply', ← follows_getElem_eq_iterate a (middle ++ [b]) hbridge
      (middle.length + 1) (by simp)]
    simp [d]
  have hd : d = orbit ω' a (middle.length + 2 : ℕ) := by
    simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using he.symm
  have hdm : d.tail = second.tail := (successor_tail ω' b).trans hmeet
  have hnp : ¬Periodic ω' a := by
    intro hp
    obtain ⟨n, hn, hret⟩ := (periodic_reverse ω' a).2 hp
    exact hfirst ((periodic_reverse ω a).1 ⟨n, hn,
      (iterate_eq_of_reads_avoid_changes changes hagree a.reverse hback n).trans hret⟩)
  have hdp : ¬Periodic ω' d := by
    rintro ⟨n, hn, hret⟩
    apply hnp
    refine ⟨n, hn, (Function.iterate_add_eq_iterate (n := middle.length + 2) (successor ω').injective).mp ?_⟩
    rw [Function.iterate_add_apply, he, hret]
  have hsp : ¬Periodic ω' second := by
    rintro ⟨n, hn, hret⟩
    exact hsecond ⟨n, hn,
      (iterate_eq_of_reads_avoid_changes changes hagree second hsecondF n).trans hret⟩
  have hstay := orbit_eq_of_reads_avoid_changes changes hagree second hsecondF hsecondB
  have hsep : ¬∃ k, orbit ω' d k = second ∨ orbit ω' d k = second.reverse := by
    rintro ⟨k, hk⟩
    rw [hd, orbit_add_time] at hk
    let m := k + ((middle.length + 2 : ℕ) : ℤ)
    have hzero : orbit ω' (orbit ω' a m) (-m) = a := by
      rw [orbit_add_time, neg_add_cancel]
      simp [orbit]
    rcases hk with h | h
    · change orbit ω' a m = second at h
      have hret : orbit ω second (-m) = a := by rw [hstay, ← h, hzero]
      exact (hdistinct (-m)).1 hret
    · change orbit ω' a m = second.reverse at h
      have hret' : orbit ω' second.reverse (-m) = a := by
        simpa only [h] using hzero
      have hret := congrArg Dart.reverse hret'
      rw [orbit_reverse_time, Dart.reverse_reverse, neg_neg] at hret
      exact (hdistinct m).2 ((hstay m).trans hret)
  have ha_eq : Dart.mk second.tail d.direction = d := Dart.ext hdm.symm rfl
  have hb_eq : (Dart.mk second.tail second.direction : Dart) = second := by cases second; rfl
  change ∃ p q : Direction, _
  refine ⟨d.direction, second.direction, ?_⟩
  rw [ha_eq, hb_eq]
  exact ⟨hdp, hsp, hsep⟩

/-- A simple bridge between distinct rays can be realized by a finite
pattern change if its transition sites miss the preserved half of the
first ray and both halves of the second ray. -/
theorem exists_finite_repair_contact_of_bridge (ω : Config) (a b second : Dart) (middle : List Dart)
    (hfirst : ¬Periodic ω a) (hsecond : ¬Periodic ω second)
    (hdistinct : ∀ n : ℤ, orbit ω second n ≠ a ∧ orbit ω second n ≠ a.reverse)
    (hmeet : b.head = second.tail)
    (hpath : let l := a :: (middle ++ [b])
      ∀ n (hn : n + 1 < l.length), (l[n]'(by omega)).head = l[n+1].tail ∧
        (l[n]'(by omega)).direction.opposite ≠ l[n+1].direction)
    (huniq : let l := a :: (middle ++ [b])
      ∀ i j (hi : i + 1 < l.length) (hj : j + 1 < l.length),
        (l[i]'(by omega)).head = (l[j]'(by omega)).head → i = j)
    (havoid : let l := a :: (middle ++ [b])
      ∀ i (hi : i + 1 < l.length) (n : ℕ),
        (l[i]'(by omega)).head ≠ ((successor ω)^[n] a.reverse).head ∧
        (l[i]'(by omega)).head ≠ ((successor ω)^[n] second).head ∧
        (l[i]'(by omega)).head ≠ ((successor ω)^[n] second.reverse).head) :
    ∃ (s : Finset Vertex) (p : ↥s → Pairing),
      (fun z ↦ if hz : z ∈ s then p ⟨z, hz⟩ else ω z) ∈ doubleRayContact second.tail := by
  classical
  obtain ⟨s, ω', hagree, hfollow, hsites⟩ :=
    exists_finite_repair_follows ω (a :: (middle ++ [b])) hpath huniq
  have hav (n : ℕ) :
      ((successor ω)^[n] a.reverse).head ∉ s ∧ ((successor ω)^[n] second).head ∉ s ∧
      ((successor ω)^[n] second.reverse).head ∉ s := by
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      obtain ⟨i, hi, he⟩ := hsites _ hx
      exact (havoid i hi n).1 he.symm
    · intro hx
      obtain ⟨i, hi, he⟩ := hsites _ hx
      exact (havoid i hi n).2.1 he.symm
    · intro hx
      obtain ⟨i, hi, he⟩ := hsites _ hx
      exact (havoid i hi n).2.2 he.symm
  refine ⟨s, fun z ↦ ω' z, ?_⟩
  have heq : (fun z ↦ if hz : z ∈ s then ω' z else ω z) = ω' := by
    funext z
    by_cases hz : z ∈ s
    · simp [hz]
    · simpa only [dite_eq_right hz] using hagree z hz
  rw [heq]
  exact doubleRayContact_of_repaired_bridge s hagree a b middle second hfirst hsecond hdistinct
    (fun n ↦ (hav n).1) (fun n ↦ (hav n).2.1) (fun n ↦ (hav n).2.2) hfollow hmeet


/-- Physical trajectory equivalence, allowing reversal and a shift of time. -/
def SameTrajectory (ω : Config) (a b : Dart) : Prop :=
  ∃ n : ℤ, orbit ω a n = b ∨ orbit ω a n = b.reverse

theorem sameTrajectory_iff_orbit (ω : Config) (a b : Dart) :
    SameTrajectory ω a b ↔ ∃ n : ℤ, orbit ω a n = b ∨ orbit ω a n = b.reverse := by
  unfold SameTrajectory
  rfl

private theorem orbit_zero_time (ω : Config) (e : Dart) : orbit ω e 0 = e := by
  simp [orbit]

private theorem orbit_nat_time (ω : Config) (e : Dart) (n : ℕ) :
    orbit ω e (n : ℤ) = (successor ω)^[n] e := by
  simp only [orbit, zpow_natCast, Equiv.Perm.coe_pow]

private theorem orbit_one_time (ω : Config) (e : Dart) : orbit ω e 1 = successor ω e := by
  simp [orbit]

namespace SameTrajectory

theorem refl (ω : Config) (e : Dart) : SameTrajectory ω e e :=
  ⟨0, Or.inl (orbit_zero_time ω e)⟩

theorem reverse (ω : Config) (e : Dart) : SameTrajectory ω e e.reverse :=
  ⟨0, Or.inr (by rw [orbit_zero_time, Dart.reverse_reverse])⟩

theorem time (ω : Config) (e : Dart) (n : ℤ) : SameTrajectory ω e (orbit ω e n) :=
  ⟨n, Or.inl rfl⟩

theorem symm {ω : Config} {a b : Dart} (h : SameTrajectory ω a b) :
    SameTrajectory ω b a := by
  obtain ⟨n, hn | hn⟩ := h
  · refine ⟨-n, Or.inl ?_⟩
    rw [← hn, orbit_add_time, neg_add_cancel, orbit_zero_time]
  · refine ⟨n, Or.inr ?_⟩
    have he : orbit ω b.reverse (-n) = a := by
      rw [← hn, orbit_add_time, neg_add_cancel, orbit_zero_time]
    have he' := congrArg Dart.reverse he
    simpa only [orbit_reverse_time, Dart.reverse_reverse, neg_neg] using he'

theorem trans {ω : Config} {a b c : Dart} (hab : SameTrajectory ω a b)
    (hbc : SameTrajectory ω b c) : SameTrajectory ω a c := by
  obtain ⟨m, hm | hm⟩ := hab
  · obtain ⟨n, hn⟩ := hbc
    exact ⟨n + m, by simpa only [← orbit_add_time, hm] using hn⟩
  · obtain ⟨n, hn | hn⟩ := hbc
    refine ⟨-n + m, ?_⟩
    rw [← orbit_add_time, hm, ← orbit_reverse_time]
    · exact Or.inr (congrArg Dart.reverse hn)
    refine ⟨-n + m, Or.inl ?_⟩
    rw [← orbit_add_time, hm, ← orbit_reverse_time, hn, Dart.reverse_reverse]

end SameTrajectory

private theorem periodic_orbit_time_iff (ω : Config) (e : Dart) (n : ℤ) :
    Periodic ω (orbit ω e n) ↔ Periodic ω e := by
  have commute (k : ℕ) : (successor ω)^[k] (orbit ω e n) =
      orbit ω ((successor ω)^[k] e) n := by
    simp only [← orbit_nat_time, orbit_add_time, add_comm (k : ℤ)]
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    rw [commute k] at h
    exact (successor ω ^ n).injective h
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by rw [commute k, h]⟩

private theorem nonperiodic_forward_injective {ω : Config} {e : Dart} (h : ¬Periodic ω e) :
    Function.Injective (fun n : ℕ ↦ (successor ω)^[n] e) := by
  intro m n hmn
  have noRepeat (i j : ℕ) (hij : i < j)
      (heq : (successor ω)^[i] e = (successor ω)^[j] e) : False := by
    have he : (successor ω)^[j-i+i] e = (successor ω)^[i] e := by
      rw [Nat.sub_add_cancel hij.le]
      exact heq.symm
    exact h ⟨j-i, by omega, (Function.iterate_add_eq_iterate (successor ω).injective).mp he⟩
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact (noRepeat m n hlt hmn).elim
  · exact heq
  · exact (noRepeat n m hgt hmn.symm).elim

/-- From a vertex on a nonperiodic trajectory, choose an outgoing dart
after the last return to that vertex in the chosen orientation. -/
theorem exists_last_departure_of_nonperiodic (ω : Config) (e : Dart) (he : ¬Periodic ω e) :
    ∃ f : Dart, SameTrajectory ω e f ∧ ¬Periodic ω f ∧ f.tail = e.tail ∧
      ∀ n : ℕ, ((successor ω)^[n] f).head ≠ e.tail := by
  classical
  let orbitForward n := (successor ω)^[n] e
  let visits := {n : ℕ | (orbitForward n).tail = e.tail}
  have hf : visits.Finite := by
    have hpre := (finite_darts_of_tails {e.tail}).preimage
      (nonperiodic_forward_injective he).injOn
    simpa only [visits, Set.preimage_ofPred_eq, Finset.mem_singleton] using hpre
  have hn : hf.toFinset.Nonempty := ⟨0, hf.mem_toFinset.mpr rfl⟩
  let m := hf.toFinset.max' hn
  have hm : m ∈ visits := hf.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨orbitForward m, ?_, ?_, hm, ?_⟩
  · exact ⟨m, Or.inl (orbit_nat_time ω e m)⟩
  · change ¬Periodic ω ((successor ω)^[m] e)
    rw [← orbit_nat_time]
    exact fun h ↦ he ((periodic_orbit_time_iff ω e m).mp h)
  · intro n h
    have hh : ((successor ω)^[n+1+m] e).tail = e.tail := by
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', successor_tail]
      exact h
    have hle := Finset.le_max' hf.toFinset (n+1+m) (hf.mem_toFinset.mpr hh)
    change n + 1 + m ≤ m at hle
    omega


private def latticeDistance (x y : Vertex) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

private theorem latticeDistance_eq_zero (x y : Vertex) : latticeDistance x y = 0 ↔ x = y := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  simp only [latticeDistance, Prod.mk.injEq]
  omega

private theorem latticeDistance_triangle (x y z : Vertex) :
    latticeDistance x z ≤ latticeDistance x y + latticeDistance y z := by
  have h₁ := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
  have h₂ := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
  rw [show x.1 - y.1 + (y.1-z.1) = x.1-z.1 by ring] at h₁
  rw [show x.2 - y.2 + (y.2-z.2) = x.2-z.2 by ring] at h₂
  unfold latticeDistance
  omega

private theorem latticeDistance_dart (e : Dart) : latticeDistance e.tail e.head = 1 := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [latticeDistance, Dart.head, Direction.step]

private def directionToward (x y : Vertex) : Direction :=
  if x.1 < y.1 then .east else if y.1 < x.1 then .west
  else if x.2 < y.2 then .north else .south

private def dartToward (x y : Vertex) : Dart := ⟨x, directionToward x y⟩

private theorem latticeDistance_step (x y : Vertex) (h : x ≠ y) :
    latticeDistance (dartToward x y).head y + 1 = latticeDistance x y := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [dartToward, directionToward, latticeDistance, Dart.head, Prod.fst_add,
    Prod.snd_add, ne_eq, Prod.mk.injEq] at h ⊢
  split
  · simp [Direction.step]
    omega
  · split
    · simp [Direction.step]
      omega
    · split
      · simp [Direction.step]
        omega
      · simp [Direction.step]
        omega

private def bridgeVertex (x y : Vertex) (n : ℕ) : Vertex :=
  (fun z ↦ (dartToward z y).head)^[n] x

private theorem bridgeVertex_succ (x y : Vertex) (n : ℕ) :
    bridgeVertex x y (n + 1) = (dartToward (bridgeVertex x y n) y).head :=
  Function.iterate_succ_apply' _ _ _

private theorem bridge_remaining (x y : Vertex) (i : ℕ) (hi : i ≤ latticeDistance x y) :
    latticeDistance (bridgeVertex x y i) y = latticeDistance x y - i := by
  induction i with
  | zero => simp [bridgeVertex]
  | succ i ih =>
    have h := ih (by omega)
    have hne : bridgeVertex x y i ≠ y := by
      intro he
      have h0 := (latticeDistance_eq_zero _ _).mpr he
      omega
    have hs := latticeDistance_step (bridgeVertex x y i) y hne
    rw [bridgeVertex_succ]
    omega

private theorem bridge_prefix (x y : Vertex) (i : ℕ) :
    latticeDistance x (bridgeVertex x y i) ≤ i := by
  induction i with
  | zero => exact (latticeDistance_eq_zero x x).mpr rfl |>.le
  | succ i ih =>
    rw [bridgeVertex_succ]
    have h := latticeDistance_triangle x (bridgeVertex x y i) (dartToward (bridgeVertex x y i) y).head
    have hd := latticeDistance_dart (dartToward (bridgeVertex x y i) y)
    change latticeDistance (bridgeVertex x y i) (dartToward (bridgeVertex x y i) y).head = 1 at hd
    omega

private theorem bridge_target (x y : Vertex) :
    bridgeVertex x y (latticeDistance x y) = y :=
  (latticeDistance_eq_zero _ _).mp (by rw [bridge_remaining _ _ _ le_rfl, Nat.sub_self])


private theorem bridgeVertex_inj (x y : Vertex) {i j : ℕ}
    (hi : i ≤ latticeDistance x y) (hj : j ≤ latticeDistance x y)
    (h : bridgeVertex x y i = bridgeVertex x y j) : i = j := by
  have he := congrArg (fun z ↦ latticeDistance z y) h
  rw [bridge_remaining _ _ _ hi, bridge_remaining _ _ _ hj] at he
  omega

private theorem repair_of_clear_lattice_bridge (ω : Config) (first second : Dart)
    (hfirst : ¬Periodic ω first) (hsecond : ¬Periodic ω second)
    (hdistinct : ¬SameTrajectory ω second first)
    (hdist : 0 < latticeDistance first.tail second.tail)
    (hstart : first.direction ≠ directionToward first.tail second.tail)
    (havoid : ∀ i < latticeDistance first.tail second.tail, ∀ n : ℕ,
      bridgeVertex first.tail second.tail i ≠ ((successor ω)^[n] first).head ∧
      bridgeVertex first.tail second.tail i ≠ ((successor ω)^[n] second).head ∧
      bridgeVertex first.tail second.tail i ≠ ((successor ω)^[n] second.reverse).head) :
    ∃ (s : Finset Vertex) (p : ↥s → Pairing),
      (fun z ↦ if hz : z ∈ s then p ⟨z,hz⟩ else ω z) ∈ doubleRayContact second.tail := by
  let x := first.tail
  let y := second.tail
  let N := latticeDistance x y
  let a := first.reverse
  let edge i := dartToward (bridgeVertex x y i) y
  let middle := List.ofFn (fun i : Fin (N-1) ↦ edge i)
  let b := edge (N-1)
  let l := a :: (middle ++ [b])
  have hN : 0 < N := hdist
  have hlen : l.length = N + 1 := by simp [l, middle]; omega
  have hheadEdge (i : ℕ) : (edge i).head = bridgeVertex x y (i+1) :=
    (bridgeVertex_succ x y i).symm
  have hget (i : ℕ) (hi : i < N) : l[i+1]'(by omega) = edge i := by
    simp only [l, List.getElem_cons_succ]
    by_cases h : i < N-1
    · rw [List.getElem_append_left (by simpa [middle] using h)]
      simp [middle]
    · have he : i = N-1 := by omega
      subst i
      rw [List.getElem_append_right (by simp [middle])]
      simp [middle, b]
  have hhead (i : ℕ) (hi : i < l.length) : l[i].head = bridgeVertex x y i := by
    cases i with
    | zero => simp [l,a,bridgeVertex,x]
    | succ i =>
      rw [hget i (by omega), hheadEdge]
  have hlast : b.head = second.tail := by
    change (edge (N-1)).head = second.tail
    rw [hheadEdge, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    exact bridge_target x y
  have hclear (i : ℕ) (hi : i+1 < l.length) :
      l[i].head = l[i+1].tail ∧ l[i].direction.opposite ≠ l[i+1].direction := by
    rw [hget i (by omega)]
    refine ⟨hhead i (by omega), ?_⟩
    cases i with
    | zero => simpa [l,a,edge,dartToward,bridgeVertex,x,y,Dart.reverse] using hstart
    | succ i =>
      rw [hget i (by omega)]
      intro hrev
      exact (by
        have hre : (edge i).reverse = edge (i+1) := Dart.ext (hheadEdge i) hrev
        have hh : bridgeVertex x y i = bridgeVertex x y (i+2) := by
          have hh' := congrArg Dart.head hre
          rw [Dart.head_reverse, hheadEdge] at hh'
          exact hh'
        have := bridgeVertex_inj x y (by omega : i ≤ N) (by omega : i+2 ≤ N) hh
        omega)
  have hu (i j : ℕ) (hi : i+1 < l.length) (hj : j+1 < l.length)
      (h : l[i].head = l[j].head) : i = j := by
    rw [hhead, hhead] at h
    exact bridgeVertex_inj x y (by omega) (by omega) h
  have hnpa : ¬Periodic ω a := fun h ↦ hfirst ((periodic_reverse ω first).mp h)
  have hnotA (n : ℤ) : orbit ω second n ≠ a ∧ orbit ω second n ≠ a.reverse := by
    constructor
    · intro h
      exact hdistinct ⟨n, Or.inr (by simpa [a] using h)⟩
    · intro h
      exact hdistinct ⟨n, Or.inl (by simpa [a] using h)⟩
  apply exists_finite_repair_contact_of_bridge ω a b second middle hnpa hsecond hnotA hlast hclear hu
  dsimp only
  intro i hi n
  change i+1 < l.length at hi
  change l[i].head ≠ ((successor ω)^[n] a.reverse).head ∧
    l[i].head ≠ ((successor ω)^[n] second).head ∧
    l[i].head ≠ ((successor ω)^[n] second.reverse).head
  have hi' : i < N := by omega
  rw [hhead i (by omega)]
  simpa only [a, Dart.reverse_reverse] using havoid i hi' n


private theorem same_of_no_contact {ω : Config} (hnone : ∀ x, ω ∉ doubleRayContact x)
    {e f : Dart} (he : ¬Periodic ω e) (hf : ¬Periodic ω f)
    (ht : e.tail = f.tail) : SameTrajectory ω e f := by
  by_contra hd
  apply hnone e.tail
  refine ⟨e.direction, f.direction, ?_⟩
  have heq : (⟨e.tail,e.direction⟩ : Dart) = e := by cases e; rfl
  have hfq : (⟨e.tail,f.direction⟩ : Dart) = f := Dart.ext ht rfl
  rw [heq, hfq]
  exact ⟨he, hf, hd⟩

private theorem nonperiodic_after (ω : Config) {e : Dart} (h : ¬Periodic ω e) (n : ℕ) :
    ¬Periodic ω ((successor ω)^[n] e) := by
  rw [← orbit_nat_time, periodic_orbit_time_iff]
  exact h

/-- A configuration with two distinct nonperiodic trajectories admits a
finite repair giving a contact of two distinct nonperiodic trajectories.
A shortest bridge between two distinct rays has no ray at an interior
site. The first ray's last departure protects its infinite backward arm. -/
theorem exists_finite_repair_of_two_doubleRays (ω : Config)
    (hmultiple : ¬AtMostOneDoubleRay ω) :
    ∃ (s : Finset Vertex) (p : ↥s → Pairing) (x : Vertex),
      (fun z ↦ if hz : z ∈ s then p ⟨z,hz⟩ else ω z) ∈ doubleRayContact x := by
  classical
  by_cases hcontact : ∃ x, ω ∈ doubleRayContact x
  · obtain ⟨x,hx⟩ := hcontact
    exact ⟨(∅ : Finset Vertex), fun z ↦ False.elim (Finset.notMem_empty _ z.property),
      x, by simpa using hx⟩
  have hnone : ∀ x, ω ∉ doubleRayContact x := not_exists.mp hcontact
  have hpair : ∃ e f : Dart, ¬Periodic ω e ∧ ¬Periodic ω f ∧ ¬SameTrajectory ω e f := by
    unfold AtMostOneDoubleRay at hmultiple
    obtain ⟨e,he⟩ := not_forall.mp hmultiple
    obtain ⟨f,hf⟩ := not_forall.mp he
    exact ⟨e,f,(not_imp.mp hf).1,(not_imp.mp (not_imp.mp hf).2).1,
      (not_imp.mp (not_imp.mp hf).2).2⟩
  let witness (n : ℕ) := ∃ e f : Dart, ¬Periodic ω e ∧ ¬Periodic ω f ∧
    ¬SameTrajectory ω e f ∧ latticeDistance e.tail f.tail = n
  have hw : ∃ n, witness n := by
    obtain ⟨e,f,he,hf,hd⟩ := hpair
    exact ⟨_,e,f,he,hf,hd,rfl⟩
  obtain ⟨e,f,he,hf,hd,hmin⟩ := Nat.find_spec hw
  have minDist (g k : Dart) (hg : ¬Periodic ω g) (hk : ¬Periodic ω k)
      (hne : ¬SameTrajectory ω g k) : latticeDistance e.tail f.tail ≤ latticeDistance g.tail k.tail :=
    hmin.trans_le (Nat.find_min' hw ⟨g,k,hg,hk,hne,rfl⟩)
  have hN : 0 < latticeDistance e.tail f.tail := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hd (same_of_no_contact hnone he hf ((latticeDistance_eq_zero _ _).mp hz))
  obtain ⟨a,ha,hanp,hat,halast⟩ := exists_last_departure_of_nonperiodic ω e he
  have had : ¬SameTrajectory ω f a := fun h ↦ hd (ha.trans h.symm)
  let N := latticeDistance e.tail f.tail
  let v := bridgeVertex e.tail f.tail
  have hclear (i : ℕ) (hi : 0 < i) (hiN : i < N) (g : Dart) (hg : g.tail = v i) :
      Periodic ω g := by
    by_contra hgnp
    by_cases h : SameTrajectory ω e g
    · have hn : ¬SameTrajectory ω g f := fun hh ↦ hd (h.trans hh)
      have hb := minDist g f hgnp hf hn
      rw [hg, bridge_remaining _ _ _ hiN.le] at hb
      change N ≤ N-i at hb
      omega
    · have hb := minDist e g he hgnp h
      rw [hg] at hb
      have hp := bridge_prefix e.tail f.tail i
      change latticeDistance e.tail (v i) ≤ i at hp
      change N ≤ latticeDistance e.tail (v i) at hb
      omega
  have hstart : a.direction ≠ directionToward a.tail f.tail := by
    intro h
    let g := successor ω a
    have hg : ¬Periodic ω g := nonperiodic_after ω hanp 1
    have hgt : g.tail = v 1 := by
      rw [show v 1 = (dartToward e.tail f.tail).head by rfl]
      change a.head = (dartToward e.tail f.tail).head
      have heq : a = dartToward e.tail f.tail := Dart.ext hat (show a.direction = directionToward e.tail f.tail by
        simpa only [hat] using h)
      rw [heq]
    by_cases hn : N = 1
    · have hv : v 1 = f.tail := by rw [← hn]; exact bridge_target _ _
      have hh := same_of_no_contact hnone hg hf (hgt.trans hv)
      have hstep : SameTrajectory ω a g := ⟨1, Or.inl (orbit_one_time ω a)⟩
      exact had (hstep.trans hh).symm
    · exact hg (hclear 1 (by decide) (by change 0 < N at hN; omega) g hgt)
  have hav other (hrel : SameTrajectory ω f other) (hnp : ¬Periodic ω other)
      (i n : ℕ) (hiN : i < N) : v i ≠ ((successor ω)^[n] other).head := by
    intro hh
    let g := (successor ω)^[n+1] other
    have hg := nonperiodic_after ω hnp (n+1)
    have hgt : g.tail = v i := by
      simp only [g, Function.iterate_succ_apply', successor_tail]
      exact hh.symm
    by_cases hi : i = 0
    · have hp : g.tail = e.tail := by simpa [hi,v,bridgeVertex] using hgt
      have hc := same_of_no_contact hnone he hg hp.symm
      have h' : SameTrajectory ω other g := ⟨n+1, Or.inl (orbit_nat_time ω other _)⟩
      exact hd (hc.trans (hrel.trans h').symm)
    · exact hg (hclear i (by omega) hiN g hgt)
  have haavoid (i n : ℕ) (hiN : i < N) : v i ≠ ((successor ω)^[n] a).head := by
    intro hh
    by_cases hi : i = 0
    · exact halast n (by simpa [hi,v,bridgeVertex] using hh.symm)
    · let g := (successor ω)^[n+1] a
      have hgt : g.tail = v i := by
        simp only [g, Function.iterate_succ_apply', successor_tail]
        exact hh.symm
      exact (nonperiodic_after ω hanp (n+1)) (hclear i (by omega) hiN g hgt)
  have hb (i : ℕ) (hi : i < latticeDistance a.tail f.tail) (n : ℕ) :
      bridgeVertex a.tail f.tail i ≠ ((successor ω)^[n] a).head ∧
      bridgeVertex a.tail f.tail i ≠ ((successor ω)^[n] f).head ∧
      bridgeVertex a.tail f.tail i ≠ ((successor ω)^[n] f.reverse).head := by
    rw [hat] at hi ⊢
    exact ⟨haavoid i n hi, hav f (SameTrajectory.refl ω f) hf i n hi,
      hav f.reverse (SameTrajectory.reverse ω f) (fun h ↦ hf ((periodic_reverse ω f).mp h)) i n hi⟩
  have hpos : 0 < latticeDistance a.tail f.tail := by simpa only [hat] using hN
  obtain ⟨s,p,hcontact'⟩ :=
    repair_of_clear_lattice_bridge ω a f hanp hf had hpos hstart hb
  exact ⟨s,p,f.tail,hcontact'⟩

/-- Absent contact probability, almost surely there is at most one ray. -/
theorem ae_atMostOne_of_null_contact (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hnull : iidLaw q hq (doubleRayContact 0) = 0) :
    ∀ᵐ ω ∂iidLaw q hq, AtMostOneDoubleRay ω :=
  ae_atMostOne_of_null_contact_of_finite_repair q hq hnull exists_finite_repair_of_two_doubleRays


/-- A pointwise lower count on a measurable event bounds the sum of
the witness probabilities. The count is over candidate pairs. -/
theorem sum_measure_ge_card_mul_of_witness_count {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset I) (good : Set Ω) (hgood : MeasurableSet good)
    (witness : I → Set Ω) (hm : ∀ i ∈ S, MeasurableSet (witness i))
    {c : ℝ≥0∞}
    (hcount : ∀ ω ∈ good,
      c ≤ ∑ i ∈ S, (witness i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) :
    c * μ good ≤ ∑ i ∈ S, μ (witness i) := by
  rw [← lintegral_indicator_const hgood]
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ S, (witness i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ good
      · simpa only [Set.indicator_of_mem hw] using hcount ω hw
      · rw [Set.indicator_of_notMem hw]
        exact zero_le
    _ = _ := by
      rw [lintegral_finsetSum S (fun i hi ↦ measurable_const.indicator (hm i hi))]
      exact Finset.sum_congr rfl (fun i hi ↦ lintegral_indicator_fun_one (hm i hi))

/-- Combining the lower witness count and its event probability contradicts
the uniform decay of two-switch completions at distant sites. -/
theorem no_uniform_density_twoSwitches
    (q : ℝ) (hq : 0 < q ∧ q < 1) (pairs : ℕ → Finset (Vertex × Vertex))
    (good : ℕ → Set Config) (witness : ℕ → (Vertex × Vertex) → Set Config)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) {δ ρ : ℝ≥0∞}
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hpair : ∀ n xy, xy ∈ pairs n → xy.1 ≠ xy.2)
    (hw : ∀ n xy, xy ∈ pairs n → witness n xy ⊆ {ω | ∃ p p' : Pairing,
      Surgery.switch (Surgery.switch ω xy.1 p) xy.2 p' ∈ largeCircuitAt xy.1 (r n)})
    (hgood : ∀ᶠ n in atTop, MeasurableSet (good n) ∧ (pairs n).Nonempty ∧
      δ ≤ iidLaw q hq (good n) ∧
      (∀ xy ∈ pairs n, MeasurableSet (witness n xy)) ∧
      ∀ ω ∈ good n, ((pairs n).card : ℝ≥0∞) * ρ ≤
        ∑ xy ∈ pairs n, (witness n xy).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) : False := by
  have ha := eventually_no_positive_density_twoSwitches q hq pairs r hr witness
    (ENNReal.mul_pos hρ.ne' hδ.ne') hpair hw
  have hfalse : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [ha, hgood] with n hu ⟨hm, hn, hprob, hm', hc⟩
    have hl := sum_measure_ge_card_mul_of_witness_count (iidLaw q hq)
      (pairs n) (good n) hm (witness n) hm' hc
    rw [← mul_assoc] at hu
    exact (not_lt_of_ge ((mul_le_mul' le_rfl hprob).trans hl)) (hu hn)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hfalse
  exact hn n le_rfl


private theorem orbit_ne_reverse_at (ω : Config) (e : Dart) (n : ℤ) :
    orbit ω e n ≠ e.reverse := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, orbit_nat_time]
    exact iterate_ne_reverse ω n e
  | negSucc n =>
    intro h
    apply iterate_ne_reverse ω (n+1) e.reverse
    rw [Dart.reverse_reverse, ← orbit_nat_time, ← h, orbit_add_time]
    rw [show ((n+1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, orbit_zero_time]

private theorem orbit_ne_bondReverse_at (ω : Config) (e : Dart) (i j : ℤ) :
    orbit ω e i ≠ (orbit ω e j).reverse := by
  intro h
  apply orbit_ne_reverse_at ω (orbit ω e j) (i-j)
  rw [orbit_add_time, sub_add_cancel, h]

private theorem sameTrajectory_pairAtTail (ω : Config) (e : Dart) :
    SameTrajectory ω e (pairAtTail ω e) := by
  refine ⟨-1, Or.inr ?_⟩
  simp only [orbit, zpow_neg_one]
  rfl

private theorem mate_port_dichotomy (p : Pairing) (d e f : Direction) :
    d ≠ f → d ≠ p.mate f → e ≠ f → e ≠ p.mate f → e = d ∨ e = p.mate d := by
  cases p <;> cases d <;> cases e <;> cases f <;> decide

/-- An oriented trajectory uses at most one outgoing dart at a contact
between distinct double rays. The other ray uses the other two ports. -/
theorem orbit_visit_unique_at_doubleRayContact (ω : Config) (x : Vertex) (e : Dart)
    (hx : ω ∈ doubleRayContact x) {i j : ℤ}
    (hi : (orbit ω e i).tail = x) (hj : (orbit ω e j).tail = x) :
    orbit ω e i = orbit ω e j := by
  let a := orbit ω e i
  let b := orbit ω e j
  have hab : SameTrajectory ω a b :=
    (SameTrajectory.time ω e i).symm.trans (SameTrajectory.time ω e j)
  obtain ⟨d,f,_,_,hdf⟩ := hx
  obtain ⟨c,hct,hac⟩ : ∃ c : Dart, c.tail = x ∧ ¬SameTrajectory ω a c := by
    by_cases h : SameTrajectory ω a ⟨x,d⟩
    · exact ⟨⟨x,f⟩,rfl, fun hh ↦ hdf (h.symm.trans hh)⟩
    · exact ⟨⟨x,d⟩,rfl,h⟩
  have hbc : ¬SameTrajectory ω b c := fun h ↦ hac (hab.trans h)
  have hports (u : Dart) (hu : u.tail = x) (h : ¬SameTrajectory ω u c) :
      u.direction ≠ c.direction ∧ u.direction ≠ (ω x).mate c.direction := by
    constructor
    · intro hh
      have heq : u = c := Dart.ext (hu.trans hct.symm) hh
      exact h (heq ▸ SameTrajectory.refl ω u)
    · intro hh
      have heq : u = pairAtTail ω c := Dart.ext (hu.trans hct.symm) (by
        change u.direction = (ω c.tail).mate c.direction
        rwa [hct])
      exact h (heq.symm ▸ (sameTrajectory_pairAtTail ω c).symm)
  have ha := hports a hi hac
  have hb := hports b hj hbc
  rcases mate_port_dichotomy (ω x) a.direction b.direction c.direction
    ha.1 ha.2 hb.1 hb.2 with heq | heq
  · exact Dart.ext (hi.trans hj.symm) heq.symm
  · exfalso
    have hb' : b = pairAtTail ω a := Dart.ext (hj.trans hi.symm) (by
      change b.direction = (ω a.tail).mate a.direction
      change a.tail = x at hi
      rwa [hi])
    have hr : orbit ω e (-1 + i) = b.reverse := by
      rw [← orbit_add_time, show orbit ω e i = a by rfl, hb']
      simp only [orbit, zpow_neg_one]
      rfl
    exact orbit_ne_bondReverse_at ω e (-1+i) j hr

/-- Every nonperiodic oriented orbit visits a contact at most once. -/
theorem forward_visit_index_unique_at_doubleRayContact (ω : Config) (x : Vertex) (e : Dart)
    (hnp : ¬Periodic ω e) (hx : ω ∈ doubleRayContact x) {i j : ℕ}
    (hi : ((successor ω)^[i] e).tail = x) (hj : ((successor ω)^[j] e).tail = x) : i = j := by
  apply nonperiodic_forward_injective hnp
  change (successor ω)^[i] e = (successor ω)^[j] e
  rw [← orbit_nat_time, ← orbit_nat_time]
  exact orbit_visit_unique_at_doubleRayContact ω x e hx
    (by rwa [orbit_nat_time]) (by rwa [orbit_nat_time])


private theorem forward_pairing_turn_ne_of_distinct
    (ω : Config) (a b : Dart) (n : ℕ)
    (ht : ((successor ω)^[n] a).head = b.tail)
    (hne : ¬SameTrajectory ω a b) :
    ((successor ω)^[n] a).direction.opposite ≠ b.direction := by
  intro h
  have he : ((successor ω)^[n] a).reverse = b := Dart.ext ht h
  apply hne
  refine ⟨n, Or.inr ?_⟩
  rw [orbit_nat_time, ← he, Dart.reverse_reverse]

private theorem paired_prefix_replays
    (ω : Config) {x y : Vertex} (p q : Pairing) (e : Dart)
    (hne : ¬Periodic ω e) (hx : ω ∈ doubleRayContact x) (hy : ω ∈ doubleRayContact y)
    {m : ℕ} (hstart : e.tail = x) (hend : ((successor ω)^[m] e).tail = y)
    (ω' : Config) (hswitch : ω' = Surgery.switch (Surgery.switch ω x p) y q)
    (t : ℕ) (ht : t < m) :
    (successor ω')^[t] e = (successor ω)^[t] e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    let d := (successor ω)^[t] e
    have ha : d.head ≠ x := by
      intro hc
      have hu := forward_visit_index_unique_at_doubleRayContact ω x e hne hx
        (i := 0) (j := t+1) hstart
        (by rw [Function.iterate_succ_apply', successor_tail]; exact hc)
      omega
    have hb : d.head ≠ y := by
      intro hc
      have hu := forward_visit_index_unique_at_doubleRayContact ω y e hne hy
        (i := m) (j := t+1) hend
        (by rw [Function.iterate_succ_apply', successor_tail]; exact hc)
      omega
    rw [hswitch, Surgery.successor_switch_eq_of_ne _ _ _ _ hb,
      Surgery.successor_switch_eq_of_ne _ _ _ _ ha]

/-- When each of the same two distinct rays visits both contacts, two
switches close the intervening segments. The two segments can leave
and reenter the local box. -/
theorem exists_twoSwitches_largeCircuitAt_of_orbit_segments
    (ω : Config) {x y : Vertex} {r : ℕ} (hfar : y ∉ square x r)
    (e f : Dart) (hne : ¬SameTrajectory ω e f)
    (he : ¬Periodic ω e) (hf : ¬Periodic ω f)
    (hx : ω ∈ doubleRayContact x) (hy : ω ∈ doubleRayContact y)
    (hex : e.tail = x) (hfy : f.tail = y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hey : ((successor ω)^[m] e).tail = y) (hfx : ((successor ω)^[n] f).tail = x) :
    ∃ p q : Pairing, Surgery.switch (Surgery.switch ω x p) y q ∈ largeCircuitAt x r := by
  have hxy : x ≠ y := by
    intro h
    apply hfar
    rw [← h]
    simp only [mem_square]
    omega
  let eEnd := (successor ω)^[m-1] e
  let fEnd := (successor ω)^[n-1] f
  have heh : eEnd.head = y := by
    rw [show m = (m-1)+1 by omega, Function.iterate_succ_apply', successor_tail] at hey
    exact hey
  have hfh : fEnd.head = x := by
    rw [show n = (n-1)+1 by omega, Function.iterate_succ_apply', successor_tail] at hfx
    exact hfx
  have hePort : eEnd.direction.opposite ≠ f.direction :=
    forward_pairing_turn_ne_of_distinct ω e f (m-1) (heh.trans hfy.symm) hne
  have hfPort : fEnd.direction.opposite ≠ e.direction :=
    forward_pairing_turn_ne_of_distinct ω f e (n-1) (hfh.trans hex.symm) (fun h ↦ hne h.symm)
  let p := Surgery.pairingFor fEnd.direction.opposite e.direction
  let q := Surgery.pairingFor eEnd.direction.opposite f.direction
  let ω' := Surgery.switch (Surgery.switch ω x p) y q
  refine ⟨p,q,?_⟩
  have hspanE : (successor ω')^[m] e = f := by
    rw [show m = (m-1)+1 by omega, Function.iterate_succ_apply',
      paired_prefix_replays ω p q e he hx hy hex hey ω' rfl (m-1) (by omega)]
    exact Surgery.successor_switch_at _ _ _ _ _ heh hfy (Surgery.pairingFor_mate hePort)
  have hspanF : (successor ω')^[n] f = e := by
    rw [show n = (n-1)+1 by omega, Function.iterate_succ_apply',
      paired_prefix_replays ω q p f hf hy hx hfy hfx ω' (Surgery.switch_comm _ hxy _ _) (n-1) (by omega)]
    change successor ω' fEnd = e
    rw [show ω' = Surgery.switch (Surgery.switch ω y q) x p from Surgery.switch_comm _ hxy _ _]
    exact Surgery.successor_switch_at _ _ _ _ _ hfh hex (Surgery.pairingFor_mate hfPort)
  refine Set.mem_iUnion.mpr ⟨e.direction, ?_⟩
  change ω' ∈ largeCircuitEvent (Dart.mk x e.direction) x r
  rw [show Dart.mk x e.direction = e from Dart.ext hex.symm rfl]
  refine ⟨⟨n+m, by omega, by rw [Function.iterate_add_apply, hspanE, hspanF]⟩, ⟨m,?_⟩⟩
  rw [hspanE, hfy]
  exact hfar


private theorem sameTrajectory_periodic_iff {ω : Config} {a b : Dart}
    (h : SameTrajectory ω a b) : Periodic ω a ↔ Periodic ω b := by
  obtain ⟨n, hn | hn⟩ := h
  · rw [← hn, periodic_orbit_time_iff]
  · have he := periodic_orbit_time_iff ω a n
    rwa [hn, periodic_reverse, iff_comm] at he

private theorem orbit_pairAtTail_reverse_time (ω : Config) (e : Dart) (n : ℤ) :
    orbit ω (pairAtTail ω e) (-n) = pairAtTail ω (orbit ω e n) := by
  have hp (d : Dart) : pairAtTail ω d = successor ω d.reverse := by
    rw [← orbit_one_time]
    change pairAtTail ω d = successor ω d.reverse
    rw [show successor ω d.reverse = pairAtTail ω d.reverse.reverse by rfl, Dart.reverse_reverse]
  rw [hp, hp, ← orbit_one_time, ← orbit_one_time, orbit_reverse_time, orbit_add_time, orbit_add_time,
    add_comm]

private theorem exists_forward_visit_of_sameTrajectory {ω : Config} {a b : Dart}
    (hs : SameTrajectory ω a b) (hne : a.tail ≠ b.tail) :
    ∃ e : Dart, e.tail = a.tail ∧ SameTrajectory ω a e ∧
      ∃ n : ℕ, 0 < n ∧ ((successor ω)^[n] e).tail = b.tail := by
  have htime : ∃ k : ℤ, (orbit ω a k).tail = b.tail := by
    obtain ⟨k,h | h⟩ := hs
    · exact ⟨k, congrArg Dart.tail h⟩
    · refine ⟨1+k, ?_⟩
      rw [← orbit_add_time, h, orbit_one_time, successor_tail, Dart.head_reverse]
  obtain ⟨k,hk⟩ := htime
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, orbit_zero_time] at hk
    exact hne hk
  by_cases hkpos : 0 ≤ k
  · have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos
    refine ⟨a,rfl,SameTrajectory.refl ω a,k.toNat,by omega,?_⟩
    rw [← orbit_nat_time, he]
    exact hk
  · have hneg : (0 : ℤ) ≤ -k := by omega
    have he : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hneg
    refine ⟨pairAtTail ω a,rfl,sameTrajectory_pairAtTail ω a,(-k).toNat,by omega,?_⟩
    rw [← orbit_nat_time, he, orbit_pairAtTail_reverse_time]
    exact hk

/-- The two rays at the first site recur at the second site in the same
physical trajectory classes. Reversing local orientation when needed
gives the two opposing segments for the switch. -/
theorem exists_twoSwitches_largeCircuitAt_of_sharedRays
    (ω : Config) {x y : Vertex} {r : ℕ} (hfar : y ∉ square x r)
    (aₓ aᵧ bₓ bᵧ : Dart)
    (haₓ : aₓ.tail = x) (haᵧ : aᵧ.tail = y)
    (hbₓ : bₓ.tail = x) (hbᵧ : bᵧ.tail = y)
    (hA : SameTrajectory ω aₓ aᵧ) (hB : SameTrajectory ω bₓ bᵧ)
    (hsep : ¬SameTrajectory ω aₓ bₓ) (ha : ¬Periodic ω aₓ) (hb : ¬Periodic ω bₓ)
    (hx : ω ∈ doubleRayContact x) (hy : ω ∈ doubleRayContact y) :
    ∃ p q : Pairing, Surgery.switch (Surgery.switch ω x p) y q ∈ largeCircuitAt x r := by
  have hxy : x ≠ y := by
    intro h
    apply hfar
    rw [← h]
    simp only [mem_square]
    omega
  obtain ⟨e,he,hAe,m,hm,heY⟩ :=
    exists_forward_visit_of_sameTrajectory hA (by simpa only [haₓ,haᵧ] using hxy)
  obtain ⟨f,hf,hBf,n,hn,hfX⟩ :=
    exists_forward_visit_of_sameTrajectory hB.symm (by simpa only [hbₓ,hbᵧ] using hxy.symm)
  have hBf' := hB.trans hBf
  have hef : ¬SameTrajectory ω e f := fun h ↦ hsep (hAe.trans (h.trans hBf'.symm))
  exact exists_twoSwitches_largeCircuitAt_of_orbit_segments ω hfar e f hef
    (fun h ↦ ha ((sameTrajectory_periodic_iff hAe).mpr h))
    (fun h ↦ hb ((sameTrajectory_periodic_iff hBf').mpr h)) hx hy
    (he.trans haₓ) (hf.trans hbᵧ) hm hn (heY.trans haᵧ) (hfX.trans hbₓ)


private theorem orbit_neg_nat_time (ω : Config) (e : Dart) (n : ℕ) :
    orbit ω e (-(n : ℤ)) = ((successor ω).symm)^[n] e := by
  simp only [orbit, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]

private theorem exists_cutStub_trace_of_backward_exit {inside : Finset Vertex}
    (ω : Config) (e : Dart) (hinside : e.tail ∈ inside)
    (hOut : ∃ n : ℕ, (orbit ω e (-(n : ℤ))).tail ∉ inside) :
    ∃ a : CutStub inside, e ∈ a.trace ω := by
  classical
  let back (n : ℕ) := orbit ω e (-(n : ℤ))
  let k := Nat.find hOut
  have hk : (back k).tail ∉ inside := Nat.find_spec hOut
  have hkpos : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    exact hk (by simpa only [hk0, back, Nat.cast_zero, neg_zero, orbit_zero_time] using hinside)
  have hstep (j : ℕ) (hj : j ≤ k) :
      (successor ω)^[j] (back k) = back (k-j) := by
    rw [← orbit_nat_time]
    simp only [back, orbit_add_time]
    congr 1
    omega
  have hhead (j : ℕ) (hj : j < k) : ((successor ω)^[j] (back k)).head ∈ inside := by
    rw [← successor_tail, ← Function.iterate_succ_apply' (successor ω), hstep _ (by omega)]
    exact not_not.mp (Nat.find_min hOut (show k-(j+1) < k by omega))
  let a : CutStub inside := ⟨back k, hhead 0 hkpos, hk⟩
  have hkexit : k ≤ a.exitIndex ω := by
    by_contra! h
    exact a.head_exitIndex ω (hhead _ h)
  have hj : k < (a.trace ω).length := by rw [a.trace_length]; omega
  have hget := a.trace_getElem ω k hj
  rw [show a.dart = back k by rfl, hstep _ le_rfl, Nat.sub_self] at hget
  have hm := List.getElem_mem (l := a.trace ω) (n := k) hj
  rw [hget, show back 0 = e by simp [back, orbit_zero_time]] at hm
  exact ⟨a,hm⟩

/-- Every outgoing visit of a double ray inside a finite set belongs to
a terminal traversal. Locate its last entry by tracing backwards to
the first exterior tail. -/
theorem exists_cutStub_trace_of_nonperiodic {inside : Finset Vertex} (ω : Config) (e : Dart)
    (he : ¬Periodic ω e) (hinside : e.tail ∈ inside) :
    ∃ a : CutStub inside, e ∈ a.trace ω := by
  classical
  let back (n : ℕ) := orbit ω e (-(n : ℤ))
  have hinj : Function.Injective back := by
    intro m n h
    have hr : ¬Periodic ω e.reverse := fun h ↦ he ((periodic_reverse ω e).mp h)
    apply nonperiodic_forward_injective hr
    change back m = back n at h
    simp only [back, orbit_neg_nat_time, backwardOrbit_reverse] at h
    simpa only [Dart.reverse_reverse] using congrArg Dart.reverse h
  have hOut : ∃ n, (back n).tail ∉ inside := by
    by_contra! h
    have hfin := (finite_darts_of_tails inside).preimage hinj.injOn
    have hu : (back ⁻¹' {d : Dart | d.tail ∈ inside}) = Set.univ :=
      Set.eq_univ_of_forall h
    exact Set.infinite_univ (hu ▸ hfin)
  exact exists_cutStub_trace_of_backward_exit ω e hinside hOut

/-- Visits on the same directed terminal trace lie on the same trajectory. -/
theorem sameTrajectory_of_mem_cutStub_trace {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) {e f : Dart}
    (he : e ∈ stub.trace ω) (hf : f ∈ stub.trace ω) : SameTrajectory ω e f := by
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j,hj,hfj⟩ := List.mem_iff_getElem.mp hf
  rw [stub.trace_getElem ω i hi, ← orbit_nat_time] at hei
  rw [stub.trace_getElem ω j hj, ← orbit_nat_time] at hfj
  exact (show SameTrajectory ω stub.dart e from ⟨i, Or.inl hei⟩).symm.trans
    ⟨j, Or.inl hfj⟩

/-- A contact realized on the same two terminal traces at two separated
sites provides a usable fixed-site two-switch witness. -/
theorem twoSwitch_witness_of_common_terminal_traces {inside : Finset Vertex}
    (ω : Config) (A B : CutStub inside) {x y : Vertex} {r : ℕ}
    (hfar : y ∉ square x r) (hx : ω ∈ doubleRayContact x) (hy : ω ∈ doubleRayContact y)
    (aₓ aᵧ bₓ bᵧ : Dart)
    (hax : aₓ ∈ A.trace ω ∧ aₓ.tail = x) (hay : aᵧ ∈ A.trace ω ∧ aᵧ.tail = y)
    (hbx : bₓ ∈ B.trace ω ∧ bₓ.tail = x) (hby : bᵧ ∈ B.trace ω ∧ bᵧ.tail = y)
    (hsep : ¬SameTrajectory ω aₓ bₓ) (ha : ¬Periodic ω aₓ) (hb : ¬Periodic ω bₓ) :
    ∃ p q : Pairing, Surgery.switch (Surgery.switch ω x p) y q ∈ largeCircuitAt x r :=
  exists_twoSwitches_largeCircuitAt_of_sharedRays ω hfar aₓ aᵧ bₓ bᵧ
    hax.2 hay.2 hbx.2 hby.2
    (sameTrajectory_of_mem_cutStub_trace ω A hax.1 hay.1)
    (sameTrajectory_of_mem_cutStub_trace ω B hbx.1 hby.1)
    hsep ha hb hx hy


private theorem head_mem_enlarged_square {r : ℕ} (e : Dart)
    (he : e.tail ∈ square 0 r) : e.head ∈ square 0 (r+1) := by
  rw [← Geometry.supRadius_le_iff_mem_square] at he ⊢
  exact (Geometry.supRadius_step 0 e).trans (by push_cast; omega)

private theorem terminal_mem_square_eightfold (r : ℕ) (hr : 0 < r) (ω : Config)
    (a : CutStub (square 0 (4*r))) {d : Dart} (hd : d ∈ a.trace ω) :
    d.tail ∈ square 0 (8*r) ∧ d.head ∈ square 0 (8*r) := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hd
  rw [a.trace_getElem ω j hj] at h
  subst d
  have hj' : j ≤ a.exitIndex ω := by
    rw [a.trace_length] at hj
    omega
  have hmono : square 0 (4*r+1) ⊆ square 0 (8*r) := square_mono 0 (by omega)
  constructor
  · apply hmono
    by_cases h0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply]
      have h := head_mem_enlarged_square a.dart.reverse a.head_inside
      simpa only [Dart.head_reverse] using h
    · exact square_mono 0 (Nat.le_succ _) (Surgery.CutStub.iterate_tail_inside a ω j
        (Nat.pos_of_ne_zero h0) hj')
  · apply hmono
    by_cases hlt : j < a.exitIndex ω
    · exact square_mono 0 (Nat.le_succ _) (a.head_before_exitIndex ω hlt)
    · apply head_mem_enlarged_square
      exact Surgery.CutStub.iterate_tail_inside a ω j (by
        have := a.exitIndex_pos ω
        omega) hj'

private noncomputable def contactTerminalStarts (r : ℕ) (ω : Config) :
    Finset (CutStub (square 0 (4*r))) := by
  classical
  exact Finset.univ.filter fun a ↦ LocalCounts.spanTest (squarePoints 0 (8*r)) r (a.trace ω)

private theorem contactTerminalTrace_admissible (r : ℕ) (hr : 0 < r) (ω : Config)
    (a : CutStub (square 0 (4*r)))
    (hs : LocalCounts.spanTest (squarePoints 0 (8*r)) r (a.trace ω)) :
    TraceSegment.admissible ω (squarePoints 0 (8*r)) r (a.trace ω) := by
  refine ⟨?_, a.trace_bond_nodup ω, a.trace_follows ω, 0,1, by norm_num,by norm_num,
    ?_, ?_, ?_⟩
  · intro hempty
    have h := a.trace_length ω
    rw [hempty] at h
    simp at h
  · intro j
    simp only [TraceSegment.lower, TraceSegment.upper, ite_self, zero_lt_one]
  · rintro p ⟨j,t,ht,hpoint⟩
    let d := (a.trace ω).get j
    have hd : d ∈ a.trace ω := List.get_mem _ _
    obtain ⟨hdt,hdh⟩ := terminal_mem_square_eightfold r hr ω a hd
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [TraceSegment.lower, TraceSegment.upper, ite_self] using ht
    rw [← hpoint]
    exact Geometry.dart_point_mem_squarePoints _ _ _ hdt hdh ht'
  · obtain ⟨p,hp,q,hq,hle⟩ := hs
    exact ⟨p, Geometry.tracePoints_subset_untrimmed _ _ hp,
      q, Geometry.tracePoints_subset_untrimmed _ _ hq, hle⟩

private theorem contactTerminalStarts_card_le_square (r : ℕ) (hr : 0 < r) (ω : Config) :
    (contactTerminalStarts r ω).card ≤
      2 * packingNumber ω (square 0 (8*r+1)) (squarePoints 0 (8*r)) (r : ℝ) := by
  classical
  have hwin (a : CutStub (square 0 (4*r))) (d : Dart) (hd : d ∈ a.trace ω) :
      d ∈ windowDarts (square 0 (8*r+1)) := by
    obtain ⟨ht,hh⟩ := terminal_mem_square_eightfold r hr ω a hd
    exact (mem_windowDarts _ _).mpr ⟨square_mono 0 (Nat.le_succ _) ht,
      square_mono 0 (Nat.le_succ _) hh⟩
  have hadm (a : CutStub (square 0 (4*r))) (ha : a ∈ contactTerminalStarts r ω) :
      TraceSegment.admissible ω (squarePoints 0 (8*r)) (r : ℝ) (a.trace ω) := by
    unfold contactTerminalStarts at ha
    exact contactTerminalTrace_admissible r hr ω a (Finset.mem_filter.mp ha).2
  exact Surgery.oriented_terminal_count_le_two_mul_packing ω (contactTerminalStarts r ω)
    (fun a ↦ a.trace ω) (square 0 (8*r+1)) (squarePoints 0 (8*r)) (r : ℝ)
    (fun _ _ _ hd ↦ hd) (fun a _ ↦ hwin a) hadm

private theorem contactTerminalStarts_card_le (i : ℕ) (ω : Config) :
    (contactTerminalStarts (2^i) ω).card ≤ 2 * scalePacking ω i := by
  have hr : 0 < (2 : ℕ)^i := pow_pos (by decide) _
  have h := contactTerminalStarts_card_le_square (2^i) hr ω
  simpa only [scalePacking, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem first_dart_mem_cutStub_trace {inside : Finset Vertex} (ω : Config) (a : CutStub inside) :
    a.dart ∈ a.trace ω := by
  refine List.mem_iff_getElem.mpr ⟨0, by simp, ?_⟩
  rw [a.trace_getElem, Function.iterate_zero_apply]

private theorem starts_of_inner_visit (r : ℕ) (hr : 0 < r) (ω : Config)
    (a : CutStub (square 0 (4*r))) {e : Dart}
    (he : e ∈ a.trace ω) (hin : e.tail ∈ square 0 r) : a ∈ contactTerminalStarts r ω := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  let p := Vertex.toPoint a.dart.tail
  let q := Vertex.toPoint e.tail
  have h_a := first_dart_mem_cutStub_trace ω a
  have hpoint (d : Dart) (hd : d ∈ a.trace ω) :
      Vertex.toPoint d.tail ∈ LocalCounts.tracePoints (squarePoints 0 (8*r)) (a.trace ω) := by
    have hzero : d.point 0 = Vertex.toPoint d.tail := by simp [Dart.point]
    obtain ⟨ht,hh⟩ := terminal_mem_square_eightfold r hr ω a hd
    exact ⟨hzero ▸ Geometry.dart_point_mem_squarePoints 0 (8*r) d ht hh
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num), d,hd,0,by norm_num,hzero⟩
  refine ⟨p,hpoint a.dart h_a,q,hpoint e he,?_⟩
  have hsep : (r : ℤ) ≤ Geometry.supRadius e.tail a.dart.tail := by
    by_contra! h
    have hnear := (Geometry.supRadius_le_iff_mem_square e.tail a.dart.tail r).mp h.le
    have hbad := a.tail_outside
    simp only [mem_square, Prod.fst_zero, Prod.snd_zero] at hnear hin hbad
    omega
  exact (show (r : ℝ) ≤ (Geometry.supRadius e.tail a.dart.tail : ℝ) from
    by exact_mod_cast hsep).trans (Geometry.cast_supRadius_le_euclideanDistance e.tail a.dart.tail)

private theorem contact_has_terminal_labels (r : ℕ) (hr : 0 < r) (ω : Config)
    {x : Vertex} (hx : x ∈ square 0 r) (hc : ω ∈ doubleRayContact x) :
    ∃ A ∈ contactTerminalStarts r ω, ∃ B ∈ contactTerminalStarts r ω, ∃ a b : Dart,
      a ∈ A.trace ω ∧ a.tail = x ∧ b ∈ B.trace ω ∧ b.tail = x ∧
        ¬Periodic ω a ∧ ¬Periodic ω b ∧ ¬SameTrajectory ω a b := by
  obtain ⟨a,b,ha,hb,hsep⟩ := hc
  have hlarge : x ∈ square 0 (4*r) := square_mono 0 (by omega) hx
  obtain ⟨A,hA⟩ := exists_cutStub_trace_of_nonperiodic ω (⟨x,a⟩ : Dart) ha hlarge
  obtain ⟨B,hB⟩ := exists_cutStub_trace_of_nonperiodic ω (⟨x,b⟩ : Dart) hb hlarge
  exact ⟨A,starts_of_inner_visit r hr ω A hA hx,B,starts_of_inner_visit r hr ω B hB hx,
    ⟨x,a⟩,⟨x,b⟩,hA,rfl,hB,rfl,ha,hb,hsep⟩


private noncomputable def contactsIn (r : ℕ) (ω : Config) : Finset Vertex := by
  classical
  exact (square 0 r).filter fun x ↦ ω ∈ doubleRayContact x

private def createsLargeCircuit (r : ℕ) (xy : Vertex × Vertex) : Set Config :=
  {ω | ∃ p q : Pairing, Surgery.switch (Surgery.switch ω xy.1 p) xy.2 q ∈ largeCircuitAt xy.1 r}

private theorem measurableSet_createsLargeCircuit (r : ℕ) (xy : Vertex × Vertex) :
    MeasurableSet (createsLargeCircuit r xy) := by
  have hswitch (x : Vertex) (p : Pairing) :
      Measurable (fun ω : Config ↦ Surgery.switch ω x p) := by
    apply Measurable.of_eval
    intro y
    by_cases h : y = x
    · subst y
      simpa only [Surgery.switch_at] using
        (measurable_const : Measurable (fun _ : Config ↦ p))
    · simpa only [Surgery.switch_eq_of_ne _ _ _ _ h] using measurable_pi_apply y
  have h :
      createsLargeCircuit r xy = ⋃ p : Pairing, ⋃ q : Pairing,
      (fun ω ↦ Surgery.switch (Surgery.switch ω xy.1 p) xy.2 q) ⁻¹' largeCircuitAt xy.1 r := by
    ext ω
    simp [createsLargeCircuit]
  rw [h]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦
    (measurableSet_largeCircuitAt xy.1 r).preimage ((hswitch xy.2 q).comp (hswitch xy.1 p))

private noncomputable def usableContactPairs (r R : ℕ) (ω : Config) :
    Finset (Vertex × Vertex) := by
  classical
  exact ((square 0 r) ×ˢ (square 0 r)).filter fun xy ↦ xy.1 ≠ xy.2 ∧
    ω ∈ createsLargeCircuit R xy

private theorem rank_count_same_terminal (ω : Config) (r m R : ℕ) (hr : 0 < r)
    (hcontact : (contactsIn r ω).Nonempty)
    (hsize : (contactTerminalStarts r ω).card^2 * m ≤ (contactsIn r ω).card) :
    m * (m - (2*R+1)^2) ≤ (usableContactPairs r R ω).card := by
  classical
  let S := contactsIn r ω
  let T := contactTerminalStarts r ω
  have hlabels : ∀ x ∈ S, ∃ A ∈ T, ∃ B ∈ T, ∃ a b : Dart,
      a ∈ A.trace ω ∧ a.tail = x ∧ b ∈ B.trace ω ∧ b.tail = x ∧
        ¬Periodic ω a ∧ ¬Periodic ω b ∧ ¬SameTrajectory ω a b := by
    intro x hx
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hx
    exact contact_has_terminal_labels r hr ω hs hc
  choose A hA B hB a b hab using hlabels
  obtain ⟨x₀,hx₀⟩ := hcontact
  let label (x : Vertex) := if hx : x ∈ S then (A x hx, B x hx) else (A x₀ hx₀,B x₀ hx₀)
  have hlabel (x : Vertex) (hx : x ∈ S) : label x = (A x hx,B x hx) := by simp [label,hx]
  have hmap (x : Vertex) (hx : x ∈ S) : label x ∈ T ×ˢ T := by
    rw [hlabel x hx, Finset.mem_product]
    exact ⟨hA x hx,hB x hx⟩
  obtain ⟨pair, _, hm, hfar⟩ := exists_tracePair_many_distantContacts S T
    ⟨A x₀ hx₀, hA x₀ hx₀⟩ label hmap (m := m) (r := R) hsize
  let shared := S.filter fun x ↦ label x = pair
  refine hfar.trans (Finset.card_le_card ?_)
  intro xy hxy
  have hh := (Finset.mem_filter.mp hxy).1
  obtain ⟨hus,hvs⟩ := Finset.mem_product.mp hh
  obtain ⟨hu,huTag⟩ := Finset.mem_filter.mp hus
  obtain ⟨hv,hvTag⟩ := Finset.mem_filter.mp hvs
  obtain ⟨hux,huc⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvx,hvc⟩ := Finset.mem_filter.mp hv
  have hfirst : A xy.1 hu = A xy.2 hv := congrArg Prod.fst
    ((hlabel xy.1 hu).symm.trans (huTag.trans (hvTag.symm.trans (hlabel xy.2 hv))))
  have hsecond : B xy.1 hu = B xy.2 hv := congrArg Prod.snd
    ((hlabel xy.1 hu).symm.trans (huTag.trans (hvTag.symm.trans (hlabel xy.2 hv))))
  obtain ⟨hax,hxt,hbx,hxb,hanp,hbnp,hsep⟩ := hab xy.1 hu
  obtain ⟨hay,hyt,hby,hyb,_,_,_⟩ := hab xy.2 hv
  have hw := twoSwitch_witness_of_common_terminal_traces ω (A xy.1 hu) (B xy.1 hu)
    (Finset.mem_filter.mp hxy).2 huc hvc (a xy.1 hu) (a xy.2 hv)
    (b xy.1 hu) (b xy.2 hv) ⟨hax,hxt⟩ ⟨hfirst.symm ▸ hay,hyt⟩
    ⟨hbx,hxb⟩ ⟨hsecond.symm ▸ hby,hyb⟩ hsep hanp hbnp
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hux,hvx⟩,
    farContactPairs_distinct shared R hxy, hw⟩


/-- A class with roughly r²/D contacts has a uniform fraction of the
candidate ordered pairs at separation exceeding r/(8D). -/
private theorem distant_pair_fraction (r D : ℕ) (hD : 0 < D) (hr : 4*D ≤ r) :
    (((square 0 r) ×ˢ (square 0 r)).card : ℝ) / (648 * (D : ℝ)^2) ≤
      ((r^2 / D * (r^2 / D - (2 * (r / (8*D)) + 1)^2) : ℕ) : ℝ) := by
  let m := r^2/D
  let R := r/(8*D)
  let near := (2*R+1)^2
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hr' : 4 * (D : ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1 : ℝ) ≤ r := by linarith
  have hmNat : r^2 ≤ 2*D*m := by
    have hqr := Nat.mod_add_div (r^2) D
    change r^2 % D + D*m = r^2 at hqr
    have hrem := Nat.mod_lt (r^2) hD
    have hrNat : 2*D ≤ r^2 := by
      calc
        2*D ≤ r := by omega
        _ ≤ _ := by
          have h : 1 ≤ r := by omega
          simpa only [pow_two, one_mul] using (Nat.mul_le_mul_right r h)
    have hd : D ≤ D*m := by omega
    have he : 2*D*m = (D*m)+(D*m) := by ring
    omega
  have hm' : (r : ℝ)^2 ≤ 2*D*(m : ℝ) := by exact_mod_cast hmNat
  have hR : (R : ℝ) * (8*D) ≤ r := by exact_mod_cast Nat.div_mul_le_self r (8*D)
  have hscaled : (2*(D : ℝ))*(2*(R : ℝ)+1) ≤ r := by nlinarith only [hR,hr']
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2*(D : ℝ))*(2*(R : ℝ)+1)) hscaled 2
  have hnear : (4*(D : ℝ)^2) * (near : ℝ) ≤ (r : ℝ)^2 := by
    push_cast [near]
    nlinarith only [hpow]
  have hnear' : (4*(D : ℝ)) * (near : ℝ) ≤ (r : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((D : ℝ)-1)])
      (Nat.cast_nonneg near)).trans hnear
  have hsmall : 2*(near : ℝ) ≤ m := by
    have hle := hnear'.trans hm'
    exact le_of_mul_le_mul_left (a := 2*(D : ℝ)) (by nlinarith only [hle]) (by positivity)
  have hsNat : near ≤ m := by exact_mod_cast (show (near : ℝ) ≤ m by
    linarith [Nat.cast_nonneg (α := ℝ) near])
  have hdiff : (m : ℝ) ≤ 2*((m-near : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsNat]
    linarith
  have hbig : (r : ℝ)^4 ≤ 4*(D : ℝ)^2*(m : ℝ)^2 := by
    have hp := pow_le_pow_left₀ (sq_nonneg (r : ℝ)) hm' 2
    nlinarith only [hp]
  have hcard : (((square 0 r) ×ˢ (square 0 r)).card : ℝ) ≤ 81*(r : ℝ)^4 := by
    rw [Finset.card_product, card_square]
    push_cast
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(r : ℝ)+1)
      (show 2*(r : ℝ)+1 ≤ 3*r by linarith) 4
    nlinarith only [h]
  apply (div_le_iff₀ (by positivity)).2
  have ht := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 324*(D : ℝ)^2*(m : ℝ) by positivity)
  push_cast only [Nat.cast_mul]
  nlinarith only [hcard,hbig,ht]


private theorem contact_count_eq_indicator (r : ℕ) (ω : Config) :
    ((contactsIn r ω).card : ℝ) =
      ∑ x ∈ square 0 r, (doubleRayContact x).indicator (fun _ ↦ (1:ℝ)) ω := by
  unfold contactsIn
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ω ∈ doubleRayContact x <;> simp [h]

private theorem measurable_contact_count (r : ℕ) :
    Measurable (fun ω ↦ ((contactsIn r ω).card : ℝ)) := by
  simp_rw [contact_count_eq_indicator]
  exact Finset.measurable_sum _ (fun x _ ↦ measurable_const.indicator (measurableSet_doubleRayContact x))

private theorem integrable_contactTerminalStarts_card (q : ℝ) (hq : 0 < q ∧ q < 1) (r : ℕ) :
    Integrable (fun ω ↦ ((contactTerminalStarts r ω).card : ℝ)) (iidLaw q hq) := by
  have h (ω : Config) : (contactTerminalStarts r ω).card =
      2 * LocalCounts.longCount (square 0 (4*r)) (squarePoints 0 (8*r)) r ω :=
    LocalCounts.orientedLongCount_eq _ _ _ ω
  simp_rw [h]
  exact LocalCounts.integrable_longCount_comp _ _ _ (iidLaw q hq) (fun n ↦ ((2*n : ℕ) : ℝ))

private theorem measurable_contactTerminalStarts_card (r : ℕ) :
    Measurable (fun ω ↦ ((contactTerminalStarts r ω).card : ℝ)) := by
  classical
  let sites := square 0 (4*r)
  let restrictConfig (ω : Config) (x : sites) := ω x
  let extend := Adaptive.extendFilling sites
  let F (a : sites → Pairing) : ℝ := (contactTerminalStarts r (extend a)).card
  have hm : Measurable restrictConfig := .of_eval fun x ↦ measurable_pi_apply x.val
  have hF : Measurable F := measurable_of_finite _
  have heq : (fun ω ↦ ((contactTerminalStarts r ω).card : ℝ)) = F ∘ restrictConfig := by
    funext ω
    apply congrArg (fun n : ℕ ↦ (n : ℝ))
    unfold contactTerminalStarts
    congr 1
    ext a
    have ht : a.trace (extend (fun x ↦ ω x)) = a.trace ω :=
      Adaptive.trace_eq_extendFilling_restrict (fun _ h ↦ h) a ω
    simp only [Finset.mem_filter, restrictConfig, ht]
  rw [heq]
  exact hF.comp hm

private theorem exists_boundedTerminal_manyContacts (q : ℝ) (hq : 0 < q ∧ q < 1)
    {B p : ℝ} (hp : 0 < p) (hp_def : p = (iidLaw q hq).real (doubleRayContact 0))
    (hpack : ∀ i, κ q hq i ≤ B) :
    ∃ L : ℕ, 0 < L ∧ ∀ i,
      let r := 2^i
      let good := {ω | p/2 * (square 0 r).card ≤ (contactsIn r ω).card ∧
        (contactTerminalStarts r ω).card < L}
      MeasurableSet good ∧ p/4 ≤ (iidLaw q hq).real good := by
  classical
  let μ := iidLaw q hq
  obtain ⟨L,hL⟩ := exists_nat_ge (max 1 (8*B/p))
  have hL₁ : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
  have hLp : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  have hLB : 8*B ≤ (L : ℝ)*p :=
    (div_le_iff₀ hp).mp ((le_max_right _ _).trans hL)
  refine ⟨L, by exact_mod_cast hLp, ?_⟩
  intro i
  let r := 2^i
  let G : Set Config := {ω | p/2 * (square 0 r).card ≤ (contactsIn r ω).card}
  let bad : Set Config := {ω | L ≤ (contactTerminalStarts r ω).card}
  have hi := integrable_contactTerminalStarts_card q hq r
  have hInt : (∫ ω, ((contactTerminalStarts r ω).card : ℝ) ∂μ) ≤ 2*B := by
    have ha := integral_mono hi ((integrable_scalePacking μ i).const_mul 2)
      (fun ω ↦ show ((contactTerminalStarts r ω).card : ℝ) ≤ 2*(scalePacking ω i : ℝ)
        by exact_mod_cast contactTerminalStarts_card_le i ω)
    rw [integral_const_mul] at ha
    have hb := hpack i
    change 1 + (∫ ω, (scalePacking ω i : ℝ) ∂μ) ≤ B at hb
    linarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall (fun ω ↦ Nat.cast_nonneg ((contactTerminalStarts r ω).card))) hi (L : ℝ)
  have hbad' : (L : ℝ) * μ.real bad ≤ 2*B := by
    have hE : {ω | (L : ℝ) ≤ ((contactTerminalStarts r ω).card : ℝ)} = bad := by
      ext ω
      simp [bad]
    rw [hE] at hMarkov
    exact hMarkov.trans hInt
  have hbad : μ.real bad ≤ p/4 := by
    apply le_of_mul_le_mul_left _ hLp
    nlinarith only [hbad', hLB]
  have hG : p/2 ≤ μ.real G := by
    have hn : (square 0 r).Nonempty := ⟨0, by simp [mem_square]⟩
    have h := probability_many_doubleRayContacts q hq (square 0 r) hn
    dsimp only at h
    rw [← hp_def] at h
    simpa only [G, contact_count_eq_indicator] using h
  have hmG : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_contact_count r)
  have hmBad : MeasurableSet bad := by
    have hE : {ω | (L : ℝ) ≤ ((contactTerminalStarts r ω).card : ℝ)} = bad := by
      ext ω
      simp [bad]
    rw [← hE]
    exact measurableSet_le measurable_const (measurable_contactTerminalStarts_card r)
  have hg : {ω | p/2 * (square 0 r).card ≤ (contactsIn r ω).card ∧
      (contactTerminalStarts r ω).card < L} = G \ bad := by
    ext ω
    simp [G, bad]
  dsimp only
  rw [hg]
  refine ⟨hmG.diff hmBad,?_⟩
  have hl := measureReal_inter_add_sdiff (μ := μ) (s := G) hmBad
  have hm := measureReal_mono (μ := μ) (Set.inter_subset_right : G ∩ bad ⊆ bad)
  linarith


private def eligibleContactPairs (r : ℕ) : Finset (Vertex × Vertex) :=
  ((square 0 r) ×ˢ (square 0 r)).filter fun xy ↦ xy.1 ≠ xy.2

private theorem eligibleContactPairs_nonempty (r : ℕ) (hr : 0 < r) :
    (eligibleContactPairs r).Nonempty := by
  refine ⟨(0, (1,0)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
  · simp [mem_square]
  · simp only [mem_square, Prod.fst_zero, Prod.snd_zero]
    omega
  · decide

private theorem count_usable_pairs_as_sum (r R : ℕ) (ω : Config) :
    ((usableContactPairs r R ω).card : ℝ≥0∞) =
      ∑ xy ∈ eligibleContactPairs r, (createsLargeCircuit R xy).indicator (fun _ ↦ (1:ℝ≥0∞)) ω := by
  classical
  have he : usableContactPairs r R ω =
      (eligibleContactPairs r).filter (fun xy ↦ ω ∈ createsLargeCircuit R xy) := by
    unfold usableContactPairs eligibleContactPairs
    rw [Finset.filter_filter]
  rw [he, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun xy _ ↦ by simp [Set.indicator_apply])

/-- Bounded scale packing rules out positive contact probability. The
contact count is grouped by the actual clipped terminal traces in the
outer square, and the resulting distant pairs are fixed-site witnesses. -/
theorem null_doubleRayContact_of_boundedPacking (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hpack : ∃ B : ℝ, ∀ i, κ q hq i ≤ B) :
    iidLaw q hq (doubleRayContact 0) = 0 := by
  classical
  by_contra hp0
  let μ := iidLaw q hq
  let p := μ.real (doubleRayContact 0)
  have hp : 0 < p := ENNReal.toReal_pos hp0 (measure_ne_top _ _)
  obtain ⟨B,hB⟩ := hpack
  obtain ⟨L,hL,hgood⟩ := exists_boundedTerminal_manyContacts q hq hp rfl hB
  have hp₂ : 0 < p/2 := half_pos hp
  obtain ⟨D,hD⟩ := exists_nat_ge (max 1 (((L : ℝ)^2) / (p/2)))
  have hD₀ : 1 ≤ (D : ℝ) := (le_max_left _ _).trans hD
  have hDpos : 0 < D := by exact_mod_cast (zero_lt_one.trans_le hD₀)
  have hLD : (L : ℝ)^2 ≤ (p/2)*D := by
    simpa only [mul_comm] using (div_le_iff₀ hp₂).mp ((le_max_right _ _).trans hD)
  let denom : ℝ := 648*(D : ℝ)^2
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let r (i : ℕ) : ℕ := 2^i
  let R (i : ℕ) := r i / (8*D)
  let pairs (i : ℕ) := eligibleContactPairs (r i)
  let good (i : ℕ) : Set Config := {ω |
    p/2 * (square 0 (r i)).card ≤ (contactsIn (r i) ω).card ∧
      (contactTerminalStarts (r i) ω).card < L}
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hr.eventually (eventually_ge_atTop (k*(8*D)))] with i hi
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 8*D)).mpr hi
  refine no_uniform_density_twoSwitches q hq pairs good (fun i ↦ createsLargeCircuit (R i))
    R hR (hδ := ENNReal.ofReal_pos.mpr (by positivity : 0 < p/4))
    (hρ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hdenom)) ?_ ?_ ?_
  · intro i xy h
    exact (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h ↦ h
  · filter_upwards [hr.eventually (eventually_ge_atTop (4*D))] with i hi
    obtain ⟨hm,hpmeasure⟩ := hgood i
    have hrpos : 0 < r i := zero_lt_one.trans_le (one_le_pow₀ (by decide))
    refine ⟨hm,eligibleContactPairs_nonempty _ hrpos,?_ ,
      (fun xy _ ↦ measurableSet_createsLargeCircuit _ _),?_⟩
    · exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hpmeasure
    intro ω hω
    obtain ⟨hnum,hcap⟩ := hω
    have hnS : (contactsIn (r i) ω).Nonempty := by
      rw [← Finset.card_pos]
      have hn : (square 0 (r i)).Nonempty := ⟨0,by simp [mem_square]⟩
      have hpS : 0 < p/2 * ((square 0 (r i)).card : ℝ) :=
        mul_pos hp₂ (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))
      exact Nat.cast_pos.mp (hpS.trans_le hnum)
    let m := (r i)^2/D
    have hfloor : (m : ℝ) * D ≤ (r i : ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self ((r i)^2) D
    have hnwindow : (r i : ℝ)^2 ≤ ((square 0 (r i)).card : ℝ) := by
      rw [card_square]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (r i)]) 2
    have hsize : (contactTerminalStarts (r i) ω).card^2 * m ≤ (contactsIn (r i) ω).card := by
      have hc : ((contactTerminalStarts (r i) ω).card : ℝ) ≤ L :=
        Nat.cast_le.mpr hcap.le
      have hpow := pow_le_pow_left₀ (by positivity) hc 2
      have ht : ((contactTerminalStarts (r i) ω).card : ℝ)^2 * m ≤
          ((contactsIn (r i) ω).card : ℝ) := by
        calc
          _ ≤ (L : ℝ)^2 * m := mul_le_mul_of_nonneg_right hpow (by positivity)
          _ ≤ ((p/2)*D)*m := mul_le_mul_of_nonneg_right hLD (by positivity)
          _ ≤ (p/2)*(r i : ℝ)^2 := by
            rw [mul_assoc, mul_comm (D : ℝ)]
            exact mul_le_mul_of_nonneg_left hfloor hp₂.le
          _ ≤ _ := (mul_le_mul_of_nonneg_left hnwindow hp₂.le).trans hnum
      exact_mod_cast ht
    have hcnt := rank_count_same_terminal ω (r i) m (R i) hrpos hnS hsize
    have hquant := distant_pair_fraction (r i) D hDpos hi
    rw [← count_usable_pairs_as_sum]
    have hcard : (pairs i).card ≤ ((square 0 (r i)) ×ˢ (square 0 (r i))).card :=
      Finset.card_filter_le _ _
    have hlow : ((pairs i).card : ℝ) * denom⁻¹ ≤ ((usableContactPairs (r i) (R i) ω).card : ℝ) := by
      rw [← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hdenom.le).trans
        (hquant.trans ?_)
      exact Nat.cast_le.mpr hcnt
    have he := ENNReal.ofReal_le_ofReal hlow
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) ((pairs i).card)),
      ENNReal.ofReal_natCast] using he

/-- Bounded packing implies that almost surely at most one double ray
exists. -/
theorem ae_atMostOne_of_boundedPacking (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hpack : ∃ B : ℝ, ∀ i, κ q hq i ≤ B) :
    ∀ᵐ ω ∂iidLaw q hq, AtMostOneDoubleRay ω :=
  ae_atMostOne_of_null_contact q hq (null_doubleRayContact_of_boundedPacking q hq hpack)


/-- The tagged physical bond is traversed by a terminal path in the window. -/
def terminalTagEvent (inside : Finset Vertex) (tag : Dart) : Set Config :=
  {ω | ∃ a : CutStub inside, ∃ d ∈ a.trace ω, d.bond = tag.bond}

theorem mem_terminalTagEvent {inside : Finset Vertex} {tag : Dart} {ω : Config} :
    ω ∈ terminalTagEvent inside tag ↔ ∃ a : CutStub inside, ∃ d ∈ a.trace ω, d.bond = tag.bond :=
  Iff.rfl

private theorem cutStub_trace_exit_from_member {inside : Finset Vertex}
    (ω : Config) (a : CutStub inside) {d : Dart} (hd : d ∈ a.trace ω) :
    ∃ n : ℕ, ((successor ω)^[n] d).tail ∉ inside := by
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hd
  have hi' : i ≤ a.exitIndex ω := by rw [a.trace_length] at hi; omega
  refine ⟨a.exitIndex ω + 1 - i,?_⟩
  rw [← hei, a.trace_getElem, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (show i ≤ a.exitIndex ω + 1 by omega),
    Function.iterate_succ_apply', successor_tail]
  exact a.head_exitIndex ω

/-- With both tagged endpoints inside the square, exiting in either
orientation is exactly membership of the tag in some terminal trace. -/
theorem terminalTagEvent_of_square {center : Vertex} {r : ℕ} {tag : Dart}
    (ht : tag.tail ∈ square center r) (hh : tag.head ∈ square center r) :
    terminalTagEvent (square center r) tag =
      exitEvent tag center r ∪ exitEvent tag.reverse center r := by
  classical
  ext ω
  constructor
  · rintro ⟨a,d,hd,hbond⟩
    rcases (Dart.bond_eq_iff _ _).mp hbond with h | h
    · exact Or.inl (h ▸ cutStub_trace_exit_from_member ω a hd)
    · exact Or.inr (h ▸ cutStub_trace_exit_from_member ω a hd)
  · have hc (d : Dart) (hdt : d.tail ∈ square center r)
        (hdh : d.head ∈ square center r) (hb : d.reverse.bond = tag.bond)
        (hex : ω ∈ exitEvent d center r) : ω ∈ terminalTagEvent (square center r) tag := by
      obtain ⟨n,hn⟩ := hex
      cases n with
      | zero => exact (hn hdt).elim
      | succ n =>
        have hOut : ∃ k : ℕ, (orbit ω d.reverse (-(k:ℤ))).tail ∉ square center r := by
          refine ⟨n,?_⟩
          rw [orbit_neg_nat_time, backwardOrbit_reverse, Dart.reverse_reverse]
          change ((successor ω)^[n] d).head ∉ square center r
          simpa only [Function.iterate_succ_apply', successor_tail] using hn
        obtain ⟨a,ha⟩ := exists_cutStub_trace_of_backward_exit ω d.reverse hdh hOut
        exact ⟨a,d.reverse,ha,hb⟩
    rintro (hex | hex)
    · exact hc tag ht hh ((Dart.bond_eq_iff _ _).2 (Or.inr rfl)) hex
    · exact hc tag.reverse hh (by simpa only [Dart.head_reverse] using ht)
        (by rw [Dart.reverse_reverse]) hex

theorem rootedExitEvent_eq_terminalTagEvent {i : ℕ} (hi : 1 ≤ i) :
    rootedExitEvent i = terminalTagEvent (square 0 (2^i-1)) (⟨0,.east⟩ : Dart) := by
  have hr : 1 ≤ 2^i - 1 := by
    have hpow : (2 : ℕ)^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
    omega
  have ht : (⟨0,.east⟩ : Dart).tail ∈ square 0 1 := by decide
  have hh : (⟨0,.east⟩ : Dart).head ∈ square 0 1 := by decide
  exact (terminalTagEvent_of_square (square_mono 0 hr ht) (square_mono 0 hr hh)).symm

/-- Apply the checked stopped-tag decoder to an annulus. The first stage
tests the tagged cycle. The restored second stage stops before the tag
and tests the other oriented leftover. -/
theorem rooted_taggedRecord_annulus (i : ℕ) (hi : 1 ≤ i) (old output : Config)
    (record : Surgery.TwoSwitchRecord (square 0 (2^(i+1)-1))) (first : Dart) (rest : List Dart)
    (cert : Surgery.TwoSwitchCertificate record old output
      (Surgery.cycleSites output (⟨0,.east⟩ : Dart)) (some (⟨0,.east⟩ : Dart)))
    (hx : cert.firstArrival.site ∉ square 0 (2^i-1))
    (hy : cert.secondArrival.site ∉ square 0 (2^i-1))
    (hmiddle : old ∈ rootedExitEvent i)
    (hclosed : TraceSegment.follows output ((first :: rest) ++ [first]))
    (hbox : ∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧
      d.tail ∈ square 0 (2^(i+1)-1))
    (htag : ∃ d ∈ first :: rest, d.bond = (⟨0,.east⟩ : Dart).bond) :
    old ∈ record.rootedCandidates output (⟨0,.east⟩ : Dart) ∧
      output ∈ rootedExitEvent i ∧ output ∉ rootedExitEvent (i+1) := by
  rw [rootedExitEvent_eq_terminalTagEvent hi] at hmiddle
  obtain ⟨hc, hm, ho⟩ := Surgery.rooted_record_valid record old output first
    (⟨0,.east⟩ : Dart) rest cert hx hy hmiddle hclosed hbox htag
  exact ⟨hc, (rootedExitEvent_eq_terminalTagEvent hi).symm ▸ hm,
    (rootedExitEvent_eq_terminalTagEvent (by omega : 1 ≤ i+1)).symm ▸ ho⟩


private noncomputable def readingStarts (inside : Finset Vertex) (ω : Config) (x : Vertex) :
    Finset (CutStub inside) := by
  classical
  exact Finset.univ.filter fun a ↦ x ∈ a.readSites ω

private theorem readingStarts_card_le_four (inside : Finset Vertex) (ω : Config) (x : Vertex) :
    (readingStarts inside ω x).card ≤ 4 := by
  classical
  by_cases hx : x ∈ inside
  · let p : inside → Pairing := fun z ↦ ω z
    have h := Adaptive.traceQuery_multiplicity_le_four (sites := inside) (inside := inside)
      (fun _ h ↦ h) (id : CutStub inside → CutStub inside) Function.injective_id p ⟨x,hx⟩
    have hset : readingStarts inside ω x =
        Finset.univ.filter fun a : CutStub inside ↦
          (⟨x,hx⟩ : inside) ∈ (Adaptive.traceQuery (fun _ h ↦ h) a).sites p := by
      ext a
      simp only [readingStarts, Finset.mem_filter, Finset.mem_univ, true_and,
        Adaptive.mem_traceQuery_sites]
      rw [← a.readSites_eq_of_agree_on_reads (ω := ω) (ω' := Adaptive.extendFilling inside p)
        (fun y hy ↦ by simp [Adaptive.extendFilling, p, a.readSites_subset ω hy])]
    rw [hset]
    exact h
  · have hset : readingStarts inside ω x = ∅ := by
      ext a
      simp only [readingStarts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      exact fun h ↦ hx (a.readSites_subset ω h)
    rw [hset]
    simp

private noncomputable def countedStubs (inside : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) : Finset (CutStub inside) := by
  classical
  exact Finset.univ.filter fun a ↦ LocalCounts.spanTest region span (a.trace ω)

private theorem countedStubs_card (inside : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) :
    (countedStubs inside region span ω).card = 2 * LocalCounts.longCount inside region span ω :=
  LocalCounts.orientedLongCount_eq inside region span ω

/-- Changing one site can create at most two new physical long terminal
paths. Count output oriented reads at changed sites and divide by two. -/
theorem longCount_le_of_agree_off (inside changed : Finset Vertex) (region : Set Point)
    (span : ℝ) {old output : Config} (hagree : ∀ x ∉ changed, old x = output x) :
    LocalCounts.longCount inside region span output ≤
      LocalCounts.longCount inside region span old + 2*changed.card := by
  classical
  let changedStarts := changed.biUnion (readingStarts inside output)
  have hsubset : countedStubs inside region span output ⊆
      countedStubs inside region span old ∪ changedStarts := by
    intro a ha
    by_cases hc : a ∈ changedStarts
    · exact Finset.mem_union_right _ hc
    · apply Finset.mem_union_left
      have hr : ∀ x ∈ a.readSites output, output x = old x := by
        intro x hx
        apply Eq.symm
        apply hagree
        intro h
        exact hc (Finset.mem_biUnion.mpr ⟨x,h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
      have ht := a.trace_eq_of_agree_on_reads hr
      have hh := (Finset.mem_filter.mp ha).2
      rw [ht] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
  have hcap : changedStarts.card ≤ 4*changed.card := by
    calc
      _ ≤ ∑ x ∈ changed, (readingStarts inside output x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ changed, (4 : ℕ) :=
        Finset.sum_le_sum fun x _ ↦ readingStarts_card_le_four inside output x
      _ = _ := by simp [mul_comm]
  have hcount := (Finset.card_le_card hsubset).trans
    (Finset.card_union_le (countedStubs inside region span old) changedStarts)
  rw [countedStubs_card, countedStubs_card] at hcount
  omega


/-- Apply the actual tagged inverse to iid route records. A two-site
change adds at most four physical long paths. The two oriented
leftovers, gap and role choice, and the decoder's four old fillings
therefore give a quadratic inverse cap in the original long count. -/
theorem rootedLoss_mass_of_tagged_records {A B R : Type*} [DecidableEq A] [DecidableEq B]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) (hi : 1 ≤ i)
    (sites : Finset Vertex) (hs : square 0 (2^(i+1)-1) ⊆ sites)
    (good : Set Config) (ins : Finset A) (witnesses : Finset R)
    (src : R → A) (dst : R → B) (old : A → Config) (new : B → Config)
    (region : Set Point) (span : ℝ) (gaps : Finset ℕ) (L choices : ℕ)
    (record : R → Surgery.TwoSwitchRecord (square 0 (2^(i+1)-1)))
    (cert : ∀ w, Surgery.TwoSwitchCertificate (record w) (old (src w)) (new (dst w))
      (Surgery.cycleSites (new (dst w)) (⟨0,.east⟩ : Dart)) (some (⟨0,.east⟩ : Dart)))
    (hcover : good ⊆ ⋃ a ∈ ins, patternCylinder sites (old a))
    (hsrc : ∀ w ∈ witnesses, src w ∈ ins)
    (hchoices : ∀ a ∈ ins, choices ≤ (witnesses.filter fun w ↦ src w = a).card)
    (hOldExit : ∀ a ∈ ins, old a ∈ rootedExitEvent i)
    (hOldCount : ∀ a ∈ ins, LocalCounts.longCount (square 0 (2^(i+1)-1)) region span (old a) ≤ L)
    (hSites : ∀ w ∈ witnesses,
      (cert w).firstArrival.site ∈ sites ∧ (cert w).secondArrival.site ∈ sites ∧
      (cert w).firstArrival.site ∉ square 0 (2^i-1) ∧ (cert w).secondArrival.site ∉ square 0 (2^i-1))
    (hClosed : ∀ w ∈ witnesses, ∃ (first : Dart) (rest : List Dart),
      TraceSegment.follows (new (dst w)) ((first :: rest) ++ [first]) ∧
      (∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧ d.tail ∈ square 0 (2^(i+1)-1)) ∧
      ∃ d ∈ first :: rest, d.bond = (⟨0,.east⟩ : Dart).bond)
    (hLong : ∀ w ∈ witnesses,
      LocalCounts.spanTest region span ((record w).left.trace (new (dst w))) ∧
      LocalCounts.spanTest region span ((record w).right.trace (new (dst w))) ∧
      (record w).gap ∈ gaps)
    (hdisjoint : Set.PairwiseDisjoint (↑(witnesses.image dst))
      fun b ↦ patternCylinder sites (new b))
    (hinj : ∀ b ∈ witnesses.image dst,
      (↑(witnesses.filter fun w ↦ dst w = b) : Set R).InjOn (fun w ↦ (record w,old (src w)))) :
    (choices : ℝ≥0∞) * iidLaw q hq good ≤
      (((2*(L+4))^2 * (gaps.card*2) * 4 : ℕ) : ℝ≥0∞) * finiteEnergy q ^ 2 *
        iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i+1)) := by
  classical
  let outer := square 0 (2^(i+1)-1)
  let tag : Dart := ⟨0,.east⟩
  let outs := witnesses.image dst
  let starts b := countedStubs outer region span (new b)
  let records b := Surgery.twoSwitchRecords (starts b) (starts b) gaps
  let oldMass a := iidLaw q hq (patternCylinder sites (old a))
  let newMass b := iidLaw q hq (patternCylinder sites (new b))
  let cap := (2*(L+4))^2 * (gaps.card*2)
  have hrec (w : R) (hw : w ∈ witnesses) : record w ∈ records (dst w) := by
    obtain ⟨hl,hr,hg⟩ := hLong w hw
    exact Surgery.mem_twoSwitchRecords.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,hg⟩
  have hcap (b : B) (hb : b ∈ outs) : (records b).card ≤ cap := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    let c := cert w
    let changed : Finset Vertex := {c.firstArrival.site,c.secondArrival.site}
    have ha : ∀ x ∉ changed, old (src w) x = new (dst w) x := by
      intro x hx
      exact c.agree_off_sites
        (fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h)))
        (fun h ↦ hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    have hcount := longCount_le_of_agree_off outer changed region span ha
    have hchanged : changed.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hcount' : LocalCounts.longCount outer region span (new (dst w)) ≤ L+4 := by
      have ho := hOldCount (src w) (hsrc w hw)
      change LocalCounts.longCount outer region span (old (src w)) ≤ L at ho
      omega
    have hstarts : (starts (dst w)).card ≤ 2*(L+4) := by
      unfold starts
      rw [countedStubs_card]
      exact Nat.mul_le_mul_left 2 hcount'
    exact Surgery.twoSwitchRecords_card_le_of_caps _ _ _ hstarts hstarts le_rfl
  have hvalid (b : B) (hb : b ∈ outs) :
      patternCylinder sites (new b) ⊆ rootedExitEvent i \ rootedExitEvent (i+1) := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨first,rest,hclosed,hbox,htag⟩ := hClosed w hw
    have h := (rooted_taggedRecord_annulus i hi (old (src w)) (new (dst w))
      (record w) first rest (cert w) (hSites w hw).2.2.1 (hSites w hw).2.2.2
      (hOldExit (src w) (hsrc w hw)) hclosed hbox htag).2
    intro ω hω
    have hagree : ∀ x ∈ outer, new (dst w) x = ω x := fun x hx ↦ (hω x (hs hx)).symm
    have hagree' : ∀ x ∈ square 0 (2^i-1), new (dst w) x = ω x := by
      intro x hx
      apply hagree
      exact square_mono 0 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) 1) hx
    exact ⟨(rootedExitEvent_congr_of_agree_inside i hagree').mp h.1,
      fun h₁ ↦ h.2 ((rootedExitEvent_congr_of_agree_inside (i+1) hagree).mpr h₁)⟩
  have hforward := Surgery.mul_sum_le_weighted_witnesses ins witnesses src oldMass choices hsrc hchoices
  have hback := Surgery.sum_twoSwitch_record_weights q hq sites witnesses outs dst record records
    (old ∘ src) new (fun b ↦ Surgery.cycleSites (new b) tag) (some tag) cap cert
    (fun w hw ↦ ⟨(hSites w hw).1, (hSites w hw).2.1⟩)
    (fun w hw ↦ Finset.mem_image.mpr ⟨w,hw,rfl⟩) hrec hcap hinj
  have hμin : iidLaw q hq good ≤ ∑ a ∈ ins, oldMass a :=
    (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
  have hμout : ∑ b ∈ outs, newMass b ≤ iidLaw q hq (rootedExitEvent i \ rootedExitEvent (i+1)) := by
    have he : iidLaw q hq (⋃ b ∈ outs, patternCylinder sites (new b)) = ∑ b ∈ outs, newMass b :=
      measure_biUnion_finset hdisjoint (fun b _ ↦ measurableSet_patternCylinder sites (new b))
    rw [← he]
    exact measure_mono (Set.iUnion₂_subset hvalid)
  exact (mul_le_mul' le_rfl hμin).trans (hforward.trans (hback.trans (mul_le_mul' le_rfl hμout)))


set_option maxHeartbeats 700000 in
/-- A fixed dyadic cover controls the mean count of long terminal paths in
the exact outer square used by the rooted surgery. The clipped region may
be any set. At lag nine the smaller test has span one 128th of the radius. -/
theorem rootedLongCount_mean_le (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (hv : 9 ≤ v) (region : Set Point) (span : ℝ)
    (hspan : 4 * ((2 ^ (v - 9) : ℕ) : ℝ) ≤ span) :
    (∫ ω, (LocalCounts.longCount (square 0 (2 ^ v - 1)) region span ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * κ q hq (v - 9) := by
  classical
  let r : ℕ := 2 ^ (v - 9)
  let inside := square 0 (2 ^ v - 1)
  let J := ForwardPacking.DyadicGrid 64
  let center := ForwardPacking.dyadicCenter r 64
  have hr : 0 < r := by positivity
  have hscale : 2 ^ v = 512 * r := by
    dsimp [r]
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add, Nat.add_sub_of_le hv]
  have hnear (a : CutStub inside) : ∃ j : J, a.dart.tail ∈ square (center j) r := by
    apply ForwardPacking.dyadic_grid_covers r 64 hr (by norm_num)
    have ht : a.dart.tail ∈ square 0 (2 ^ v) := by
      rcases a with ⟨⟨⟨x, y⟩, d⟩, h, _⟩
      change (Dart.mk (x, y) d).head ∈ square 0 (2 ^ v - 1) at h
      cases d <;> simp [Dart.head, Direction.step, mem_square] at h ⊢ <;> omega
    exact square_mono 0 (by rw [hscale]; omega) ht
  choose home hhome using hnear
  let P (j : J) (ω : Config) : ℝ := (packingNumber ω (square (center j) (2 * r + 1))
    (squarePoints (center j) (2 * r)) (r : ℝ) : ℝ)
  have hcover (ω : Config) : (LocalCounts.longCount inside region span ω : ℝ) ≤ ∑ j, P j ω := by
    have hle : LocalCounts.longCount inside region span ω ≤
        LocalCounts.longCount inside region (4 * (r : ℝ)) ω := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨⟨x, hx, y, hy, hdist⟩, hord⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, y, hy, hspan.trans hdist⟩, hord⟩
    have h := Geometry.longCount_le_packingCover inside region ω Finset.univ home center r r hr
      (fun _ ↦ Finset.mem_univ _) hhome
    dsimp [P]
    rw [← Nat.cast_sum, two_mul]
    exact_mod_cast hle.trans h
  change (∫ ω, (LocalCounts.longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤ _
  calc
    _ ≤ (1 : ℝ) * ∑ j, ∫ ω, P j ω ∂iidLaw q hq :=
      LocalCounts.mean_le_of_cover (iidLaw q hq)
        (fun ω ↦ (LocalCounts.longCount inside region span ω : ℝ)) P 1
        (fun _ ↦ Nat.cast_nonneg _) (fun j ↦ CenteredMean.integrable_squarePacking _ _ _ _)
        (fun ω ↦ by simpa only [one_mul] using hcover ω)
    _ ≤ (1 : ℝ) * ∑ _j : J, κ q hq (v - 9) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_one
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [P, r, Nat.cast_pow, Nat.cast_ofNat] using
        CenteredMean.mean_smallPacking_le_kappa q hq (v - 9) (center j)
    _ = _ := by rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The root inverse count only needs a fixed-lag backwards comparison to
make the long-terminal exceptional event exponentially small in the outer
packing mean. -/
theorem rootedLongCount_tail_of_fixedLag (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (hv : 9 ≤ v) (region : Set Point) (span : ℝ)
    (hspan : 4 * ((2 ^ (v - 9) : ℕ) : ℝ) ≤ span)
    {A : ℝ} (hA : 0 ≤ A) (hgap : κ q hq (v - 9) ≤ A * κ q hq v) :
    let K := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * (A * κ q hq v)
    (iidLaw q hq).real {ω | 2 * K ≤
      (LocalCounts.longCount (square 0 (2 ^ v - 1)) region span ω : ℝ)} ≤
      Real.exp (-K / 192) := by
  dsimp only
  apply LocalCounts.longCount_upper_tail_twice_scale
  · have := zero_lt_one.trans_le (one_le_κ q hq v)
    positivity
  · exact (rootedLongCount_mean_le q hq v hv region span hspan).trans
      (mul_le_mul_of_nonneg_left hgap (by positivity))

/-- Excluding the long-terminal tail and any separate route failure leaves
the full required outer exit mass up to their two losses. Every retained
field obeys the integral cap used by the tagged decoder. -/
theorem rootedGood_mass_and_count_of_fixedLag (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (hv : 9 ≤ v) (region : Set Point) (span : ℝ)
    (hspan : 4 * ((2 ^ (v - 9) : ℕ) : ℝ) ≤ span)
    {A : ℝ} (hA : 0 ≤ A) (hgap : κ q hq (v - 9) ≤ A * κ q hq v)
    (bad : Set Config) (err : ℝ) (hbad : (iidLaw q hq).real bad ≤ err) :
    let K := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * (A * κ q hq v)
    let count := LocalCounts.longCount (square 0 (2 ^ v - 1)) region span
    let good := rootedExitEvent v \ (bad ∪ {ω | 2 * K ≤ (count ω : ℝ)})
    rootedExitProb q hq v - (err + Real.exp (-K / 192)) ≤ (iidLaw q hq).real good ∧
      ∀ ω ∈ good, count ω ≤ ⌊2 * K⌋₊ := by
  dsimp only
  constructor
  · have hb := (measureReal_union_le bad _).trans
      (add_le_add hbad (rootedLongCount_tail_of_fixedLag q hq v hv region span hspan hA hgap))
    exact (sub_le_sub_left hb _).trans (le_measureReal_sdiff (μ := iidLaw q hq))
  · intro ω hω
    apply Nat.le_floor
    apply le_of_lt
    apply lt_of_not_ge
    intro hle
    exact hω.2 (Or.inr hle)

/-- The inverse cap from the exact tag decoder is quadratic in the packing as
soon as the old long count is bounded on that same scale. -/
theorem rootedTagged_inverseCap_le (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v L G : ℕ) {B : ℝ} (hL : (L : ℝ) ≤ B * κ q hq v) :
    ((((2 * (L + 4)) ^ 2 * (G * 2) * 4 : ℕ) : ℝ) * (finiteEnergy q).toReal ^ 2) ≤
      (32 * G * (B + 4) ^ 2 * (finiteEnergy q).toReal ^ 2) * κ q hq v ^ 2 := by
  have hκ := one_le_κ q hq v
  have h : (L : ℝ) + 4 ≤ (B + 4) * κ q hq v := by linarith only [hκ, hL]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (L : ℝ) + 4) h 2
  push_cast
  calc
    _ = (32 * G * (finiteEnergy q).toReal ^ 2) * ((L : ℝ) + 4) ^ 2 := by ring
    _ ≤ (32 * G * (finiteEnergy q).toReal ^ 2) * ((B + 4) * κ q hq v) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- The checked rooted reduction uses forward packing and bounded-packing
uniqueness. Its remaining quantitative inputs are transport and annular loss. -/
theorem localization_or_unique_ray_of_transport_and_loss
    (q : ℝ) (hq : 0 < q ∧ q < 1) {c C a D : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hD : 0 < D)
    (htransport : ∀ n : ℕ, κ q hq n ≤ D * (1 + n * Real.log (2 + n)))
    (hloss : ∀ᶠ n in atTop,
      c / κ q hq (n + 1) *
        (rootedExitProb q hq (n + 1) - C * Real.exp (-a * κ q hq (n + 1))) ≤
        rootedExitProb q hq n - rootedExitProb q hq (n + 1)) :
    Localization q hq ∨
      (∃ B : ℝ, ∀ n, κ q hq n ≤ B) ∧
        (∀ᵐ ω ∂iidLaw q hq, UniqueDoubleRay ω) ∧
        0 < iidLaw q hq {ω | ¬Periodic ω (⟨0, .east⟩ : Dart)} := by
  refine localization_or_boundedPacking_uniqueDoubleRay q hq
    (A := 1446) (by norm_num) hc ha hD ?_ htransport hloss (ae_atMostOne_of_boundedPacking q hq)
  filter_upwards with n
  have h := ForwardPacking.kappa_le_forward q hq (show n ≤ n + 1 by omega)
  norm_num [Nat.add_sub_cancel_left] at h ⊢
  exact h

end Lorentz
