module

public import Lorentz.Network
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Lorentz.Network

noncomputable def incomingLabel (tail head : ℝ) : ℝ := (3 * head - tail) / 2

noncomputable def forwardDrift (tail head : ℝ) (forward : Fin 3 → ℝ) : ℝ :=
  ((tail - head) + ∑ i, (forward i - head)) / 2

def forwardStar (tail head : ℝ) (forward : Fin 3 → ℝ) : ℝ :=
  (tail - head) ^ 2 + ∑ i, (forward i - head) ^ 2

/-- Local drift at a fresh head, averaged under the uniform forward incidence
law. Equal neighboring labels do not identify their incidences. -/
theorem forwardIncrement_mean (tail head : ℝ) (forward : Fin 3 → ℝ) :
    (∑ i, (incomingLabel head (forward i) - incomingLabel tail head)) / 3 =
      forwardDrift tail head forward := by
  simp [forwardDrift, incomingLabel, Fin.sum_univ_succ]
  ring

theorem forwardIncrement_second_moment (tail head : ℝ) (forward : Fin 3 → ℝ) :
    (∑ i, (incomingLabel head (forward i) - incomingLabel tail head) ^ 2) / 3 ≤
      (3 / 2) * forwardStar tail head forward := by
  have hi (i : Fin 3) :
      (incomingLabel head (forward i) - incomingLabel tail head) ^ 2 ≤
        ((tail - head) ^ 2 + 9 * (forward i - head) ^ 2) / 2 := by
    unfold incomingLabel
    nlinarith only [sq_nonneg ((tail - head) - 3 * (forward i - head))]
  simp only [forwardStar, Fin.sum_univ_three]
  nlinarith only [hi 0, hi 1, hi 2, sq_nonneg (tail - head)]

theorem incomingLabel_correction (tail head : ℝ) :
    (incomingLabel tail head - head) ^ 2 = (tail - head) ^ 2 / 4 := by
  unfold incomingLabel
  ring

/-- A finite weighted expectation. Normalization is unnecessary for the
maximal inequality, so it can also be used on restricted laws. -/
def weightedMean [Fintype Ω] (mass : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, mass ω * f ω

private theorem weightedMean_mono [Fintype Ω] (mass : Ω → ℝ) {f g : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (h : ∀ ω, f ω ≤ g ω) :
    weightedMean mass f ≤ weightedMean mass g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hmass ω)

private theorem weightedMean_add [Fintype Ω] (mass f g : Ω → ℝ) :
    weightedMean mass (fun ω => f ω + g ω) = weightedMean mass f + weightedMean mass g := by
  simp [weightedMean, mul_add, Finset.sum_add_distrib]

private theorem weightedMean_sub [Fintype Ω] (mass f g : Ω → ℝ) :
    weightedMean mass (fun ω => f ω - g ω) = weightedMean mass f - weightedMean mass g := by
  simp [weightedMean, mul_sub, Finset.sum_sub_distrib]

private theorem weightedMean_mul [Fintype Ω] (mass f : Ω → ℝ) (c : ℝ) :
    weightedMean mass (fun ω => c * f ω) = c * weightedMean mass f := by
  unfold weightedMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

noncomputable def runningAbsMax (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => max (runningAbsMax X k ω) |X k ω|

noncomputable def recordGain (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  runningAbsMax X (k + 1) ω - runningAbsMax X k ω

theorem recordGain_nonneg (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ recordGain X k ω := sub_nonneg.mpr (le_max_left _ _)

private theorem gain_mul_runningMax (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    recordGain X k ω * runningAbsMax X (k + 1) ω = recordGain X k ω * |X k ω| := by
  change (max (runningAbsMax X k ω) |X k ω| - runningAbsMax X k ω) *
      max (runningAbsMax X k ω) |X k ω| = _
  unfold recordGain
  change _ = (max (runningAbsMax X k ω) |X k ω| - runningAbsMax X k ω) * |X k ω|
  by_cases h : runningAbsMax X k ω ≤ |X k ω|
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h), sub_self, zero_mul, zero_mul]

private theorem runningMax_sq_le (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningAbsMax X n ω ^ 2 ≤ 2 * ∑ k ∈ Finset.range n, (recordGain X k ω * |X k ω|) := by
  induction n with
  | zero => simp [runningAbsMax]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← gain_mul_runningMax]
    have h := sq_nonneg (recordGain X n ω)
    rw [show recordGain X n ω = runningAbsMax X (n + 1) ω - runningAbsMax X n ω from rfl] at h ⊢
    nlinarith only [h, ih]

private theorem sum_recordGain (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range n, recordGain X k ω = runningAbsMax X n ω := by
  induction n with
  | zero => simp [runningAbsMax]
  | succ n ih => rw [Finset.sum_range_succ, ih, recordGain, add_sub_cancel]

/-- This bounded adapted test is a function of the martingale history
through time `k`. The conditional martingale equality can be tested
against it before using the finite maximal estimate. -/
noncomputable def signedRecordGain (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if 0 ≤ X k ω then recordGain X k ω else -recordGain X k ω

/-- A finite square maximal inequality. The given equalities are the
martingale identities tested against the signed record increments.
The proof telescopes record gains and controls their terminal contribution. -/
theorem weighted_runningMax_sq_le [Fintype Ω] (mass : Ω → ℝ) (hmass : ∀ ω, 0 ≤ mass ω)
    (X : ℕ → Ω → ℝ) (n : ℕ)
    (htest : ∀ k < n, weightedMean mass
      (fun ω => (X n ω - X k ω) * signedRecordGain X k ω) = 0) :
    weightedMean mass (fun ω => runningAbsMax X n ω ^ 2) ≤
      4 * weightedMean mass (fun ω => X n ω ^ 2) := by
  let M := runningAbsMax X n
  have hstep (k : ℕ) (hk : k < n) :
      weightedMean mass (fun ω => recordGain X k ω * |X k ω|) ≤
      weightedMean mass (fun ω => recordGain X k ω * |X n ω|) := by
    have hpt (ω : Ω) : recordGain X k ω * |X k ω| ≤
        recordGain X k ω * |X n ω| - (X n ω - X k ω) * signedRecordGain X k ω := by
      by_cases hx : 0 ≤ X k ω
      · rw [abs_of_nonneg hx, signedRecordGain, ite_eq_left hx]
        have hb := mul_le_mul_of_nonneg_left (le_abs_self (X n ω)) (recordGain_nonneg X k ω)
        linarith only [hb]
      · have hx' := le_of_not_ge hx
        rw [abs_of_nonpos hx', signedRecordGain, ite_eq_right hx]
        have hb := mul_le_mul_of_nonneg_left (neg_le_abs (X n ω)) (recordGain_nonneg X k ω)
        linarith only [hb]
    have hsub := weightedMean_mono mass hmass hpt
    rw [weightedMean_sub, htest k hk, sub_zero] at hsub
    exact hsub
  have hmax : weightedMean mass (fun ω => M ω ^ 2) ≤
      2 * weightedMean mass (fun ω => M ω * |X n ω|) := by
    calc
      _ ≤ 2 * ∑ k ∈ Finset.range n,
          weightedMean mass (fun ω => recordGain X k ω * |X k ω|) := by
        unfold weightedMean
        rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ), Finset.mul_sum]
        apply Finset.sum_le_sum
        intro ω _
        simpa only [Finset.mul_sum, mul_left_comm] using
          mul_le_mul_of_nonneg_left (runningMax_sq_le X n ω) (hmass ω)
      _ ≤ 2 * ∑ k ∈ Finset.range n,
          weightedMean mass (fun ω => recordGain X k ω * |X n ω|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk))
          (by norm_num)
      _ = _ := by
        unfold weightedMean
        rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
        congr 1
        apply Finset.sum_congr rfl
        intro ω _
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, sum_recordGain]
        rfl
  have hyoung (ω : Ω) : 2 * (M ω * |X n ω|) ≤ M ω ^ 2 / 2 + 2 * (X n ω) ^ 2 := by
    nlinarith only [sq_nonneg (M ω - 2 * |X n ω|), sq_abs (X n ω)]
  have hs := weightedMean_mono mass hmass hyoung
  simp only [div_eq_inv_mul, weightedMean_add, weightedMean_mul] at hs
  change weightedMean mass (fun ω => M ω ^ 2) ≤ _
  linarith only [hmax, hs]

theorem abs_le_runningAbsMax (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : k < n) (ω : Ω) :
    |X k ω| ≤ runningAbsMax X n ω := by
  induction n with
  | zero => omega
  | succ n ih =>
    change |X k ω| ≤ max (runningAbsMax X n ω) |X n ω|
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem prefix_sq_le (B : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, B i) ^ 2 ≤ n * (∑ i ∈ Finset.range n, B i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ)) B
  simp at h
  exact h.trans (mul_le_mul (by exact_mod_cast hk)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n))

/-- The oscillation of corrected head labels is controlled by the
martingale maximum, the sum of squared drifts, and the incoming-label
corrections. This holds for endpoints chosen after reading the entire list. -/
theorem endpoint_difference_sq_le (X drift correction label : ℕ → Ω → ℝ)
    (base : Ω → ℝ) {n i j : ℕ} (hi : i < n) (hj : j < n) (ω : Ω)
    (hlabel : ∀ k < n, label k ω = base ω + X k ω +
      (∑ l ∈ Finset.range k, drift l ω) + correction k ω) :
    (label i ω - label j ω) ^ 2 ≤
      12 * (runningAbsMax X n ω ^ 2 + n * (∑ k ∈ Finset.range n, drift k ω ^ 2) +
        (∑ k ∈ Finset.range n, correction k ω ^ 2)) := by
  let D := n * (∑ k ∈ Finset.range n, drift k ω ^ 2)
  let C := ∑ k ∈ Finset.range n, correction k ω ^ 2
  let M := runningAbsMax X n ω
  have hpoint (k : ℕ) (hk : k < n) : (label k ω - base ω) ^ 2 ≤ 3 * (M ^ 2 + D + C) := by
    have hM : X k ω ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (X k ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_runningAbsMax X hk ω) 2
    have hD := prefix_sq_le (fun l => drift l ω) hk.le
    change _ ≤ D at hD
    have hC : correction k ω ^ 2 ≤ C :=
      Finset.single_le_sum (fun l _ => sq_nonneg (correction l ω)) (Finset.mem_range.mpr hk)
    let x := X k ω
    let y := ∑ l ∈ Finset.range k, drift l ω
    let z := correction k ω
    rw [hlabel k hk]
    change (base ω + x + y + z - base ω) ^ 2 ≤ _
    change x ^ 2 ≤ M ^ 2 at hM
    change y ^ 2 ≤ D at hD
    change z ^ 2 ≤ C at hC
    nlinarith only [hM, hD, hC, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hdiff : (label i ω - label j ω) ^ 2 ≤
      2 * ((label i ω - base ω) ^ 2 + (label j ω - base ω) ^ 2) := by
    nlinarith only [sq_nonneg (label i ω + label j ω - 2 * base ω)]
  change _ ≤ 12 * (M ^ 2 + D + C)
  linarith only [hdiff, hpoint i hi, hpoint j hj]

/-- A bounded endpoint score may choose either endpoint after the full
exploration. A zero score also covers empty and failed explorations.
The filtration adapter supplies the record-increment test identities. -/
theorem weighted_endpoint_score_le [Fintype Ω] (mass : Ω → ℝ) (hmass : ∀ ω, 0 ≤ mass ω)
    (X drift correction label : ℕ → Ω → ℝ) (base score : Ω → ℝ) (n : ℕ)
    (htest : ∀ k < n, weightedMean mass
      (fun ω => (X n ω - X k ω) * signedRecordGain X k ω) = 0)
    (hlabel : ∀ ω k, k < n → label k ω = base ω + X k ω +
      (∑ l ∈ Finset.range k, drift l ω) + correction k ω)
    (hscore : ∀ ω, score ω = 0 ∨
      ∃ i < n, ∃ j < n, score ω = (label i ω - label j ω) ^ 2) :
    weightedMean mass score ≤
      48 * weightedMean mass (fun ω => X n ω ^ 2) +
      12 * n * weightedMean mass (fun ω => ∑ k ∈ Finset.range n, drift k ω ^ 2) +
      12 * weightedMean mass (fun ω => ∑ k ∈ Finset.range n, correction k ω ^ 2) := by
  have hpt (ω : Ω) : score ω ≤ 12 * (runningAbsMax X n ω ^ 2 +
      n * (∑ k ∈ Finset.range n, drift k ω ^ 2) + (∑ k ∈ Finset.range n, correction k ω ^ 2)) := by
    rcases hscore ω with h | ⟨i, hi, j, hj, h⟩
    · rw [h]
      positivity
    · rw [h]
      exact endpoint_difference_sq_le X drift correction label base hi hj ω (hlabel ω)
  have hb := weightedMean_mono mass hmass hpt
  simp only [weightedMean_mul, weightedMean_add] at hb
  have hm := weighted_runningMax_sq_le mass hmass X n htest
  linarith only [hb, hm]

/-- Orthogonality of each martingale increment to the current label
identifies terminal variance with the total increment variance. -/
theorem weighted_terminal_sq [Fintype Ω] (mass : Ω → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hinit : ∀ ω, X 0 ω = 0)
    (hstep : ∀ k < n, weightedMean mass (fun ω => X k ω * (X (k + 1) ω - X k ω)) = 0) :
    weightedMean mass (fun ω => X n ω ^ 2) =
      ∑ k ∈ Finset.range n, weightedMean mass (fun ω => (X (k + 1) ω - X k ω) ^ 2) := by
  induction n with
  | zero => simp [weightedMean, hinit]
  | succ n ih =>
    have h := hstep n (Nat.lt_succ_self n)
    have hExpand : (fun ω => X (n + 1) ω ^ 2) =
        fun ω => X n ω ^ 2 + 2 * (X n ω * (X (n + 1) ω - X n ω)) +
          (X (n + 1) ω - X n ω) ^ 2 := by
      funext ω
      ring
    rw [hExpand, weightedMean_add, weightedMean_add, weightedMean_mul, h, mul_zero, add_zero,
      ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)), Finset.sum_range_succ]

/-- Initial mean of the conductance test at the source. The incoming
incidence is excluded from the uniform forward choice. -/
theorem source_incomingLabel_mean_le (incoming : ℝ) (forward : Fin 3 → ℝ)
    (h : 0 ≤ incoming) :
    (∑ i, incomingLabel 0 (forward i)) / 3 ≤ (incoming + ∑ i, forward i) / 2 := by
  simp [incomingLabel, Fin.sum_univ_three]
  linarith only [h]

/-- Optional stopping reduces the probability of success to a conductance
bound once the incoming-label test has its initial mean bound. Terminal
and return outcomes may be pooled under the lower bound `-C/2`. -/
theorem weighted_hit_le_conductance [Fintype Ω] (mass : Ω → ℝ)
    (hmass : ∀ ω, 0 ≤ mass ω) (htotal : ∑ ω, mass ω ≤ 1)
    (success : Ω → Bool) (stopped : Ω → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hstop : ∀ ω, (if success ω then 1 else -C / 2) ≤ stopped ω)
    (hmean : weightedMean mass stopped ≤ C / 2) :
    weightedMean mass (fun ω => if success ω then 1 else 0) ≤ C := by
  let hit : Ω → ℝ := fun ω => if success ω then 1 else 0
  have hpoint (ω : Ω) : hit ω - C / 2 ≤ stopped ω := by
    cases h : success ω
    · simpa [hit, h, neg_div] using hstop ω
    · have hsmall : hit ω - C / 2 ≤ 1 := by simp [hit, h]; linarith
      exact hsmall.trans (by simpa [h] using hstop ω)
  have h := (weightedMean_mono mass hmass hpoint).trans hmean
  rw [weightedMean_sub] at h
  have hconst : weightedMean mass (fun _ => C / 2) ≤ C / 2 := by
    unfold weightedMean
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htotal (show 0 ≤ C / 2 by linarith)
  change weightedMean mass hit ≤ C
  linarith only [h, hconst]

/-- Directed trace occurrences from fixed starts may be charged to
distinct incidence names. Naming each active head's four incidences
gives the fourfold bound, regardless of how the occurrences were selected. -/
theorem sum_fixed_start_visits_le [Fintype V] (visits : Finset T)
    (name : T → V × Fin 4) (hinj : Set.InjOn name ↑visits)
    (cost : V → ℝ) (hn : ∀ v, 0 ≤ cost v) :
    (∑ t ∈ visits, cost (name t).1) ≤ 4 * ∑ v, cost v := by
  classical
  calc
    _ = ∑ i ∈ visits.image name, cost i.1 :=
      (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ i : V × Fin 4, cost i.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hn i.1
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.mul_sum]

/-- Aggregate charge bounds using the event at each fixed incidence
and bin. The realized charge can depend on all explored pairings.
Only the dominating event is used in the expectation comparison. -/
theorem weighted_incidence_charges_le [Fintype Ω] [Fintype I] [Fintype B]
    (mass : Ω → ℝ) (hmass : ∀ ω, 0 ≤ mass ω)
    (cost : I → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (scale limit : B → ℝ) (hs : ∀ b, 0 ≤ scale b)
    (event : I → B → Ω → Bool) (charge : I → B → Ω → ℝ)
    (hcharge : ∀ i b ω, charge i b ω ≤
      (cost i * scale b) * (if event i b ω then 1 else 0))
    (hprob : ∀ i b, weightedMean mass (fun ω => if event i b ω then 1 else 0) ≤ limit b) :
    weightedMean mass (fun ω => ∑ i, ∑ b, charge i b ω) ≤
      (∑ i, cost i) * (∑ b, scale b * limit b) := by
  have hm (i : I) (b : B) : weightedMean mass (charge i b) ≤ cost i * scale b * limit b := by
    have h := weightedMean_mono mass hmass (hcharge i b)
    rw [weightedMean_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hprob i b) (mul_nonneg (hc i) (hs b)))
  calc
    _ = ∑ i, ∑ b, weightedMean mass (charge i b) := by
      unfold weightedMean
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i, ∑ b, cost i * scale b * limit b :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hm i b
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- A test is measurable for a finite history when it is constant on
each fiber of the history map. -/
def HistoryMeasurable (history : Ω → H) (test : Ω → ℝ) : Prop :=
  ∀ ⦃ω ω'⦄, history ω = history ω' → test ω = test ω'

private theorem signedRecordGain_history (history : ℕ → Ω → H) (X : ℕ → Ω → ℝ)
    (href : ∀ i j, i ≤ j → ∀ ⦃ω ω'⦄, history j ω = history j ω' → history i ω = history i ω')
    (hX : ∀ k, HistoryMeasurable (history k) (X k)) (k : ℕ) :
    HistoryMeasurable (history k) (signedRecordGain X k) := by
  intro ω ω' he
  have hvalues (j : ℕ) (hj : j ≤ k) : X j ω = X j ω' :=
    hX j (href j k hj he)
  have hmax (j : ℕ) (hj : j ≤ k + 1) : runningAbsMax X j ω = runningAbsMax X j ω' := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [runningAbsMax, ih (by omega), hvalues j (by omega)]
  simp only [signedRecordGain, recordGain, hvalues k le_rfl, hmax (k + 1) le_rfl,
    hmax k (Nat.le_succ k)]

/-- For a finite exploration the martingale identities against a test from
time `k` follow by summing the one-step conditional identities. -/
theorem weighted_martingale_later [Fintype Ω] (mass : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (history : ℕ → Ω → H)
    (href : ∀ i j, i ≤ j → ∀ ⦃ω ω'⦄, history j ω = history j ω' → history i ω = history i ω')
    {k n : ℕ} (hkn : k ≤ n) (test : Ω → ℝ) (ht : HistoryMeasurable (history k) test)
    (hstep : ∀ j < n, ∀ g, HistoryMeasurable (history j) g →
      weightedMean mass (fun ω => (X (j + 1) ω - X j ω) * g ω) = 0) :
    weightedMean mass (fun ω => (X n ω - X k ω) * test ω) = 0 := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk, weightedMean]
  | succ n ih =>
    by_cases hk : k = n + 1
    · simp [hk, weightedMean]
    · have hlt : k ≤ n := by omega
      have hbefore := ih hlt fun j hj => hstep j (Nat.lt_succ_of_lt hj)
      have ht' : HistoryMeasurable (history n) test := by
        intro ω ω' h
        exact ht (href k n hlt h)
      have hafter := hstep n (Nat.lt_succ_self n) test ht'
      rw [show (fun ω => (X (n + 1) ω - X k ω) * test ω) =
        (fun ω => (X (n + 1) ω - X n ω) * test ω + (X n ω - X k ω) * test ω) by
          funext ω; ring,
        weightedMean_add, hafter, hbefore, zero_add]

/-- Stopped endpoint estimate in terms of the sum of conditional
increment variances. The filtration adapter supplies just the one-step
mean identities for tests known at the current head. -/
theorem weighted_endpoint_score_of_history [Fintype Ω] (mass : Ω → ℝ)
    (hmass : ∀ ω, 0 ≤ mass ω) (history : ℕ → Ω → H)
    (href : ∀ i j, i ≤ j → ∀ ⦃ω ω'⦄, history j ω = history j ω' → history i ω = history i ω')
    (X drift correction label : ℕ → Ω → ℝ) (base score : Ω → ℝ) (n : ℕ)
    (hX : ∀ k, HistoryMeasurable (history k) (X k)) (hinit : ∀ ω, X 0 ω = 0)
    (hstep : ∀ j < n, ∀ g, HistoryMeasurable (history j) g →
      weightedMean mass (fun ω => (X (j + 1) ω - X j ω) * g ω) = 0)
    (hlabel : ∀ ω k, k < n → label k ω = base ω + X k ω +
      (∑ l ∈ Finset.range k, drift l ω) + correction k ω)
    (hscore : ∀ ω, score ω = 0 ∨
      ∃ i < n, ∃ j < n, score ω = (label i ω - label j ω) ^ 2) :
    weightedMean mass score ≤
      48 * (∑ k ∈ Finset.range n, weightedMean mass (fun ω => (X (k + 1) ω - X k ω) ^ 2)) +
      12 * n * weightedMean mass (fun ω => ∑ k ∈ Finset.range n, drift k ω ^ 2) +
      12 * weightedMean mass (fun ω => ∑ k ∈ Finset.range n, correction k ω ^ 2) := by
  rw [← weighted_terminal_sq mass X n hinit (fun k hk => ?_)]
  · refine weighted_endpoint_score_le mass hmass X drift correction label base score n
      (fun k hk => ?_) hlabel hscore
    exact weighted_martingale_later mass X history href hk.le (signedRecordGain X k)
      (signedRecordGain_history history X href hX k) hstep
  · simpa only [mul_comm] using hstep k hk (X k) (hX k)

/-- A uniform bound on the weighted dyadic voltage-tail bins. The smallest
positive bin starts at `z`, and the estimate is independent of the number
of available bins in the finite graph. -/
theorem dyadic_tail_charge_le {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (n : ℕ) :
    (∑ k ∈ Finset.range n, (z * (2 : ℝ) ^ k) * Real.exp (-c * (z * (2 : ℝ) ^ k))) ≤
      4 / (c ^ 2 * z) := by
  have hpt (x : ℝ) (hx : 0 < x) : x * Real.exp (-c * x) ≤ 2 / c ^ 2 / x := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have he := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx.le) 2
    norm_num at he
    calc
      x = (2 / c ^ 2 / x) * ((c * x) ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hgeom (m : ℕ) : (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) =
      2 * (1 - (1 / 2 : ℝ) ^ m) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (2 / c ^ 2 / z) * (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      apply (hpt _ (by positivity)).trans_eq
      rw [← div_div, div_eq_mul_inv (2 / c ^ 2 / z), ← inv_pow]
      norm_num
    _ = (2 / c ^ 2 / z) * (2 * (1 - (1 / 2 : ℝ) ^ n)) := by
      rw [← Finset.mul_sum, hgeom]
    _ ≤ (2 / c ^ 2 / z) * 2 := by
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [← div_div]; ring

end Lorentz.Network
