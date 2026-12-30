import LorentzMirror.Escape.Coefficient.ShortReturn
import LorentzMirror.Escape.Coefficient.BridgeSeries
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace LorentzMirror.Escape.Coefficient

/-- The step before `j` on the cyclic trace. In particular the predecessor
of time zero is the last incoming step, at time `N-1`. -/
def prevTime (N j : ℕ) : ℕ := if j = 0 then N - 1 else j - 1

/-- Run starts, with the outgoing axis different from the preceding one. -/
def runStarts (s : ℕ → State d) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j => (s (prevTime N j)).2.1 ≠ (s j).2.1)

def sameLine (s : ℕ → State d) (j k : ℕ) : Prop :=
  (s j).2.1 = (s k).2.1 ∧ ∀ i ≠ (s j).2.1, (s j).1 i = (s k).1 i

/-- A planar trace with distinct parallel runs and `n + 2` runs on each
of its two axes. Direction within a run is supplied by the physical dynamics. -/
def RegularShape (s : ℕ → State d) (N : ℕ) (rootAxis : Fin d) (n : ℕ) : Prop :=
  ∃ transverse : Fin d, transverse ≠ rootAxis ∧
    (∀ j < N, (s j).2.1 = rootAxis ∨ (s j).2.1 = transverse) ∧
    ((runStarts s N).filter (fun j => (s j).2.1 = rootAxis)).card = n + 2 ∧
    ((runStarts s N).filter (fun j => (s j).2.1 = transverse)).card = n + 2 ∧
    ∀ j ∈ runStarts s N, ∀ k ∈ runStarts s N, sameLine s j k → j = k

def regularReturnEvent (hd : 0 < d) (N n : ℕ) : Set (Environment d) :=
  {ω | ∃ T, 0 < T ∧ T ≤ N ∧ ω ∈ ExactReturnEvent hd T ∧
    RegularShape (stateAt ω (root hd)) T (Port.first hd).1 n}

theorem regularShape_index_unique {s : ℕ → State d} {N n m : ℕ} {i : Fin d}
    (hn : RegularShape s N i n) (hm : RegularShape s N i m) : n = m := by
  obtain ⟨_, _, _, hn, _⟩ := hn
  obtain ⟨_, _, _, hm, _⟩ := hm
  omega

theorem exactReturnEvent_time_unique {hd : 0 < d} {N M : ℕ} {ω : Environment d}
    (hN : 0 < N) (hM : 0 < M)
    (hn : ω ∈ ExactReturnEvent hd N) (hm : ω ∈ ExactReturnEvent hd M) : N = M := by
  rcases lt_trichotomy N M with h | h | h
  · exact False.elim (hm.2 N hN h hn.1)
  · exact h
  · exact False.elim (hn.2 M hM h hm.1)

theorem disjoint_regularReturnEvents (hd : 0 < d) (N : ℕ) :
    Pairwise (fun n m => Disjoint (regularReturnEvent hd N n) (regularReturnEvent hd N m)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  rintro ω ⟨S, hS, _, hωS, hs⟩ ⟨T, hT, _, hωT, ht⟩
  have he := exactReturnEvent_time_unique hS hT hωS hωT
  subst T
  exact h (regularShape_index_unique hs ht)

theorem regularReturnEvent_subset (hd : 0 < d) (N n : ℕ) :
    regularReturnEvent hd N n ⊆ shortReturnEvent hd N := by
  rintro ω ⟨T, hp, hT, hω, _⟩
  exact ⟨T, hT, hp, hω.1⟩

theorem regularShape_congr {s r : ℕ → State d} {N n : ℕ} {i : Fin d}
    (h : ∀ j < N, s j = r j) : RegularShape s N i n ↔ RegularShape r N i n := by
  have hprev {j : ℕ} (hj : j < N) : prevTime N j < N := by
    unfold prevTime
    split <;> omega
  have hstarts : runStarts s N = runStarts r N := by
    ext j
    simp only [runStarts, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hj, ht⟩ <;> refine ⟨hj, ?_⟩
    · rwa [← h j hj, ← h _ (hprev hj)]
    · rwa [h j hj, h _ (hprev hj)]
  have hrange (j : ℕ) (hj : j ∈ runStarts s N) : j < N :=
    Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hfilter (a : Fin d) :
      (runStarts s N).filter (fun j => (s j).2.1 = a) =
        (runStarts r N).filter (fun j => (r j).2.1 = a) := by
    rw [← hstarts]
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hj => by rw [h j (hrange j hj)])
  have hline (j k : ℕ) (hj : j ∈ runStarts s N) (hk : k ∈ runStarts s N) :
      sameLine s j k ↔ sameLine r j k := by
    unfold sameLine
    rw [h j (hrange j hj), h k (hrange k hk)]
  unfold RegularShape
  refine exists_congr fun transverse => ?_
  simp only [hfilter]
  apply and_congr_right
  intro _
  apply and_congr
  · exact forall_congr' fun j => by
      apply forall_congr'
      intro hj
      rw [h j hj]
  · refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← hstarts]
    exact forall_congr' fun j => forall_congr' fun hj =>
      forall_congr' fun k => forall_congr' fun hk => imp_congr (hline j k hj hk) Iff.rfl

/-- The regular return event is a union over finite words with both the
first-return and geometric conditions. This uses the frozen prefix law. -/
theorem regularReturnEvent_eq_words (hd : 0 < d) (N n : ℕ) :
    regularReturnEvent hd N n =
      ⋃ T : ℕ, ⋃ _ : 0 < T, ⋃ _ : T ≤ N,
        ⋃ v : {v : Fin (T + 1) → Port d //
          FirstReturnWord hd v ∧ RegularShape (wordTrace v) T (Port.first hd).1 n},
          traceEvent (wordTrace v.val) T := by
  ext ω
  constructor
  · rintro ⟨T, hT, hN, hr, hg⟩
    have hw := Set.mem_iUnion.mp (exactReturnEvent_eq_words hd T ▸ hr)
    obtain ⟨⟨v, hv⟩, htrace⟩ := hw
    have he (j : ℕ) (hj : j < T) : stateAt ω (root hd) j = wordTrace v j :=
      hv.1 ▸ htrace j hj.le
    have hshape := (regularShape_congr he).mp hg
    exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨hT, Set.mem_iUnion.mpr
      ⟨hN, Set.mem_iUnion.mpr ⟨⟨v, hv, hshape⟩, htrace⟩⟩⟩⟩
  · intro h
    obtain ⟨T, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hT, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hN, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨⟨v, hv, hshape⟩, htrace⟩ := Set.mem_iUnion.mp h
    have he (j : ℕ) (hj : j < T) : stateAt ω (root hd) j = wordTrace v j :=
      hv.1 ▸ htrace j hj.le
    have hret : ω ∈ ExactReturnEvent hd T := by
      rw [exactReturnEvent_eq_words]
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, htrace⟩
    exact ⟨T, hT, hN, hret, (regularShape_congr he).mpr hshape⟩

theorem measurableSet_regularReturnEvent (hd : 0 < d) (N n : ℕ) :
    MeasurableSet (regularReturnEvent hd N n) := by
  classical
  rw [regularReturnEvent_eq_words]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => traceEvent_measurable

noncomputable def regularProbability (hd : 0 < d) (p : ℝ) (n : ℕ) : ℝ :=
  (environmentLaw d p (regularReturnEvent hd (cutoff p) n)).toReal

/-- Short circuits outside all the regular turn-count classes. -/
def irregularReturnEvent (hd : 0 < d) (N : ℕ) : Set (Environment d) :=
  shortReturnEvent hd N \ (⋃ n, regularReturnEvent hd N n)

noncomputable def irregularProbability (hd : 0 < d) (p : ℝ) : ℝ :=
  (environmentLaw d p (irregularReturnEvent hd (cutoff p))).toReal

theorem shortReturn_decomposition (hd : 0 < d) (p : ℝ) :
    shortReturnProbability hd p =
      irregularProbability hd p + ∑' n, regularProbability hd p n := by
  let U := ⋃ n, regularReturnEvent hd (cutoff p) n
  let S := shortReturnEvent hd (cutoff p)
  let μ := environmentLaw d p
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion (fun n => measurableSet_regularReturnEvent hd _ n)
  have hu : U ⊆ S := Set.iUnion_subset fun n => regularReturnEvent_subset hd _ n
  have h := measure_sdiff_add_inter (μ := μ) S hU
  rw [Set.inter_eq_right.mpr hu] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at he
  change (μ S).toReal = (μ (S \ U)).toReal + ∑' n, (μ (regularReturnEvent hd (cutoff p) n)).toReal
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),
    ← measure_iUnion (disjoint_regularReturnEvents hd _) (measurableSet_regularReturnEvent hd _)]
  exact he.symm

/-- Coefficient at turn count `2(n+2)`. The index is one less in the
elliptic series, which starts with an identically zero term at index zero. -/
noncomputable def regularCoefficient (d n : ℕ) : ℝ :=
  seriesTerm (1 / ((d : ℝ) - 1)^2) (n + 1) / (4 * (2 * (d : ℝ) - 1))

/-- Normalized unrestricted contribution of a pair of bridges. The scale
combines the signed-length parameter, transverse-axis choice and root
orientation in the count. Geometric exclusions are imposed separately. -/
noncomputable def unrestrictedRegularRatio (d n : ℕ) (t : ℝ) : ℝ :=
  countedLengthMass t n * countedMassRatio t n *
    (1 / ((d : ℝ) - 1)^2) ^ (n + 1) / (2 * (d : ℝ) - 1)

theorem unrestrictedRegularRatio_limit (d n : ℕ) :
    Tendsto (unrestrictedRegularRatio d n) (𝓝[>] 0) (𝓝 (regularCoefficient d n)) := by
  have h := (((countedLengthMass_limit n).mul (countedMassRatio_limit n)).mul_const
    ((1 / ((d : ℝ) - 1)^2) ^ (n + 1))).div_const (2 * (d : ℝ) - 1)
  convert h using 2 <;> try rfl
  simp only [regularCoefficient, seriesTerm, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  have hd₀ : 2 * (d : ℝ) - 1 ≠ 0 := by
    cases d with
    | zero => norm_num
    | succ d => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  field_simp
  ring

theorem sum_regularCoefficient {d : ℕ} (hd : 3 ≤ d) :
    ∑' n, regularCoefficient d n = closureConstant d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let z : ℝ := 1 / ((d : ℝ) - 1)^2
  have hpos : 0 < (d : ℝ) - 1 := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one (by positivity)]; nlinarith
  have hs : Summable (seriesTerm z) := by
    have h := (hasSum_integral_series hz hz1).summable.mul_left (2 / Real.pi)
    simpa only [← mul_assoc,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], one_mul] using h
  change (∑' n, seriesTerm z (n + 1) / (4 * (2 * (d : ℝ) - 1))) = _
  have he := hs.tsum_eq_zero_add
  rw [show seriesTerm z 0 = 0 by simp [seriesTerm], zero_add] at he
  rw [tsum_div_const, ← he, closureConstant_eq_series hd]

/-- Transfer from fixed-turn limits and summable domination to the full
short-return coefficient. The explicit final hypothesis isolates the
irregular-word estimate; no late-return assertion is used here. -/
theorem shortReturn_limit_of_regular {d : ℕ} (hd : 3 ≤ d)
    (hd₀ : 0 < d) (B : ℕ → ℝ) (hsum : Summable B)
    (hfixed : ∀ n, Tendsto (fun p => regularProbability hd₀ p n / p) (𝓝[>] 0)
      (𝓝 (regularCoefficient d n)))
    (hbound : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ n, |regularProbability hd₀ p n / p| ≤ B n)
    (hirregular : Tendsto (fun p => shortReturnProbability hd₀ p / p -
      ∑' n, regularProbability hd₀ p n / p) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => shortReturnProbability hd₀ p / p) (𝓝[>] 0)
      (𝓝 (closureConstant d)) := by
  have hs := tendsto_tsum_of_dominated_convergence hsum hfixed
    (hbound.mono fun p hp n => by rw [Real.norm_eq_abs]; exact hp n)
  rw [sum_regularCoefficient hd] at hs
  simpa only [zero_add, sub_add_cancel] using hirregular.add hs

theorem shortReturn_limit_of_estimates {d : ℕ} (hd : 3 ≤ d) (hd₀ : 0 < d)
    (B : ℕ → ℝ) (hsum : Summable B)
    (hfixed : ∀ n, Tendsto (fun p => regularProbability hd₀ p n / p) (𝓝[>] 0)
      (𝓝 (regularCoefficient d n)))
    (hbound : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ n, |regularProbability hd₀ p n / p| ≤ B n)
    (hirregular : Tendsto (fun p => irregularProbability hd₀ p / p) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => shortReturnProbability hd₀ p / p) (𝓝[>] 0)
      (𝓝 (closureConstant d)) := by
  apply shortReturn_limit_of_regular hd hd₀ B hsum hfixed hbound
  convert hirregular using 1
  ext p
  rw [shortReturn_decomposition, add_div, ← tsum_div_const, add_sub_cancel_right]

end LorentzMirror.Escape.Coefficient
