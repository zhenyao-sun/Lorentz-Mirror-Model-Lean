module

public import Lorentz.RootedAnnularTube
public import Lorentz.RootedAnnularLoss
public import Lorentz.ArmCollisionSums.Scales

@[expose] public section

namespace Lorentz

open Geometry Surgery Function MeasureTheory
open scoped Classical

/-- Actual captured terminal paths in one fixed gap. The left and
right windows orient each path. -/
noncomputable def rootedCapturedStarts (v : ℕ) (ω : Config) (g : Fin 9) :
    Finset (CutStub (square 0 (2^v-1))) :=
  Finset.univ.filter (RootedCapturedRoute v ω g)

theorem rootedCapturedStarts_no_reverse {v : ℕ} (hv : 9 ≤ v) {ω : Config} {g : Fin 9}
    {a : CutStub (square 0 (2^v-1))} (ha : a ∈ rootedCapturedStarts v ω g) :
    reverseStub a ω ∉ rootedCapturedStarts v ω g := by
  intro hb
  have ha' := (Finset.mem_filter.mp ha).2.right_window
  have hb' := (Finset.mem_filter.mp hb).2.left_window
  have hN : (512 : ℝ) ≤ (2:ℝ)^v := by
    have h : (512 : ℕ) ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
    exact_mod_cast h
  have hInv : ((2:ℝ)^v)⁻¹ ≤ (512 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
  linarith only [(abs_le.mp ha').1,(abs_le.mp hb').2,hInv]

/-- This fixed-template exception is defined even when the tag is
closed. -/
def rootedFixedGapFailure (i choices : ℕ) (g : Fin 9) : Set Config :=
  {ω | let sites := square 0 (2^(i+1)-1)
    (rootedCapturedStarts (i+1) (Adaptive.extendFilling sites (fun x => ω x)) g).card < choices}

theorem measurableSet_rootedFixedGapFailure (i choices : ℕ) (g : Fin 9) :
    MeasurableSet (rootedFixedGapFailure i choices g) := by
  let sites := square 0 (2^(i+1)-1)
  let bad := {f : sites → Pairing |
    (rootedCapturedStarts (i+1) (Adaptive.extendFilling sites f) g).card < choices}
  have h : Measurable fun ω : Config => fun x : sites => ω x :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.val
  exact (Set.to_countable bad).measurableSet.preimage h

theorem rootedAnnularRouteFailure_subset_fixedGaps {i choices : ℕ} (hi : 9 ≤ i+1) :
    rootedAnnularRouteFailure i choices ⊆ ⋃ g : Fin 9, rootedFixedGapFailure i choices g := by
  intro ω hw
  by_contra hu
  let sites := square 0 (2^(i+1)-1)
  let field := Adaptive.extendFilling sites (fun x => ω x)
  have hOpen : field ∈ rootedExitEvent (i+1) :=
    (rootedExitEvent_congr_of_agree_inside (i+1) (fun x hx =>
      (Adaptive.extendFilling_apply (fun x => ω x) ⟨x,hx⟩).symm)).mp hw.1
  obtain ⟨A⟩ := rootedAnnularArms_nonempty (by omega) hOpen
  have hchoices : choices ≤ (rootedCapturedStarts (i+1) field A.gap).card := by
    by_contra! h
    exact hu (Set.mem_iUnion.mpr ⟨A.gap,h⟩)
  apply hw.2
  exact ⟨⟨A,rootedCapturedStarts (i+1) field A.gap,hchoices,
    fun r hr => RootedCapturedRoute.evidence hi ((Finset.mem_filter.mp hr).2)⟩⟩

theorem rootedAnnularRouteFailure_measureReal_le {i choices : ℕ} (hi : 9 ≤ i+1)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (err : ℝ)
    (h : ∀ g : Fin 9, (iidLaw q hq).real (rootedFixedGapFailure i choices g) ≤ err) :
    (iidLaw q hq).real (rootedAnnularRouteFailure i choices) ≤ 9*err := by
  calc
    _ ≤ (iidLaw q hq).real (⋃ g : Fin 9, rootedFixedGapFailure i choices g) :=
      measureReal_mono (rootedAnnularRouteFailure_subset_fixedGaps hi) (measure_ne_top _ _)
    _ ≤ ∑ g : Fin 9, (iidLaw q hq).real (rootedFixedGapFailure i choices g) :=
      measureReal_iUnion_fintype_le _
    _ ≤ 9*err := by simpa using (Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => h g)

/-- Equation loss18 with explicit constants, given an exponentially
small probability of missing the selected physical routes. -/
theorem rootedLoss_of_route_failure_exp_bound (q : ℝ) (hq : 0 < q ∧ q < 1)
    (i : ℕ) (hi : 9 ≤ i+1) (choices : ℕ) {c A d E : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hd : 0 < d) (hE : 0 ≤ E)
    (hchoices : c * κ q hq (i+1) ≤ choices)
    (hback : κ q hq (i+1-9) ≤ A * κ q hq (i+1))
    (hprob : (iidLaw q hq).real (rootedAnnularRouteFailure i choices) ≤
      9 * (E * Real.exp (-d * κ q hq (i+1)))) :
    let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
    let C := 32 * 9 * (2*M*A+4)^2 * (finiteEnergy q).toReal^2
    let γ := min (c/C) (min d (M*A/192))
    0 < γ ∧
    γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - (9*E+1) * Real.exp (-γ * κ q hq (i+1))) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  let k := κ q hq (i+1)
  let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
  let C := 32 * 9 * (2*M*A+4)^2 * (finiteEnergy q).toReal^2
  let γ := min (c/C) (min d (M*A/192))
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast Fintype.card_pos
  have hk : 0 < k := zero_lt_one.trans_le (one_le_κ q hq (i+1))
  have hEnergy : 0 < (finiteEnergy q).toReal := by
    have hpos := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [finiteEnergy,ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le]
    exact inv_pos.mpr hpos
  have hC : 0 < C := by dsimp [C]; positivity
  have hγ : 0 < γ := lt_min (div_pos hc hC) (lt_min hd (by positivity))
  refine ⟨hγ,?_⟩
  let err := 9 * (E * Real.exp (-d*k))
  have hLoss := rootedLoss_of_actual_annular_routes q hq i hi choices hc hA.le
    hchoices hback hprob
  have hγ₁ : γ ≤ c/C := min_le_left _ _
  have hγ₂ : γ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₃ : γ ≤ M*A/192 := (min_le_right _ _).trans (min_le_right _ _)
  have hExp₁ : Real.exp (-d*k) ≤ Real.exp (-γ*k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ₂) hk.le)
  have hExp₂ : Real.exp (-(M*(A*k))/192) ≤ Real.exp (-γ*k) := by
    rw [show -(M*(A*k))/192 = -(M*A/192)*k by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ₃) hk.le)
  have hErr : err + Real.exp (-(M*(A*k))/192) ≤ (9*E+1)*Real.exp (-γ*k) := by
    unfold err
    rw [add_mul,one_mul,← mul_assoc 9]
    exact add_le_add (mul_le_mul_of_nonneg_left hExp₁ (by positivity)) hExp₂
  let P := rootedExitProb q hq (i+1)
  let D := rootedExitProb q hq i - P
  change (c/C)/k*(P-(err + Real.exp (-(M*(A*k))/192))) ≤ D at hLoss
  change γ/k*(P-(9*E+1)*Real.exp (-γ*k)) ≤ D
  by_cases hnon : 0 ≤ P-(9*E+1)*Real.exp (-γ*k)
  · calc
      _ ≤ (c/C)/k*(P-(9*E+1)*Real.exp (-γ*k)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ₁ hk.le) hnon
      _ ≤ (c/C)/k*(P-(err+Real.exp (-(M*(A*k))/192))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hErr _) (by positivity)
      _ ≤ D := hLoss
  · have hD : 0 ≤ D := by
      change 0 ≤ rootedExitProb q hq i - rootedExitProb q hq (i+1)
      rw [← measureReal_rootedLoss_eq]
      exact measureReal_nonneg
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnon)).trans hD

/-- Apply the annular estimate to the nine fixed-gap failures. -/
theorem rootedLoss_of_captured_U_routes (q : ℝ) (hq : 0 < q ∧ q < 1)
    (i : ℕ) (hi : 9 ≤ i+1) (choices : ℕ) {c A d E : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hd : 0 < d) (hE : 0 ≤ E)
    (hchoices : c * κ q hq (i+1) ≤ choices)
    (hback : κ q hq (i+1-9) ≤ A * κ q hq (i+1))
    (hgap : ∀ g : Fin 9, (iidLaw q hq).real (rootedFixedGapFailure i choices g) ≤
      E * Real.exp (-d * κ q hq (i+1))) :
    let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
    let C := 32 * 9 * (2*M*A+4)^2 * (finiteEnergy q).toReal^2
    let γ := min (c/C) (min d (M*A/192))
    0 < γ ∧
    γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - (9*E+1) * Real.exp (-γ * κ q hq (i+1))) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i+1) :=
  rootedLoss_of_route_failure_exp_bound q hq i hi choices hc hA hd hE hchoices hback
    (rootedAnnularRouteFailure_measureReal_le hi q hq _ hgap)

/-- The same fixed-window test written on a terminal dart list. -/
def rootedCaptureTraceTest (v : ℕ) (g : Fin 9) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    first.tail.2 = (2 : ℤ)^v ∧ last.head.2 = (2 : ℤ)^v ∧
    |(first.tail.1 : ℝ)/(2 : ℝ)^v-(Exposure.entranceGapCoordinate g-1/50)| ≤
      1/5000+((2 : ℝ)^v)⁻¹ ∧
    |(last.head.1 : ℝ)/(2 : ℝ)^v-(Exposure.entranceGapCoordinate g+1/50)| ≤
      1/5000+((2 : ℝ)^v)⁻¹ ∧
    ∀ d ∈ l, rootedUTube (Exposure.entranceGapCoordinate g)
      ((d.point (1/2)).1/(2 : ℝ)^v) ((d.point (1/2)).2/(2 : ℝ)^v)

theorem rootedCaptureTraceTest_iff (v : ℕ) (g : Fin 9) (ω : Config)
    (a : CutStub (square 0 (2^v-1))) :
    rootedCaptureTraceTest v g (a.trace ω) ↔ RootedCapturedRoute v ω g a := by
  constructor
  · rintro ⟨first,last,hfirst,hlast,hU,hV,hL,hR,hTube⟩
    rw [terminal_head?_eq,Option.some.injEq] at hfirst
    rw [terminal_last?_eq_reverseStub,Option.some.injEq] at hlast
    rw [← hfirst] at hU hL
    rw [← hlast,Dart.head_reverse] at hV hR
    exact ⟨hU,hV,hL,hR,hTube⟩
  · intro H
    exact ⟨a.dart,(reverseStub a ω).dart.reverse,terminal_head?_eq a ω,
      terminal_last?_eq_reverseStub ω a,H.starts_top,by simpa only [Dart.head_reverse] using H.ends_top,
      H.left_window,by simpa only [Dart.head_reverse] using H.right_window,H.tube⟩

theorem rootedCapturedStarts_card_eq_windowCount (v : ℕ) (g : Fin 9) (ω : Config) :
    (rootedCapturedStarts v ω g).card =
      LocalCounts.windowCount (fun _ : CutStub (square 0 (2^v-1)) => ())
        (fun _ => square 0 (2^v-1)) id (fun _ => rootedCaptureTraceTest v g) ω := by
  unfold rootedCapturedStarts LocalCounts.windowCount Adaptive.terminalCount
  congr 1
  ext a
  simp [rootedCaptureTraceTest_iff]

theorem rootedCapturedStarts_card_extend (v : ℕ) (g : Fin 9) (ω : Config) :
    (rootedCapturedStarts v (Adaptive.extendFilling (square 0 (2^v-1)) (fun x => ω x)) g).card =
      (rootedCapturedStarts v ω g).card := by
  rw [rootedCapturedStarts_card_eq_windowCount,rootedCapturedStarts_card_eq_windowCount]
  exact LocalCounts.windowCount_extend (sites := square 0 (2^v-1))
    (fun _ : CutStub (square 0 (2^v-1)) => ()) (fun _ => square 0 (2^v-1)) id
    (fun _ => rootedCaptureTraceTest v g) (fun _ _ hx => hx) ω

/-- Apply the actual finite-terminal count lower-tail theorem to the
captured U-route predicate for each fixed gap. -/
theorem rootedFixedGapFailure_of_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (i : ℕ) (g : Fin 9) (m : ℝ)
    (hmean : 2*m ≤ ∫ ω, ((rootedCapturedStarts (i+1) ω g).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real (rootedFixedGapFailure i ⌈m⌉₊ g) ≤ Real.exp (-m/768) := by
  let sites := square 0 (2^(i+1)-1)
  let stat := LocalCounts.windowCount (fun _ : CutStub sites => ()) (fun _ => sites) id
    (fun _ => rootedCaptureTraceTest (i+1) g)
  have hstat (ω : Config) : (rootedCapturedStarts (i+1) ω g).card = stat ω :=
    rootedCapturedStarts_card_eq_windowCount (i+1) g ω
  have hm : 2*m ≤ ∫ ω, (stat ω : ℝ) ∂iidLaw q hq := by simpa only [hstat] using hmean
  have htail := LocalCounts.windowCount_lower_tail_half_scale (sites := sites)
    (fun _ : CutStub sites => ()) (fun _ => sites) id (fun _ => rootedCaptureTraceTest (i+1) g)
    (fun _ _ hx => hx) (fun u v hne => (hne (Subsingleton.elim u v)).elim)
    (fun _ _ he => LocalCounts.stub_eq_of_dart_eq he) q hq (2*m) hm
  have hsub : rootedFixedGapFailure i ⌈m⌉₊ g ⊆ {ω | (stat ω : ℝ) ≤ (2*m)/2} := by
    intro ω hω
    change (stat ω : ℝ) ≤ (2*m)/2
    have h' : (rootedCapturedStarts (i+1) ω g).card < ⌈m⌉₊ := by
      change (rootedCapturedStarts (i+1) (Adaptive.extendFilling sites (fun x => ω x)) g).card < _ at hω
      rwa [rootedCapturedStarts_card_extend] at hω
    have h'' : (stat ω : ℝ) < m := by
      by_contra! hn
      exact (not_le_of_gt h') (Nat.ceil_le.mpr (by simpa only [hstat] using hn))
    linarith
  have h := (measureReal_mono hsub (measure_ne_top _ _)).trans htail
  simpa only [show -(2*m)/1536 = -m/768 by ring] using h

/-- Equation loss18 from the mean lower bound for the nine fixed U
templates. The exponential route failures, the long-terminal tail, and
the weighted inverse count are proved by the preceding theorems. -/
theorem rootedLoss_of_captured_U_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (i : ℕ) (hi : 9 ≤ i+1) {c A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hback : κ q hq (i+1-9) ≤ A * κ q hq (i+1))
    (hmean : ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((rootedCapturedStarts (i+1) ω g).card : ℝ) ∂iidLaw q hq) :
    let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
    let C := 32 * 9 * (2*M*A+4)^2 * (finiteEnergy q).toReal^2
    let γ := min (c/C) (min (c/768) (M*A/192))
    0 < γ ∧
    γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  have h := rootedLoss_of_captured_U_routes q hq i hi ⌈c*κ q hq (i+1)⌉₊
    hc hA (by positivity : 0 < c/768) (by norm_num : (0:ℝ) ≤ 1)
    (Nat.le_ceil _) hback (fun g => by
      have hg := rootedFixedGapFailure_of_mean q hq i g (c*κ q hq (i+1)) (hmean g)
      simpa only [one_mul,show -(c*κ q hq (i+1))/768 = -(c/768)*κ q hq (i+1) by ring] using hg)
  simpa only [show 9 * (1 : ℝ) + 1 = 10 by norm_num] using h

/-- Consume the project's global backwards packing bound at the fixed
lag, and put the annular loss in the eventual form required by the
localization reduction. The only U-route input is the fixed-gap mean. -/
theorem rootedLoss_eventually_of_captured_U_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c B : ℝ} (hc : 0 < c)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((rootedCapturedStarts (i+1) ω g).card : ℝ) ∂iidLaw q hq) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  let A := B * (2 : ℝ)^9
  let M := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)
  let C := 32 * 9 * (2*M*A+4)^2 * (finiteEnergy q).toReal^2
  let γ := min (c/C) (min (c/768) (M*A/192))
  have hB : 1 ≤ B := by
    have h := hback 0 0 le_rfl
    have hk : 0 < κ q hq 0 := zero_lt_one.trans_le (one_le_κ q hq 0)
    apply le_of_mul_le_mul_right ?_ hk
    simpa using h
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le hB) (by positivity)
  have hlag (i : ℕ) (hi : 9 ≤ i+1) : κ q hq (i+1-9) ≤ A * κ q hq (i+1) := by
    have h := hback (i+1-9) (i+1) (by omega)
    rwa [show i+1-(i+1-9) = 9 by omega] at h
  have hev : ∀ᶠ i : ℕ in Filter.atTop, 0 < γ ∧
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
    filter_upwards [hmean,Filter.eventually_ge_atTop (8 : ℕ)] with i hm hi
    exact rootedLoss_of_captured_U_mean q hq i (by omega) hc hA (hlag i (by omega)) hm
  obtain ⟨i,hi⟩ := hev.exists
  exact ⟨γ,hi.1,hev.mono (fun _ h => h.2)⟩

end Lorentz
