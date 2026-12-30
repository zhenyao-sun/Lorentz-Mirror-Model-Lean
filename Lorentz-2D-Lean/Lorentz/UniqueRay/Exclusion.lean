module

public import Lorentz.UniqueRay.BridgeEstimates
public import Lorentz.UniqueRay.Conclusion

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology

private theorem forwardHeight_add (d : Direction) (x y : Vertex) :
    forwardHeight d (x + y) = forwardHeight d x + forwardHeight d y := by
  cases d <;> simp [forwardHeight, add_comm]

private def maskStrip (d : Direction) (x : Vertex) (L r : ℕ) : Finset Vertex :=
  match d with
  | .east => Finset.Icc (x.1 + 1) (x.1 + L) ×ˢ Finset.Icc (x.2 - 5 * r) (x.2 + 5 * r)
  | .north => Finset.Icc (x.1 - 5 * r) (x.1 + 5 * r) ×ˢ Finset.Icc (x.2 + 1) (x.2 + L)
  | .west => Finset.Icc (x.1 - L) (x.1 - 1) ×ˢ Finset.Icc (x.2 - 5 * r) (x.2 + 5 * r)
  | .south => Finset.Icc (x.1 - 5 * r) (x.1 + 5 * r) ×ˢ Finset.Icc (x.2 - L) (x.2 - 1)

private theorem card_maskStrip (d : Direction) (x : Vertex) (L r : ℕ) :
    (maskStrip d x L r).card = L * (10 * r + 1) := by
  have short₁ (z : ℤ) : (z + (L : ℤ) + 1 - (z + 1)).toNat = L := by omega
  have short₂ (z : ℤ) : (z - 1 + 1 - (z - (L : ℤ))).toNat = L := by omega
  have long (z : ℤ) : (z + 5 * (r : ℤ) + 1 - (z - 5 * (r : ℤ))).toNat =
      10 * r + 1 := by omega
  cases d <;> simp only [maskStrip, Finset.card_product, Int.card_Icc, short₁, short₂, long]
  all_goals ac_rfl

private theorem mem_maskStrip {d : Direction} {x y : Vertex} {L r : ℕ}
    (hlo : y ∈ freshHalfPlane x d) (hhi : forwardHeight d y ≤ forwardHeight d x + L)
    (hclose : latticeSupDistance y (x + d.step) ≤ 5 * r) : y ∈ maskStrip d x L r := by
  have hc : Geometry.supRadius (x + d.step) y ≤ (5 : ℤ) * (r : ℤ) := by
    rw [← cast_latticeSupDistance]
    exact_mod_cast hclose
  rw [← show ((5 * r : ℕ) : ℤ) = 5 * (r : ℤ) by push_cast; rfl,
    Geometry.supRadius_le_iff_mem_square, mem_square] at hc
  change forwardHeight d x < forwardHeight d y at hlo
  cases d <;> simp [maskStrip, forwardHeight, Direction.step] at * <;> omega

private theorem mem_maskStrip_of_not_fits {sites : Finset Vertex} {d : Direction} {x : Vertex}
    {a : Dart} {L r : ℕ} (hsites : sites ⊆ square 0 L)
    (hfresh : a.tail ∈ freshHalfPlane x d)
    (hclose : latticeSupDistance a.tail (x + d.step) ≤ 5 * r)
    (hfit : ¬ observationFits sites (freshHalfPlane x d) a) :
    a.tail ∈ maskStrip d x L r := by
  apply mem_maskStrip hfresh _ hclose
  obtain ⟨v, hv, hnot⟩ := not_forall₂.mp hfit
  change ¬ forwardHeight d x < forwardHeight d (a.tail + v) at hnot
  rw [forwardHeight_add] at hnot
  have hv' := (forwardHeight_mem_square L d (hsites hv)).1
  omega

private theorem orbit_natCast (ω : Config) (root : Dart) (n : ℕ) :
    orbit ω root (n : ℤ) = (successor ω)^[n] root := by
  rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]

theorem card_masked_freshSteps_le {ω : Config} {root : Dart} (hroot : ¬ Periodic ω root)
    {sites : Finset Vertex} {L start n r : ℕ} (hsites : sites ⊆ square 0 L)
    {x : Vertex} {d : Direction} (hconf : ω ∈ halfPlaneConfined x d n r)
    (htime : ∀ j < n, freshDeparture ω x d j = (successor ω)^[start + j] root) :
    ((Finset.range n).filter fun j ↦
      ¬ observationFits sites (freshHalfPlane x d) (freshDeparture ω x d j)).card ≤
      4 * (L * (10 * r + 1)) := by
  let bad := (Finset.range n).filter fun j ↦
    ¬ observationFits sites (freshHalfPlane x d) (freshDeparture ω x d j)
  let time : ℕ ↪ ℤ := ⟨fun j ↦ (start + j : ℕ), fun i j h ↦ by
    exact Nat.add_left_cancel (Int.ofNat_inj.mp h)⟩
  have htail (j : ℤ) (hj : j ∈ bad.map time) : (orbit ω root j).tail ∈ maskStrip d x L r := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hkn, hkbad⟩ := Finset.mem_filter.mp hk
    have hs := hconf k (Finset.mem_range.mp hkn)
    have he : orbit ω root (time k) = freshDeparture ω x d k := by
      rw [htime k (Finset.mem_range.mp hkn)]
      exact orbit_natCast ω root (start + k)
    rw [he]
    exact mem_maskStrip_of_not_fits hsites
      (by simpa only [freshDeparture, Function.iterate_succ_apply', successor_tail] using hs.1)
      (by simpa only [freshDeparture, Function.iterate_succ_apply', successor_tail] using hs.2)
      hkbad
  simpa [card_maskStrip, bad] using
    card_orbit_indices_le_of_tails hroot (maskStrip d x L r) (bad.map time) htail

private theorem absoluteTime_le_of_firstArrival {ω : Config} {root : Dart} {r t : ℕ}
    (hroot : root.tail ∈ square 0 r) (hs : ¬ Periodic ω root)
    (ht : FirstArrival ω root (square 0 r) t) :
    t ≤ 4 * (2 * r + 1) ^ 2 := by
  apply orbit_segment_length_le_of_square hs 0 r 0 t
  intro j
  rcases j with ⟨j, hj⟩
  rw [zero_add, orbit_natCast]
  cases j with
  | zero => exact hroot
  | succ k =>
    rw [Function.iterate_succ_apply', successor_tail]
    exact ht.2 k (by omega)

private theorem sum_mask_error_le {ω : Config} {root : Dart} (hroot : ¬ Periodic ω root)
    {sites : Finset Vertex} {L start n r : ℕ} (hsites : sites ⊆ square 0 L)
    {x : Vertex} {d : Direction} (hconf : ω ∈ halfPlaneConfined x d n r)
    (htime : ∀ j < n, freshDeparture ω x d j = (successor ω)^[start + j] root)
    {f : ParticleState → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (start + j) *
      f (particleFrame ω ((successor ω)^[start + j] root))) -
      freshAlternatingSum sites f ω x d start n ≤ (4 : ℝ) * L * (10 * r + 1) := by
  let bad (j : ℕ) := ¬ observationFits sites (freshHalfPlane x d) (freshDeparture ω x d j)
  let term (j : ℕ) := (-1 : ℝ) ^ (start + j) * f (particleFrame ω (freshDeparture ω x d j))
  have hcard := card_masked_freshSteps_le hroot hsites hconf htime
  have he :
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (start + j) *
        f (particleFrame ω ((successor ω)^[start + j] root))) -
        freshAlternatingSum sites f ω x d start n =
      ∑ j ∈ (Finset.range n).filter bad, term j := by
    rw [Finset.sum_filter, freshAlternatingSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← htime j (Finset.mem_range.mp hj)]
    by_cases hb : bad j
    · simp [bad, term, maskedValue] at hb ⊢
      simp [hb]
    · have hfit : observationFits sites (freshHalfPlane x d) (freshDeparture ω x d j) :=
        not_not.mp hb
      simp [term, maskedValue, hfit]
  rw [he]
  calc
    _ ≤ ∑ _ ∈ (Finset.range n).filter bad, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
      simpa [term, abs_mul, abs_pow] using hf (particleFrame ω (freshDeparture ω x d j))
    _ = (((Finset.range n).filter bad).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (show ((Finset.range n).filter bad).card ≤ 4 * L * (10 * r + 1)
                  by simpa [Nat.mul_assoc] using hcard)

private theorem Bridge.actualTestClock (b : Bridge) (t : ℕ) :
    b.testParity (t + 2) = t + b.duration + 1 := by
  cases b <;> simp [Bridge.testParity, Bridge.duration, Nat.add_assoc]

private theorem same_root_frame (s : ParticleState) :
    particleFrame s.1 (⟨0, s.2⟩ : Dart) = s := by
  apply Prod.ext
  · funext z
    simp [particleFrame, translateConfig]
  · rfl

private theorem eventually_stoppedBridge_failure {δ : ℝ} (hδ : 0 < δ)
    {B : Set ParticleState} {c : ℝ} (hc : c = 1 ∨ c = -1) (sites : Finset Vertex)
    {s : ParticleState} (hs : s ∈ rootSurvival)
    (hsegments : ∀ W ≥ (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ start length : ℕ,
      ((start + length : ℕ) : ℝ) ≤ (40 + δ) * (r : ℝ) ^ 2 →
      δ / 2 * (r : ℝ) ^ 2 ≤ (length : ℝ) →
      W * (r : ℝ) < ∑ j ∈ Finset.range length,
        (-1 : ℝ) ^ (start + j) * (c * (if particleShift^[start + j] s ∈ B then 1 else -1))) :
    ∀ᶠ r : ℕ in atTop, s ∉ particleStoppedBridge r ∅ sites
      (fun s ↦ c * (if s ∈ B then 1 else -1)) ⌊δ * (r : ℝ) ^ 2⌋₊ r := by
  let root : Dart := ⟨0, s.2⟩
  let f : ParticleState → ℝ := fun s ↦ c * (if s ∈ B then 1 else -1)
  let L := sites.sup fun x ↦ (Geometry.supRadius 0 x).toNat
  have hsites : sites ⊆ square 0 L := by
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hbound : (Geometry.supRadius 0 x).toNat ≤ L := Finset.le_sup (f := fun x ↦ (Geometry.supRadius 0 x).toNat) hx
    omega
  have hf (u : ParticleState) : |f u| ≤ 1 := by
    have hc' : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
    simp only [f, abs_mul, hc', one_mul]
    split <;> norm_num
  have hlarge : ∀ᶠ r : ℕ in atTop, max 1 (2 / δ) ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  filter_upwards [hlarge, hsegments (44 * L) (by positivity)] with r hr hpos
  intro hB
  let n := ⌊δ * (r : ℝ) ^ 2⌋₊
  change s.1 ∈ stoppedTest root (square 0 r) ∅ (bridgeRecordTest sites f n r) at hB
  obtain ⟨key, hrecord, htest⟩ := Set.mem_iUnion.mp hB
  have ht : FirstArrival s.1 root (square 0 r) key.1 := hrecord.1
  have he : key.2.1 = (successor s.1)^[key.1] root :=
    (congrArg (fun k : ArrivalKey ↦ k.2.1) hrecord.2).symm
  have hb : ∃ b : Bridge, s.1 ∈ b.successTest sites f key.2.1.head key.2.1.direction
      (key.1 + 2) n r := by
    exact htest.elim (fun h ↦ ⟨.straight, h⟩) (fun h ↦ ⟨.lateral, h⟩)
  obtain ⟨b, hpattern, hconf, hnonpos⟩ := hb
  let x := (b.entrance key.2.1.head key.2.1.direction).tail
  let d := key.2.1.direction
  let start := b.testParity (key.1 + 2)
  have hent : b.entrance key.2.1.head d = (⟨x, d⟩ : Dart) := by
    cases b <;> rfl
  have htime (j : ℕ) (_ : j < n) : freshDeparture s.1 x d j =
      (successor s.1)^[start + j] root := by
    dsimp only [start]
    rw [freshDeparture, ← hent, ← b.entrance_eq_iterate key.2.1 hpattern, he,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, b.actualTestClock]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hroot : root.tail ∈ square 0 r := by simp [root, mem_square]
  have htbound := absoluteTime_le_of_firstArrival hroot hs ht
  have hstartbound : start ≤ 4 * (2 * r + 1) ^ 2 + 3 := by
    change b.testParity (key.1 + 2) ≤ _
    rw [b.actualTestClock]
    have hb' : b.duration ≤ 2 := by cases b <;> decide
    omega
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := (le_max_left _ _).trans hr
  have hstartbound' : (start : ℝ) ≤ 4 * (2 * (r : ℝ) + 1) ^ 2 + 3 := by
    exact_mod_cast hstartbound
  have hnhi : (n : ℝ) ≤ δ * (r : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hclock : ((start + n : ℕ) : ℝ) ≤ (40 + δ) * (r : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((r : ℝ) - 1)]
  have hrδ := (div_le_iff₀ hδ).mp ((le_max_right 1 (2 / δ)).trans hr)
  have hnlo : δ / 2 * (r : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hn := Nat.lt_floor_add_one (δ * (r : ℝ) ^ 2)
    have hlarge' : 2 ≤ δ * (r : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
        (show 0 ≤ δ * (r : ℝ) by positivity)]
    change δ / 2 * (r : ℝ) ^ 2 ≤ (⌊δ * (r : ℝ) ^ 2⌋₊ : ℝ)
    linarith
  have herr := sum_mask_error_le hs hsites hconf htime hf
  have hsample := hpos start n hclock hnlo
  have hstates (j : ℕ) : particleFrame s.1 ((successor s.1)^[start + j] root) =
      particleShift^[start + j] s := by
    rw [← particleShift_iterate_particleFrame, show particleFrame s.1 root = s from same_root_frame s]
  have hsum :
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (start + j) *
        f (particleFrame s.1 ((successor s.1)^[start + j] root))) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (start + j) *
        (c * (if particleShift^[start + j] s ∈ B then 1 else -1)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hstates j]
  change (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (start + j) *
        f (particleFrame s.1 ((successor s.1)^[start + j] root))) -
      freshAlternatingSum sites f s.1 x d start n ≤ _ at herr
  rw [hsum] at herr
  change freshAlternatingSum sites f s.1 x d start n ≤ 0 at hnonpos
  have hlinear : (4 : ℝ) * L * (10 * r + 1) ≤ (44 * L) * (r : ℝ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (show 0 ≤ (r : ℝ) - 1 by linarith)]
  linarith

/-- A measurable sign that flips along every surviving root would contradict
the conditional stopped-bridge estimates. -/
theorem no_ae_measurable_alternating_sign {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1)
    (hflip : ∀ᵐ s ∂(particleLaw q hq).restrict rootSurvival,
      sign (particleShift s) = -sign s) : False := by
  obtain ⟨δ, c₀, C₀, hδ, hc₀, hC₀, hest⟩ := exists_stoppedBridge_radius_estimates h
  obtain ⟨B, c, G, hB, hc, hG, hGsub, hGpos, hpos⟩ :=
    exists_positive_confined_sign_event_ae h hm hsign hflip
      (C := 40 + δ) (δ := δ / 2) (by positivity) (by positivity)
  let f : ParticleState → ℝ := fun s ↦ c * (if s ∈ B then 1 else -1)
  have hf : Measurable f :=
    measurable_const.mul (Measurable.ite hB.measurable measurable_const measurable_const)
  obtain ⟨sites, hloc⟩ := observesOnly_local_sign hB c
  let tests (r : ℕ) := particleStoppedBridge r ∅ sites f ⌊δ * (r : ℝ) ^ 2⌋₊ r
  refine contradiction_of_local_two_radius (particleLaw q hq) hG hGpos tests
    (fun r ↦ measurableSet_particleStoppedBridge r ∅ sites hf _ r) hc₀ hC₀ ?_ ?_
  · intro s hs
    exact eventually_atTop.mp (eventually_stoppedBridge_failure hδ hc sites (hGsub hs) (hpos s hs))
  · intro A hA hApos hcond
    exact hest sites f hf hloc A hA hApos (hcond.trans (measureReal_mono hGsub))

theorem no_measurable_alternating_sign {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1)
    (hflip : ∀ s ∈ rootSurvival, sign (particleShift s) = -sign s) : False :=
  no_ae_measurable_alternating_sign h hm hsign
    ((ae_restrict_mem measurableSet_rootSurvival).mono hflip)

end Lorentz.UniqueRay
