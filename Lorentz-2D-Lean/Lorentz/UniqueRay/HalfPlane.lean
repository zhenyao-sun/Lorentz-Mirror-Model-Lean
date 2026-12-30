module

public import Lorentz.SpanPiece
public import Lorentz.UniqueRay.Bridge
public import Lorentz.UniqueRay.RootedAdapter
public import Lorentz.LocalCounts.TerminalPaths

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Convert long half-plane terminal witnesses into the uniform entrance
probability bound. The inputs require actual admissible pieces in the
common dyadic square and a uniform probability for the translated starts. -/
theorem halfPlaneEntrance_probability_le_of_packing
    {q : ℝ} {hq : 0 < q ∧ q < 1} {K : ℝ}
    (hpack : ∀ i, κ q hq i ≤ K) (i N : ℕ) {inside : Finset Vertex}
    (start : Fin N ↪ CutStub inside) (success : Fin N → Set Config)
    (hmeas : ∀ j, MeasurableSet (success j))
    (piece : Config → CutStub inside → List Dart)
    (hsub : ∀ ω j, ω ∈ success j → ∀ d ∈ piece ω (start j), d ∈ (start j).trace ω)
    (hwindow : ∀ ω j, ω ∈ success j → ∀ d ∈ piece ω (start j),
      d ∈ windowDarts (square 0 (8 * 2 ^ i + 1)))
    (hadm : ∀ ω j, ω ∈ success j →
      TraceSegment.admissible ω (squarePoints 0 (8 * 2 ^ i)) (2 ^ i) (piece ω (start j)))
    {p : ℝ} (huniform : ∀ j, (iidLaw q hq).real (success j) = p) :
    (N : ℝ) * p ≤ 2 * K := by
  classical
  let tally (ω : Config) : ℝ := ∑ j : Fin N, (success j).indicator (fun _ ↦ (1 : ℝ)) ω
  have htally : Integrable tally (iidLaw q hq) :=
    integrable_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j)
  have htallyIntegral : (∫ ω, tally ω ∂iidLaw q hq) = (N : ℝ) * p := by
    change (∫ ω, ∑ j : Fin N, (success j).indicator (fun _ ↦ (1 : ℝ)) ω ∂iidLaw q hq) = _
    rw [integral_finsetSum _ (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j))]
    simp [integral_indicator (hmeas _), huniform]
  have hcount (ω : Config) : tally ω ≤ (2 : ℝ) * (scalePacking ω i : ℝ) := by
    let J := Finset.univ.filter (fun j : Fin N ↦ ω ∈ success j)
    let S := J.map start
    have hcard : S.card ≤ 2 * scalePacking ω i := by
      unfold scalePacking
      apply Surgery.oriented_terminal_count_le_two_mul_packing ω S (piece ω) _ _ _
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
        exact hsub ω j (Finset.mem_filter.mp hj).2
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
        exact hwindow ω j (Finset.mem_filter.mp hj).2
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
        exact hadm ω j (Finset.mem_filter.mp hj).2
    have hEq : tally ω = (S.card : ℝ) := by
      simp [tally, S, J, Set.indicator_apply, Finset.sum_boole]
    rw [hEq]
    exact_mod_cast hcard
  have hcompare :=
    integral_mono htally ((integrable_scalePacking (iidLaw q hq) i).const_mul (2 : ℝ)) hcount
  rw [htallyIntegral, integral_const_mul] at hcompare
  have hk := hpack i
  unfold κ at hk
  linarith

def latticeSupDistance (x y : Vertex) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

theorem latticeSupDistance_add (x y v : Vertex) :
    latticeSupDistance (x + v) (y + v) = latticeSupDistance x y := by
  simp [latticeSupDistance, add_sub_add_right_eq_sub]

/-- Travel from the normal entrance until the first departure from the
fresh half-plane, attaining the given distance before departing. -/
def halfPlaneReaches (x : Vertex) (d : Direction) (radius : ℕ) : Set Config :=
  {ω | ∃ n : ℕ,
    (∀ j ≤ n, ((successor ω)^[j] (⟨x, d⟩ : Dart)).head ∈ freshHalfPlane x d) ∧
    radius ≤ latticeSupDistance ((successor ω)^[n] (⟨x, d⟩ : Dart)).head (x + d.step)}

theorem measurableSet_halfPlaneReaches (x : Vertex) (d : Direction) (radius : ℕ) :
    MeasurableSet (halfPlaneReaches x d radius) := by
  let head (n : ℕ) (ω : Config) := ((successor ω)^[n] (⟨x, d⟩ : Dart)).head
  have hh (n : ℕ) : Measurable (head n) :=
    (measurable_of_countable Dart.head).comp (measurable_forwardOrbit _ n)
  have heq : halfPlaneReaches x d radius =
      ⋃ n : ℕ, (⋂ j : ℕ, ⋂ (_ : j ≤ n), head j ⁻¹' freshHalfPlane x d) ∩
        head n ⁻¹' {y | radius ≤ latticeSupDistance y (x + d.step)} := by
    ext ω
    simp [halfPlaneReaches, head]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      hh j ((Set.to_countable _).measurableSet)).inter
      (hh n ((Set.to_countable _).measurableSet))

theorem freshHalfPlane_add_iff (x y v : Vertex) (d : Direction) :
    y + v ∈ freshHalfPlane (x + v) d ↔ y ∈ freshHalfPlane x d := by
  change forwardHeight d (x + v) < forwardHeight d (y + v) ↔
    forwardHeight d x < forwardHeight d y
  cases d <;> simp [forwardHeight] <;> omega

theorem translated_head_iterate (ω : Config) (x v : Vertex) (d : Direction) (j : ℕ) :
    ((successor ω)^[j] (⟨x + v, d⟩ : Dart)).head =
      ((successor (translateConfig v ω))^[j] (⟨x, d⟩ : Dart)).head + v := by
  have hhead (e : Dart) : (e.translate v).head = e.head + v := by
    simp [Dart.translate, Dart.head, add_right_comm]
  rw [← hhead]
  exact (congrArg Dart.head ((translate_successor v ω).iterate_right j
    (⟨x, d⟩ : Dart))).symm

theorem halfPlaneReaches_translate_preimage (x v : Vertex) (d : Direction) (radius : ℕ) :
    translateConfig v ⁻¹' halfPlaneReaches x d radius = halfPlaneReaches (x + v) d radius := by
  ext ω
  have hbase : (x + v) + d.step = (x + d.step) + v := add_right_comm _ _ _
  simp only [halfPlaneReaches, Set.mem_preimage, Set.mem_ofPred_eq, translated_head_iterate, hbase,
    freshHalfPlane_add_iff, latticeSupDistance_add]

theorem iidLaw_halfPlaneReaches_translate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x v : Vertex) (d : Direction) (radius : ℕ) :
    iidLaw q hq (halfPlaneReaches (x + v) d radius) = iidLaw q hq (halfPlaneReaches x d radius) := by
  have hm : Measurable (translateConfig v) :=
    .of_eval fun y ↦ measurable_pi_apply (y + v)
  rw [← halfPlaneReaches_translate_preimage, ← Measure.map_apply hm
      (measurableSet_halfPlaneReaches x d radius), iidLaw_translate]

theorem cast_latticeSupDistance (x y : Vertex) :
    (latticeSupDistance x y : ℤ) = Geometry.supRadius y x := by
  simp [latticeSupDistance, Geometry.supRadius, Nat.cast_max]

theorem halfPlaneReaches_exists_first_hit {ω : Config} {x : Vertex} {d : Direction} {radius : ℕ}
    (hs : ω ∈ halfPlaneReaches x d radius) :
    ∃ n : ℕ, (∀ j ≤ n, ((successor ω)^[j] (⟨x, d⟩ : Dart)).head ∈ freshHalfPlane x d ∧
      Geometry.supRadius (x + d.step) ((successor ω)^[j] (⟨x, d⟩ : Dart)).head ≤ radius) ∧
      Geometry.supRadius (x + d.step) ((successor ω)^[n] (⟨x, d⟩ : Dart)).head = radius := by
  obtain ⟨n, hstay, hreach⟩ := hs
  let origin := x + d.step
  let f (j : ℕ) := Geometry.supRadius origin ((successor ω)^[j] (⟨x, d⟩ : Dart)).head
  have hh : ∃ j, (radius : ℤ) ≤ f j := by
    refine ⟨n, ?_⟩
    have h := Int.ofNat_le.mpr hreach
    rwa [cast_latticeSupDistance] at h
  let first := Geometry.firstAtLeast f radius hh
  have hfirst : first ≤ n := by
    apply Geometry.firstAtLeast_le_of_hit
    have h := Int.ofNat_le.mpr hreach
    rwa [cast_latticeSupDistance] at h
  have hlevel : f first = radius := by
    apply Geometry.firstAtLeast_exact
    · simp [f, origin, Dart.head]
    · intro j
      rw [show f (j + 1) =
          Geometry.supRadius origin ((successor ω) ((successor ω)^[j] (⟨x, d⟩ : Dart))).head by
        simp [f, Function.iterate_succ_apply']]
      exact (Geometry.supRadius_step origin _).trans_eq (by rw [successor_tail])
  refine ⟨first, fun j hj ↦ ⟨hstay j (hj.trans hfirst), ?_⟩, hlevel⟩
  change f j ≤ radius
  rcases eq_or_lt_of_le hj with rfl | hj'
  · exact hlevel.le
  · exact (Geometry.lt_before_firstAtLeast f radius hh hj').le

def eastHalfWindow (r : ℕ) : Finset Vertex :=
  (square 0 (8 * r)).filter fun x ↦ 0 < x.1

def eastHalfStub (r l : ℕ) (hr : 0 < r) (hl : l ≤ 2 * r) (j : Fin l) :
    CutStub (eastHalfWindow r) where
  dart := ⟨(0, j.val), .east⟩
  head_inside := by
    simp only [eastHalfWindow, Finset.mem_filter, Dart.head, Direction.step, Prod.mk_add_mk,
      zero_add, add_zero, mem_square, Prod.fst_zero, Prod.snd_zero]
    have hj : (j.val : ℤ) < (l : ℤ) := Int.ofNat_lt.mpr j.isLt
    have hl' : (l : ℤ) ≤ 2 * (r : ℤ) := by exact_mod_cast hl
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    omega
  tail_outside := by simp [eastHalfWindow]

private theorem squarePoints_from_eastStub_subset (r l : ℕ) (hl : l ≤ 2 * r) (j : Fin l) :
    squarePoints (0, j.val) r ⊆ squarePoints 0 (8 * r) := by
  intro p hp
  obtain ⟨ha, hb, hc, hd⟩ := hp
  have hj : (j.val : ℝ) < (l : ℝ) := by exact_mod_cast j.isLt
  have hl' : (l : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hl
  have hnon : 0 ≤ (j.val : ℝ) := by positivity
  have hr : 0 ≤ (r : ℝ) := by positivity
  simp only [squarePoints, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    zero_add, zero_sub, Nat.cast_mul, Nat.cast_ofNat]
  norm_num at ha hb
  change (j.val : ℝ) - r ≤ p.2 at hc
  change p.2 ≤ (j.val : ℝ) + r at hd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exists_eastHalfStub_admissible_piece (ω : Config) (r l : ℕ)
    (hr : 0 < r) (hrl : r ≤ l) (hl : l ≤ 2 * r) (j : Fin l)
    (hs : ω ∈ halfPlaneReaches (0, j.val) .east l) :
    let start := eastHalfStub r l hr hl j
    ∃ piece : List Dart, (∀ d ∈ piece, d ∈ start.trace ω) ∧
      TraceSegment.admissible ω (squarePoints 0 (8 * r)) r piece := by
  intro a
  obtain ⟨n, hbefore, hhit⟩ := halfPlaneReaches_exists_first_hit hs
  let point (k : ℕ) : Vertex := ((successor ω)^[k] a.dart).head
  have hpoint (k : ℕ) (hk : k ≤ n) : point k ∈ eastHalfWindow r := by
    have hfresh : 0 < (point k).1 := (hbefore k hk).1
    have hbound : Geometry.supRadius (1, j.val) (point k) ≤ l := (hbefore k hk).2
    rw [Geometry.supRadius, max_le_iff, abs_le, abs_le] at hbound
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hbound
    rw [eastHalfWindow, Finset.mem_filter, mem_square]
    refine ⟨?_, hfresh⟩
    have hj : (j.val : ℤ) < (l : ℤ) := Int.ofNat_lt.mpr j.isLt
    have hl' : (l : ℤ) ≤ 2 * (r : ℤ) := by exact_mod_cast hl
    have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  have hn : n < a.exitIndex ω := by
    by_contra! h
    exact a.head_exitIndex ω (hpoint _ h)
  have hsup : (r : ℤ) ≤ Geometry.supRadius a.dart.tail (point n) := by
    have hfresh : 0 < (point n).1 := (hbefore n le_rfl).1
    have hlhit : Geometry.supRadius (1, j.val) (point n) = l := hhit
    have hmono : Geometry.supRadius (1, j.val) (point n) ≤
        Geometry.supRadius (0, j.val) (point n) := by
      unfold Geometry.supRadius
      apply max_le_max _ le_rfl
      change |(point n).1 - 1| ≤ |(point n).1 - 0|
      rw [sub_zero, abs_of_nonneg (show 0 ≤ (point n).1 - 1 by omega),
        abs_of_nonneg hfresh.le]
      omega
    exact (Int.ofNat_le.mpr hrl).trans ((le_of_eq hlhit.symm).trans hmono)
  have hhit' : ∃ k ≤ (a.trace ω).length, (r : ℤ) ≤
      Geometry.supRadius a.dart.tail ((successor ω)^[k] a.dart).tail := by
    refine ⟨n + 1, by simpa [CutStub.trace] using hn.le, ?_⟩
    rwa [Function.iterate_succ_apply', successor_tail]
  have hhead : (a.trace ω).head? = some a.dart := by simp [CutStub.trace]
  obtain ⟨piece, hp, hadm⟩ := Geometry.exists_admissible_square_prefix ω a.dart (a.trace ω)
    hhead (a.trace_follows ω) (a.trace_bond_nodup ω) r hr hhit'
  refine ⟨piece, fun _ h ↦ hp.subset h, ?_⟩
  obtain ⟨hnil, hnodup, hfollows, u, v, hu, hv, htrim, hsubset, hspan⟩ := hadm
  exact ⟨hnil, hnodup, hfollows, u, v, hu, hv, htrim,
    hsubset.trans (squarePoints_from_eastStub_subset r l hl j), hspan⟩

theorem eastHalfPlaneReaches_dyadic_upper {q : ℝ} {hq : 0 < q ∧ q < 1}
    {K : ℝ} (hpack : ∀ i, κ q hq i ≤ K) (i l : ℕ)
    (hrl : 2 ^ i ≤ l) (hl : l ≤ 2 * 2 ^ i) :
    (l : ℝ) * (iidLaw q hq).real (halfPlaneReaches 0 .east l) ≤ 2 * K := by
  classical
  let r := 2 ^ i
  have hr : 0 < r := by dsimp [r]; positivity
  let start : Fin l ↪ CutStub (eastHalfWindow r) :=
    ⟨eastHalfStub r l hr hl, fun j k h ↦ Fin.ext (by
      have hy := congrArg (fun a : CutStub (eastHalfWindow r) ↦ a.dart.tail.2) h
      exact Int.ofNat_inj.mp hy)⟩
  let success (j : Fin l) := halfPlaneReaches (0, j.val) .east l
  have hw (ω : Config) (a : CutStub (eastHalfWindow r))
      (h : ∃ j, start j = a ∧ ω ∈ success j) :
      ∃ piece : List Dart, (∀ d ∈ piece, d ∈ a.trace ω) ∧
        TraceSegment.admissible ω (squarePoints 0 (8 * r)) r piece := by
    obtain ⟨j, rfl, h⟩ := h
    exact exists_eastHalfStub_admissible_piece ω r l hr hrl hl j h
  let piece (ω : Config) (a : CutStub (eastHalfWindow r)) :=
    if h : ∃ j, start j = a ∧ ω ∈ success j then Classical.choose (hw ω a h) else []
  have hs (ω : Config) (j : Fin l) (hs : ω ∈ success j) :
      (∀ d ∈ piece ω (start j), d ∈ (start j).trace ω) ∧
        TraceSegment.admissible ω (squarePoints 0 (8 * r)) r (piece ω (start j)) := by
    have h : ∃ k, start k = start j ∧ ω ∈ success k := ⟨j, rfl, hs⟩
    simpa only [piece, dite_eq_left h] using Classical.choose_spec (hw ω (start j) h)
  apply halfPlaneEntrance_probability_le_of_packing hpack i l start success
    (fun j ↦ measurableSet_halfPlaneReaches _ _ _) piece
    (fun ω j h ↦ (hs ω j h).1) (fun ω j h _ hd ↦
      TraceSegment.mem_windowDarts_of_admissible (hs ω j h).2 hd) (fun ω j h ↦ by
      simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using (hs ω j h).2)
  intro j
  rw [Measure.real_def, Measure.real_def]
  simpa [success] using congrArg ENNReal.toReal
    (iidLaw_halfPlaneReaches_translate q hq 0 (0, (j.val : ℤ)) .east l)

theorem latticeSupDistance_rotate (x y : Vertex) :
    latticeSupDistance (rotateVertex x) (rotateVertex y) = latticeSupDistance x y := by
  change max (-x.2 - -y.2).natAbs (x.1 - y.1).natAbs = _
  rw [show -x.2 - -y.2 = -(x.2 - y.2) by ring, Int.natAbs_neg, max_comm]
  rfl

theorem freshHalfPlane_rotate_iff (x y : Vertex) (d : Direction) :
    rotateVertex y ∈ freshHalfPlane (rotateVertex x) d.quarterTurn ↔ y ∈ freshHalfPlane x d := by
  change forwardHeight d.quarterTurn (rotateVertex x) <
      forwardHeight d.quarterTurn (rotateVertex y) ↔ _
  cases d <;> simp [freshHalfPlane, forwardHeight, rotateVertex, Direction.quarterTurn]

theorem rotate_head (e : Dart) : e.rotate.head = rotateVertex e.head := by
  rcases e with ⟨⟨a, b⟩, port⟩
  cases port <;>
    simp [Dart.rotate, Dart.head, rotateVertex, Direction.quarterTurn, Direction.step, add_comm]

theorem rotated_head_iterate (ω : Config) (x : Vertex) (d : Direction) (j : ℕ) :
    ((successor (rotateConfig ω))^[j] (⟨rotateVertex x, d.quarterTurn⟩ : Dart)).head =
      rotateVertex (((successor ω)^[j] (⟨x, d⟩ : Dart)).head) := by
  rw [← rotate_head]
  exact (congrArg Dart.head ((rotate_successor ω).iterate_right j (⟨x, d⟩ : Dart))).symm

theorem halfPlaneReaches_rotate_preimage (x : Vertex) (d : Direction) (radius : ℕ) :
    rotateConfig ⁻¹' halfPlaneReaches (rotateVertex x) d.quarterTurn radius =
      halfPlaneReaches x d radius := by
  have he : rotateVertex (x + d.step) = rotateVertex x + d.quarterTurn.step :=
    (rotate_head ⟨x, d⟩).symm
  ext ω
  simp only [halfPlaneReaches, Set.mem_preimage, Set.mem_ofPred_eq, rotated_head_iterate, ← he,
    freshHalfPlane_rotate_iff, latticeSupDistance_rotate]

theorem iidLaw_halfPlaneReaches_rotate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) (radius : ℕ) :
    iidLaw q hq (halfPlaneReaches (rotateVertex x) d.quarterTurn radius) =
      iidLaw q hq (halfPlaneReaches x d radius) := by
  have hm : Measurable rotateConfig := .of_eval fun y ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm y))
  rw [← iidLaw_rotate q hq, Measure.map_apply hm
    (measurableSet_halfPlaneReaches _ _ _), halfPlaneReaches_rotate_preimage, iidLaw_rotate]

theorem iidLaw_halfPlaneReaches_east_origin (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) (radius : ℕ) :
    iidLaw q hq (halfPlaneReaches x d radius) = iidLaw q hq (halfPlaneReaches 0 .east radius) := by
  have ht := iidLaw_halfPlaneReaches_translate q hq 0 x d radius
  have he (port : Direction) :
      iidLaw q hq (halfPlaneReaches 0 port.quarterTurn radius) =
        iidLaw q hq (halfPlaneReaches 0 port radius) :=
    iidLaw_halfPlaneReaches_rotate q hq 0 port radius
  rw [zero_add] at ht
  rw [ht]
  cases d
  · rfl
  · exact he .east
  · exact (he .north).trans (he .east)
  · exact (he .west).trans ((he .north).trans (he .east))

/-- Under bounded dyadic packing, the probability of reaching distance
l through a fresh half-plane is at most 2K/l. -/
theorem halfPlaneReaches_upper {q : ℝ} {hq : 0 < q ∧ q < 1} {K : ℝ}
    (hpack : ∀ i, κ q hq i ≤ K) (x : Vertex) (d : Direction) {l : ℕ} (hl : 0 < l) :
    (iidLaw q hq).real (halfPlaneReaches x d l) ≤ 2 * K / (l : ℝ) := by
  let i := Nat.log 2 l
  have hlow : 2 ^ i ≤ l := Nat.pow_log_le_self 2 hl.ne'
  have hhi : l ≤ 2 * 2 ^ i := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) l
    rw [pow_succ, Nat.mul_comm] at h
    exact h.le
  have h := eastHalfPlaneReaches_dyadic_upper hpack i l hlow hhi
  rw [Measure.real_def, iidLaw_halfPlaneReaches_east_origin q hq x d l, ← Measure.real_def]
  exact (le_div_iff₀ (by exact_mod_cast hl)).mpr (by linarith)

def halfPlaneStays (x : Vertex) (d : Direction) (n : ℕ) : Set Config :=
  {ω | ∀ j < n, ((successor ω)^[j] (⟨x, d⟩ : Dart)).head ∈ freshHalfPlane x d}

theorem halfPlaneStays_subset_reaches_of_length (x : Vertex) (d : Direction)
    {n m : ℕ} (hlarge : 4 * (2 * m + 1) ^ 2 < n) :
    halfPlaneStays x d n ⊆ halfPlaneReaches x d m := by
  classical
  intro ω hstay
  by_contra! hno
  let e : Dart := ⟨x, d⟩
  let inside := (square e.head m).filter fun y ↦ y ∈ freshHalfPlane x d
  let a : CutStub inside := ⟨e, by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [← Geometry.supRadius_le_iff_mem_square, Geometry.supRadius_self]
        positivity
      · exact Bridge.straight.entrance_head_fresh x d,
    fun h ↦ lt_irrefl (forwardHeight d x) (Finset.mem_filter.mp h).2⟩
  have hin (j : ℕ) (hj : j < n) : ((successor ω)^[j] e).head ∈ inside := by
    have hfresh : ((successor ω)^[j] e).head ∈ freshHalfPlane x d := hstay j hj
    have hdist : latticeSupDistance ((successor ω)^[j] e).head e.head < m :=
      lt_of_not_ge fun h ↦ hno ⟨j, fun k hk ↦ hstay k (hk.trans_lt hj), h⟩
    refine Finset.mem_filter.mpr ⟨?_, hfresh⟩
    rw [← Geometry.supRadius_le_iff_mem_square, ← cast_latticeSupDistance]
    exact_mod_cast hdist.le
  have hn : n ≤ a.exitIndex ω := by
    by_contra! hh
    exact a.head_exitIndex ω (hin _ hh)
  let out (j : Fin n) := (successor ω)^[j.val + 1] e
  let f (j : Fin n) : ↥inside × Direction :=
    (⟨(out j).tail, by simpa [out, Function.iterate_succ_apply'] using hin j.val j.isLt⟩,
      (out j).direction)
  have hj : Function.Injective f := by
    intro j k h
    have htail := congrArg (fun p : ↥inside × Direction ↦ p.1.val) h
    have hport := congrArg (fun p : ↥inside × Direction ↦ p.2) h
    have hdart : out j = out k := Dart.ext htail hport
    have ht (i : Fin n) : i.val + 1 < ((a.trace ω).map Dart.bond).length := by
      simp [CutStub.trace]
      omega
    have hb : ((a.trace ω).map Dart.bond)[j.val + 1]'(ht j) =
        ((a.trace ω).map Dart.bond)[k.val + 1]'(ht k) := by
      simp only [List.getElem_map, CutStub.trace_getElem]
      exact congrArg Dart.bond hdart
    have hidx := (a.trace_bond_nodup ω).getElem_inj_iff.mp hb
    exact Fin.ext (by omega)
  have hdir : Fintype.card Direction = 4 := by decide
  have hcard : n ≤ 4 * inside.card := by
    simpa [Fintype.card_prod, hdir, Nat.mul_comm] using Fintype.card_le_of_injective f hj
  have hl : inside.card ≤ (2 * m + 1) ^ 2 := by
    simpa only [square_card] using Finset.card_le_card (Finset.filter_subset _ (square e.head m))
  exact (not_lt_of_ge (hcard.trans (Nat.mul_le_mul_left 4 hl))) hlarge

theorem halfPlaneStays_upper {q : ℝ} {hq : 0 < q ∧ q < 1} {K : ℝ}
    (hpack : ∀ i, κ q hq i ≤ K) (x : Vertex) (d : Direction)
    {n m : ℕ} (hm : 0 < m) (hlarge : 4 * (2 * m + 1) ^ 2 < n) :
    (iidLaw q hq).real (halfPlaneStays x d n) ≤ 2 * K / (m : ℝ) :=
  (measureReal_mono (halfPlaneStays_subset_reaches_of_length x d hlarge)).trans
    (halfPlaneReaches_upper hpack x d hm)

theorem nonperiodic_exists_exit (ω : Config) (root : Dart) (inside : Finset Vertex)
    (hinfinite : ¬ Periodic ω root) :
    ∃ n : ℕ, ((successor ω)^[n] root).head ∉ inside := by
  by_contra! h
  have hfinite : (Set.range fun n : ℕ ↦ (successor ω)^[n] root).Finite := by
    apply ((finite_darts_of_tails inside).insert root).subset
    rintro z ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      exact Or.inr (by simpa [Function.iterate_succ_apply'] using h n)
  exact hinfinite ((periodic_iff_finite_forwardOrbit ω root).mpr hfinite)

private theorem iterate_reverse_from_hit (ω : Config) (e : Dart) (n j : ℕ) (hj : j ≤ n) :
    (successor ω)^[j] ((successor ω)^[n] e).reverse =
      ((successor ω)^[n - j] e).reverse := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      show n - j = (n - (j + 1)) + 1 by omega, Function.iterate_succ_apply',
      reverse_successor, Equiv.apply_symm_apply]

/-- Every infinite-orbit dart with tail inside a finite window belongs
to a terminal trace of that window, in its given orientation. -/
theorem exists_terminal_trace_of_infinite_dart (ω : Config) (e : Dart) (inside : Finset Vertex)
    (hin : e.tail ∈ inside) (hinfinite : ¬ Periodic ω e) :
    ∃ a : CutStub inside, e ∈ a.trace ω := by
  classical
  let ex := nonperiodic_exists_exit ω e.reverse inside (fun h ↦ hinfinite ((periodic_reverse ω e).mp h))
  let n := Nat.find ex
  have hn : 0 < n := by
    by_contra! hz
    have h := Nat.find_spec ex
    rw [show Nat.find ex = 0 by omega] at h
    exact h (by simpa using hin)
  have hout : ((successor ω)^[n] e.reverse).head ∉ inside := Nat.find_spec ex
  have hbefore (j : ℕ) (hj : j < n) : ((successor ω)^[j] e.reverse).head ∈ inside := by
    exact not_not.mp (Nat.find_min ex hj)
  let a : CutStub inside := ⟨((successor ω)^[n] e.reverse).reverse,
    by rw [Dart.head_reverse, show n = (n - 1) + 1 by omega,
      Function.iterate_succ_apply', successor_tail]; exact hbefore _ (by omega), hout⟩
  have hnexit : n ≤ a.exitIndex ω := by
    by_contra! hlt
    have h := a.head_exitIndex ω
    change ((successor ω)^[a.exitIndex ω] ((successor ω)^[n] e.reverse).reverse).head ∉ inside at h
    rw [iterate_reverse_from_hit ω e.reverse n (a.exitIndex ω) hlt.le, Dart.head_reverse,
      show n - a.exitIndex ω = (n - a.exitIndex ω - 1) + 1 by omega,
      Function.iterate_succ_apply', successor_tail] at h
    exact h (hbefore _ (by omega))
  have heq : (successor ω)^[n] a.dart = e := by
    change (successor ω)^[n] ((successor ω)^[n] e.reverse).reverse = e
    simp [iterate_reverse_from_hit ω e.reverse n n le_rfl]
  have hlt : n < (a.trace ω).length := by simpa [CutStub.trace] using Nat.lt_succ_of_le hnexit
  refine ⟨a, ?_⟩
  have hmem := List.getElem_mem (l := a.trace ω) (n := n) hlt
  rwa [CutStub.trace_getElem, heq] at hmem

theorem periodic_translate_iff (ω : Config) (root : Dart) (v : Vertex) :
    Periodic (translateConfig v ω) root ↔ Periodic ω (root.translate v) := by
  have hinj : Function.Injective (Dart.translate v) := by
    intro a b h
    have htail := congrArg Dart.tail h
    have hdir := congrArg Dart.direction h
    exact Dart.ext (add_right_cancel htail) hdir
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, ((translate_successor v ω).iterate_right n root).symm.trans
      (congrArg (Dart.translate v) h)⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, hinj (((translate_successor v ω).iterate_right n root).trans h)⟩

def infiniteEast (x : Vertex) : Set Config :=
  {ω | ¬ Periodic ω (⟨x, .east⟩ : Dart)}

theorem iidLaw_infiniteEast (q : ℝ) (hq : 0 < q ∧ q < 1) (x : Vertex) :
    iidLaw q hq (infiniteEast x) = iidLaw q hq (infiniteEast 0) := by
  have heq : translateConfig x ⁻¹' infiniteEast 0 = infiniteEast x := by
    ext ω
    change (¬ Periodic (translateConfig x ω) (⟨0, .east⟩ : Dart)) ↔
      ¬ Periodic ω (⟨x, .east⟩ : Dart)
    rw [periodic_translate_iff]
    simp [Dart.translate]
  have hm : Measurable (translateConfig x) := .of_eval fun y ↦ measurable_pi_apply (y + x)
  have hM : MeasurableSet (infiniteEast 0) := (measurableSet_periodic _).compl
  rw [← heq, ← Measure.map_apply hm hM, iidLaw_translate]

theorem probability_many_infiniteEast (q : ℝ) (hq : 0 < q ∧ q < 1)
    (S : Finset Vertex) (hne : S.Nonempty) :
    let p := (iidLaw q hq).real (infiniteEast 0)
    p / 2 ≤ (iidLaw q hq).real {ω | p / 2 * S.card ≤
      ∑ x ∈ S, (infiniteEast x).indicator (fun _ ↦ (1 : ℝ)) ω} := by
  dsimp
  apply Lorentz.probability_many_contacts (iidLaw q hq) S hne infiniteEast
    (fun x _ ↦ (measurableSet_periodic (⟨x, .east⟩ : Dart)).compl) measureReal_nonneg
  intro x _
  exact le_of_eq (congrArg ENNReal.toReal (iidLaw_infiniteEast q hq x).symm)

theorem positive_infiniteEast_of_lastRay {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) : 0 < (iidLaw q hq).real (infiniteEast 0) :=
  ENNReal.toReal_pos h.rootedSurvival.ne' (measure_ne_top _ _)

open scoped Classical in
noncomputable def terminalStartsVisiting (ω : Config) (inner outer : ℕ) :
    Finset (CutStub (square 0 outer)) :=
  Finset.univ.filter fun a ↦ ∃ e ∈ a.trace ω, e.tail ∈ square 0 inner

theorem terminalStartsVisiting_card_le (ω : Config) (r i : ℕ)
    (hsmall : 2 ^ i ≤ r) (hlarge : r ≤ 2 * 2 ^ i) :
    (terminalStartsVisiting ω r (2 * r)).card ≤ 2 * scalePacking ω i := by
  classical
  let t := 2 ^ i
  have ht : 0 < t := by dsimp [t]; positivity
  let starts := terminalStartsVisiting ω r (2 * r)
  have hpiece (a : CutStub (square 0 (2 * r))) (ha : a ∈ starts) :
      ∃ piece : List Dart, (∀ d ∈ piece, d ∈ a.trace ω) ∧
        TraceSegment.admissible ω (squarePoints 0 (8 * t)) t piece := by
    obtain ⟨e, he, htail⟩ := (Finset.mem_filter.mp ha).2
    have hspan : (r : ℤ) ≤ Geometry.supRadius a.dart.tail e.tail := by
      by_contra! h
      rw [Geometry.supRadius, max_lt_iff, abs_lt, abs_lt] at h
      have he' := (mem_square 0 e.tail r).mp htail
      apply a.tail_outside
      rw [mem_square]
      simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Nat.cast_mul, Nat.cast_ofNat] at *
      omega
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem he
    have hhit : ∃ n ≤ (a.trace ω).length, (t : ℤ) ≤
        Geometry.supRadius a.dart.tail ((successor ω)^[n] a.dart).tail := by
      refine ⟨k, hk.le, ?_⟩
      rw [← CutStub.trace_getElem a ω k hk, hget]
      exact (Int.ofNat_le.mpr hsmall).trans hspan
    obtain ⟨piece, hp, hadm⟩ := Geometry.exists_admissible_square_prefix ω a.dart (a.trace ω)
      (Surgery.terminal_head?_eq a ω) (a.trace_follows ω) (a.trace_bond_nodup ω) t ht hhit
    have hcenter : a.dart.tail ∈ square 0 (2 * r + 1) := by
      rw [← Geometry.supRadius_le_iff_mem_square]
      have hcc := Geometry.supRadius_step 0 a.dart.reverse
      rw [Dart.head_reverse] at hcc
      have hhead := (Geometry.supRadius_le_iff_mem_square 0 a.dart.head (2 * r)).mpr a.head_inside
      change Geometry.supRadius 0 a.dart.tail ≤ Geometry.supRadius 0 a.dart.head + 1 at hcc
      exact hcc.trans (by push_cast at *; omega)
    have hcover : squarePoints a.dart.tail t ⊆ squarePoints 0 (8 * t) := by
      apply (Geometry.squarePoints_subset_shift _ _ _ _ hcenter).trans
      rintro p ⟨h₁, h₂, h₃, h₄⟩
      have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hrt : (r : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hlarge
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      simp only [squarePoints, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
        zero_sub, zero_add, Nat.cast_mul, Nat.cast_ofNat]
      norm_num at h₁ h₂ h₃ h₄
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨hne, hd, hf, u, v, hu, hv, htrim, hsubset, hspan'⟩ := hadm
    exact ⟨piece, fun _ h ↦ hp.subset h, hne, hd, hf, u, v, hu, hv, htrim,
      hsubset.trans hcover, hspan'⟩
  let piece (a : CutStub (square 0 (2 * r))) :=
    if h : a ∈ starts then Classical.choose (hpiece a h) else []
  have hs (a : CutStub (square 0 (2 * r))) (ha : a ∈ starts) :
      (∀ d ∈ piece a, d ∈ a.trace ω) ∧
        TraceSegment.admissible ω (squarePoints 0 (8 * t)) t (piece a) := by
    simpa only [piece, dite_eq_left ha] using Classical.choose_spec (hpiece a ha)
  have hb := Surgery.oriented_terminal_count_le_two_mul_packing ω starts piece
    (square 0 (8 * t + 1)) (squarePoints 0 (8 * t)) t
    (fun a ha ↦ (hs a ha).1)
    (fun a ha _ hd ↦ TraceSegment.mem_windowDarts_of_admissible (hs a ha).2 hd)
    (fun a ha ↦ (hs a ha).2)
  simpa [starts, scalePacking, t] using hb

def halfPlaneConfined (x : Vertex) (d : Direction) (n r : ℕ) : Set Config :=
  {ω | ∀ j < n, ((successor ω)^[j] (⟨x, d⟩ : Dart)).head ∈ freshHalfPlane x d ∧
    latticeSupDistance ((successor ω)^[j] (⟨x, d⟩ : Dart)).head (x + d.step) ≤ 5 * r}

theorem measurableSet_halfPlaneConfined (x : Vertex) (d : Direction) (n r : ℕ) :
    MeasurableSet (halfPlaneConfined x d n r) := by
  let head (j : ℕ) (ω : Config) := ((successor ω)^[j] (⟨x, d⟩ : Dart)).head
  have hh (j : ℕ) : Measurable (head j) :=
    (measurable_of_countable Dart.head).comp (measurable_forwardOrbit _ j)
  have heq : halfPlaneConfined x d n r =
      ⋂ j : ℕ, ⋂ (_ : j < n), head j ⁻¹'
        (freshHalfPlane x d ∩ {y | latticeSupDistance y (x + d.step) ≤ 5 * r}) := by
    ext ω
    simp [halfPlaneConfined, head]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    hh j (Set.to_countable _).measurableSet

theorem forwardHeight_mem_square (R : ℕ) (d : Direction) {y : Vertex} (hy : y ∈ square 0 R) :
    -(R : ℤ) ≤ forwardHeight d y ∧ forwardHeight d y ≤ R := by
  rw [mem_square] at hy
  cases d <;> simp [forwardHeight] at * <;> omega

theorem forwardHeight_cutStub_tail (R : ℕ) (a : CutStub (square 0 R)) :
    forwardHeight a.dart.direction a.dart.tail = -(R : ℤ) - 1 := by
  rcases a with ⟨⟨⟨x, y⟩, d⟩, hi, ho⟩
  rw [mem_square] at hi ho
  cases d <;> simp [forwardHeight, Dart.head, Direction.step] at * <;> omega

theorem CutStub.halfPlaneConfined_of_length {r n : ℕ} (a : CutStub (square 0 (2 * r)))
    (ω : Config) (hn : n ≤ a.exitIndex ω) :
    ω ∈ halfPlaneConfined a.dart.tail a.dart.direction n r := by
  intro j hj
  let y := ((successor ω)^[j] a.dart).head
  have hy : y ∈ square 0 (2 * r) := a.head_before_exitIndex ω (hj.trans_le hn)
  refine ⟨?_, ?_⟩
  · change forwardHeight a.dart.direction a.dart.tail < forwardHeight a.dart.direction y
    rw [forwardHeight_cutStub_tail]
    have hh := (forwardHeight_mem_square (2 * r) a.dart.direction hy).1
    omega
  · change latticeSupDistance y a.dart.head ≤ 5 * r
    have hy' := (mem_square 0 y (2 * r)).mp hy
    have ha' := (mem_square 0 a.dart.head (2 * r)).mp a.head_inside
    rw [← Int.ofNat_le, cast_latticeSupDistance, Geometry.supRadius, max_le_iff, abs_le, abs_le]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Nat.cast_mul, Nat.cast_ofNat] at *
    omega

theorem card_square_cutStubs_le (R : ℕ) :
    Fintype.card (CutStub (square 0 R)) ≤ 4 * (2 * R + 1) := by
  classical
  let tangent := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let f (a : CutStub (square 0 R)) : Direction × ↥tangent :=
    (a.dart.direction, ⟨forwardHeight a.dart.direction.quarterTurn a.dart.head,
      Finset.mem_Icc.mpr (forwardHeight_mem_square R _ a.head_inside)⟩)
  have hf : Function.Injective f := by
    intro a b heq
    have hd : a.dart.direction = b.dart.direction := congrArg Prod.fst heq
    have hv : forwardHeight a.dart.direction.quarterTurn a.dart.head =
        forwardHeight b.dart.direction.quarterTurn b.dart.head :=
      congrArg (fun p : Direction × ↥tangent ↦ p.2.val) heq
    have hfa := forwardHeight_cutStub_tail R a
    have hfb := forwardHeight_cutStub_tail R b
    apply LocalCounts.stub_eq_of_dart_eq
    apply Dart.ext _ hd
    rcases a with ⟨⟨⟨ax, ay⟩, ad⟩, _, _⟩
    rcases b with ⟨⟨⟨bx, byCoord⟩, bd⟩, _, _⟩
    change ad = bd at hd
    subst bd
    cases ad <;> simp [forwardHeight, Dart.head, Direction.step, Direction.quarterTurn] at * <;> omega
  have hdir : Fintype.card Direction = 4 := by decide
  have htan : tangent.card = 2 * R + 1 := by
    dsimp [tangent]
    rw [Int.card_Icc]
    omega
  simpa [Fintype.card_prod, hdir, htan] using Fintype.card_le_of_injective f hf

theorem iidLaw_halfPlaneConfined_east_origin (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x : Vertex) (d : Direction) (n r : ℕ) :
    iidLaw q hq (halfPlaneConfined x d n r) = iidLaw q hq (halfPlaneConfined 0 .east n r) := by
  have ht : translateConfig x ⁻¹' halfPlaneConfined 0 d n r = halfPlaneConfined x d n r := by
    ext ω
    have he : x + d.step = d.step + x := add_comm _ _
    have hstep (j : ℕ) := translated_head_iterate ω 0 x d j
    have hplane (y : Vertex) := freshHalfPlane_add_iff 0 y x d
    simp only [zero_add] at hstep hplane
    simp only [halfPlaneConfined, Set.mem_preimage, Set.mem_ofPred_eq, zero_add, hstep, he,
      hplane, latticeSupDistance_add]
  have hm : Measurable (translateConfig x) := .of_eval fun y ↦ measurable_pi_apply (y + x)
  rw [← ht, ← Measure.map_apply hm (measurableSet_halfPlaneConfined _ _ _ _), iidLaw_translate]
  have hrot (port : Direction) :
      rotateConfig ⁻¹' halfPlaneConfined 0 port.quarterTurn n r = halfPlaneConfined 0 port n r := by
    ext ω
    have he : rotateVertex (0 + port.step) = (0 : Vertex) + port.quarterTurn.step :=
      (rotate_head ⟨0, port⟩).symm
    have hz : rotateVertex (0 : Vertex) = 0 := rfl
    have hstep (j : ℕ) := rotated_head_iterate ω (0 : Vertex) port j
    rw [hz] at hstep
    simp only [halfPlaneConfined, Set.mem_preimage, Set.mem_ofPred_eq, hstep, ← he,
      latticeSupDistance_rotate]
    have hplane := freshHalfPlane_rotate_iff (0 : Vertex)
    rw [hz] at hplane
    simp only [hplane]
  have hr (port : Direction) :
      iidLaw q hq (halfPlaneConfined 0 port.quarterTurn n r) =
        iidLaw q hq (halfPlaneConfined 0 port n r) := by
    have hm' : Measurable rotateConfig := .of_eval fun y ↦
      (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm y))
    rw [← iidLaw_rotate q hq, Measure.map_apply hm' (measurableSet_halfPlaneConfined _ _ _ _),
      hrot, iidLaw_rotate]
  cases d
  · rfl
  · exact hr .east
  · exact (hr .north).trans (hr .east)
  · exact (hr .west).trans ((hr .north).trans (hr .east))

open scoped Classical in
noncomputable def infiniteEastSites (ω : Config) (r : ℕ) : Finset Vertex :=
  (square 0 r).filter fun x ↦ ω ∈ infiniteEast x

theorem infiniteEastSites_card_eq (ω : Config) (r : ℕ) :
    ((infiniteEastSites ω r).card : ℝ) =
      ∑ x ∈ square 0 r, (infiniteEast x).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  simp [infiniteEastSites, Set.indicator_apply, Finset.sum_boole]

theorem infiniteEastSites_card_le_terminal_lengths (ω : Config) (r : ℕ) :
    (infiniteEastSites ω r).card ≤
      ∑ a ∈ terminalStartsVisiting ω r (2 * r), (a.trace ω).length := by
  classical
  let starts := terminalStartsVisiting ω r (2 * r)
  let tails (a : CutStub (square 0 (2 * r))) := ((a.trace ω).map Dart.tail).toFinset
  have hsub : infiniteEastSites ω r ⊆ starts.biUnion tails := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    let e : Dart := ⟨x, .east⟩
    have houter : e.tail ∈ square 0 (2 * r) := square_mono 0 (by omega) hx'.1
    obtain ⟨a, ha⟩ := exists_terminal_trace_of_infinite_dart ω e _ houter hx'.2
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨e, ha, hx'.1⟩⟩, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, ha, rfl⟩)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun a _ ↦ by simpa [tails] using List.toFinset_card_le ((a.trace ω).map Dart.tail)))

theorem exists_long_terminal_of_many_infiniteEast (ω : Config) (r n : ℕ) {A : ℝ}
    (hcount : ((terminalStartsVisiting ω r (2 * r)).card : ℝ) ≤ A)
    (hmany : A * (n : ℝ) < ((infiniteEastSites ω r).card : ℝ)) :
    ∃ a ∈ terminalStartsVisiting ω r (2 * r), n ≤ a.exitIndex ω := by
  by_contra! hnone
  have hle : (∑ a ∈ terminalStartsVisiting ω r (2 * r), (a.trace ω).length) ≤
      (terminalStartsVisiting ω r (2 * r)).card * n := by
    calc
      _ ≤ ∑ _ ∈ terminalStartsVisiting ω r (2 * r), n := by
        apply Finset.sum_le_sum
        intro a ha
        have h := hnone a ha
        simp [CutStub.trace]
        omega
      _ = _ := by simp
  have hcard := (infiniteEastSites_card_le_terminal_lengths ω r).trans hle
  have hreal : ((infiniteEastSites ω r).card : ℝ) ≤
      ((terminalStartsVisiting ω r (2 * r)).card : ℝ) * (n : ℝ) := by exact_mod_cast hcard
  exact hmany.not_ge (hreal.trans (mul_le_mul_of_nonneg_right hcount (by positivity)))

theorem halfPlaneConfined_lower_of_length {q : ℝ} {hq : 0 < q ∧ q < 1}
    {K : ℝ} (hpack : ∀ i, κ q hq i ≤ K) (h : LastRayHypotheses q hq)
    (x : Vertex) (d : Direction) {n r : ℕ} (hr : 0 < r)
    (hbudget : (n : ℝ) ≤ ((iidLaw q hq).real (infiniteEast 0)) ^ 2 * (r : ℝ) ^ 2 / (8 * K)) :
    (iidLaw q hq).real (infiniteEast 0) / (80 * (r : ℝ)) ≤
      (iidLaw q hq).real (halfPlaneConfined x d n r) := by
  classical
  let μ := iidLaw q hq
  let p := μ.real (infiniteEast 0)
  have hp : 0 < p := positive_infiniteEast_of_lastRay h
  have hK : 0 < K := zero_lt_one.trans_le ((one_le_κ q hq 0).trans (hpack 0))
  let M := 4 * K / p
  have hM : 0 < M := by dsimp [M]; positivity
  let i := Nat.log 2 r
  have hrl : 2 ^ i ≤ r := Nat.pow_log_le_self 2 hr.ne'
  have hru : r ≤ 2 * 2 ^ i := by
    have hz := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) r
    rw [pow_succ, Nat.mul_comm] at hz
    exact hz.le
  let G := {ω | p / 2 * ((square 0 r).card : ℝ) ≤ ((infiniteEastSites ω r).card : ℝ)}
  let Bad := {ω | M ≤ (scalePacking ω i : ℝ)}
  let U := ⋃ a : CutStub (square 0 (2 * r)),
    halfPlaneConfined a.dart.tail a.dart.direction n r
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hgood : p / 2 ≤ μ.real G := by
    have hne : (square 0 r).Nonempty := ⟨0, by simp [mem_square]⟩
    simpa only [G, μ, p, infiniteEastSites_card_eq] using probability_many_infiniteEast q hq _ hne
  have hbad : μ.real Bad ≤ p / 4 := by
    have hh := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω ↦ (scalePacking ω i : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (integrable_scalePacking μ i) M
    have hk := hpack i
    unfold κ at hk
    have hlim : M * μ.real Bad ≤ K := by dsimp [Bad, μ] at *; linarith
    have hquot : K / M = p / 4 := by
      dsimp [M]
      field_simp
    rw [← hquot]
    exact (le_div_iff₀ hM).mpr (by simpa [mul_comm] using hlim)
  have hbudget' : 2 * M * (n : ℝ) ≤ p * (r : ℝ) ^ 2 := by
    have hb : (n : ℝ) * (8 * K) ≤ p ^ 2 * (r : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hbudget
    dsimp [M]
    have he : 2 * (4 * K / p) * (n : ℝ) = ((n : ℝ) * (8 * K)) / p := by
      ring
    rw [he]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hsub : G \ Bad ⊆ U := by
    intro ω hω
    have hc : ((terminalStartsVisiting ω r (2 * r)).card : ℝ) ≤ 2 * M := by
      have hh := terminalStartsVisiting_card_le ω r i hrl hru
      have hh' : ((terminalStartsVisiting ω r (2 * r)).card : ℝ) ≤ 2 * (scalePacking ω i : ℝ) :=
        by exact_mod_cast hh
      exact hh'.trans (by have hb : ¬ M ≤ (scalePacking ω i : ℝ) := hω.2; linarith)
    have hg : p / 2 * ((square 0 r).card : ℝ) ≤ ((infiniteEastSites ω r).card : ℝ) := hω.1
    have hstrict : 2 * M * (n : ℝ) < ((infiniteEastSites ω r).card : ℝ) := by
      apply hbudget'.trans_lt
      rw [square_card] at hg
      push_cast at hg
      nlinarith [mul_pos hp hR, mul_pos hp (sq_pos_of_pos hR)]
    obtain ⟨a, _, ha⟩ := exists_long_terminal_of_many_infiniteEast ω r n hc hstrict
    exact Set.mem_iUnion.mpr ⟨a, CutStub.halfPlaneConfined_of_length a ω ha⟩
  have hprob : p / 4 ≤ μ.real U := by
    have hdiff := le_measureReal_sdiff (μ := μ) (s₁ := G) (s₂ := Bad)
    have hmono := measureReal_mono (μ := μ) hsub
    linarith
  have hunif (a : CutStub (square 0 (2 * r))) :
      μ.real (halfPlaneConfined a.dart.tail a.dart.direction n r) =
        μ.real (halfPlaneConfined x d n r) := by
    simp only [μ, Measure.real_def, iidLaw_halfPlaneConfined_east_origin q hq]
  have hU : μ.real U ≤ (Fintype.card (CutStub (square 0 (2 * r))) : ℝ) *
      μ.real (halfPlaneConfined x d n r) := by
    unfold U
    exact (measureReal_iUnion_fintype_le _).trans_eq (by simp [hunif])
  have hboundary := card_square_cutStubs_le (2 * r)
  have hsize : (Fintype.card (CutStub (square 0 (2 * r))) : ℝ) ≤ 20 * (r : ℝ) := by
    have hc : Fintype.card (CutStub (square 0 (2 * r))) ≤ 20 * r := by omega
    exact_mod_cast hc
  have hbound := hU.trans (mul_le_mul_of_nonneg_right hsize measureReal_nonneg)
  apply (div_le_iff₀ (by positivity : 0 < 80 * (r : ℝ))).mpr
  dsimp [p, μ] at *
  linarith

theorem halfPlaneConfined_bounds {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ r : ℕ in atTop, ∀ x : Vertex, ∀ d : Direction,
        c / (r : ℝ) ≤ (iidLaw q hq).real (halfPlaneConfined x d ⌊δ * (r : ℝ) ^ 2⌋₊ r) ∧
        (iidLaw q hq).real (halfPlaneConfined x d ⌊δ * (r : ℝ) ^ 2⌋₊ r) ≤ C / (r : ℝ) := by
  obtain ⟨K, hpack⟩ := h.boundedPacking
  let p := (iidLaw q hq).real (infiniteEast 0)
  have hp : 0 < p := positive_infiniteEast_of_lastRay h
  have hK : 0 < K := zero_lt_one.trans_le ((one_le_κ q hq 0).trans (hpack 0))
  let δ := p ^ 2 / (8 * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let β := min 1 (δ / 100)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ₁ : β ≤ 1 := min_le_left _ _
  have hβδ : β ≤ δ / 100 := min_le_right _ _
  refine ⟨δ, p / 80, 4 * K / β, hδ, by positivity, by positivity, ?_⟩
  have hlarge₁ : ∀ᶠ r : ℕ in atTop, (1 : ℝ) ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  have hlarge₂ : ∀ᶠ r : ℕ in atTop, 2 / β ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  have hlarge₃ : ∀ᶠ r : ℕ in atTop, 4 / δ ≤ (r : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) _
  filter_upwards [hlarge₁, hlarge₂, hlarge₃] with r hr₁ hr₂ hr₃ x d
  have hrpos : 0 < (r : ℝ) := by linarith
  have hr : 0 < r := by exact_mod_cast hrpos
  let n := ⌊δ * (r : ℝ) ^ 2⌋₊
  let m := ⌊β * (r : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ δ * (r : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hn₂ : δ * (r : ℝ) ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm₁ : (m : ℝ) ≤ β * (r : ℝ) := Nat.floor_le (by positivity)
  have hm₂ : β * (r : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hβr : 2 ≤ β * (r : ℝ) := by linarith [(div_le_iff₀ hβ).mp hr₂]
  have hmpos : 0 < m := by
    have hmpos' : 0 < (m : ℝ) := by linarith
    exact_mod_cast hmpos'
  have hnshort : 4 * (2 * m + 1) ^ 2 < n := by
    have hm' : 2 * (m : ℝ) + 1 ≤ 3 * (β * (r : ℝ)) := by linarith
    have hsq : (2 * (m : ℝ) + 1) ^ 2 ≤ (3 * (β * (r : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm' 2
    have hβsq : β ^ 2 ≤ δ / 100 := by
      exact (by nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hβ₁)] :
        β ^ 2 ≤ β).trans hβδ
    have hβsq' := mul_le_mul_of_nonneg_right hβsq (sq_nonneg (r : ℝ))
    have hδr := (div_le_iff₀ hδ).mp hr₃
    have hδsq : 4 ≤ δ * (r : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
        (show 0 ≤ δ * (r : ℝ) by positivity)]
    have hlt : (4 : ℝ) * (2 * (m : ℝ) + 1) ^ 2 < (n : ℝ) := by nlinarith
    exact_mod_cast hlt
  constructor
  · have hbudget : (n : ℝ) ≤ p ^ 2 * (r : ℝ) ^ 2 / (8 * K) := by
      simpa [δ, div_mul_eq_mul_div] using hn₁
    change p / 80 / (r : ℝ) ≤ (iidLaw q hq).real (halfPlaneConfined x d n r)
    rw [div_div]
    exact halfPlaneConfined_lower_of_length hpack h x d hr hbudget
  · have hupper := (measureReal_mono (μ := iidLaw q hq)
      (show halfPlaneConfined x d n r ⊆ halfPlaneStays x d n from
        fun _ hs j hj ↦ (hs j hj).1)).trans (halfPlaneStays_upper hpack x d hmpos hnshort)
    refine hupper.trans ?_
    have hlen : (β * (r : ℝ)) / 2 ≤ (m : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2 * K by positivity)
      (show 0 < β * (r : ℝ) / 2 by positivity) hlen
    convert hdiv using 1
    field_simp
    ring

theorem FirstArrival.incoming_tail_inside {ω : Config} {root : Dart}
    {inside : Finset Vertex} {n : ℕ} (h : FirstArrival ω root inside n)
    (hroot : root.tail ∈ inside) : ((successor ω)^[n] root).tail ∈ inside := by
  cases n with
  | zero => exact hroot
  | succ k =>
    rw [Function.iterate_succ_apply', successor_tail]
    exact h.2 k (Nat.lt_succ_self k)

theorem outgoing_forwardHeight_head (r : ℕ) (e : Dart)
    (htail : e.tail ∈ square 0 r) (hhead : e.head ∉ square 0 r) :
    forwardHeight e.direction e.head = (r : ℤ) + 1 := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rw [mem_square] at htail hhead
  cases d <;> simp [forwardHeight, Dart.head, Direction.step] at * <;> omega

theorem FirstArrival.bridge_fresh_of_square {ω : Config} {root : Dart} {r n : ℕ}
    (h : FirstArrival ω root (square 0 r) n) (hroot : root.tail ∈ square 0 r)
    (initial : Finset Vertex) (hinitial : initial ⊆ square 0 r) :
    let e := (successor ω)^[n] root
    let record := arrivalReadSites ω root n ∪ initial
    (∀ b : Bridge, Disjoint record (b.sites e.head e.direction)) ∧
      Disjoint (↑record : Set Vertex) (freshHalfPlane e.head e.direction) := by
  intro e record
  have hheight : forwardHeight e.direction e.head = (r : ℤ) + 1 :=
    outgoing_forwardHeight_head r e (h.incoming_tail_inside hroot) h.1
  have hrec : record ⊆ square 0 r := Finset.union_subset h.readSites_subset hinitial
  refine ⟨?_, ?_⟩
  · intro b
    apply Finset.disjoint_left.mpr
    intro y hy hyb
    have hl : forwardHeight e.direction y ≤ r :=
      (forwardHeight_mem_square r e.direction (hrec hy)).2
    have hcoord : forwardHeight e.direction y = forwardHeight e.direction e.head := by
      cases b with
      | straight =>
        rw [Bridge.sites, Finset.mem_singleton] at hyb
        rw [hyb]
      | lateral =>
        rw [Bridge.sites, Finset.mem_insert, Finset.mem_singleton] at hyb
        rcases hyb with rfl | rfl
        · rfl
        · exact forwardHeight_add_quarter _ _
    omega
  · apply Set.disjoint_left.mpr
    intro y hy hyH
    have hl : forwardHeight e.direction y ≤ r :=
      (forwardHeight_mem_square r e.direction (hrec hy)).2
    change forwardHeight e.direction e.head < forwardHeight e.direction y at hyH
    omega

end Lorentz.UniqueRay
