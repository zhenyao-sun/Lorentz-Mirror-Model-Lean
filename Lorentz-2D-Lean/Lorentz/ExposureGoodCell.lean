module

public import Lorentz.ArmCollisionSums
public import Lorentz.ExposureClockFirst
public import Lorentz.ExposureDisintegration
public import Lorentz.ExposureGap
public import Lorentz.PackingExits.Geometry

@[expose] public section

namespace Lorentz.Exposure

open Function MeasureTheory
open ArmCollisionSums LocalCounts
open scoped ENNReal

/-- The physical good-cell test square and the smaller anchor core. -/
def entranceTestSquare (center : Vertex) (step : ℕ) : Finset Vertex := square center (8 * step)

def entranceAnchorCore (center : Vertex) (step : ℕ) : Finset Vertex := square center (step / 2)

/-- The nominees retained by the actual clock and return tests at the
specified time. -/
noncomputable def activeAnchorMask {ι : Type*} (D : ClockTest ι) (v : ι ⊕ ι → ℝ) (i : ι) :
    Bool :=
  open Classical in decide (D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i)

@[simp] theorem activeAnchorMask_eq_true {ι : Type*} (D : ClockTest ι) (v : ι ⊕ ι → ℝ)
    (i : ι) : activeAnchorMask D v i = true ↔
      D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i := by
  classical
  simp [activeAnchorMask]

/-- Count marked physical paths once, even at a double visit and when
several retained nominees lie on the same terminal path. -/
noncomputable def markedTerminals {ι : Type*} [Fintype ι] (inside core : Finset Vertex)
    (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool) : Finset (CutStub inside) :=
  open Classical in (terminals inside ω).filter (fun a ↦ 0 < retainedCount core ω nom keep a)

theorem mem_markedTerminals {ι : Type*} [Fintype ι] {inside core : Finset Vertex}
    {ω : Config} {nom : ι → Option Vertex} {keep : ι → Bool} {a : CutStub inside} :
    a ∈ markedTerminals inside core ω nom keep ↔
      a ∈ terminals inside ω ∧ ∃ i, keep i = true ∧ terminalUses core ω nom a i := by
  classical
  simp [markedTerminals, retainedCount, Finset.card_pos, Finset.nonempty_def]

/-- If the blank ports cannot return inside the test square, the nominee
is on an actual terminal passage of that square. -/
theorem exists_terminal_touches_of_no_return {inside : Finset Vertex} {x : Vertex}
    (hx : x ∈ inside) (ω : Config)
    (hno : ¬ ReturnWithin ω x inside (fun _ ↦ True)) :
    ∃ a ∈ terminals inside ω, touches x (a.trace ω) := by
  classical
  let b : WireEnd inside {x} := ⟨⟨x, .east⟩,
    (fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp)), Or.inl hx⟩
  have hb : (b.lastDart ω).head ≠ x := by
    intro h
    apply hno
    refine ⟨.east, b.stopIndex ω, ?_, ?_, trivial⟩
    · simpa [b.lastDart_eq_at_stopIndex ω] using h
    · intro j hj
      have hm := Finset.mem_sdiff.mp (b.head_before_stopIndex ω hj)
      exact ⟨hm.1, by simpa using hm.2⟩
  have hout : (b.lastDart ω).head ∉ inside := by
    intro h
    exact b.lastDart_head_stop ω (Finset.mem_sdiff.mpr ⟨h, by simpa using hb⟩)
  let rev := b.other ω
  have htail : rev.dart.tail ∉ inside := hout
  have hhead : rev.dart.head ∈ inside := by
    rw [show rev.dart = (b.lastDart ω).reverse from rfl, Dart.head_reverse]
    exact (b.lastDart_crossesOrInside ω).resolve_right hout
  let a : CutStub inside := ⟨rev.dart, hhead, htail⟩
  have hlast : rev.lastDart ω = b.dart.reverse := by
    have ha := congrArg WireEnd.dart (b.other_other ω)
    change (rev.lastDart ω).reverse = b.dart at ha
    simpa using congrArg Dart.reverse ha
  have hstop : ∀ j ≤ rev.stopIndex ω, ((successor ω)^[j] a.dart).head ∈ inside := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hlt
    · change ((successor ω)^[rev.stopIndex ω] rev.dart).head ∈ inside
      rw [← rev.lastDart_eq_at_stopIndex ω, hlast, Dart.head_reverse]
      exact hx
    · exact (Finset.mem_sdiff.mp (rev.head_before_stopIndex ω hlt)).1
  have hlt : rev.stopIndex ω < a.exitIndex ω :=
    lt_of_not_ge (fun h ↦ a.head_exitIndex ω (hstop _ h))
  have hn : rev.stopIndex ω < (a.trace ω).length := by simp; omega
  have htouch : touches x (a.trace ω) := by
    refine ⟨(a.trace ω)[rev.stopIndex ω], List.getElem_mem hn, Or.inl ?_⟩
    rw [a.trace_getElem, show a.dart = rev.dart from rfl, ← rev.lastDart_eq_at_stopIndex ω,
      hlast, Dart.head_reverse]
  let rank := Fintype.equivFin (CutStub inside)
  have hne : rank a ≠ rank (otherEnd a ω) := fun e ↦ otherEnd_ne a ω (rank.injective e).symm
  rcases lt_or_gt_of_ne hne with hsmall | hlarge
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall⟩, htouch⟩
  · refine ⟨otherEnd a ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [otherEnd_otherEnd] using hlarge
    · rw [trace_otherEnd]
      exact (touches_reverse _ _).mpr htouch

/-- Return the first directed arrival at a marked core nominee of the
chosen terminal path. The index resolves multiple visits deterministically. -/
noncomputable def firstMarkedAnchor {ι : Type*} [Fintype ι] {inside : Finset Vertex}
    (core : Finset Vertex) (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool)
    (a : CutStub inside) : Option ℕ :=
  open Classical in (a.trace ω).findIdx? fun e ↦
    decide (e.head ∈ core ∧ ∃ i, keep i = true ∧ nom i = some e.head)

theorem firstMarkedAnchor_isSome {ι : Type*} [Fintype ι] {inside core : Finset Vertex}
    (hcore : core ⊆ inside) (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool)
    {a : CutStub inside} (ha : a ∈ markedTerminals inside core ω nom keep) :
    ∃ n, firstMarkedAnchor core ω nom keep a = some n := by
  classical
  obtain ⟨_, i, hkeep, x, hx, hnom, e, he, hhead | htail⟩ := mem_markedTerminals.mp ha
  · have hp : ∃ e ∈ a.trace ω, e.head ∈ core ∧ ∃ i, keep i = true ∧ nom i = some e.head :=
      ⟨e, he, hhead ▸ hx, i, hkeep, by rw [hhead]; exact hnom⟩
    rw [← Option.isSome_iff_exists, firstMarkedAnchor, List.findIdx?_isSome]
    simpa using hp
  · obtain ⟨n, hn, hget⟩ := List.getElem_of_mem he
    cases n with
    | zero =>
      rw [a.trace_getElem, iterate_zero_apply] at hget
      exact (a.tail_outside (by simpa [hget, htail] using (hcore hx))).elim
    | succ n =>
      have hni : n < (a.trace ω).length := by omega
      have hf : (a.trace ω)[n].head = x := by
        rw [a.trace_getElem] at hget ⊢
        rw [iterate_succ_apply'] at hget
        exact (successor_tail ω _).symm.trans ((congrArg Dart.tail hget).trans htail)
      have hp : ∃ e ∈ a.trace ω, e.head ∈ core ∧ ∃ i, keep i = true ∧ nom i = some e.head :=
        ⟨(a.trace ω)[n], List.getElem_mem hni, hf ▸ hx, i, hkeep, by rw [hf]; exact hnom⟩
      rw [← Option.isSome_iff_exists, firstMarkedAnchor, List.findIdx?_isSome]
      simpa using hp

/-- The selected anchor is an interior arrival at an actual retained
nominee, with no preceding arrival at a retained core nominee. -/
theorem firstMarkedAnchor_spec {ι : Type*} [Fintype ι] {inside core : Finset Vertex}
    (hcore : core ⊆ inside) (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool)
    (a : CutStub inside) {n : ℕ} (h : firstMarkedAnchor core ω nom keep a = some n) :
    let isAnchor (d : Dart) := d.head ∈ core ∧ ∃ i, keep i = true ∧ nom i = some d.head
    n < a.exitIndex ω ∧ isAnchor ((successor ω)^[n] a.dart) ∧
      ∀ k < n, ¬ isAnchor ((successor ω)^[k] a.dart) := by
  classical
  let isAnchor (d : Dart) := d.head ∈ core ∧ ∃ i, keep i = true ∧ nom i = some d.head
  change (a.trace ω).findIdx? (fun e ↦ decide (isAnchor e)) = some n at h
  obtain ⟨hn, hfind⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp h
  have htest := (List.findIdx_eq hn).mp hfind
  have ha : isAnchor ((successor ω)^[n] a.dart) := by
    rw [← a.trace_getElem ω n hn]
    exact of_decide_eq_true htest.1
  have hlt : n < a.exitIndex ω := by
    by_contra! hge
    rw [a.trace_length] at hn
    have he : n = a.exitIndex ω := by omega
    exact a.head_exitIndex ω (he ▸ hcore ha.1)
  exact ⟨hlt, ha, fun k hk ↦ by
    rw [← a.trace_getElem ω k (hk.trans hn)]
    exact of_decide_eq_false (htest.2 k hk)⟩

/-- Site-to-path incidence and Cauchy–Schwarz give the required conversion
from retained anchor abundance to distinct marked physical paths. -/
theorem markedTerminals_card_sq_bound {ι : Type*} [Fintype ι] {inside core : Finset Vertex}
    (ω : Config) (nom : ι → Option Vertex) (keep : ι → Bool)
    (hcover : ∀ i, keep i = true → ∃ a ∈ terminals inside ω, terminalUses core ω nom a i) :
    (((Finset.univ.filter fun i ↦ keep i = true).card : ℕ) : ℝ) ^ 2 ≤
      ((markedTerminals inside core ω nom keep).card : ℝ) *
        ∑ a ∈ terminals inside ω, (retainedCount core ω nom keep a : ℝ) ^ 2 := by
  classical
  let A := Finset.univ.filter (fun i ↦ keep i = true)
  let T := terminals inside ω
  let P := markedTerminals inside core ω nom keep
  let f := retainedCount core ω nom keep (inside := inside)
  let incidence (a : CutStub inside) :=
    Finset.univ.filter fun i ↦ keep i = true ∧ terminalUses core ω nom a i
  have hinc : A ⊆ P.biUnion incidence := by
    intro i hi
    have hk := (Finset.mem_filter.mp hi).2
    obtain ⟨a, ha, hu⟩ := hcover i hk
    exact Finset.mem_biUnion.mpr ⟨a, mem_markedTerminals.mpr ⟨ha, i, hk, hu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hu⟩⟩
  have hsum : ((A.card : ℕ) : ℝ) ≤ ∑ a ∈ P, (f a : ℝ) := by
    exact_mod_cast (Finset.card_le_card hinc).trans Finset.card_biUnion_le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (s := P) (f := fun _ : CutStub inside ↦ (1 : ℝ))
    (g := fun a ↦ (f a : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  refine ((pow_le_pow_left₀ (Nat.cast_nonneg A.card) hsum 2).trans hc).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg P.card)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ ↦ sq_nonneg _

/-- The eight ordered vertices of the source route, normalized by the
radius of the clipped test square. -/
noncomputable def entranceRouteVertex (g : Fin 9) : Fin 8 → Point :=
  let x := entranceGapCoordinate g
  ![(x - 1 / 50, 1), (x - 1 / 50, 5 / 8), (-(5 / 8), 5 / 8), (-(5 / 8), -(5 / 8)),
    (5 / 8, -(5 / 8)), (5 / 8, 5 / 8), (x + 1 / 50, 5 / 8), (x + 1 / 50, 1)]

/-- A single axis-aligned leg with longitudinal extensions of .004 and
transverse half-width .0002. -/
def entranceRouteLeg (a b p : Point) : Prop :=
  let xpad := if a.2 = b.2 then (1 : ℝ) / 250 else 1 / 5000
  let ypad := if a.1 = b.1 then (1 : ℝ) / 250 else 1 / 5000
  p.1 ∈ Set.Icc (min a.1 b.1 - xpad) (max a.1 b.1 + xpad) ∧
    p.2 ∈ Set.Icc (min a.2 b.2 - ypad) (max a.2 b.2 + ypad)

def entranceRouteTube (g : Fin 9) (p : Point) : Prop :=
  ∃ j : Fin 7, entranceRouteLeg (entranceRouteVertex g j.castSucc)
    (entranceRouteVertex g j.succ) p

/-- The outer lattice cut lies halfway across the boundary bond. -/
noncomputable def entranceNormalize (center : Vertex) (r : ℕ) (p : Point) : Point :=
  ((p.1 - center.1) / (r + 1 / 2), (p.2 - center.2) / (r + 1 / 2))

def entranceTopWindow (g : Fin 9) (left : Bool) (p : Point) : Prop :=
  p.2 = 1 ∧ |p.1 - (entranceGapCoordinate g + if left then -(1 / 50) else 1 / 50)| ≤ 1 / 5000

/-- The actual terminal paths crossing a normalized gap tube. The two
orientations of a path count once via the canonical terminal list. -/
def crossesEntranceRoute (center : Vertex) (r : ℕ) (g : Fin 9) (ω : Config)
    (a : CutStub (square center r)) : Prop :=
  let u := entranceNormalize center r (a.dart.point (1 / 2))
  let v := entranceNormalize center r ((otherEnd a ω).dart.point (1 / 2))
  ((entranceTopWindow g true u ∧ entranceTopWindow g false v) ∨
    (entranceTopWindow g false u ∧ entranceTopWindow g true v)) ∧
      ∀ p ∈ tracePoints (PackingExits.cutSquare center r) (a.trace ω),
        entranceRouteTube g (entranceNormalize center r p)

noncomputable def entranceRoutePaths (center : Vertex) (r : ℕ) (g : Fin 9) (ω : Config) :
    Finset (CutStub (square center r)) :=
  open Classical in (terminals (square center r) ω).filter (crossesEntranceRoute center r g ω)

/-- The three deterministic tests in one actual good cell. -/
def goodEntranceCell {ι : Type*} [Fintype ι] (center : Vertex) (step cap anchors routes : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) : Prop :=
  longCount (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
      ((8 * (step : ℝ) + 1 / 2) / 100) D.field ≤ cap ∧
    anchors ≤ (markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
      D.field D.nomination (activeAnchorMask D clocks)).card ∧
    ∀ g : Fin 9, routes ≤ (entranceRoutePaths center (8 * step) g D.field).card

private theorem dist_toPoint_le_iff_mem_square (center x : Vertex) (r : ℕ) :
    dist center.toPoint x.toPoint ≤ (r : ℝ) ↔ x ∈ square center r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le, mem_square]
  simp only [Vertex.toPoint]
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩
    have hx₁' : (center.1 : ℝ) - r ≤ x.1 := by linarith
    have hx₂' : (x.1 : ℝ) ≤ center.1 + r := by linarith
    have hy₁' : (center.2 : ℝ) - r ≤ x.2 := by linarith
    have hy₂' : (x.2 : ℝ) ≤ center.2 + r := by linarith
    exact_mod_cast And.intro hx₁' (And.intro hx₂' (And.intro hy₁' hy₂'))
  · intro h
    have h' : (center.1 : ℝ) - r ≤ x.1 ∧ (x.1 : ℝ) ≤ center.1 + r ∧
        (center.2 : ℝ) - r ≤ x.2 ∧ (x.2 : ℝ) ≤ center.2 + r := by exact_mod_cast h
    exact ⟨⟨by linarith [h'.2.1], by linarith [h'.1]⟩,
      by linarith [h'.2.2.2], by linarith [h'.2.2.1]⟩

theorem otherEnd_congr_trace {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (h : a.trace ω = a.trace ω') :
    otherEnd a ω = otherEnd a ω' := by
  have hl := congrArg List.length h
  simp only [CutStub.trace_length] at hl
  have hi : a.exitIndex ω < (a.trace ω).length := by simp
  have hi' : a.exitIndex ω < (a.trace ω').length := h ▸ hi
  have he := congrArg (fun l : List Dart ↦ l[a.exitIndex ω]?) h
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.some.injEq,
    CutStub.trace_getElem] at he
  apply stub_eq_of_dart_eq
  change ((successor ω)^[a.exitIndex ω] a.dart).reverse =
    ((successor ω')^[a.exitIndex ω'] a.dart).reverse
  rw [← Nat.add_right_cancel hl]
  exact congrArg Dart.reverse he

/-- The centered anchor test reads only local nominations and clocks, even
though the original activity test is on the plane. -/
theorem activeAnchor_in_core_congr_local {ι : Type*} (D : ClockTest ι)
    (centers : ι → Point) (origin : Vertex) (step : ℕ) {d : ℝ}
    (hdist : D.distance = fun i j ↦ dist (centers i) (centers j))
    (hd : d ≤ step) (hgsmall : D.threshold D.time ≤ step) (hαsmall : D.alpha ≤ 1)
    (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (v v' : ι ⊕ ι → ℝ)
    (hv : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) → 0 ≤ v (.inr i))
    (nom' : ι → Option Vertex) (ω' : Config)
    (hnear : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hnear' : ∀ i x, nom' i = some x → dist (centers i) x.toPoint ≤ d)
    (hnom : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) → D.nomination i = nom' i)
    (hclock : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) →
      v (.inl i) = v' (.inl i) ∧ v (.inr i) = v' (.inr i))
    (hfield : ∀ y ∈ square origin (10 * step), D.field y = ω' y)
    (i : ι) {x : Vertex} (hx : x ∈ entranceAnchorCore origin step) :
    (D.nomination i = some x ∧ activeAnchorMask D v i = true) ↔
      (nom' i = some x ∧
        activeAnchorMask ({D with nomination := nom', field := ω'} : ClockTest ι) v' i = true) := by
  have hcore : dist origin.toPoint x.toPoint ≤ step :=
    ((dist_toPoint_le_iff_mem_square _ _ _).mpr hx).trans (by
      exact_mod_cast Nat.div_le_self step 2)
  have hloc (hi : D.nomination i = some x ∨ nom' i = some x) :
      dist origin.toPoint (centers i) ≤ 2 * (step : ℝ) := by
    have h := hi.elim (hnear i x) (hnear' i x)
    have ht := dist_triangle origin.toPoint x.toPoint (centers i)
    rw [dist_comm x.toPoint] at ht
    linarith
  have he (h : D.nomination i = some x ∨ nom' i = some x) :
      D.nomination i = nom' i ∧ (activeAnchorMask D v i = true ↔
        activeAnchorMask ({D with nomination := nom', field := ω'} : ClockTest ι) v' i = true) := by
    have hi := hloc h
    have hi' : dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) := by linarith
    have hni := hnom i hi'
    refine ⟨hni, ?_⟩
    simp only [activeAnchorMask_eq_true]
    refine D.active_congr_local i hmono hg hα (hv i hi') (hclock i hi').2 (hclock i hi').1
      ?_ nom' ω' hni ?_
    · intro j hj
      have ht := dist_triangle origin.toPoint (centers i) (centers j)
      rw [hdist] at hj
      exact (hclock j (by linarith)).1
    · intro y hy z _ hz _
      have hy' : y = x := Option.some.inj (hy.symm.trans (h.elim id (hni.trans ·)))
      subst y
      have hαg : D.alpha * D.threshold D.time ≤ step := by
        calc
          _ ≤ 1 * D.threshold D.time := mul_le_mul_of_nonneg_right hαsmall hg
          _ ≤ step := by simpa only [one_mul] using hgsmall
      have hb := dist_triangle origin.toPoint x.toPoint z.toPoint
      apply hfield
      exact (dist_toPoint_le_iff_mem_square _ _ _).mp (by push_cast; linarith)
  constructor
  · rintro ⟨hn, ha⟩
    obtain ⟨hn', he'⟩ := he (Or.inl hn)
    exact ⟨hn'.symm.trans hn, he'.mp ha⟩
  · rintro ⟨hn, ha⟩
    obtain ⟨hn', he'⟩ := he (Or.inr hn)
    exact ⟨hn'.trans hn, he'.mpr ha⟩

/-- All three good-cell tests are local to the radius-ten window. This
includes the full clock-only eligibility history at active anchors. -/
theorem goodEntranceCell_congr_local {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (centers : ι → Point) (origin : Vertex) (step cap anchors routes : ℕ) {d : ℝ}
    (hdist : D.distance = fun i j ↦ dist (centers i) (centers j))
    (hd : d ≤ step) (hgsmall : D.threshold D.time ≤ step) (hαsmall : D.alpha ≤ 1)
    (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (v v' : ι ⊕ ι → ℝ)
    (hv : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) → 0 ≤ v (.inr i))
    (nom' : ι → Option Vertex) (ω' : Config)
    (hnear : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hnear' : ∀ i x, nom' i = some x → dist (centers i) x.toPoint ≤ d)
    (hnom : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) → D.nomination i = nom' i)
    (hclock : ∀ i, dist origin.toPoint (centers i) ≤ 4 * (step : ℝ) →
      v (.inl i) = v' (.inl i) ∧ v (.inr i) = v' (.inr i))
    (hfield : ∀ y ∈ square origin (10 * step), D.field y = ω' y) :
    goodEntranceCell origin step cap anchors routes D v ↔
      goodEntranceCell origin step cap anchors routes
        ({D with nomination := nom', field := ω'} : ClockTest ι) v' := by
  classical
  let I := entranceTestSquare origin step
  have htrace (a : CutStub (square origin (8 * step))) : a.trace D.field = a.trace ω' := by
    apply a.trace_eq_of_agree
    intro x hx
    exact hfield x (square_mono origin (by omega : 8 * step ≤ 10 * step) hx)
  have hend (a : CutStub (square origin (8 * step))) : otherEnd a D.field = otherEnd a ω' :=
    otherEnd_congr_trace a (htrace a)
  have htraceI (a : CutStub I) : a.trace D.field = a.trace ω' := htrace a
  have hendI (a : CutStub I) : otherEnd a D.field = otherEnd a ω' := hend a
  have ht : terminals I D.field = terminals I ω' := by
    unfold terminals
    apply Finset.filter_congr
    intro a _
    rw [hendI a]
  have hl (r : Set Point) (span : ℝ) :
      longCount I r span D.field = longCount I r span ω' := by
    unfold longCount unorientedCount
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [htraceI a, hendI a]
  have hr (g : Fin 9) : entranceRoutePaths origin (8 * step) g D.field =
      entranceRoutePaths origin (8 * step) g ω' := by
    unfold entranceRoutePaths
    rw [show terminals (square origin (8 * step)) D.field =
      terminals (square origin (8 * step)) ω' from ht]
    apply Finset.filter_congr
    intro a _
    simp only [crossesEntranceRoute, htrace a, hend a]
  let D' := ({D with nomination := nom', field := ω'} : ClockTest ι)
  let C := entranceAnchorCore origin step
  have ha : markedTerminals I C D.field D.nomination (activeAnchorMask D v) =
      markedTerminals I C ω' nom' (activeAnchorMask D' v') := by
    ext a
    rw [mem_markedTerminals, mem_markedTerminals, ht]
    apply and_congr_right
    intro _
    apply exists_congr
    intro i
    unfold terminalUses terminalUsesNominee
    rw [htraceI a]
    constructor
    · rintro ⟨hk, x, hx, hn, hhit⟩
      have he := (activeAnchor_in_core_congr_local D centers origin step hdist hd hgsmall
        hαsmall hmono hg hα v v' hv nom' ω' hnear hnear' hnom hclock hfield i hx).mp ⟨hn, hk⟩
      exact ⟨he.2, x, hx, he.1, hhit⟩
    · rintro ⟨hk, x, hx, hn, hhit⟩
      have he := (activeAnchor_in_core_congr_local D centers origin step hdist hd hgsmall
        hαsmall hmono hg hα v v' hv nom' ω' hnear hnear' hnom hclock hfield i hx).mpr ⟨hn, hk⟩
      exact ⟨he.2, x, hx, he.1, hhit⟩
  change goodEntranceCell origin step cap anchors routes D v ↔
    goodEntranceCell origin step cap anchors routes D' v'
  unfold goodEntranceCell
  change (longCount I _ _ D.field ≤ cap ∧
    anchors ≤ (markedTerminals I C D.field D.nomination (activeAnchorMask D v)).card ∧
    ∀ g, routes ≤ (entranceRoutePaths origin (8 * step) g D.field).card) ↔
      (longCount I _ _ ω' ≤ cap ∧
        anchors ≤ (markedTerminals I C ω' nom' (activeAnchorMask D' v')).card ∧
        ∀ g, routes ≤ (entranceRoutePaths origin (8 * step) g ω').card)
  simp only [hl, ha, hr]

/-- Active core nominees whose ports do not return within the test square.
Survival of the larger blank-arm cut is sufficient for membership here. -/
noncomputable def armQualifiedAnchors {ι : Type*} [Fintype ι] (center : Vertex) (step : ℕ)
    (D : ClockTest ι) (v : ι ⊕ ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i ↦ activeAnchorMask D v i = true ∧
    ∃ x ∈ entranceAnchorCore center step, D.nomination i = some x ∧
      ¬ ReturnWithin D.field x (entranceTestSquare center step) (fun _ ↦ True)

/-- Potential centers only use the lifetime clock, including when the
center is ineligible or its sampled nomination is empty. -/
noncomputable def potentialAnchorMask {ι : Type*} (s : ℝ) (v : ι ⊕ ι → ℝ) (i : ι) : Bool :=
  open Classical in decide (Potential (fun j ↦ v (.inl j)) s i)

theorem activeAnchorMask_imp_potential {ι : Type*}
    (D : ClockTest ι) (v : ι ⊕ ι → ℝ) (i : ι) (hi : activeAnchorMask D v i = true) :
    potentialAnchorMask D.time v i = true := by
  classical
  simpa [potentialAnchorMask] using ((activeAnchorMask_eq_true D v i).mp hi).1.1

theorem retainedCount_mono_keep {ι : Type*} [Fintype ι] {inside : Finset Vertex}
    (core : Finset Vertex) (ω : Config) (nom : ι → Option Vertex) (a : CutStub inside)
    (k k' : ι → Bool) (hk : ∀ i, k i = true → k' i = true) :
    retainedCount core ω nom k a ≤ retainedCount core ω nom k' a := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm, ht, hu⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm, hk i ht, hu⟩

/-- The actual number of distinct marked terminal paths is controlled by
the qualified active sites and the potential-center collision statistic. -/
theorem marked_active_paths_bound {ι : Type*} [Fintype ι]
    (center : Vertex) (step : ℕ) (D : ClockTest ι) (v : ι ⊕ ι → ℝ) :
    ((armQualifiedAnchors center step D v).card : ℝ) ^ 2 ≤
      ((markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
        D.field D.nomination (activeAnchorMask D v)).card : ℝ) *
        ∑ a ∈ terminals (entranceTestSquare center step) D.field,
          (retainedCount (entranceAnchorCore center step) D.field D.nomination
            (potentialAnchorMask D.time v) a : ℝ) ^ 2 := by
  classical
  let I := entranceTestSquare center step
  let C := entranceAnchorCore center step
  let A := armQualifiedAnchors center step D v
  let keep (i : ι) := decide (i ∈ A)
  have hcore : C ⊆ I := square_mono center (by omega : step / 2 ≤ 8 * step)
  have hA : (Finset.univ.filter fun i ↦ keep i = true) = A := by ext i; simp [keep]
  have hcover (i : ι) (hi : keep i = true) :
      ∃ a ∈ terminals I D.field, terminalUses C D.field D.nomination a i := by
    have him : i ∈ A := of_decide_eq_true hi
    obtain ⟨_, x, hx, hn, hno⟩ := (Finset.mem_filter.mp him).2
    obtain ⟨a, ha, ht⟩ := exists_terminal_touches_of_no_return (hcore hx) D.field hno
    exact ⟨a, ha, x, hx, hn, ht⟩
  have h := markedTerminals_card_sq_bound D.field D.nomination keep hcover
  rw [hA] at h
  have hkeep (i : ι) (hi : keep i = true) : activeAnchorMask D v i = true :=
    ((Finset.mem_filter.mp (of_decide_eq_true hi : i ∈ A)).2).1
  have hm : markedTerminals I C D.field D.nomination keep ⊆
      markedTerminals I C D.field D.nomination (activeAnchorMask D v) := by
    intro a ha
    obtain ⟨hterm, i, hi, ht⟩ := mem_markedTerminals.mp ha
    exact mem_markedTerminals.mpr ⟨hterm, i, hkeep i hi, ht⟩
  refine h.trans ?_
  apply mul_le_mul
  · exact_mod_cast Finset.card_le_card hm
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast retainedCount_mono_keep C D.field D.nomination a keep
        (potentialAnchorMask D.time v) (fun i hi ↦ activeAnchorMask_imp_potential D v i (hkeep i hi))) 2
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · positivity

/-- The potential-center moment is an upper bound for squared marked-site
multiplicity. A cell passes the anchor condition when it has enough
qualified sites and the moment meets the prescribed cap. -/
theorem marked_active_paths_ge_of_moment {ι : Type*} [Fintype ι]
    (center : Vertex) (step anchors : ℕ) (D : ClockTest ι) (v : ι ⊕ ι → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hc : A ≤ (armQualifiedAnchors center step D v).card)
    (hm : (∑ a ∈ terminals (entranceTestSquare center step) D.field,
          (retainedCount (entranceAnchorCore center step) D.field D.nomination
            (potentialAnchorMask D.time v) a : ℝ) ^ 2) ≤ B)
    (hsize : (anchors : ℝ) * B ≤ A ^ 2) :
    anchors ≤ (markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
      D.field D.nomination (activeAnchorMask D v)).card := by
  have hs := (pow_le_pow_left₀ hA hc 2).trans (marked_active_paths_bound center step D v)
  have hb := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg
    (markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
      D.field D.nomination (activeAnchorMask D v)).card)
  have h := (le_of_mul_le_mul_right ((hsize.trans hs).trans hb) hB)
  exact_mod_cast h

/-- At fixed nominations and field, the good-cell event is a Borel test
on the actual clock vector. -/
theorem measurableSet_goodEntranceCell {ι : Type*} [Fintype ι]
    (center : Vertex) (step cap anchors routes : ℕ) (D : ClockTest ι)
    (hs : D.start ≤ D.time) (hm : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet {v | goodEntranceCell center step cap anchors routes D v} := by
  classical
  let I := entranceTestSquare center step
  let C := entranceAnchorCore center step
  let T := terminals I D.field
  let marked (a : CutStub I) (v : ι ⊕ ι → ℝ) :=
    ∃ i, D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i ∧
      terminalUses C D.field D.nomination a i
  have hv : Measurable (fun v : ι ⊕ ι → ℝ ↦
      ((fun i : ι ↦ v (.inl i)), (fun i : ι ↦ v (.inr i)))) :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i : ι ⊕ ι)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i : ι ⊕ ι))
  have hmark (a : CutStub I) : MeasurableSet {v | marked a v} := by
    unfold marked
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases h : terminalUses C D.field D.nomination a i
    · simp only [h, and_true]
      exact hv (D.measurableSet_active hs hm hg hα i)
    · simp [h]
  have hcount : Measurable (fun v : ι ⊕ ι → ℝ ↦
      (markedTerminals I C D.field D.nomination (activeAnchorMask D v)).card) := by
    have he : (fun v : ι ⊕ ι → ℝ ↦
        (markedTerminals I C D.field D.nomination (activeAnchorMask D v)).card) =
        fun v ↦ ∑ a ∈ T, if marked a v then 1 else 0 := by
      funext v
      have h : markedTerminals I C D.field D.nomination (activeAnchorMask D v) =
          T.filter (fun a ↦ marked a v) := by
        ext a
        simp only [mem_markedTerminals, activeAnchorMask_eq_true, Finset.mem_filter, T, marked]
      rw [h]
      exact Finset.card_filter (fun a ↦ marked a v) T
    rw [he]
    exact T.measurable_sum fun a _ ↦ Measurable.ite (hmark a) measurable_const measurable_const
  unfold goodEntranceCell
  rw [Set.ofPred_and, Set.ofPred_and]
  apply MeasurableSet.inter
  · by_cases h : longCount I (PackingExits.cutSquare center (8 * step))
        ((8 * (step : ℝ) + 1 / 2) / 100) D.field ≤ cap
    · change MeasurableSet {v : ι ⊕ ι → ℝ | longCount I (PackingExits.cutSquare center (8 * step))
          ((8 * (step : ℝ) + 1 / 2) / 100) D.field ≤ cap}
      simp
    · change MeasurableSet {v : ι ⊕ ι → ℝ | longCount I (PackingExits.cutSquare center (8 * step))
          ((8 * (step : ℝ) + 1 / 2) / 100) D.field ≤ cap}
      simp
  · refine MeasurableSet.inter (measurableSet_le measurable_const hcount) ?_
    by_cases h : ∀ g : Fin 9, routes ≤ (entranceRoutePaths center (8 * step) g D.field).card
    · simp [h]
    · simp [h]

/-- The concrete one-cell failure estimate splits into a long-count upper
tail, a qualified-anchor lower tail, a collision-moment tail, and the
nine route-count lower tails. -/
theorem goodEntranceCell_failure_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → ClockTest ι) (v : Ω → ι ⊕ ι → ℝ)
    (center : Vertex) (step cap anchors routes : ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hsize : (anchors : ℝ) * B ≤ A ^ 2) :
    μ.real {z | ¬ goodEntranceCell center step cap anchors routes (D z) (v z)} ≤
      μ.real {z | cap < longCount (entranceTestSquare center step)
        (PackingExits.cutSquare center (8 * step)) ((8 * (step : ℝ) + 1 / 2) / 100) (D z).field} +
      μ.real {z | ((armQualifiedAnchors center step (D z) (v z)).card : ℝ) < A} +
      μ.real {z | B < ∑ a ∈ terminals (entranceTestSquare center step) (D z).field,
        (retainedCount (entranceAnchorCore center step) (D z).field (D z).nomination
          (potentialAnchorMask (D z).time (v z)) a : ℝ) ^ 2} +
      ∑ g : Fin 9, μ.real {z | (entranceRoutePaths center (8 * step) g (D z).field).card < routes} := by
  classical
  let E₁ := {z | cap < longCount (entranceTestSquare center step)
    (PackingExits.cutSquare center (8 * step)) ((8 * (step : ℝ) + 1 / 2) / 100) (D z).field}
  let E₂ := {z | ((armQualifiedAnchors center step (D z) (v z)).card : ℝ) < A}
  let E₃ := {z | B < ∑ a ∈ terminals (entranceTestSquare center step) (D z).field,
    (retainedCount (entranceAnchorCore center step) (D z).field (D z).nomination
      (potentialAnchorMask (D z).time (v z)) a : ℝ) ^ 2}
  let E₄ (g : Fin 9) := {z | (entranceRoutePaths center (8 * step) g (D z).field).card < routes}
  have hsub : {z | ¬ goodEntranceCell center step cap anchors routes (D z) (v z)} ⊆
      ((E₁ ∪ E₂) ∪ E₃) ∪ ⋃ g, E₄ g := by
    intro z hz
    by_contra! h
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, E₁, E₂, E₃, E₄,
      Set.mem_ofPred_eq, not_lt] at h
    exact hz ⟨h.1.1.1, marked_active_paths_ge_of_moment center step anchors (D z) (v z)
      hA hB h.1.1.2 h.1.2 hsize, h.2⟩
  calc
    _ ≤ μ.real (((E₁ ∪ E₂) ∪ E₃) ∪ ⋃ g, E₄ g) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real ((E₁ ∪ E₂) ∪ E₃) + μ.real (⋃ g, E₄ g) := measureReal_union_le _ _
    _ ≤ _ := by
      exact add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) (measureReal_iUnion_fintype_le _)

end Lorentz.Exposure
