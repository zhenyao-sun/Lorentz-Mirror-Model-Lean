module

public import Lorentz.ProductLaw

@[expose] public section

namespace Lorentz

open Function MeasureTheory
open scoped ENNReal

/-- Euclidean coordinates of the straight-line embedding. -/
abbrev Point := ℝ × ℝ

def Vertex.toPoint (x : Vertex) : Point := (x.1, x.2)

def Dart.point (e : Dart) (t : ℝ) : Point :=
  (1 - t) • Vertex.toPoint e.tail + t • Vertex.toPoint e.head

/-- Use the Euclidean distance, including when points lie inside bonds. -/
noncomputable def euclideanDistance (x y : Point) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

/-- A physical bond is identified by its two opposite orientations. -/
def Dart.bond (e : Dart) : Finset Dart := {e, e.reverse}

@[simp] theorem Dart.bond_reverse (e : Dart) : e.reverse.bond = e.bond := by
  simp [Dart.bond, Finset.pair_comm]

theorem Dart.bond_eq_iff (e f : Dart) : e.bond = f.bond ↔ e = f ∨ e = f.reverse := by
  constructor
  · intro h
    have hem : e ∈ e.bond := by simp [Dart.bond]
    rw [h] at hem
    simpa [Dart.bond] using hem
  · rintro (rfl | rfl)
    · rfl
    · exact bond_reverse f

/-- A closed lattice square of radius `r`, centered at `x`. -/
def square (x : Vertex) (r : ℕ) : Finset Vertex :=
  (Finset.Icc (x.1 - r) (x.1 + r)) ×ˢ (Finset.Icc (x.2 - r) (x.2 + r))

@[simp] theorem mem_square (x y : Vertex) (r : ℕ) :
    y ∈ square x r ↔ x.1 - r ≤ y.1 ∧ y.1 ≤ x.1 + r ∧
      x.2 - r ≤ y.2 ∧ y.2 ≤ x.2 + r := by
  simp [square, and_assoc]

theorem square_mono (x : Vertex) : Monotone (square x) := by
  intro r s hrs y hy
  simp only [mem_square] at hy ⊢
  omega

theorem finite_darts_of_tails (S : Finset Vertex) : {e : Dart | e.tail ∈ S}.Finite := by
  let fs : Finset (Vertex × Direction) := S ×ˢ Finset.univ
  refine (fs.finite_toSet.image (fun p ↦ Dart.mk p.1 p.2)).subset ?_
  intro e he
  exact ⟨(e.tail, e.direction), by simpa [fs] using he, by cases e; rfl⟩

theorem periodic_iff_confined (ω : Config) (e : Dart) (center : Vertex) :
    Periodic ω e ↔ ∃ r : ℕ, ∀ n : ℕ, ((successor ω)^[n] e).tail ∈ square center r := by
  rw [periodic_iff_finite_forwardOrbit]
  constructor
  · intro h
    have htail := h.image Dart.tail
    have hrad : ∀ y : Vertex, ∃ r : ℕ, y ∈ square center r := by
      intro y
      refine ⟨(y.1 - center.1).natAbs + (y.2 - center.2).natAbs, ?_⟩
      simp only [mem_square]
      omega
    classical
    let radius (y : Vertex) : ℕ := Classical.choose (hrad y)
    refine ⟨htail.toFinset.sup radius, fun n ↦ ?_⟩
    apply square_mono center (Finset.le_sup (f := radius) ?_) (Classical.choose_spec (hrad _))
    exact htail.mem_toFinset.mpr ⟨_, ⟨n, rfl⟩, rfl⟩
  · rintro ⟨r, hr⟩
    exact (finite_darts_of_tails (square center r)).subset (by rintro _ ⟨n, rfl⟩; exact hr n)

/-- The rooted forward trajectory has a vertex outside the square. -/
def exitEvent (e : Dart) (center : Vertex) (r : ℕ) : Set Config :=
  {ω | ∃ n : ℕ, ((successor ω)^[n] e).tail ∉ square center r}

theorem measurableSet_exitEvent (e : Dart) (center : Vertex) (r : ℕ) :
    MeasurableSet (exitEvent e center r) := by
  rw [show exitEvent e center r =
      ⋃ n : ℕ, (fun ω : Config ↦ (successor ω)^[n] e) ⁻¹' {d | d.tail ∉ square center r} by
    ext ω
    simp [exitEvent]]
  exact MeasurableSet.iUnion fun n ↦ measurable_forwardOrbit e n (by trivial)

theorem exitEvent_antitone (e : Dart) (center : Vertex) : Antitone (exitEvent e center) := by
  intro r s hrs ω
  rintro ⟨n, hn⟩
  exact ⟨n, fun h ↦ hn (square_mono center hrs h)⟩

theorem iInter_exitEvent (e : Dart) (center : Vertex) :
    (⋂ r : ℕ, exitEvent e center r) = {ω | ¬Periodic ω e} := by
  ext ω
  simp [exitEvent, periodic_iff_confined ω e center]

/-- The precise rooted-to-simultaneous implication used at the end of the proof. -/
theorem ae_allCircuits_of_exit_tendsto (μ : Measure Config) [IsProbabilityMeasure μ]
    (center : Vertex)
    (h : ∀ e : Dart, Filter.Tendsto (fun r : ℕ ↦ μ (exitEvent e center r))
      Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, AllCircuits ω := by
  apply ae_allCircuits_of_ae_periodic μ
  intro e
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun r ↦ (measurableSet_exitEvent e center r).nullMeasurableSet)
    (exitEvent_antitone e center) ⟨0, measure_ne_top μ _⟩
  rw [iInter_exitEvent] at hlim
  exact ae_iff.mpr (tendsto_nhds_unique hlim (h e))

/-- An inward cut stub crosses a bond from outside to inside. Its reverse points out. -/
structure CutStub (inside : Finset Vertex) where
  dart : Dart
  head_inside : dart.head ∈ inside
  tail_outside : dart.tail ∉ inside

theorem CutStub.exists_exit {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    ∃ n : ℕ, ((successor ω)^[n] a.dart).head ∉ inside := by
  by_contra! h
  have hf : (Set.range fun n : ℕ ↦ (successor ω)^[n] a.dart).Finite := by
    refine ((finite_darts_of_tails inside).insert a.dart).subset ?_
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact Set.mem_insert _ _
    | succ n =>
        apply Set.mem_insert_of_mem
        change ((successor ω)^[n + 1] a.dart).tail ∈ inside
        rw [iterate_succ_apply', successor_tail]
        exact h n
  obtain ⟨n, hn, he⟩ := (periodic_iff_finite_forwardOrbit ω a.dart).mpr hf
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn)
  | succ n =>
      have hninside := h n
      rw [← successor_tail ω ((successor ω)^[n] a.dart), ← iterate_succ_apply' (successor ω) n a.dart, he] at hninside
      exact a.tail_outside hninside

/-- Index of the first outward dart, starting from the inward dart at index zero. -/
noncomputable def CutStub.exitIndex {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) : ℕ := by
  classical
  exact Nat.find (a.exists_exit ω)

theorem CutStub.head_exitIndex {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    ((successor ω)^[a.exitIndex ω] a.dart).head ∉ inside := by
  classical
  exact Nat.find_spec (a.exists_exit ω)

theorem CutStub.head_before_exitIndex {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {n : ℕ} (hn : n < a.exitIndex ω) :
    ((successor ω)^[n] a.dart).head ∈ inside := by
  classical
  exact not_not.mp (Nat.find_min (a.exists_exit ω) hn)

/-- The terminal path includes both crossing darts, in their travel order. -/
noncomputable def CutStub.trace {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    List Dart := List.ofFn (fun n : Fin (a.exitIndex ω + 1) ↦ (successor ω)^[n.val] a.dart)

theorem CutStub.exitIndex_pos {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    0 < a.exitIndex ω := by
  by_contra! h
  have hout := a.head_exitIndex ω
  rw [Nat.eq_zero_of_le_zero h, iterate_zero, id_eq] at hout
  exact hout a.head_inside

@[simp] theorem CutStub.trace_length {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).length = a.exitIndex ω + 1 := List.length_ofFn

theorem CutStub.trace_getElem {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (i : ℕ) (hi : i < (a.trace ω).length) :
    (a.trace ω)[i] = (successor ω)^[i] a.dart := by
  exact List.getElem_ofFn
    (f := fun n : Fin (a.exitIndex ω + 1) ↦ (successor ω)^[n.val] a.dart) hi

theorem CutStub.iterate_eq_of_agree_along {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config}
    (h : ∀ n < a.exitIndex ω, ω ((successor ω)^[n] a.dart).head =
      ω' ((successor ω)^[n] a.dart).head)
    (i : ℕ) (hi : i ≤ a.exitIndex ω) :
    (successor ω)^[i] a.dart = (successor ω')^[i] a.dart := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih (by omega)]
      let d := (successor ω)^[i] a.dart
      have hh : ω d.head = ω' d.head := h i (by omega)
      change (⟨d.head, (ω d.head).mate d.direction.opposite⟩ : Dart) =
        ⟨d.head, (ω' d.head).mate d.direction.opposite⟩
      rw [hh]

/-- The terminal exploration reads exactly the heads before the outward dart. -/
noncomputable def CutStub.readSites {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) : Finset Vertex :=
  (Finset.range (a.exitIndex ω)).image (fun n ↦ ((successor ω)^[n] a.dart).head)

theorem CutStub.readSites_subset {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    a.readSites ω ⊆ inside := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  exact a.head_before_exitIndex ω (Finset.mem_range.mp hn)

theorem CutStub.exitIndex_eq_of_agree_on_reads {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (h : ∀ x ∈ a.readSites ω, ω x = ω' x) :
    a.exitIndex ω = a.exitIndex ω' := by
  classical
  have hreplay := a.iterate_eq_of_agree_along (ω := ω) (ω' := ω') fun n hn ↦
    h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
  have hle : a.exitIndex ω' ≤ a.exitIndex ω := by
    apply Nat.find_min'
    rw [← hreplay _ le_rfl]
    exact a.head_exitIndex ω
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) hle
  exact a.head_exitIndex ω'
    ((congrArg Dart.head (hreplay _ hle)) ▸ a.head_before_exitIndex ω hlt)

theorem CutStub.trace_eq_of_agree_on_reads {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (h : ∀ x ∈ a.readSites ω, ω x = ω' x) : a.trace ω = a.trace ω' := by
  apply List.ext_getElem
  · simp [a.exitIndex_eq_of_agree_on_reads h]
  · intro i hi hi'
    rw [a.trace_getElem ω i hi, a.trace_getElem ω' i hi']
    refine a.iterate_eq_of_agree_along (fun n hn ↦ h _ (?_)) i (by simpa using hi)
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)

theorem CutStub.readSites_eq_of_agree_on_reads {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (h : ∀ x ∈ a.readSites ω, ω x = ω' x) :
    a.readSites ω = a.readSites ω' := by
  unfold readSites
  rw [← a.exitIndex_eq_of_agree_on_reads h]
  apply Finset.image_congr
  intro n hn
  have hlt := Finset.mem_range.mp hn
  exact congrArg Dart.head (a.iterate_eq_of_agree_along
    (fun k hk ↦ h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))) n hlt.le)

theorem CutStub.trace_eq_of_agree {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (h : ∀ x ∈ inside, ω x = ω' x) : a.trace ω = a.trace ω' :=
  a.trace_eq_of_agree_on_reads (fun x hx ↦ h x (a.readSites_subset ω hx))

theorem CutStub.trace_bond_nodup {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    ((a.trace ω).map Dart.bond).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j he
  apply Fin.ext
  have hget (k : Fin ((a.trace ω).map Dart.bond).length) :
      ((a.trace ω).map Dart.bond).get k = ((successor ω)^[k.val] a.dart).bond := by
    change ((a.trace ω).map Dart.bond)[k.val] = _
    rw [List.getElem_map, a.trace_getElem]
  rw [hget i, hget j] at he
  have hi : i.val ≤ a.exitIndex ω := by simpa using i.isLt
  have hj : j.val ≤ a.exitIndex ω := by simpa using j.isLt
  by_contra hne
  wlog hij : i.val < j.val generalizing i j
  · exact this (i := j) (j := i) he.symm hj hi (Ne.symm hne) (by omega)
  have hab : j.val - i.val + i.val = j.val := Nat.sub_add_cancel hij.le
  have hiter : (successor ω)^[j.val - i.val] ((successor ω)^[i.val] a.dart) =
      (successor ω)^[j.val] a.dart := by
    rw [← iterate_add_apply, hab]
  rcases (Dart.bond_eq_iff _ _).mp he.symm with heq | hrev
  · have hc : (successor ω)^[j.val - i.val] a.dart = a.dart := by
      apply (iterate_add_eq_iterate (successor ω).injective).mp
      rwa [hab]
    have hs : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
    have hm := a.head_before_exitIndex ω (n := j.val - i.val - 1) (by omega)
    rw [hs, iterate_succ_apply'] at hc
    rw [← successor_tail, hc] at hm
    exact a.tail_outside hm
  · exact iterate_ne_reverse ω _ _ (hiter.trans hrev)

/-- The geometric cut is supplied independently of the vertices on either side. -/
def CutStub.PointOnStub {inside : Finset Vertex} (a : CutStub inside) (p : Point) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, a.dart.point t = p

/-- The closed Euclidean embedding of an axial square. -/
def squarePoints (center : Vertex) (r : ℕ) : Set Point :=
  {p | (center.1 : ℝ) - r ≤ p.1 ∧ p.1 ≤ (center.1 : ℝ) + r ∧
    (center.2 : ℝ) - r ≤ p.2 ∧ p.2 ≤ (center.2 : ℝ) + r}

theorem mem_square_of_point_mem {r : ℕ} {center : Vertex} {e : Dart}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : e.point t ∈ squarePoints center r) :
    e.tail ∈ square center (r + 1) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  obtain ⟨hlo, hhi⟩ := ht
  simp only [mem_square]
  cases d
  all_goals
    simp [Dart.point, Vertex.toPoint, Dart.head, Direction.step, squarePoints] at h
    rcases h with ⟨hx₁, hx₂, hy₁, hy₂⟩
    constructor
    · exact_mod_cast (show (center.1 : ℝ) - (r + 1 : ℕ) ≤ x by push_cast; nlinarith)
    constructor
    · exact_mod_cast (show (x : ℝ) ≤ (center.1 : ℝ) + (r + 1 : ℕ) by push_cast; nlinarith)
    constructor
    · exact_mod_cast (show (center.2 : ℝ) - (r + 1 : ℕ) ≤ y by push_cast; nlinarith)
    · exact_mod_cast (show (y : ℝ) ≤ (center.2 : ℝ) + (r + 1 : ℕ) by push_cast; nlinarith)

def TraceSegment.follows (ω : Config) (trace : List Dart) : Prop :=
  trace.IsChain (fun a b ↦ successor ω a = b)

/-- The support discards orientation while retaining every bond used by a positive segment. -/
def TraceSegment.support (trace : List Dart) : Finset (Finset Dart) :=
  (trace.map Dart.bond).toFinset

def TraceSegment.lower (start : ℝ) (i : ℕ) : ℝ := if i = 0 then start else 0

def TraceSegment.upper (finish : ℝ) (length i : ℕ) : ℝ :=
  if i + 1 = length then finish else 1

def TraceSegment.trimmedPoints (trace : List Dart) (start finish : ℝ) : Set Point :=
  {p | ∃ i : Fin trace.length, ∃ t ∈ Set.Icc (lower start i) (upper finish trace.length i),
    (trace.get i).point t = p}

/-- A bond-simple interval can be trimmed at both ends, including within a single bond. -/
def TraceSegment.admissible (ω : Config) (region : Set Point) (span : ℝ)
    (trace : List Dart) : Prop :=
  trace ≠ [] ∧ (trace.map Dart.bond).Nodup ∧ follows ω trace ∧
    ∃ start finish : ℝ,
      start ∈ Set.Icc 0 1 ∧ finish ∈ Set.Icc 0 1 ∧
        (∀ i : Fin trace.length, lower start i < upper finish trace.length i) ∧
        trimmedPoints trace start finish ⊆ region ∧
        ∃ p ∈ trimmedPoints trace start finish, ∃ q ∈ trimmedPoints trace start finish,
          span ≤ euclideanDistance p q

/-- Finite set of darts with both endpoints in the supplied vertex window. -/
def windowDarts (vertices : Finset Vertex) : Finset Dart :=
  ((vertices ×ˢ (Finset.univ : Finset Direction)).image (fun p ↦ Dart.mk p.1 p.2)).filter
    (fun e ↦ e.head ∈ vertices)

@[simp] theorem mem_windowDarts (vertices : Finset Vertex) (e : Dart) :
    e ∈ windowDarts vertices ↔ e.tail ∈ vertices ∧ e.head ∈ vertices := by
  rcases e with ⟨x, d⟩
  simp [windowDarts]

def PackingFamily (ω : Config) (vertices : Finset Vertex) (region : Set Point) (span : ℝ)
    (supports : Finset (Finset (Finset Dart))) : Prop :=
  (↑supports : Set (Finset (Finset Dart))).PairwiseDisjoint id ∧
    ∀ support ∈ supports, ∃ trace : List Dart,
      (∀ e ∈ trace, e ∈ windowDarts vertices) ∧
      TraceSegment.admissible ω region span trace ∧ TraceSegment.support trace = support

/-- The finite maximum of cardinalities of families with disjoint physical bond supports. -/
noncomputable def packingNumber (ω : Config) (vertices : Finset Vertex)
    (region : Set Point) (span : ℝ) : ℕ := by
  classical
  let candidates := ((windowDarts vertices).image Dart.bond).powerset.powerset
  exact (candidates.filter (PackingFamily ω vertices region span)).sup Finset.card

theorem packingNumber_congr {ω ω' : Config} {vertices : Finset Vertex}
    (h : ∀ x ∈ vertices, ω x = ω' x) (region : Set Point) (span : ℝ) :
    packingNumber ω vertices region span = packingNumber ω' vertices region span := by
  classical
  unfold packingNumber
  apply congrArg (fun fs : Finset (Finset (Finset (Finset Dart))) ↦ fs.sup Finset.card)
  apply Finset.filter_congr
  intro family _
  unfold PackingFamily
  apply and_congr Iff.rfl
  refine forall_congr' fun support ↦ forall_congr' fun _ ↦ exists_congr fun trace ↦ ?_
  refine and_congr_right fun htrace ↦ ?_
  have hchain : TraceSegment.follows ω trace ↔ TraceSegment.follows ω' trace := by
    unfold TraceSegment.follows
    apply List.IsChain.iff_of_mem_imp
    intro a _ ha _
    have hh := h a.head ((mem_windowDarts vertices a).mp (htrace a ha)).2
    change (⟨a.head, (ω a.head).mate a.direction.opposite⟩ : Dart) = _ ↔
      (⟨a.head, (ω' a.head).mate a.direction.opposite⟩ : Dart) = _
    rw [hh]
  rw [TraceSegment.admissible, TraceSegment.admissible, hchain]

/-- The terminal trace follows the same successor at each interior passage. -/
theorem CutStub.trace_follows {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    TraceSegment.follows ω (a.trace ω) := by
  rw [TraceSegment.follows, List.isChain_iff_getElem]
  intro i hi
  rw [a.trace_getElem ω, a.trace_getElem ω, iterate_succ_apply']

theorem measurable_packingNumber (vertices : Finset Vertex) (region : Set Point) (span : ℝ) :
    Measurable fun ω : Config ↦ packingNumber ω vertices region span := by
  classical
  let extend (pattern : vertices → Pairing) : Config :=
    fun x ↦ if h : x ∈ vertices then pattern ⟨x, h⟩ else .straight
  have heq : (fun ω : Config ↦ packingNumber ω vertices region span) =
      (fun pattern : vertices → Pairing ↦ packingNumber (extend pattern) vertices region span)
        ∘ vertices.restrict := by
    funext ω
    apply packingNumber_congr
    intro x hx
    simp [extend, hx]
  rw [heq]
  exact (measurable_of_finite _).comp (Finset.measurable_restrict vertices)

theorem PackingFamily.card_le_packingNumber {ω : Config} {vertices : Finset Vertex}
    {region : Set Point} {span : ℝ} {supports : Finset (Finset (Finset Dart))}
    (hf : PackingFamily ω vertices region span supports) :
    supports.card ≤ packingNumber ω vertices region span := by
  classical
  unfold packingNumber
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hf⟩
  intro support hsupport
  refine Finset.mem_powerset.mpr ?_
  obtain ⟨l, hl, _, rfl⟩ := hf.2 support hsupport
  intro bond hbond
  simp only [TraceSegment.support, List.mem_toFinset, List.mem_map] at hbond
  obtain ⟨e, he, rfl⟩ := hbond
  exact Finset.mem_image_of_mem Dart.bond (hl e he)

theorem exists_packingFamily_card (ω : Config) (vertices : Finset Vertex)
    (region : Set Point) (span : ℝ) :
    ∃ supports, PackingFamily ω vertices region span supports ∧
      supports.card = packingNumber ω vertices region span := by
  classical
  let candidates := ((windowDarts vertices).image Dart.bond).powerset.powerset
  let feasible := candidates.filter (PackingFamily ω vertices region span)
  have hfeasible : feasible.Nonempty := ⟨∅, by simp [feasible, candidates, PackingFamily]⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup feasible hfeasible Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2, he.symm⟩

theorem Dart.point_reverse (e : Dart) (t : ℝ) : e.reverse.point (1 - t) = e.point t := by
  simp only [Dart.point, Dart.head_reverse]
  apply Prod.ext <;> simp [Dart.reverse, Vertex.toPoint] <;> ring

/-- Every positively used bond of a trimmed square interval has both endpoints
in the square enlarged by one. Thus the finite dart window excludes no witness. -/
theorem TraceSegment.mem_windowDarts_of_admissible {ω : Config} {center : Vertex}
    {r : ℕ} {span : ℝ} {l : List Dart} (hl : admissible ω (squarePoints center r) span l)
    {e : Dart} (he : e ∈ l) : e ∈ windowDarts (square center (r + 1)) := by
  obtain ⟨_, _, _, start, finish, hs, hf, htrim, hsubset, _⟩ := hl
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  let j : Fin l.length := ⟨i, hi⟩
  let t := lower start i
  have ht₀ : 0 ≤ t := by
    dsimp [t, lower]
    split <;> simp_all [Set.mem_Icc]
  have ht₁ : t ≤ 1 := by
    dsimp [t, lower]
    split <;> simp_all [Set.mem_Icc]
  have hp : e.point t ∈ squarePoints center r := hsubset
    ⟨j, t, ⟨le_rfl, (htrim j).le⟩, congrArg (fun d : Dart ↦ d.point t) hie⟩
  refine (mem_windowDarts _ _).mpr ⟨mem_square_of_point_mem ⟨ht₀, ht₁⟩ hp, ?_⟩
  apply mem_square_of_point_mem (e := e.reverse) (t := 1 - t) (by constructor <;> linarith)
  simpa only [Dart.point_reverse] using hp

/-- The dyadic packing statistic from the source. -/
noncomputable def scalePacking (ω : Config) (i : ℕ) : ℕ :=
  let r := 8 * 2^i
  packingNumber ω (square 0 (r + 1)) (squarePoints 0 r) (2^i)

noncomputable def κ (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) : ℝ :=
  1 + ∫ ω, (scalePacking ω i : ℝ) ∂iidLaw q hq

theorem measurable_scalePacking (i : ℕ) : Measurable fun ω ↦ scalePacking ω i :=
  measurable_packingNumber _ _ _

theorem packingNumber_le_candidates (ω : Config) (vertices : Finset Vertex)
    (region : Set Point) (span : ℝ) :
    packingNumber ω vertices region span ≤
      (((windowDarts vertices).image Dart.bond).powerset.powerset).sup Finset.card := by
  classical
  unfold packingNumber
  exact Finset.sup_mono (Finset.filter_subset _ _)

theorem integrable_scalePacking (μ : Measure Config) [IsFiniteMeasure μ] (i : ℕ) :
    Integrable (fun ω ↦ (scalePacking ω i : ℝ)) μ := by
  let vertices := square 0 (8 * 2^i + 1)
  let candidates := ((windowDarts vertices).image Dart.bond).powerset.powerset
  have hm : Measurable (fun ω ↦ (scalePacking ω i : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_scalePacking i)
  refine Integrable.of_bound hm.aestronglyMeasurable (↑(candidates.sup Finset.card : ℕ))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (packingNumber_le_candidates ω vertices (squarePoints 0 (8 * 2^i)) (2^i))

theorem one_le_κ (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) : 1 ≤ κ q hq i := by
  unfold κ
  have h : 0 ≤ ∫ ω, (scalePacking ω i : ℝ) ∂iidLaw q hq :=
    integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  linarith

theorem localization_of_originEast_exit_tendsto (q : ℝ) (hq : 0 < q ∧ q < 1)
    (h : Filter.Tendsto (fun r : ℕ ↦ iidLaw q hq (exitEvent ⟨0, .east⟩ 0 r))
      Filter.atTop (nhds 0)) :
    Localization q hq := by
  apply localization_of_ae_originEast
  let e : Dart := ⟨0, .east⟩
  have hl := tendsto_measure_iInter_atTop (μ := iidLaw q hq)
    (fun r ↦ (measurableSet_exitEvent e 0 r).nullMeasurableSet)
    (exitEvent_antitone e 0) ⟨0, measure_ne_top _ _⟩
  rw [iInter_exitEvent] at hl
  exact ae_iff.mpr (tendsto_nhds_unique hl h)

end Lorentz
