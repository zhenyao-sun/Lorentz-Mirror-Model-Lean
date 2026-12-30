module

public import Lorentz.NetworkEnergyEndpoints
public import Lorentz.ExposureSwitchCap

@[expose] public section

namespace Lorentz.Network.PhysicalEnergy

open Lorentz.Exposure ExposedWire LocalCounts Function

variable {inside active : Finset Vertex}

/-- The exposed incidence associated with a physical inward cut stub.
A boundary stub exists at every exposure level. -/
def terminalEnd (active : Finset Vertex) (a : CutStub inside) : WireEnd inside active where
  dart := a.dart
  atStop := fun h => a.tail_outside (Finset.mem_sdiff.mp h).1
  crossesOrInside := Or.inr a.head_inside

theorem terminalEnd_injective (active : Finset Vertex) :
    Function.Injective (terminalEnd (inside := inside) active) := by
  intro a b h
  exact stub_eq_of_dart_eq (congrArg WireEnd.dart h)

def uninterrupted (ω : Config) (active : Finset Vertex) (a : CutStub inside) : Prop :=
  Disjoint (a.readSites ω) active

noncomputable instance (ω : Config) (active : Finset Vertex) (a : CutStub inside) :
    Decidable (uninterrupted ω active a) := by
  unfold uninterrupted
  infer_instance

/-- With no active head on the original path, contraction preserves
both original terminal incidences and the whole physical wire. -/
theorem uninterrupted_terminal_other (ω : Config) (a : CutStub inside)
    (h : uninterrupted ω active a) :
    (terminalEnd active a).other ω = terminalEnd active (otherEnd a ω) := by
  have hbefore (j : ℕ) (hj : j < a.exitIndex ω) :
      ((successor ω)^[j] a.dart).head ∈ spliceInterior inside active := by
    apply Finset.mem_sdiff.mpr
    refine ⟨a.head_before_exitIndex ω hj, ?_⟩
    exact fun hm => Finset.disjoint_left.mp h
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)) hm
  have hinside : a.dart.head ∈ spliceInterior inside active :=
    hbefore 0 (a.exitIndex_pos ω)
  let small : CutStub (spliceInterior inside active) :=
    ⟨a.dart, hinside, (terminalEnd active a).atStop⟩
  have hout : ((successor ω)^[a.exitIndex ω] a.dart).head ∉ spliceInterior inside active :=
    fun h => a.head_exitIndex ω (Finset.mem_sdiff.mp h).1
  have hexit : small.exitIndex ω = a.exitIndex ω := by
    classical
    apply le_antisymm
    · exact Nat.find_min' (small.exists_exit ω) hout
    · by_contra! hn
      exact small.head_exitIndex ω (hbefore _ hn)
  apply WireEnd.dart_injective
  change ((terminalEnd active a).lastDart ω).reverse = (otherEnd a ω).dart
  have hlast : (terminalEnd active a).lastDart ω = (successor ω)^[small.exitIndex ω] a.dart := by
    unfold WireEnd.lastDart
    rw [dite_eq_left (show (terminalEnd active a).dart.head ∈ spliceInterior inside active from hinside)]
    rfl
  rw [hlast, hexit]
  rfl

/-- Surviving terminal wires persist when the active set shrinks.
Their midpoint labels and the opposite-side test depend only on the
two boundary darts. -/
theorem terminal_pair_persists {active' : Finset Vertex} (hsub : active' ⊆ active)
    (ω : Config) (a : CutStub inside) (h : uninterrupted ω active a) :
    (terminalEnd active' a).other ω = terminalEnd active' (otherEnd a ω) :=
  uninterrupted_terminal_other ω a (h.mono_right hsub)

noncomputable def terminalDart (ω : Config) (active : Finset Vertex) (a : CutStub inside) :
    Incidence (Wires inside active ω) := (endEquiv ω).symm (terminalEnd active a)

theorem terminalDart_injective (ω : Config) (active : Finset Vertex) :
    Function.Injective (terminalDart (inside := inside) ω active) :=
  (endEquiv ω).symm.injective.comp (terminalEnd_injective active)

theorem uninterrupted_of_terminal_other (ω : Config) (a : CutStub inside)
    (h : ((terminalEnd active a).other ω).dart.tail ∉ inside) :
    uninterrupted ω active a := by
  classical
  let e := terminalEnd active a
  have hs : a.dart.head ∈ spliceInterior inside active := by
    by_contra hn
    have he : e.lastDart ω = a.dart := by
      unfold WireEnd.lastDart
      rw [dite_eq_right (show e.dart.head ∉ spliceInterior inside active from hn)]
      rfl
    change (e.lastDart ω).head ∉ inside at h
    exact h (he.symm ▸ a.head_inside)
  let s : CutStub (spliceInterior inside active) := ⟨a.dart, hs, e.atStop⟩
  have he : e.lastDart ω = (successor ω)^[s.exitIndex ω] s.dart := by
    unfold WireEnd.lastDart
    rw [dite_eq_left (show e.dart.head ∈ spliceInterior inside active from hs)]
    rfl
  change (e.lastDart ω).head ∉ inside at h
  rw [he] at h
  have hs' : a.exitIndex ω ≤ s.exitIndex ω := Nat.find_min' (a.exists_exit ω) h
  refine Finset.disjoint_left.mpr ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_sdiff.mp (s.head_before_exitIndex ω
    ((Finset.mem_range.mp hi).trans_le hs'))).2

theorem isolatedConstant_comm (geo : Geometry) (axis : Bool)
    (a b : ExposedVertex inside active) :
    isolatedConstant geo axis a b = isolatedConstant geo axis b a := by
  cases a <;> cases b <;> simp only [isolatedConstant]
  rename_i a b
  have ho : opposite a.val b.val ↔ opposite b.val a.val := by
    unfold opposite
    constructor <;> intro h <;> rw [← h, Direction.opposite_opposite]
  simp only [ho]
  split <;> ring

theorem wireConstant_eq_terminalEnds (geo : Geometry) (axis : Bool) (ω : Config)
    (d : Incidence (Wires inside active ω)) :
    wireConstant geo axis ω d.1 =
      isolatedConstant geo axis (endVertex (endEquiv ω d)) (endVertex ((endEquiv ω d).other ω)) := by
  rw [← depart_exterior, ← arrive_exterior]
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · exact isolatedConstant_comm geo axis _ _

/-- Each already isolated terminal pair keeps exactly its old
subtraction constant when active pairings are subsequently resolved. -/
theorem existing_terminal_constant_persists {active' : Finset Vertex} (hsub : active' ⊆ active)
    (geo : Geometry) (axis : Bool) (ω : Config) (a : CutStub inside)
    (h : ((terminalEnd active a).other ω).dart.tail ∉ inside) :
    wireConstant geo axis (inside := inside) (active := active') ω (terminalDart ω active' a).1 =
      wireConstant geo axis (inside := inside) (active := active) ω (terminalDart ω active a).1 := by
  have hc := uninterrupted_of_terminal_other ω a h
  simp only [wireConstant_eq_terminalEnds, terminalDart, Equiv.apply_symm_apply,
    uninterrupted_terminal_other ω a hc, terminal_pair_persists hsub ω a hc]
  have hev (ac : Finset Vertex) (s : CutStub inside) :
      endVertex (terminalEnd ac s) = .inr ⟨terminalEnd ac s, s.tail_outside⟩ := by
    unfold endVertex
    rw [dite_eq_right (show (terminalEnd ac s).dart.tail ∉ inside from s.tail_outside)]
  simp only [hev, isolatedConstant]
  rfl

/-- Opposite crossing stubs of the original filled box, counted in
both orientations. -/
noncomputable def oppositeStarts (inside : Finset Vertex) (ω : Config) : Finset (CutStub inside) :=
  Finset.univ.filter fun a => a.dart.direction.opposite = (otherEnd a ω).dart.direction

theorem oppositeStarts_congr {inside : Finset Vertex} {ω ω' : Config}
    (h : ∀ v ∈ inside, ω v = ω' v) :
    oppositeStarts inside ω = oppositeStarts inside ω' := by
  unfold oppositeStarts
  apply Finset.filter_congr
  intro a _
  have hindex := a.exitIndex_eq_of_agree_on_reads (ω := ω) (ω' := ω')
    (fun v hv => h v (a.readSites_subset ω hv))
  have hiter := a.iterate_eq_of_agree_along (ω := ω) (ω' := ω')
    (fun n hn => h _ (a.head_before_exitIndex ω hn)) _ le_rfl
  have hend : (otherEnd a ω).dart = (otherEnd a ω').dart := by
    change ((successor ω)^[a.exitIndex ω] a.dart).reverse =
      ((successor ω')^[a.exitIndex ω'] a.dart).reverse
    rw [← hindex, hiter]
  rw [hend]

noncomputable def survivingStarts (inside active : Finset Vertex) (ω : Config) :
    Finset (CutStub inside) :=
  (oppositeStarts inside ω).filter (uninterrupted ω active)

noncomputable def survivingWires (inside active : Finset Vertex) (ω : Config) :
    Finset (Wires inside active ω) :=
  (survivingStarts inside active ω).image (fun a => (terminalDart ω active a).1)

/-- At most four oriented crossing starts are interrupted by each
active site. Division by two at the wire-count step gives the manuscript's
two possible interrupted unoriented paths per active site. -/
theorem oppositeStarts_card_le (inside active : Finset Vertex) (ω : Config) :
    (oppositeStarts inside ω).card ≤ (survivingStarts inside active ω).card + 4 * (inside ∩ active).card := by
  classical
  let affected := fun x : Vertex =>
    (Finset.univ : Finset (CutStub inside)).filter (fun a => x ∈ a.readSites ω)
  have hcover : oppositeStarts inside ω ⊆ survivingStarts inside active ω ∪ (inside ∩ active).biUnion affected := by
    intro a ha
    by_cases h : uninterrupted ω active a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_inter.mpr ⟨a.readSites_subset ω hx, hx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  calc
    _ ≤ (survivingStarts inside active ω ∪ (inside ∩ active).biUnion affected).card := Finset.card_le_card hcover
    _ ≤ (survivingStarts inside active ω).card + ((inside ∩ active).biUnion affected).card := Finset.card_union_le _ _
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∑ x ∈ inside ∩ active, (affected x).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ inside ∩ active, 4 := Finset.sum_le_sum fun x _ => affectedTerminalStarts_card_le ω x
        _ = _ := by simp [Nat.mul_comm]

theorem survivingStarts_card_le (inside active : Finset Vertex) (ω : Config) :
    (survivingStarts inside active ω).card ≤ 2 * (survivingWires inside active ω).card := by
  classical
  let f := terminalDart (inside := inside) ω active
  have h := Finset.card_le_card_of_injOn f
    (s := survivingStarts inside active ω) (t := (survivingWires inside active ω) ×ˢ Finset.univ)
    (fun a ha => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩)
    (terminalDart_injective ω active).injOn
  simpa [Finset.card_product, Nat.mul_comm] using h

def normalAxis (d : Direction) : Bool := decide (d = .north ∨ d = .south)

/-- The midpoint of an inward boundary bond is on the corresponding
face of the real square of side twice the lattice radius plus one. -/
theorem terminal_normal_midpoint {c : Vertex} {r : ℕ} {active : Finset Vertex}
    (a : WireEnd (square c r) active) (ha : a.dart.tail ∉ square c r) :
    coordinate (normalAxis a.dart.direction) (a.dart.point (1 / 2)) =
      coordinate (normalAxis a.dart.direction) c.toPoint +
        (if a.dart.direction = .east ∨ a.dart.direction = .north then -1 else 1) *
          ((r : ℝ) + 1 / 2) := by
  have hin := a.crossesOrInside.resolve_left ha
  rw [mem_square] at ha hin
  cases hd : a.dart.direction
  all_goals simp only [Dart.head, hd, Direction.step, Prod.fst_add, Prod.snd_add] at hin
  · have hx : a.dart.tail.1 = c.1 - r - 1 := by omega
    simp [Dart.point, Dart.head, hd, Direction.step, normalAxis, coordinate, Vertex.toPoint,
      smul_eq_mul, hx]
    ring
  · have hx : a.dart.tail.2 = c.2 - r - 1 := by omega
    simp [Dart.point, Dart.head, hd, Direction.step, normalAxis, coordinate, Vertex.toPoint,
      smul_eq_mul, hx]
    ring
  · have hx : a.dart.tail.1 = c.1 + r + 1 := by omega
    simp [Dart.point, Dart.head, hd, Direction.step, normalAxis, coordinate, Vertex.toPoint,
      smul_eq_mul, hx]
    ring
  · have hx : a.dart.tail.2 = c.2 + r + 1 := by omega
    simp [Dart.point, Dart.head, hd, Direction.step, normalAxis, coordinate, Vertex.toPoint,
      smul_eq_mul, hx]
    ring

theorem opposite_terminal_gap {c : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (hside : geo.side = 2 * (r : ℝ) + 1)
    (a b : WireEnd (square c r) active)
    (ha : a.dart.tail ∉ square c r) (hb : b.dart.tail ∉ square c r) (ho : opposite a b) :
    (terminalPosition geo (normalAxis a.dart.direction) a -
      terminalPosition geo (normalAxis a.dart.direction) b) ^ 2 = 1 := by
  have h₁ := terminal_normal_midpoint a ha
  have h₂ := terminal_normal_midpoint b hb
  have ho' : a.dart.direction.opposite = b.dart.direction := ho
  cases hd : a.dart.direction <;> rw [hd] at ho' <;> simp only [Direction.opposite] at ho'
  all_goals
    unfold terminalPosition
    simp only [hd] at h₁ ⊢
    rw [← ho'] at h₂
    norm_num [normalAxis] at h₁ h₂ ⊢
    rw [h₁, h₂, ← sub_div, hside]
    have hn : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn]
    ring_nf
    simp

/-- Each surviving unoriented crossing is an isolated wire retained by
the subtraction. Its prescribed gap is one on the normal coordinate. -/
theorem survivingWire_opposite {c : Vertex} {r : ℕ}
    (active : Finset Vertex) (ω : Config) (e : Wires (square c r) active ω)
    (h : e ∈ survivingWires (square c r) active ω) :
    ∃ a b : {a : WireEnd (square c r) active // a.dart.tail ∉ square c r},
      tailVertex ω e = .inr a ∧ headVertex ω e = .inr b ∧ opposite a.val b.val := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hopp, hinter⟩ := Finset.mem_filter.mp hs
  have hd := (Finset.mem_filter.mp hopp).2
  let d := terminalDart ω active s
  let a : WireEnd (square c r) active := terminalEnd active s
  let b : WireEnd (square c r) active := terminalEnd active (otherEnd s ω)
  have he : endEquiv ω d = a := (endEquiv ω).apply_symm_apply _
  have ho : a.other ω = b := uninterrupted_terminal_other ω s hinter
  let aTerm : {a : WireEnd (square c r) active // a.dart.tail ∉ square c r} := ⟨a, s.tail_outside⟩
  let bt : {a : WireEnd (square c r) active // a.dart.tail ∉ square c r} :=
    ⟨b, (otherEnd s ω).tail_outside⟩
  have ha : (exterior ω).depart d = .inr aTerm := by
    rw [depart_exterior, he]
    exact (endVertex_eq_inr_iff _ _).mpr rfl
  have hb : (exterior ω).arrive d = .inr bt := by
    rw [arrive_exterior, he, ho]
    exact (endVertex_eq_inr_iff _ _).mpr rfl
  have hop : opposite a b := hd
  change ∃ l r, tailVertex ω d.1 = .inr l ∧ headVertex ω d.1 = .inr r ∧ opposite l.val r.val
  cases hd' : d.2
  · refine ⟨aTerm, bt, ?_, ?_, hop⟩
    · simpa [Exterior.depart, hd', tailVertex] using ha
    · simpa [Exterior.arrive, Exterior.depart, Exterior.reverseDart, hd', headVertex] using hb
  · refine ⟨bt, aTerm, ?_, ?_, ?_⟩
    · simpa [Exterior.arrive, Exterior.depart, Exterior.reverseDart, hd', tailVertex] using hb
    · simpa [Exterior.depart, hd', headVertex] using ha
    · unfold opposite at hop ⊢
      rw [← hop, Direction.opposite_opposite]

/-- The lower endpoint in a single realized square. The number on
the right counts physical opposite starts in both orientations. -/
theorem energy_end_pointwise {c : Vertex} {r : ℕ} (active : Finset Vertex) (ω : Config)
    (geo : Geometry) (hside : geo.side = 2 * (r : ℝ) + 1) :
    (oppositeStarts (square c r) ω).card / (4 : ℝ) -
      ((square c r ∩ active).card : ℝ) ≤ D (inside := square c r) (active := active) geo ω := by
  classical
  let S := survivingWires (square c r) active ω
  let u := fun axis => minimizer (inside := square c r) (active := active) geo axis ω
  have he (e : S) := survivingWire_opposite active ω e.val e.property
  choose a b ha hb hop using he
  let side := fun e : S => normalAxis (a e).val.dart.direction
  have hhalf : ((S.card : ℝ) / 2) ≤
      ∑ e : S, ∑ axis : Bool,
        (wireCost geo axis ω (u axis) e.val - wireConstant geo axis ω e.val) := by
    rw [← Fintype.card_coe S, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e _
    have h := Lorentz.Transport.oppositeCrossings_energy_ge ({e} : Finset S)
      (fun z => u (side e) (.inl (.inr (a z)))) (fun z => u (side e) (.inl (.inr (b z))))
      (fun z => terminalPosition geo (side e) (a z).val)
      (fun z => terminalPosition geo (side e) (b z).val)
      (fun z hz => by
        have hz' := Finset.mem_singleton.mp hz
        subst z
        rw [opposite_terminal_gap geo hside _ _ (a e).property (b e).property (hop e)])
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton] at h
    have hw : (1 / 2 : ℝ) ≤ wireCost geo (side e) ω (u (side e)) e.val - wireConstant geo (side e) ω e.val := by
      simpa only [wireCost, wireConstant, ha e, hb e, penaltyCost, isolatedConstant,
        ite_eq_left (hop e), sub_zero] using h
    simpa only [one_div] using hw.trans (Finset.single_le_sum
      (fun axis _ => wire_remainder_nonneg geo axis ω (u axis) e.val) (Finset.mem_univ (side e)))
  have hbound :
      (∑ e : S, ∑ axis : Bool,
        (wireCost geo axis ω (u axis) e.val - wireConstant geo axis ω e.val)) ≤
        D (inside := square c r) (active := active) geo ω := by
    rw [Finset.sum_comm]
    unfold D
    apply Finset.sum_le_sum
    intro axis _
    change _ ≤ subtracted geo axis ω (u axis)
    rw [subtracted_eq, Finset.sum_coe_sort S
      (fun e => wireCost geo axis ω (u axis) e - wireConstant geo axis ω e)]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun e _ _ => wire_remainder_nonneg geo axis ω (u axis) e)
    linarith only [h, energy_nonneg (grid geo axis) (u axis), energy_nonneg (connection geo) (u axis)]
  have hcount := survivingStarts_card_le (square c r) active ω
  have hcover := oppositeStarts_card_le (square c r) active ω
  have hcount' : ((survivingStarts (square c r) active ω).card : ℝ) ≤ 2 * S.card := by
    exact_mod_cast hcount
  have hcover' : ((oppositeStarts (square c r) ω).card : ℝ) ≤
      (survivingStarts (square c r) active ω).card + 4 * (square c r ∩ active).card := by
    exact_mod_cast hcover
  linarith only [hcount', hcover', hhalf.trans hbound]

end Lorentz.Network.PhysicalEnergy
