module

public import Lorentz.Transport.PhysicalDrift
public import Lorentz.UniqueRay.CircuitSign
public import Lorentz.CircuitTrace

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery UniqueRay Network.PhysicalEnergy MeasureTheory Function
open scoped Classical

/-- The actual ordered active heads of a directed physical circuit. -/
def circuitActiveHeads (active : Finset Vertex) (path : List Dart) : List Vertex :=
  (path.map Dart.head).filter fun x ↦ decide (x ∈ active)

theorem mem_circuitActiveHeads {active : Finset Vertex} {path : List Dart} {x : Vertex} :
    x ∈ circuitActiveHeads active path ↔ x ∈ active ∧ ∃ a ∈ path, a.head = x := by
  simp only [circuitActiveHeads, List.mem_filter, List.mem_map, decide_eq_true_eq]
  exact and_comm

/-- One representative of each actual contained circuit with a nonempty
simple active projection. Its admissible active length is the source cap. -/
noncomputable def transportCircuits (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (ω : Config) (cap : ℕ) : Finset Dart := by
  classical
  exact (windowDarts inside).filter fun e ↦ CircuitRepresentative code ω e ∧
    (∀ d ∈ circuitTrace ω e, d ∈ windowDarts inside) ∧
    let heads := circuitActiveHeads active (circuitTrace ω e)
    heads.Nodup ∧ 0 < heads.length ∧ heads.length ≤ cap

/-- A dyadic bin uses the actual maximum distance over the embedded
circuit. The lower comparison is a strict violation of the open bound,
and the upper comparison is strict. -/
def circuitInBin (path : List Dart) (v : ℕ) : Prop :=
  (∃ p ∈ TraceSegment.trimmedPoints path 0 1,
    ∃ q ∈ TraceSegment.trimmedPoints path 0 1, (2 : ℝ)^v ≤ euclideanDistance p q) ∧
  ∀ p ∈ TraceSegment.trimmedPoints path 0 1,
    ∀ q ∈ TraceSegment.trimmedPoints path 0 1, euclideanDistance p q < (2 : ℝ)^(v+1)

theorem circuitInBin_index_unique {path : List Dart} {v w : ℕ}
    (hv : circuitInBin path v) (hw : circuitInBin path w) : v = w := by
  have hnot {i j : ℕ} (hi : circuitInBin path i) (hj : circuitInBin path j) : ¬ i < j := by
    intro hij
    obtain ⟨p,hp,q,hq,hD⟩ := hj.1
    have hscale : (2 : ℝ)^(i+1) ≤ (2 : ℝ)^j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    exact (not_lt_of_ge (hscale.trans hD)) (hi.2 p hp q hq)
  exact le_antisymm (le_of_not_gt (hnot hw hv)) (le_of_not_gt (hnot hv hw))

private theorem successor_mem_circuitTrace {ω : Config} {e d : Dart} (hp : Periodic ω e)
    (hd : d ∈ circuitTrace ω e) : successor ω d ∈ circuitTrace ω e := by
  obtain ⟨i,hi⟩ := (mem_circuitTrace_iff hp).mp hd
  exact (mem_circuitTrace_iff hp).mpr ⟨i+1, by rw [iterate_succ_apply',hi]⟩

private theorem sameRay_of_mem_circuitTrace {ω : Config} {e d : Dart} (hp : Periodic ω e)
    (hd : d ∈ circuitTrace ω e) : SameRay ω e d := by
  obtain ⟨i,hi⟩ := (mem_circuitTrace_iff hp).mp hd
  exact ⟨i, Or.inl (by rwa [orbit, zpow_natCast, Equiv.Perm.coe_pow])⟩

/-- Both ports of a physical passage through a vertex, with the arrival
dart reversed to give the local outgoing direction at that same vertex. -/
noncomputable def circuitIncidentPorts (ω : Config) (tag : Dart) (x : Vertex) : Finset Direction :=
  (((circuitTrace ω tag).filter fun e ↦ decide (e.head = x)).toFinset.image
    fun e ↦ e.direction.opposite) ∪
    (((circuitTrace ω tag).filter fun e ↦ decide (e.tail = x)).toFinset.image Dart.direction)

private theorem mem_circuitIncidentPorts_iff (ω : Config) (tag : Dart) (x : Vertex) (port : Direction) :
    port ∈ circuitIncidentPorts ω tag x ↔
      (⟨x,port⟩ : Dart) ∈ circuitTrace ω tag ∨ (⟨x,port⟩ : Dart).reverse ∈ circuitTrace ω tag := by
  simp only [circuitIncidentPorts, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨d,⟨hd,hh⟩,hr⟩ | ⟨d,⟨hd,hh⟩,hr⟩)
    · right
      have he : d.reverse = (⟨x,port⟩ : Dart) := Dart.ext hh hr
      simpa only [← he, Dart.reverse_reverse] using hd
    · left
      have he : d = (⟨x,port⟩ : Dart) := Dart.ext hh hr
      rwa [← he]
  · rintro (h | h)
    · exact Or.inr ⟨_, ⟨h,rfl⟩,rfl⟩
    · exact Or.inl ⟨_, ⟨h,Dart.head_reverse _⟩, Direction.opposite_opposite _⟩

private theorem two_le_circuitIncidentPorts {ω : Config} {tag a : Dart} (hp : Periodic ω tag)
    (ha : a ∈ circuitTrace ω tag) : 2 ≤ (circuitIncidentPorts ω tag a.head).card := by
  have hne : a.direction.opposite ≠ (successor ω a).direction := by
    intro he
    apply successor_ne_reverse ω a
    exact Dart.ext (successor_tail ω a) he.symm
  have hsub : {a.direction.opposite, (successor ω a).direction} ⊆ circuitIncidentPorts ω tag a.head := by
    intro port hport
    rcases Finset.mem_insert.mp hport with rfl | h
    · apply (mem_circuitIncidentPorts_iff ω tag a.head _).mpr
      exact Or.inr (by simpa only [show (⟨a.head,a.direction.opposite⟩ : Dart) = a.reverse from rfl,
        Dart.reverse_reverse] using ha)
    · have he := Finset.mem_singleton.mp h
      subst port
      apply (mem_circuitIncidentPorts_iff ω tag a.head _).mpr
      have hs : (⟨a.head,(successor ω a).direction⟩ : Dart) = successor ω a :=
        Dart.ext (successor_tail ω a).symm rfl
      exact Or.inl (hs ▸ successor_mem_circuitTrace hp ha)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  exact hcard

/-- Across all diameter scales, a vertex contributes to at most two
distinct circuit representatives. Disjointness follows from the real
pairing orbits, including when one traversal is reversed. -/
theorem circuitRepresentatives_at_vertex_card_le (code : Dart ↪ ℕ) (ω : Config)
    (T : Finset Dart) (x : Vertex) (hrep : ∀ a ∈ T, CircuitRepresentative code ω a)
    (hhit : ∀ e ∈ T, ∃ a ∈ circuitTrace ω e, a.head = x) : T.card ≤ 2 := by
  classical
  let P (e : Dart) := circuitIncidentPorts ω e x
  have hdis : (↑T : Set Dart).PairwiseDisjoint P := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro d had hbd
    have hsame (e : Dart) (he : e ∈ T) (h : d ∈ P e) : SameRay ω e (⟨x,d⟩ : Dart) := by
      rcases (mem_circuitIncidentPorts_iff ω e x d).mp h with h | h
      · exact sameRay_of_mem_circuitTrace (hrep e he).1 h
      · obtain ⟨i,hi⟩ := (mem_circuitTrace_iff (hrep e he).1).mp h
        exact ⟨i, Or.inr (by rwa [orbit, zpow_natCast, Equiv.Perm.coe_pow])⟩
    exact hab ((hrep a ha).eq_of_sameRay (hrep b hb) ((hsame a ha had).trans (hsame b hb hbd).symm))
  have hsize (e : Dart) (he : e ∈ T) : 2 ≤ (P e).card := by
    obtain ⟨a,ha,hx⟩ := hhit e he
    change 2 ≤ (circuitIncidentPorts ω e x).card
    rw [← hx]
    exact two_le_circuitIncidentPorts (hrep e he).1 ha
  have hcount : (T.biUnion P).card ≤ 4 :=
    (Finset.card_le_univ _).trans (by decide)
  rw [Finset.card_biUnion hdis] at hcount
  have hlo : 2 * T.card ≤ ∑ e ∈ T, (P e).card := by
    calc
      _ = ∑ _ ∈ T, (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hsize
  omega

theorem transportCircuits_at_vertex_card_le (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (ω : Config) (cap : ℕ) (x : Vertex) :
    ((transportCircuits code inside active ω cap).filter fun e ↦
      ∃ a ∈ circuitTrace ω e, a.head = x).card ≤ 2 := by
  apply circuitRepresentatives_at_vertex_card_le code ω _ x
  · exact fun _ ha ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
  · exact fun _ he ↦ (Finset.mem_filter.mp he).2

theorem transportCircuits_at_head_card_le (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (ω : Config) (cap : ℕ) (x : Vertex) :
    ((transportCircuits code inside active ω cap).filter fun e ↦
      x ∈ circuitActiveHeads active (circuitTrace ω e)).card ≤ 2 := by
  apply le_trans (Finset.card_le_card _) (transportCircuits_at_vertex_card_le code inside active ω cap x)
  intro e he
  obtain ⟨h,eHead⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h,(mem_circuitActiveHeads.mp eHead).2⟩

/-- A finite list of canonical circuits in one diameter bin gives a
bond-disjoint physical packing. The geometry is independent of which
sites will later be declared active. -/
theorem representativeCircuits_card_le_packing (code : Dart ↪ ℕ) (center : Vertex) (r v : ℕ)
    (ω : Config) (T : Finset Dart)
    (hrep : ∀ a ∈ T, CircuitRepresentative code ω a)
    (hcut : ∀ a ∈ T, ∀ d ∈ circuitTrace ω a, d ∈ windowDarts (square center r))
    (hbin : ∀ a ∈ T, circuitInBin (circuitTrace ω a) v) :
    T.card ≤ packingNumber ω (square center r) (squarePoints center r) ((2 : ℝ)^v) := by
  classical
  let P (e : Dart) := TraceSegment.support (circuitTrace ω e)
  have hdis : (↑T : Set Dart).PairwiseDisjoint P := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro u hua hub
    obtain ⟨d, hd, hdu⟩ := List.mem_map.mp (List.mem_toFinset.mp hua)
    obtain ⟨e, he, heu⟩ := List.mem_map.mp (List.mem_toFinset.mp hub)
    have hbond := (Dart.bond_eq_iff d e).mp (hdu.trans heu.symm)
    have hreachA := sameRay_of_mem_circuitTrace (hrep a ha).1 hd
    have hreachB := sameRay_of_mem_circuitTrace (hrep b hb).1 he
    have hde : SameRay ω d e := ⟨0, by simpa [orbit] using hbond⟩
    exact hab ((hrep a ha).eq_of_sameRay (hrep b hb) (hreachA.trans (hde.trans hreachB.symm)))
  have hinj : Set.InjOn P T := by
    intro a ha b hb heq
    by_contra hne
    have ha' : a ∈ circuitTrace ω a :=
      (mem_circuitTrace_iff (hrep a ha).1).mpr ⟨0,rfl⟩
    have hm : a.bond ∈ P a := List.mem_toFinset.mpr (List.mem_map_of_mem ha')
    exact Finset.disjoint_left.mp (hdis ha hb hne) hm (heq ▸ hm)
  have hfamily : PackingFamily ω (square center r) (squarePoints center r) ((2 : ℝ)^v) (T.image P) := by
    constructor
    · intro a ha b hb hab
      obtain ⟨ea, hea, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hb
      exact hdis hea heb (fun h ↦ hab (congrArg P h))
    · intro bonds hb
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
      have hp := (hrep e he).1
      have hboxed : ∀ d ∈ circuitTrace ω e, d ∈ windowDarts (square center r) :=
        hcut e he
      have hnonempty : circuitTrace ω e ≠ [] := by
        intro hn
        have ht := circuitTrace_head hp
        simp [hn] at ht
      refine ⟨circuitTrace ω e,hboxed,⟨hnonempty,circuitTrace_bond_nodup ω e,
        (List.isChain_append.mp (circuitTrace_follows_closed hp)).1,0,1,by norm_num,by norm_num,?_,?_,?_⟩,rfl⟩
      · intro i
        simp [TraceSegment.lower, TraceSegment.upper]
      · rintro p ⟨i,t,ht,rfl⟩
        let d := (circuitTrace ω e).get i
        have hd : d ∈ circuitTrace ω e := List.get_mem _ _
        have hb := (mem_windowDarts (square center r) d).mp (hboxed d hd)
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [TraceSegment.lower, TraceSegment.upper] using ht
        exact dart_point_mem_squarePoints center r _ hb.1 hb.2 ht'
      · exact hbin e he|>.1
  have hcount := hfamily.card_le_packingNumber
  rw [Finset.card_image_of_injOn hinj] at hcount
  exact hcount

/-- Every physical circuit of a specified diameter bin in the local
window contributes one actual disjoint packing piece. -/
theorem transportCircuits_bin_card_le_packing (code : Dart ↪ ℕ) (center : Vertex) (r v : ℕ)
    (active : Finset Vertex) (ω : Config) (cap : ℕ) :
    ((transportCircuits code (square center r) active ω cap).filter fun e ↦
      circuitInBin (circuitTrace ω e) v).card ≤
      packingNumber ω (square center r) (squarePoints center r) ((2 : ℝ)^v) := by
  classical
  let T := (transportCircuits code (square center r) active ω cap).filter fun e ↦
    circuitInBin (circuitTrace ω e) v
  exact representativeCircuits_card_le_packing code center r v ω T
    (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1)
    (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.1)
    (fun e he ↦ (Finset.mem_filter.mp he).2)

noncomputable def circuitStarCharge {inside active : Finset Vertex}
    (geo : Network.PhysicalEnergy.Geometry) (ω : Config) (tag : Dart) : ℝ :=
  ∑ a : Network.PhysicalEnergy.Active inside active,
    if a.val ∈ circuitActiveHeads active (circuitTrace ω tag) then H geo ω a else 0

noncomputable def SquareSample.transportCost {inside : Finset Vertex} (s : SquareSample inside)
    (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) : ℝ := by
  classical
  let ω := s.field exterior
  exact ∑ e ∈ (transportCircuits code inside s.active ω cap).filter fun tag ↦
    ∃ v ∈ bins, circuitInBin (circuitTrace ω tag) v,
    circuitStarCharge (inside := inside) (active := s.active) geo ω e

theorem integrable_transportCost {inside : Finset Vertex} (μ : Measure (SquareSample inside))
    [IsFiniteMeasure μ] (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry)
    (exterior : Config) (cap : ℕ) (bins : Set ℕ) :
    Integrable (fun s : SquareSample inside ↦ SquareSample.transportCost s code geo exterior cap bins) μ :=
  SquareSample.integrable _

/-- The true per-sample circuit cost across any collection of bins is at
most four times the physical subtracted energy. Each physical active
star is used by at most two actual circuits. -/
theorem transportCost_le_four_D {inside : Finset Vertex} (s : SquareSample inside)
    (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) :
    SquareSample.transportCost s code geo exterior cap bins ≤
      4 * D (inside := inside) (active := s.active) geo (s.field exterior) := by
  classical
  let ω := s.field exterior
  let C := transportCircuits code inside s.active ω cap
  let B := C.filter fun tag ↦ ∃ v ∈ bins, circuitInBin (circuitTrace ω tag) v
  have hH (a : Active inside s.active) : 0 ≤ H geo ω a := by
    unfold H activeStar stepSq
    apply Finset.sum_nonneg
    intro axis _
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  change (∑ e ∈ B, circuitStarCharge geo ω e) ≤ _
  unfold circuitStarCharge
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ a : Active inside s.active, 2 * H geo ω a := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub :
          B.filter (fun e ↦ a.val ∈ circuitActiveHeads s.active (circuitTrace ω e)) ⊆
            C.filter (fun e ↦ a.val ∈ circuitActiveHeads s.active (circuitTrace ω e)) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have htwo := (Finset.card_le_card hsub).trans
        (transportCircuits_at_head_card_le code inside s.active ω cap a.val)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast htwo) (hH a)
    _ = 2 * ∑ a : Active inside s.active, H geo ω a := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_H_le_two_D geo ω) (by norm_num)).trans_eq (by ring)

end Lorentz.Transport
