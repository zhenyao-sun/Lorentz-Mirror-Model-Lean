module

public import Lorentz.Transport.CanonicalCircuit
public import Lorentz.Transport.RemovalTrialCosts

@[expose] public section

namespace Lorentz.Transport

open Network Network.ExposedWire Network.PhysicalEnergy Exposure Geometry Function UniqueRay
open scoped Classical

variable {inside active : Finset Vertex}

/-- An oriented stopping end found on another stopped wire is an actual
end of that wire. The reverse case is its final dart. -/
theorem wireId_eq_of_end_on_stopped_trace (ω : Config) (a b : WireEnd inside active)
    (h : a.dart ∈ b.trace ω ∨ a.dart.reverse ∈ b.trace ω) : a.wireId ω = b.wireId ω := by
  rw [WireEnd.wireId_eq_iff]
  rcases h with h | h
  · rw [b.trace_eq_prefix] at h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
    have hj0 : j.val = 0 := by
      by_contra hj0
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hl' : l < b.stopIndex ω := by have := j.isLt; omega
      have hs := b.head_before_stopIndex ω hl'
      rw [hl,iterate_succ_apply'] at hj
      have he := congrArg Dart.tail hj
      rw [successor_tail] at he
      exact a.atStop (he ▸ hs)
    left
    apply WireEnd.dart_injective
    simpa only [hj0,iterate_zero_apply] using hj.symm
  · rw [b.trace_eq_prefix] at h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
    have hjMax : j.val = b.stopIndex ω := by
      have hle := Nat.le_of_lt_succ j.isLt
      by_contra hne
      have hs := b.head_before_stopIndex ω (lt_of_le_of_ne hle hne)
      rw [hj,Dart.head_reverse] at hs
      exact a.atStop hs
    right
    apply WireEnd.dart_injective
    have he := (b.lastDart_eq_at_stopIndex ω).trans
      ((congrArg (fun t : ℕ ↦ (successor ω)^[t] b.dart) hjMax.symm).trans hj)
    change a.dart = (b.lastDart ω).reverse
    simpa only [Dart.reverse_reverse] using (congrArg Dart.reverse he).symm

private theorem orientedTrace_subset_or_reverse {η : Config} {a b : Dart}
    (ha : Periodic η a) (hb : Periodic η b) (h : SameRay η b a) :
    (∀ d ∈ circuitTrace η a, d ∈ circuitTrace η b) ∨
    (∀ d ∈ circuitTrace η a, d.reverse ∈ circuitTrace η b) := by
  obtain ⟨i,hi | hi⟩ := h
  · left
    intro d hd
    obtain ⟨j,hj⟩ := (mem_circuitTrace_iff ha).mp hd
    have he : orbit η b (i+(j:ℤ)) = d := by
      rw [← orbit_from_orbit,hi]
      simpa only [orbit,zpow_natCast,Equiv.Perm.coe_pow] using hj
    obtain ⟨u,hu⟩ := exists_forward_time_of_periodic_orbit hb (i+(j:ℤ))
    exact (mem_circuitTrace_iff hb).mpr ⟨u,hu.symm.trans he⟩
  · right
    intro d hd
    obtain ⟨j,hj⟩ := (mem_circuitTrace_iff ha).mp hd
    have hj' : orbit η a (j:ℤ) = d := by simpa only [orbit,zpow_natCast,Equiv.Perm.coe_pow] using hj
    have he := congrArg Dart.reverse hj'
    rw [orbit_reverse_geometry,← hi,orbit_from_orbit] at he
    obtain ⟨u,hu⟩ := exists_forward_time_of_periodic_orbit hb (i + -(j:ℤ))
    exact (mem_circuitTrace_iff hb).mpr ⟨u,hu.symm.trans he⟩

set_option maxHeartbeats 550000 in
/-- Every realized forest cross edge yields a distinct counted physical
circuit through the removed active site. Its projection contains at
most `2*r+3` actual active visits. -/
theorem removalForest_realized_card_le_physical (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i ↦ (exterior ω).arrive (spoke ω x i)))
    (r : ℕ) (code : Dart ↪ ℕ) (colors : ExposedVertex inside active → Fin 3) :
    let F := physicalForest ω x hloop hroot
    let P := physicalForestNames ω x hloop hroot
    let η := fillActive inside active ω colors
    ((Finset.univ : Finset (F.cross r)).filter (fun e ↦ (P.crossCycle e).Realizes η)).card ≤
      ((transportCircuits code inside active η (2*r+3)).filter
        (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))).card := by
  classical
  intro F P η
  let realized := (Finset.univ : Finset (F.cross r)).filter (fun e ↦ (P.crossCycle e).Realizes η)
  let counted := (transportCircuits code inside active η (2*r+3)).filter
    (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))
  let k (e : F.cross r) := ((F.crossCircuitVertices e).map P.vertex).length
  have hk (e : F.cross r) : 3 ≤ k e ∧ k e ≤ 2*r+3 := by
    have he := e.property
    simp only [Exterior.RootForest.cross,Finset.mem_filter,Finset.mem_univ,true_and,
      Exterior.RootForest.live] at he
    change 3 ≤ ((F.crossCircuitVertices e).map P.vertex).length ∧
      ((F.crossCircuitVertices e).map P.vertex).length ≤ 2*r+3
    rw [P.vertex_count_eq_support_card,P.support_card]
    dsimp [F] at he
    omega
  let start (e : F.cross r) := (endEquiv ω ((P.crossCycle e).dart ⟨0,lt_of_lt_of_le (by decide : 0 < 3) (hk e).1⟩)).dart
  have hrecord (e : realized) :
      Periodic η (start e.val) ∧ (∀ d ∈ circuitTrace η (start e.val), d ∈ windowDarts inside) ∧
      (circuitActiveHeads active (circuitTrace η (start e.val))).Nodup ∧
      0 < (circuitActiveHeads active (circuitTrace η (start e.val))).length ∧
      (circuitActiveHeads active (circuitTrace η (start e.val))).length = k e.val ∧
      (∀ i : Fin (k e.val), ((P.crossCycle e.val).incoming i).dart.tail ∈
        circuitActiveHeads active (circuitTrace η (start e.val))) ∧
      (∀ d, d ∈ circuitTrace η (start e.val) ↔ ∃ i : Fin (k e.val),
        d ∈ (endEquiv ω ((P.crossCycle e.val).dart i)).trace ω) :=
    realizedCircuit_physical_trace (P.crossCycle e.val) (lt_of_lt_of_le (by decide : 0 < 3) (hk e.val).1)
      ((P.crossCycle e.val).no_reverse (hk e.val).1) (fillActive_agree_inactive ω colors)
      (Finset.mem_filter.mp e.property).2
  have hx (e : realized) : x.val ∈ circuitActiveHeads active (circuitTrace η (start e.val)) := by
    let i : Fin (k e.val) := ⟨0,by have := (hk e.val).1; omega⟩
    obtain ⟨j,hj⟩ := cycleNext_surjective (hk e.val).1 i
    have hh := (P.crossCycle e.val).same_tail ((P.crossCycle e.val).no_reverse (hk e.val).1) j
    change ((P.crossCycle e.val).incoming j).dart.tail =
      (endEquiv ω ((P.crossCycle e.val).dart (cycleNext j))).dart.tail at hh
    rw [hj] at hh
    have hfirst := (P.exists_simple_wire_cycle_exact e.val).choose_spec.1
    have hd : (endEquiv ω ((P.crossCycle e.val).dart i)).dart.tail = x.val := by
      change (exterior ω).depart ((P.crossCycle e.val).dart i) = P.vertex none at hfirst
      rw [depart_exterior] at hfirst
      exact (endVertex_eq_inl_iff _ _).mp hfirst
    exact (hh.trans hd) ▸ (hrecord e).2.2.2.2.2.1 j
  have ht (e : realized) : ∃ tag ∈ counted, SameRay η (start e.val) tag := by
    obtain ⟨hp,hcut,hn,hpos,hlen,_,_⟩ := hrecord e
    obtain ⟨tag,ht,hSame,hheads⟩ := transportCircuit_canonical_of_realized code (2*r+3) hp hcut hn hpos
      (hlen.trans_le (hk e.val).2)
    refine ⟨tag,Finset.mem_filter.mpr ⟨ht,?_⟩,hSame⟩
    rw [← List.mem_toFinset,hheads,List.mem_toFinset]
    exact hx e
  let tag (e : realized) : counted := ⟨(ht e).choose,(ht e).choose_spec.1⟩
  have htag (e : realized) : SameRay η (start e.val) (tag e).val := (ht e).choose_spec.2
  have hsupport (a b : realized) (horbit : SameRay η (start b.val) (start a.val)) :
      P.support a.val ⊆ P.support b.val := by
    intro id hid
    rw [← P.crossCycle_wireIds] at hid
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hid
    let w := endEquiv ω ((P.crossCycle a.val).dart i)
    have hd : w.dart ∈ circuitTrace η (start a.val) := by
      apply ((hrecord a).2.2.2.2.2.2 _).mpr
      refine ⟨i,?_⟩
      change w.dart ∈ w.trace ω
      rw [w.trace_eq_prefix]
      exact List.mem_ofFn.mpr ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
    have hd' : w.dart ∈ circuitTrace η (start b.val) ∨ w.dart.reverse ∈ circuitTrace η (start b.val) := by
      rcases orientedTrace_subset_or_reverse (hrecord a).1 (hrecord b).1 horbit with h | h
      · exact Or.inl (h _ hd)
      · exact Or.inr (h _ hd)
    have hd'' : ∃ j : Fin (k b.val), w.dart ∈ (endEquiv ω ((P.crossCycle b.val).dart j)).trace ω ∨
        w.dart.reverse ∈ (endEquiv ω ((P.crossCycle b.val).dart j)).trace ω := by
      rcases hd' with hd' | hd'
      · obtain ⟨j,hj⟩ := ((hrecord b).2.2.2.2.2.2 _).mp hd'
        exact ⟨j,Or.inl hj⟩
      · obtain ⟨j,hj⟩ := ((hrecord b).2.2.2.2.2.2 _).mp hd'
        exact ⟨j,Or.inr hj⟩
    obtain ⟨j,hj⟩ := hd''
    rw [← P.crossCycle_wireIds]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(wireId_eq_of_end_on_stopped_trace ω w _ hj).symm⟩
  have hInj : Injective tag := by
    intro a b he
    have he' := congrArg Subtype.val he
    have horbit := (htag a).trans (he'.symm ▸ (htag b).symm)
    apply Subtype.ext
    apply P.support_injective r
    exact Finset.Subset.antisymm (hsupport a b horbit.symm) (hsupport b a horbit)
  change realized.card ≤ counted.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag hInj

/-- Averaging over the untouched active colors converts the forest
coefficient in the actual removal drift into a physical visit count. -/
theorem removalForestRealizedCount_le_physical_average (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i ↦ (exterior ω).arrive (spoke ω x i))) (r : ℕ) (code : Dart ↪ ℕ) :
    removalForestRealizedCount ω x hloop hroot r ≤
      (∑ colors : ExposedVertex inside active → Fin 3,
        let η := fillActive inside active ω colors
        (((transportCircuits code inside active η (2*r+3)).filter
          (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))).card : ℝ)) /
          (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) := by
  classical
  unfold removalForestRealizedCount
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro colors _
  have hc := removalForest_realized_card_le_physical ω x hloop hroot r code colors
  dsimp only at hc
  simp only [eventWeight,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

/-- The mean number of counted physical circuits visiting a given
active site in the actual uniform completion. -/
noncomputable def physicalCircuitVisitMean (ω : Config) (code : Dart ↪ ℕ) (cap : ℕ) (x : Active inside active) : ℝ :=
  (∑ colors : ExposedVertex inside active → Fin 3,
    let η := fillActive inside active ω colors
    (((transportCircuits code inside active η cap).filter
      (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))).card : ℝ)) /
    (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)

/-- One prescribed circuit of size at most the drift cap contributes
its exact realization probability to the mean physical visit count. -/
theorem physicalCircuitVisitMean_ge_chosen_realization (ω : Config) (code : Dart ↪ ℕ)
    (x : Active inside active) {k cap : ℕ} (hk : 0 < k) (hcap : k ≤ cap)
    (C : SimpleWireCycle (inside := inside) (active := active) ω k)
    (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i))
    (hx : (exterior ω).depart (C.dart ⟨0,hk⟩) = .inl x) :
    (1 / 3 : ℝ)^k ≤ physicalCircuitVisitMean ω code cap x := by
  classical
  rw [← C.uniform_realization_probability_of_nonbacktracking hrev]
  unfold physicalCircuitVisitMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro colors _
  let η := fillActive inside active ω colors
  by_cases hr : C.Realizes η
  · rw [eventWeight,ite_eq_left hr]
    obtain ⟨hp,hcut,hn,hpos,hlen,_,_⟩ := realizedCircuit_physical_trace C hk hrev
      (fillActive_agree_inactive ω colors) hr
    let start := (endEquiv ω (C.dart ⟨0,hk⟩)).dart
    have he : start.tail = x.val := by
      rw [depart_exterior,endVertex_eq_inl_iff] at hx
      exact hx
    have hstart : start ∈ circuitTrace η start := (mem_circuitTrace_iff hp).mpr ⟨0,rfl⟩
    obtain ⟨b,hb,hbHead⟩ := circuitTrace_head_of_incident hp (w := x.val)
      ⟨start,hstart,Or.inl he⟩
    have hx' : x.val ∈ circuitActiveHeads active (circuitTrace η start) :=
      mem_circuitActiveHeads.mpr ⟨(Finset.mem_inter.mp x.property).2,b,hb,hbHead⟩
    obtain ⟨tag,ht,_,hsame⟩ := transportCircuit_canonical_of_realized code cap hp hcut hn hpos (hlen.trans_le hcap)
    have htag : x.val ∈ circuitActiveHeads active (circuitTrace η tag) := by
      rw [← List.mem_toFinset,hsame,List.mem_toFinset]
      exact hx'
    have hcard : 1 ≤ ((transportCircuits code inside active η cap).filter
          (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))).card :=
      Finset.card_pos.mpr ⟨tag,Finset.mem_filter.mpr ⟨ht,htag⟩⟩
    change (1 : ℝ) ≤ ((transportCircuits code inside active η cap).filter
          (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace η e))).card
    exact_mod_cast hcard
  · rw [eventWeight,ite_eq_right hr]
    exact Nat.cast_nonneg _

/-- A physical loop is counted at the drift site with its exact one-port
pairing probability. -/
theorem physicalCircuitVisitMean_ge_loop (ω : Config) (code : Dart ↪ ℕ)
    (x : Active inside active) {cap : ℕ} (hc : 1 ≤ cap) (i : Fin 4)
    (h : (exterior ω).arrive (spoke ω x i) = .inl x) :
    (1 / 3 : ℝ) ≤ physicalCircuitVisitMean ω code cap x := by
  let d := spoke ω x i
  have hh : (exterior ω).arrive d = (exterior ω).depart d := h.trans (depart_spoke ω x i).symm
  let C := loopCycle d hh
  have hrev (j : Fin 1) : C.dart (cycleNext j) ≠ Exterior.reverseDart (C.dart j) := by
    intro hj
    have he := congrArg Prod.snd hj
    change d.2 = !d.2 at he
    cases hD : d.2 <;> simp [hD] at he
  have hh' := physicalCircuitVisitMean_ge_chosen_realization ω code x (by decide : 0 < 1)
    hc C hrev (depart_spoke ω x i)
  simpa only [pow_one] using hh'

/-- Two distinct nonloop spokes to the same neighbor contribute their
actual two-pairing probability to the mean physical visit count. -/
theorem physicalCircuitVisitMean_ge_parallel (ω : Config) (code : Dart ↪ ℕ)
    (x : Active inside active) {cap : ℕ} (hc : 2 ≤ cap)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (i j : Fin 4) (hij : i ≠ j)
    (h : (exterior ω).arrive (spoke ω x i) = (exterior ω).arrive (spoke ω x j)) :
    (1 / 9 : ℝ) ≤ physicalCircuitVisitMean ω code cap x := by
  let d := spoke ω x i
  let e := spoke ω x j
  have hd := depart_spoke ω x i
  have he := depart_spoke ω x j
  let C := parallelCycle d e (hd.trans he.symm) h (by rw [hd]; exact hloop i)
  have hw : d.1 ≠ e.1 := fun hh ↦ hij (spoke_wire_injective ω x hloop hh)
  have hrev (l : Fin 2) : C.dart (cycleNext l) ≠ Exterior.reverseDart (C.dart l) := by
    intro hl
    have hh := congrArg Prod.fst hl
    fin_cases l <;> change _ at hh
    · exact hw hh.symm
    · exact hw hh
  have hstart : (exterior ω).depart (C.dart ⟨0,by decide⟩) = .inl x := by
    simpa [C,parallelCycle] using hd
  have hh := physicalCircuitVisitMean_ge_chosen_realization ω code x (by decide : 0 < 2) hc C hrev hstart
  norm_num at hh ⊢
  exact hh

/-- The four physical incidences at an active site sum exactly to its
ordinary star. A loop contributes two zero steps. -/
theorem activeStar_eq_spokeSum (ω : Config) (u : LabelVertex inside active → ℝ)
    (x : Active inside active) :
    activeStar ω u x =
      ∑ i : Fin 4, (u (.inl ((exterior ω).arrive (spoke ω x i))) - u (.inl (.inl x)))^2 := by
  classical
  let term (d : Incidence (Wires inside active ω)) :=
    (u (.inl ((exterior ω).arrive d)) - u (.inl (.inl x)))^2
  let takes := (Finset.univ : Finset (Incidence (Wires inside active ω))).filter
    (fun d ↦ (exterior ω).depart d = .inl x)
  have himage : takes = Finset.univ.image (spoke ω x) := by
    ext d
    simp only [takes,Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨exists_spoke_of_depart ω x d,fun ⟨i,hi⟩ ↦ hi ▸ depart_spoke ω x i⟩
  have hsum : (∑ d ∈ takes, term d) = activeStar ω u x := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    unfold activeStar
    simp only [Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro e _
    have hfalse : (exterior ω).depart (e,false) = tailVertex ω e := rfl
    have htrue : (exterior ω).depart (e,true) = headVertex ω e := rfl
    rw [hfalse,htrue]
    by_cases ht : tailVertex ω e = .inl x <;> by_cases hh : headVertex ω e = .inl x <;>
      simp only [ht,hh,ite_true,ite_false,term,stepSq,
        show (exterior ω).arrive (e,false) = headVertex ω e from rfl,
        show (exterior ω).arrive (e,true) = tailVertex ω e from rfl] <;> ring
  rw [← hsum,himage,Finset.sum_image (spoke_injective ω x).injOn]

/-- After identifying forest and parallel contributions with the
same expected physical visit count, the two nonloop removal branches
obey a common one-site drift bound. -/
theorem physicalRemoval_mean_nonloop_of_physical_visits (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Active inside active) (code : Dart ↪ ℕ)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x) (r : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let η (p : Fin 3) := Surgery.switch ω x.val (pairingColor p)
    uniformMean (fun p ↦ subtracted (inside := inside) (active := active.erase x.val)
        geo axis (η p) (minimizer geo axis (η p)) - subtracted geo axis ω u) ≤
      (4 * physicalCircuitVisitMean ω code (2*r+3) x +
        (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r + 3 / 16 * geo.weak) * activeStar ω u x := by
  classical
  intro u η
  let ports (i : Fin 4) := u (.inl ((exterior ω).arrive (spoke ω x i)))
  let c := physicalCircuitVisitMean ω code (2*r+3) x
  let S := centeredStar (centered ports)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hStar : S ≤ activeStar ω u x := by
    rw [activeStar_eq_spokeSum]
    change S ≤ ∑ i, (ports i - u (.inl (.inl x)))^2
    rw [star_decomposition]
    exact le_add_of_nonneg_right (by positivity)
  have hweak := geo.weak_nonneg
  have hdecay : 0 ≤ (1 / 8 : ℝ) * (1 / 3 : ℝ)^r := by positivity
  have hbound (b : ℝ) (hb₀ : 0 ≤ b)
      (hb : b ≤ 4*c + (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak) :
      b*S - 4 * (meanFour ports - u (.inl (.inl x)))^2 ≤
       (4*c + (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak) * activeStar ω u x :=
    (sub_le_self _ (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hb hS).trans
        (mul_le_mul_of_nonneg_left hStar (hb₀.trans hb)))
  by_cases hroot : Injective (fun i ↦ (exterior ω).arrive (spoke ω x i))
  · have hm := physicalRemoval_mean_distinct geo axis ω x hloop hroot r
    have hf := removalForestRealizedCount_le_physical_average ω x hloop hroot r code
    have hf' : removalForestRealizedCount ω x hloop hroot r ≤ c := hf
    have hc : 0 ≤ removalForestRealizedCount ω x hloop hroot r := by
      unfold removalForestRealizedCount
      dsimp only
      refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_) (Nat.cast_nonneg _)
      unfold eventWeight
      split <;> norm_num
    exact hm.trans (hbound _ (by positivity) (by linarith only [hf']))
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hroot
    have hc : (1 / 9 : ℝ) ≤ c :=
      physicalCircuitVisitMean_ge_parallel ω code x (by omega) hloop i j hne hij
    exact (physicalRemoval_mean_nonloop_unchanged geo axis ω x hloop).trans
      (hbound _ (by norm_num) (by linarith only [hc,hdecay,hweak]))

/-- In every frozen physical graph, the centered one-site removal
increment is controlled by the actual expected physical visit count,
plus the two small residual terms. -/
theorem physicalRemoval_mean_of_physical_visits (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Active inside active) (code : Dart ↪ ℕ) (r : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let η (p : Fin 3) := Surgery.switch ω x.val (pairingColor p)
    uniformMean (fun p ↦ subtracted (inside := inside) (active := active.erase x.val)
        geo axis (η p) (minimizer geo axis (η p)) - subtracted geo axis ω u) ≤
      (4 * physicalCircuitVisitMean ω code (2*r+3) x +
        (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r + 3 / 16 * geo.weak) * activeStar ω u x := by
  classical
  intro u η
  by_cases hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x
  · exact physicalRemoval_mean_nonloop_of_physical_visits geo axis ω x code hloop r
  · push Not at hloop
    obtain ⟨i,hi⟩ := hloop
    have hvisit := physicalCircuitVisitMean_ge_loop ω code x (cap := 2*r+3) (by omega) i hi
    have hweak := geo.weak_nonneg
    have hdecay : 0 ≤ (1 / 8 : ℝ) * (1 / 3 : ℝ)^r := by positivity
    have hstar : 0 ≤ activeStar ω u x := by
      rw [activeStar_eq_spokeSum]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcoeff : 1 ≤ 4 * physicalCircuitVisitMean ω code (2*r+3) x +
        (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak := by
      linarith only [hvisit,hweak,hdecay]
    refine le_trans ?_ (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff hstar)
    let cost (p : Fin 3) := subtracted (inside := inside) (active := active.erase x.val)
        geo axis (η p) (minimizer geo axis (η p)) - subtracted geo axis ω u
    change (∑ p : Fin 3, cost p) / 3 ≤ activeStar ω u x
    calc
      _ ≤ (∑ _ : Fin 3, activeStar ω u x) / 3 :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun p _ ↦ physicalRemoval_shiftZero_le geo axis ω x p) (by norm_num)
      _ = _ := by simp

end Lorentz.Transport
