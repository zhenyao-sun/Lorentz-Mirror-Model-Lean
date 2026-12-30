module

public import Lorentz.Transport.ChosenBelowBand
public import Lorentz.NetworkPhysicalCircuit

@[expose] public section

namespace Lorentz.Transport

open Network Network.ExposedWire Exposure Function Geometry
open scoped Classical

variable {inside active : Finset Vertex} {ω η : Config} {k : ℕ}

private theorem cycleNext_surj {k : ℕ} : Surjective (@cycleNext k) := by
  intro i
  by_cases hi : i.val = 0
  · refine ⟨⟨k-1,by have := i.isLt; omega⟩,Fin.ext ?_⟩
    simp only [cycleNext_val,hi]
    split <;> omega
  · refine ⟨⟨i.val-1,by have := i.isLt; omega⟩,Fin.ext ?_⟩
    simp only [cycleNext_val]
    split <;> omega

private theorem activeHead_of_arrival (C : SimpleWireCycle (inside := inside) (active := active) ω k)
    (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) (i : Fin k) :
    (C.incoming i).dart.tail ∈ inside ∩ active :=
  (activeLocation (C.incoming i) (C.incoming_inside hrev i)).property

/-- A realized named cycle traverses only contained physical wires. Its
active arrivals are exactly the distinct arrivals of that cycle. The
argument also covers a loop and a parallel pair by their port condition. -/
theorem realizedCircuit_physical_trace
    (C : SimpleWireCycle (inside := inside) (active := active) ω k)
    (hk : 0 < k) (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i))
    (hag : ∀ x ∈ spliceInterior inside active, ω x = η x) (hreal : C.Realizes η) :
    let start := (endEquiv ω (C.dart ⟨0,hk⟩)).dart
    let heads := circuitActiveHeads active (circuitTrace η start)
    Periodic η start ∧ (∀ d ∈ circuitTrace η start, d ∈ windowDarts inside) ∧
      heads.Nodup ∧ 0 < heads.length ∧ heads.length = k ∧
      (∀ i : Fin k, (C.incoming i).dart.tail ∈ heads) ∧
      (∀ d : Dart, d ∈ circuitTrace η start ↔ ∃ i : Fin k, d ∈ (endEquiv ω (C.dart i)).trace ω) := by
  classical
  intro start heads
  let wire (i : Fin k) := endEquiv ω (C.dart i)
  let last (i : Fin k) := (wire i).lastDart η
  let first : Fin k := ⟨0,hk⟩
  have herr (i : Fin k) : last i = (wire i).lastDart ω := by
    have hv := congrArg WireEnd.dart (other_agree_inactive (wire i) hag)
    change ((wire i).lastDart ω).reverse = (last i).reverse at hv
    simpa only [Dart.reverse_reverse] using congrArg Dart.reverse hv.symm
  have hlastHead (i : Fin k) : (last i).head = (C.incoming i).dart.tail := by
    rw [herr]
    rfl
  have hstartHead (i : Fin k) : (wire i).dart.tail ∈ inside ∩ active := by
    obtain ⟨j,hj⟩ := cycleNext_surj i
    have hh := C.same_tail hrev j
    change (C.incoming j).dart.tail = (wire (cycleNext j)).dart.tail at hh
    rw [hj] at hh
    exact hh ▸ activeHead_of_arrival C hrev j
  have hstep (i : Fin k) : successor η (last i) = (wire (cycleNext i)).dart := by
    rw [herr]
    exact hreal i
  have hpoint (i : Fin k) (j : ℕ) (hj : j ≤ (wire i).stopIndex η) :
      ((successor η)^[j] (wire i).dart).head ∈ inside := by
    rcases hj.eq_or_lt with he | hl
    · rw [he, ← (wire i).lastDart_eq_at_stopIndex η]
      exact (Finset.mem_inter.mp (hlastHead i ▸ activeHead_of_arrival C hrev i)).1
    · exact (Finset.mem_sdiff.mp ((wire i).head_before_stopIndex η hl)).1
  have hnext_mem (d : Dart) (hd : ∃ i : Fin k, d ∈ (wire i).trace η) :
      ∃ i : Fin k, successor η d ∈ (wire i).trace η := by
    obtain ⟨i,hi⟩ := hd
    rw [(wire i).trace_eq_prefix] at hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    have hj : j.val ≤ (wire i).stopIndex η := Nat.le_of_lt_succ j.isLt
    rcases hj.eq_or_lt with he | hl
    · change ∃ h : Fin k, successor η ((successor η)^[j.val] (wire i).dart) ∈ (wire h).trace η
      rw [he, ← (wire i).lastDart_eq_at_stopIndex η, hstep]
      refine ⟨cycleNext i, ?_⟩
      rw [(wire (cycleNext i)).trace_eq_prefix]
      exact List.mem_ofFn.mpr ⟨⟨0, Nat.succ_pos _⟩,rfl⟩
    · refine ⟨i,?_⟩
      rw [(wire i).trace_eq_prefix]
      exact List.mem_ofFn.mpr ⟨⟨j.val+1, by omega⟩,iterate_succ_apply' _ _ _⟩
  have hp : Periodic η start := C.periodic_of_realization hk hag hreal
  have hmem (d : Dart) (hd : d ∈ circuitTrace η start) : ∃ i : Fin k, d ∈ (wire i).trace η := by
    obtain ⟨j,rfl⟩ := (mem_circuitTrace_iff hp).mp hd
    clear hd
    induction j with
    | zero =>
      refine ⟨first,?_⟩
      rw [(wire first).trace_eq_prefix]
      exact List.mem_ofFn.mpr ⟨⟨0, Nat.succ_pos _⟩,rfl⟩
    | succ j ih =>
      rw [iterate_succ_apply']
      exact hnext_mem _ ih
  have hdarts (d : Dart) (hd : d ∈ circuitTrace η start) : d ∈ windowDarts inside := by
    obtain ⟨i, hi⟩ := hmem d hd
    rw [(wire i).trace_eq_prefix] at hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    have hj : j.val ≤ (wire i).stopIndex η := Nat.le_of_lt_succ j.isLt
    refine (mem_windowDarts _ _).mpr ⟨?_, hpoint _ _ hj⟩
    rcases hzero : j.val with _ | l
    · simpa only [hzero,iterate_zero_apply] using (Finset.mem_inter.mp (hstartHead i)).1
    · rw [iterate_succ_apply',successor_tail]
      exact hpoint _ _ (by omega)
  have hstop (d : Dart) (hd : d ∈ circuitTrace η start) (ha : d.head ∈ active) :
      ∃ i : Fin k, d = last i := by
    obtain ⟨i,hi⟩ := hmem d hd
    rw [(wire i).trace_eq_prefix] at hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    have hj : j.val ≤ (wire i).stopIndex η := Nat.le_of_lt_succ j.isLt
    rcases hj.eq_or_lt with he | hl
    · exact ⟨i, (congrArg (fun t : ℕ ↦ (successor η)^[t] (wire i).dart) he).trans
        ((wire i).lastDart_eq_at_stopIndex η).symm⟩
    · exact ((Finset.mem_sdiff.mp ((wire i).head_before_stopIndex η hl)).2 ha).elim
  have hheadInj : Set.InjOn Dart.head
      {d | d ∈ circuitTrace η start ∧ d.head ∈ active} := by
    intro d hd e he hhead
    obtain ⟨i,rfl⟩ := hstop d hd.1 hd.2
    obtain ⟨j,rfl⟩ := hstop e he.1 he.2
    rw [hlastHead,hlastHead] at hhead
    exact congrArg last (C.incoming_tail_injective hrev hhead)
  have hL : heads = ((circuitTrace η start).filter (fun d => decide (d.head ∈ active))).map Dart.head := by
    simp [heads,circuitActiveHeads,List.filter_map,Function.comp_def]
  have hn : heads.Nodup := by
    rw [hL, List.nodup_map_iff_inj_on ((circuitTrace_bond_nodup η start).of_map.filter _)]
    intro d hd e he heq
    have hcond (f : Dart) (hf : f ∈ (circuitTrace η start).filter (fun d => decide (d.head ∈ active))) :
        f ∈ circuitTrace η start ∧ f.head ∈ active := by simpa only [List.mem_filter,decide_eq_true_eq] using hf
    exact hheadInj (hcond _ hd) (hcond _ he) heq
  have hle : heads.toFinset ⊆ Finset.univ.image (fun i ↦ (C.incoming i).dart.tail) := by
    intro x hx
    obtain ⟨ha,d,hd,rfl⟩ := mem_circuitActiveHeads.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,rfl⟩ := hstop d hd ha
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(hlastHead i).symm⟩
  have hreach (j : ℕ) : ∃ n, (successor η)^[n] start = (wire ⟨j%k,Nat.mod_lt _ hk⟩).dart := by
    induction j with
    | zero => exact ⟨0,by simp [start,wire]⟩
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih
      let i : Fin k := ⟨j%k,Nat.mod_lt _ hk⟩
      obtain ⟨m,_,hm⟩ := positive_iterate_of_wire_pair hag (herr i ▸ hstep i)
      refine ⟨m+n,?_⟩
      rw [iterate_add_apply,hn,hm,cycleNext_at_mod hk]
  have hex (i : Fin k) : (C.incoming i).dart.tail ∈ heads := by
    obtain ⟨n,hn⟩ := hreach i.val
    rw [show (⟨i.val%k,Nat.mod_lt _ hk⟩ : Fin k) = i by ext; exact Nat.mod_eq_of_lt i.isLt] at hn
    have hlast : last i ∈ circuitTrace η start := by
      refine (mem_circuitTrace_iff hp).mpr ⟨(wire i).stopIndex η+n,?_⟩
      rw [iterate_add_apply,hn]
      exact ((wire i).lastDart_eq_at_stopIndex η).symm
    exact mem_circuitActiveHeads.mpr ⟨(Finset.mem_inter.mp (activeHead_of_arrival C hrev i)).2,
      last i,hlast,hlastHead i⟩
  have hset : heads.toFinset = Finset.univ.image (fun i ↦ (C.incoming i).dart.tail) := by
    refine Finset.Subset.antisymm hle ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hex i)
  have hcard : heads.length = k := by
    rw [← List.toFinset_card_of_nodup hn,hset,Finset.card_image_of_injective _ (C.incoming_tail_injective hrev)]
    simp
  refine ⟨hp,hdarts,hn,List.length_pos_of_mem (hex first),hcard,hex,?_⟩
  intro d
  constructor
  · intro hd
    obtain ⟨i,hi⟩ := hmem d hd
    exact ⟨i, (wire i).trace_eq_of_agree_inactive hag ▸ hi⟩
  · rintro ⟨i,hi⟩
    change d ∈ (wire i).trace ω at hi
    rw [(wire i).trace_eq_of_agree_inactive hag,(wire i).trace_eq_prefix] at hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨n,hn⟩ := hreach i.val
    rw [show (⟨i.val%k,Nat.mod_lt _ hk⟩ : Fin k) = i by ext; exact Nat.mod_eq_of_lt i.isLt] at hn
    exact (mem_circuitTrace_iff hp).mpr ⟨j.val+n,by rw [iterate_add_apply,hn]⟩

end Lorentz.Transport
