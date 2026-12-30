import LorentzMirror.Affine.ErasedCircuits
import LorentzMirror.Affine.PhysicalBondScore

open scoped Classical

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

local notation "A" => V.alternating ω core
local notation "X" => erasedAlternating V ω core

private theorem active_iterate_val (a : V.ActiveDart ω) (n : ℕ) :
    ((A).step^[n] a).val = (X).step^[n] a.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (X).step ih

/-- An erased trace starting on an active dart has the same first return
as the actual cut-network jump, with the exact crossing indices. -/
theorem activeJump_of_erasedTrace (e : (X).Stop) (he : V.Active ω e.val) :
    ∃ j : V.Jump ω core, j.val.val = e.val ∧ (A).length j = (X).length e ∧
      ((A).opposite j).val.val = ((X).opposite e).val ∧
      ∀ i : Fin ((A).length j), V.route ω core j i = (X).step^[i.val] e.val := by
  let j : V.Jump ω core := ⟨⟨e.val,he⟩,Subtype.ext e.property⟩
  have hstop (n : ℕ) :
      (A).turn ((A).step^[n] j.val) = (A).step^[n] j.val ↔
        (X).turn ((X).step^[n] e.val) = (X).step^[n] e.val := by
    have hstep := active_iterate_val V ω core j.val n
    change ((A).turn ((A).step^[n] j.val) = (A).step^[n] j.val) ↔ _
    constructor
    · intro h
      have h' : (X).turn (((A).step^[n] j.val).val) = ((A).step^[n] j.val).val :=
        congrArg Subtype.val h
      rw [hstep] at h'
      exact h'
    · intro h
      apply Subtype.ext
      change (X).turn (((A).step^[n] j.val).val) = ((A).step^[n] j.val).val
      rw [hstep]
      exact h
  have hlength : (A).length j = (X).length e :=
    le_antisymm ((A).length_le_of_hit j ((X).length_pos e) ((hstop ((X).length e)).2 ((X).opposite e).property))
      ((X).length_le_of_hit e ((A).length_pos j) ((hstop ((A).length j)).1 ((A).opposite j).property))
  refine ⟨j,rfl,hlength,?_,fun i => active_iterate_val V ω core j.val i.val⟩
  change ((A).step^[(A).length j] j.val).val = (X).step^[(X).length e] e.val
  rw [active_iterate_val,hlength]

/-- A certified straight mark-to-mark segment in the retained core is
exactly a physical first-return jump, including its length and every
intermediate crossing. Matching at the two retained endpoints is not
used in identifying the jump. -/
theorem straight_active_jump_trace (a : ℕ → V.PortAt) {n : ℕ} (hn : 0 < n)
    (hfirst : (a 0).1.val ∈ core) (hlast : (a n).1.val ∈ core)
    (hnext : ∀ i < n, (a (i + 1)).1.val = (a i).neighbor)
    (hdir : ∀ i < n, (a (i + 1)).2 = (a i).2)
    (huncut : ∀ i < n, ¬ V.IsTerminated (a i))
    (hblank : ∀ i, 0 < i → i < n →
      (a i).1.val ∉ core ∧ ω (a i).1.val = Matching.straight d)
    (hactive : V.Active ω (.inl (a 0))) :
    ∃ j : V.Jump ω core, j.val.val = .inl (a 0) ∧ (A).length j = n ∧
      (V.reverseJump ω core j).val.val = .inl ((a n).1, (a n).2.opposite) ∧
      ∀ i : Fin ((A).length j), V.route ω core j i = .inl (a i.val) := by
  obtain ⟨e,he,ho,hl,ht⟩ := straight_erased_link_trace V ω core a hn hfirst hlast
    hnext hdir huncut hblank
  obtain ⟨j,hj,hjlen,hjo,htrace⟩ := activeJump_of_erasedTrace V ω core e (he.symm ▸ hactive)
  have hlen := hjlen.trans hl
  refine ⟨j,hj.trans he,hlen,hjo.trans ho,fun i => ?_⟩
  exact (htrace i).trans (ht i.val (hlen ▸ i.isLt))

variable (O : V.Orientation ω core)

private theorem regular_of_two_site_ends (e : V.Arrow ω core O) (l r : V.PortAt)
    (hl : e.val.val.val = .inl l)
    (hr : (V.reverseJump ω core e.val).val.val = .inl r) :
    e ∈ (V.directed ω core O).regularEdges := by
  simp only [regularEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro (⟨t,h⟩ | ⟨t,h⟩)
  · have he := (V.activeTail_eq_inr_iff ω core e.val t).1 h
    rw [he] at hl
    cases hl
  · have he := (V.activeTail_eq_inr_iff ω core (V.reverseJump ω core e.val) t).1 h
    rw [he] at hr
    cases hr

/-- A positive dart on a certified interior-to-interior jump becomes
the unique scored crossing for the corresponding physical bond.
The selected direction may reverse the certified route. -/
theorem crossing_of_positive_route_dart (j : V.Jump ω core) (l r x : V.PortAt)
    (hl : j.val.val = .inl l)
    (hr : (V.reverseJump ω core j).val.val = .inl r)
    (i : Fin ((A).length j)) (hi : V.route ω core j i = .inl x)
    (hx : x.2.2 = true) :
    ∃ z : Crossing V ω core O, positiveBond V ω core O z = x ∧
      (z.1.val.val = j ∧ crossingSign V ω core O z = 1 ∨
        z.1.val.val = V.reverseJump ω core j ∧ crossingSign V ω core O z = -1) := by
  by_cases hf : O.forward j = true
  · let e : V.Arrow ω core O := ⟨j,hf⟩
    let z : Crossing V ω core O := ⟨⟨e,regular_of_two_site_ends V ω core O e l r hl hr⟩,i⟩
    have hd := route_eq_departure V ω core O z
    change V.route ω core j i = _ at hd
    have he : departure V ω core O z = x := Sum.inl.inj (hd.symm.trans hi)
    exact ⟨z,by simp [positiveBond,he,hx],Or.inl ⟨rfl,by simp [crossingSign,he,hx]⟩⟩
  · let j' := V.reverseJump ω core j
    have hf' : O.forward j' = true := by
      rw [O.reverse_forward,Bool.eq_false_iff.mpr hf]
      rfl
    let e : V.Arrow ω core O := ⟨j',hf'⟩
    have hrev : (V.reverseJump ω core j').val.val = .inl l := by
      rw [V.reverseJump_reverseJump]
      exact hl
    let k := (A).length j - (i.val+1)
    have hk : k < (A).length j' := by
      change k < (A).length ((A).opposite j)
      rw [(A).length_opposite]
      have hp := i.isLt
      dsimp [k]
      omega
    let z : Crossing V ω core O := ⟨⟨e,regular_of_two_site_ends V ω core O e r l hr hrev⟩,⟨k,hk⟩⟩
    have he : V.cross (V.route ω core j i) = V.route ω core j' ⟨k,hk⟩ :=
      congrArg Subtype.val ((A).cross_on_route j (show i.val+1+k = (A).length j by
        have hp := i.isLt
        dsimp [k]
        omega))
    have hd := route_eq_departure V ω core O z
    change V.route ω core j' ⟨k,hk⟩ = _ at hd
    rw [hi,hd] at he
    have ha := route_cross_eq_arrival V ω core O z
    rw [← he,V.cross_involutive] at ha
    have hae : arrival V ω core O z = x := (Sum.inl.inj ha).symm
    have hflip := arrival_port V ω core O z
    rw [hae] at hflip
    have hneg : (departure V ω core O z).2.2 = false := by
      have hb := congrArg Prod.snd hflip
      change x.2.2 = !(departure V ω core O z).2.2 at hb
      rw [hx] at hb
      exact Bool.eq_false_iff.mpr (Bool.not_eq.mp hb.symm)
    have hn : ¬ (departure V ω core O z).2.2 = true := by rw [hneg]; decide
    exact ⟨z,by rw [positiveBond,if_neg hn,hae],Or.inr ⟨rfl,by rw [crossingSign,if_neg hn]⟩⟩

end LorentzMirror.Affine.CutVolume
