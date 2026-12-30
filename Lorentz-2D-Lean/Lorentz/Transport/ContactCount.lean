module

public import Lorentz.SupportingMultiplicity

@[expose] public section

namespace Lorentz.Transport

open Geometry Function

private theorem next_mem_cutTrace {cut : Finset Vertex} (stub : CutStub cut) (ω : Config)
    {d : Dart} (hd : d ∈ stub.trace ω) (hin : d.head ∈ cut) : successor ω d ∈ stub.trace ω := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hd
  rw [stub.trace_getElem ω k hk] at he
  have hk' : k < stub.exitIndex ω := by
    rw [stub.trace_length] at hk
    by_contra! hn
    have h : k = stub.exitIndex ω := by omega
    exact stub.head_exitIndex ω (by rwa [← h, he])
  rw [← he, ← iterate_succ_apply' (successor ω) k stub.dart]
  unfold CutStub.trace
  exact List.mem_ofFn.mpr ⟨⟨k+1, by omega⟩, rfl⟩

private theorem next_mem_followed_cycle (ω : Config) (b : Dart) (middle : List Dart)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    {d : Dart} (hd : d ∈ (successor ω b :: middle) ++ [b]) :
    successor ω d ∈ (successor ω b :: middle) ++ [b] := by
  let C := (successor ω b :: middle) ++ [b]
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < C.length := hi
  change C[i] = d at he
  by_cases hj : i + 1 < C.length
  · have hf := List.isChain_iff_getElem.mp (show TraceSegment.follows ω C from hfollow) i hj
    rw [he] at hf
    rw [hf]
    exact List.getElem_mem _
  · have hil : i = (successor ω b :: middle).length := by
      have hh : C.length = (successor ω b :: middle).length + 1 := by simp [C]
      omega
    have hb : d = b := by
      rw [← he, List.getElem_append_right (by omega : (successor ω b :: middle).length ≤ i)]
      simp
    simp [hb]

/-- Every active cycle vertex can spoil at most one old return in a
bond-disjoint terminal-return family. The cycle occupies two incident
bonds at such a vertex, so both returns would need the same other passage. -/
theorem badActiveContacts_card_le {I : Type*} [DecidableEq I] {cut : Finset Vertex}
    (indices : Finset I) (stub : I → CutStub cut) (ω : Config) (b : Dart) (middle : List Dart)
    (active : Finset Vertex)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hcycleDisjoint : ∀ i ∈ indices, Disjoint
      (TraceSegment.support ((successor ω b :: middle) ++ [b])) (TraceSegment.support ((stub i).trace ω)))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      Disjoint (TraceSegment.support ((stub i).trace ω)) (TraceSegment.support ((stub j).trace ω))) :
    let C := (successor ω b :: middle) ++ [b]
    let used := active ∩ (C.map Dart.head).toFinset
    (indices.filter fun i ↦ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset).card ≤ used.card := by
  classical
  intro C used
  let bad := indices.filter fun i ↦ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset
  have hwit (i : bad) : ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset :=
    (Finset.mem_filter.mp i.property).2
  let pick (i : bad) := Classical.choose (hwit i)
  have hsite (i : bad) : ∃ Cᵢ : InteriorContact ω C ((stub i).trace ω), Cᵢ.site = pick i := by
    obtain ⟨hc, hr⟩ := Classical.choose_spec (hwit i)
    obtain ⟨p, hp, hphead⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hc).2)
    obtain ⟨r, hr, hrhead⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    have hpin := hinside p hp
    refine ⟨⟨p, r, hp, next_mem_followed_cycle ω b middle hfollow hp, hr, ?_, hphead.trans hrhead.symm⟩, hphead⟩
    exact next_mem_cutTrace (stub i) ω hr (by rwa [hrhead, ← hphead])
  let toSite (i : bad) : used := ⟨pick i, (Classical.choose_spec (hwit i)).1⟩
  have hinj : Injective toSite := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    obtain ⟨ci, hi⟩ := hsite i
    obtain ⟨cj, hj⟩ := hsite j
    have hii := (Finset.mem_filter.mp i.property).1
    have hjj := (Finset.mem_filter.mp j.property).1
    have hneq := ci.site_ne cj (hcycleDisjoint i hii) (hcycleDisjoint j hjj) (hpair i hii j hjj hne)
    exact hneq (hi.trans ((congrArg Subtype.val hij).trans hj.symm))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toSite hinj

/-- Removing sampled contacts and returns that touch a protected active
cycle head leaves the original count minus the two actual losses. -/
theorem retainedTransportContacts_card {I : Type*} [DecidableEq I] {cut : Finset Vertex}
    (indices eligible : Finset I) (stub : I → CutStub cut) (ω : Config) (b : Dart) (middle : List Dart)
    (active : Finset Vertex) (loss : ℕ)
    (hmissing : (indices \ eligible).card ≤ loss)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hcycleDisjoint : ∀ i ∈ indices, Disjoint
      (TraceSegment.support ((successor ω b :: middle) ++ [b])) (TraceSegment.support ((stub i).trace ω)))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      Disjoint (TraceSegment.support ((stub i).trace ω)) (TraceSegment.support ((stub j).trace ω))) :
    let C := (successor ω b :: middle) ++ [b]
    let used := active ∩ (C.map Dart.head).toFinset
    indices.card ≤ ((indices ∩ eligible).filter fun i ↦
      ¬ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset).card + loss + used.card := by
  classical
  intro C used
  let bad i := ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset
  have hbad := badActiveContacts_card_le (indices ∩ eligible) stub ω b middle active hfollow hinside
    (fun i hi ↦ hcycleDisjoint i (Finset.mem_inter.mp hi).1)
    (fun i hi j hj hne ↦ hpair i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1 hne)
  change ((indices ∩ eligible).filter bad).card ≤ used.card at hbad
  have hpart := Finset.card_filter_add_card_filter_not (s := indices ∩ eligible) bad
  have hsplit := Finset.card_sdiff_add_card_inter indices eligible
  change indices.card ≤ ((indices ∩ eligible).filter (fun i ↦ ¬ bad i)).card + loss + used.card
  omega

end Lorentz.Transport
