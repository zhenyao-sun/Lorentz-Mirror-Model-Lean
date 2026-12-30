module

public import Lorentz.NominatedSeedArms
public import Lorentz.NominatedCollisionGeometry
public import Lorentz.ErasedWalk
public import Lorentz.StripOverlap

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Geometry Surgery

private theorem arrival_of_walk_touches {u v x : Vertex} {l : List Dart}
    (W : EdgeWalk u l v) (hu : x ≠ u) (ht : touches x l) : ∃ d ∈ l, d.head = x := by
  induction W with
  | nil => obtain ⟨_, hm, _⟩ := ht; simp at hm
  | @cons a l v W ih =>
    rcases eq_or_ne x a.head with he | he
    · exact ⟨a, by simp, he.symm⟩
    · obtain ⟨d, hd, hE⟩ := ht
      rcases List.mem_cons.mp hd with h | hd
      · subst d
        exact (hE.elim (fun h ↦ he h.symm) (fun h ↦ hu h.symm)).elim
      · obtain ⟨e, hm, he'⟩ := ih he ⟨d, hd, hE⟩
        exact ⟨e, List.mem_cons_of_mem _ hm, he'⟩

private theorem last_head_outside {inside : Finset Vertex} (ω : Config) (a : CutStub inside)
    (e : Dart) (he : (a.trace ω).getLast? = some e) : e.head ∉ inside := by
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem, Option.some.injEq] at he
  exact he ▸ a.head_exitIndex ω

/-- A pair of transverse strip passages gives an actual nomination
choice at the first meeting of the erased horizontal trace and the
vertical trace. The strip bounds apply to the original physical darts. -/
theorem exists_choice_of_transverse_tile_crossings
    (Q : NominationSquare) (cap : ℕ) (ω : Config)
    (stub : RectSide → CutStub Q.rectangle.vertices) (mate : RectSide → RectSide)
    (hpair : Q.windowPairing ω stub mate) (hcap : Q.longCount ω ≤ 2 * cap)
    (hwest : mate .left = .right) (H V : Dart)
    (hH : ((stub .left).trace ω).getLast? = some H)
    (hV : ((stub .bottom).trace ω).getLast? = some V)
    (hstrip : ∀ d ∈ (stub .bottom).trace ω,
      ((stub .left).dart.tail.1 ≤ d.tail.1 ∧ d.tail.1 < H.head.1) ∧
      ((stub .left).dart.tail.1 ≤ d.head.1 ∧ d.head.1 < H.head.1))
    (hub : (stub .bottom).dart.tail.2 < (stub .left).dart.tail.2)
    (hua : (stub .left).dart.tail.2 ≤ V.head.2)
    (hbelow : ∀ d ∈ (stub .left).trace ω,
      (stub .bottom).dart.tail.2 < d.tail.2 ∧ (stub .bottom).dart.tail.2 < d.head.2)
    (habove : ∀ d ∈ (stub .left).trace ω, d.tail.2 ≤ V.head.2 ∧ d.head.2 ≤ V.head.2)
    (hinterior : ∀ x, touches x ((stub .left).trace ω) →
      touches x ((stub .bottom).trace ω) → x ∈ Q.rectangle.vertices)
    (hcenter : ∀ x ∈ (stub .left).readSites ω, x ∈ (stub .bottom).readSites ω →
      dist Q.center x.toPoint ≤ Q.size / 20) :
    ∃ contact : Arrival, Q.isChoice cap ω contact.site ∧
      firstContact (fun y ↦ decide (y ∈ (stub .bottom).readSites ω))
        (eraseCutTrace (stub .left) ω) = some contact := by
  classical
  let l := (eraseCutTrace (stub .left) ω).map Arrival.dart ++ [H]
  have hsub := Lorentz.Geometry.CutStub.erasedCutTrace_append_sublist (stub .left) ω H hH
  have hwalk := Lorentz.Geometry.CutStub.erasedCutTrace_edgeWalk (stub .left) ω H hH
  have hv := edgeWalk_of_followed ((stub .bottom).trace_follows ω)
    (terminal_head?_eq (stub .bottom) ω) hV
  obtain ⟨d,hd, e,he, h⟩ := strip_overlap_walks_meet hwalk hv hstrip hub hua
    (fun a ha ↦ hbelow a (hsub.subset ha)) (fun a ha ↦ habove a (hsub.subset ha))
  have hcommon : ∃ x, (d.tail = x ∨ d.head = x) ∧ (e.tail = x ∨ e.head = x) := by
    rcases h with h | h | h | h
    · exact ⟨_, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨_, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨_, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨_, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨x, hx, hy⟩ := hcommon
  have hhx : touches x l := ⟨d, hd, hx.symm⟩
  have hvx : touches x ((stub .bottom).trace ω) := ⟨e, he, hy.symm⟩
  have hin := hinterior x ⟨d, hsub.subset hd, hx.symm⟩ hvx
  have hread := touches_readSites ω (stub .bottom) hin hvx
  obtain ⟨u, hu, hux⟩ := arrival_of_walk_touches hwalk
    (fun h ↦ (stub .left).tail_outside (h ▸ hin)) hhx
  have hn : u ∈ (eraseCutTrace (stub .left) ω).map Arrival.dart := by
    rcases List.mem_append.mp hu with h | h
    · exact h
    · have huH := List.mem_singleton.mp h
      exact (last_head_outside ω (stub .left) H hH (huH ▸ hux.symm ▸ hin)).elim
  obtain ⟨a,ha, rfl⟩ := List.mem_map.mp hn
  let select := firstContact (fun y ↦ decide (y ∈ (stub .bottom).readSites ω))
    (eraseCutTrace (stub .left) ω)
  have hselect : select.isSome := List.find?_isSome.mpr
    ⟨a, ha, decide_eq_true (by change a.dart.head ∈ _; rwa [hux])⟩
  obtain ⟨contact, hcontact⟩ := Option.isSome_iff_exists.mp hselect
  have hh := firstContact_mem_readSites (stub .left) (stub .bottom) ω contact hcontact
  refine ⟨contact, ⟨(stub .left).readSites_subset ω hh.1, hcenter _ hh.1 hh.2, hcap,
    stub, mate, hpair, .bottom, by decide, ?_, contact, rfl, hcontact⟩, hcontact⟩
  rw [hwest]
  decide

end Lorentz.ArmCollisionSums
