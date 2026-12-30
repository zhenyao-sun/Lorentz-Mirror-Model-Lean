module

public import Lorentz.Transport.ContactRotation
public import Lorentz.Transport.ContactRetention
public import Lorentz.Transport.ContactStartupLaw
public import Mathlib.Data.List.MinMax

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Function
open scoped Classical

/-- Break ties on the supporting row by the first vertex in the
canonical circuit traversal. A fixed circuit therefore contributes at
most one startup test for each of the four normals. -/
noncomputable def circuitChartNear (ω : Config) (tag : Dart) (turn : Fin 4) : Option Vertex :=
  let e := (Dart.rotate^[turn.val]) tag
  (walkVertices e.tail (circuitTrace ((rotateConfig^[turn.val]) ω) e)).argmin Prod.snd

theorem circuitChartNear_mem_turnedWindow (code : Dart ↪ ℕ) (window : Finset Vertex)
    (ω : Config) (v : ℕ) (tag : Dart) (htag : tag ∈ preclockCircuits code window ω v)
    (turn : Fin 4) : (circuitChartNear ω tag turn).getD 0 ∈ window.image (rotateVertex^[turn.val]) := by
  obtain ⟨hD,hrep,hL,_⟩ := Finset.mem_filter.mp htag
  let V := rotateVertex^[turn.val]
  let e := (Dart.rotate^[turn.val]) tag
  let L := circuitTrace ((rotateConfig^[turn.val]) ω) e
  let W := walkVertices e.tail L
  have hmap := (circuitTrace_rotate_iterate_of_periodic hrep.1 turn.val).2
  have hex (x : Vertex) (hx : x ∈ W) : x ∈ window.image V := by
    change x ∈ walkVertices e.tail L at hx
    simp only [walkVertices,List.mem_cons,List.mem_map] at hx
    rcases hx with rfl | ⟨d,hd,rfl⟩
    · exact Finset.mem_image.mpr ⟨tag.tail,(mem_windowDarts _ _).mp hD |>.1,
        (iterated_rotatedDart_tail tag turn.val).symm⟩
    · change d ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag) at hd
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hmap ▸ hd)
      exact Finset.mem_image.mpr ⟨a.head,(mem_windowDarts _ _).mp (hL a ha) |>.2,
        (iterated_rotatedDart_head a turn.val).symm⟩
  change (W.argmin Prod.snd).getD 0 ∈ _
  cases hn : W.argmin Prod.snd with
  | some near =>
    change near ∈ _
    exact hex near (List.argmin_mem hn)
  | none =>
    have hw := List.argmin_eq_none.mp hn
    have he : e.tail ∈ W := List.mem_cons_self
    exact (List.not_mem_nil (hw ▸ he)).elim

/-- The lower supporting chart of an actual circuit. All 256 return
families are read from the same rotated field on their fixed grids. -/
structure RetainedContactChart (ω : Config) (tag : Dart) (mark : Vertex) (r v : ℕ) where
  turn : Fin 4
  near : Vertex
  far : Vertex
  walk : List Dart
  periodic_original : Periodic ω tag
  periodic : Periodic ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag)
  near_canonical : circuitChartNear ω tag turn = some near
  near_mem : near ∈ square 0 r
  near_touch : ∃ e ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag), e.head = near
  walk_ends : EdgeWalk near walk far
  walk_on : ∀ e ∈ walk, e ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag)
  inside : ∀ e ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag),
    e.head ∈ square 0 r ∧ e.tail ∈ square 0 r
  lower : ∀ e ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag),
    near.2 ≤ e.tail.2 ∧ near.2 ≤ e.head.2
  span : (near.2 : ℝ) + 2*(2 : ℝ)^v/3 ≤ far.2
  mark_far : (near.2 : ℝ) + (2 : ℝ)^v/3 ≤ ((rotateVertex^[turn.val]) mark).2

namespace RetainedContactChart

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}

theorem exists_of_circuit (hp : Periodic ω tag) (hv : circuitInBin (circuitTrace ω tag) v)
    (hin : ∀ e ∈ circuitTrace ω tag, e.head ∈ square 0 r ∧ e.tail ∈ square 0 r) :
    Nonempty (RetainedContactChart ω tag mark r v) := by
  obtain ⟨turn,near₀,far,_,hnear₀,hfar,_,_,hlo,hspan,hsep⟩ :=
    circuitInBin_rotated_support_far_from hp hv mark
  obtain ⟨hper,htrace⟩ := circuitTrace_rotate_iterate_of_periodic hp turn.val
  let e := (Dart.rotate^[turn.val]) tag
  let L := circuitTrace ((rotateConfig^[turn.val]) ω) e
  let V := walkVertices e.tail L
  change near₀ ∈ V at hnear₀
  have hN : ∃ near, circuitChartNear ω tag turn = some near := by
    cases h : V.argmin Prod.snd with
    | some near => exact ⟨near,h⟩
    | none =>
      have hv := List.argmin_eq_none.mp h
      exact (List.not_mem_nil (hv ▸ hnear₀)).elim
  obtain ⟨near,hN⟩ := hN
  have hn : near ∈ V.argmin Prod.snd := hN
  have hnear : near ∈ V := List.argmin_mem hn
  have hmin (x : Vertex) (hx : x ∈ V) : near.2 ≤ x.2 := List.le_of_mem_argmin hx hn
  have hz : (near.2 : ℝ) ≤ near₀.2 := by exact_mod_cast hmin near₀ hnear₀
  obtain ⟨walk,hw,hwOn,_⟩ := (circuitTrace_walk hper).closed_supporting_arc Prod.snd near far hnear hfar hmin
  have hin' (e : Dart) (he : e ∈ circuitTrace ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag)) :
      e.head ∈ square 0 r ∧ e.tail ∈ square 0 r := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (htrace ▸ he)
    exact ⟨by rw [iterated_rotatedDart_head,iterated_rotateVertex_mem_centered_square]; exact (hin d hd).1,
      by rw [iterated_rotatedDart_tail,iterated_rotateVertex_mem_centered_square]; exact (hin d hd).2⟩
  have hne : near ∈ square 0 r := by
    change near ∈ walkVertices e.tail L at hnear
    simp only [walkVertices,List.mem_cons,List.mem_map] at hnear
    rcases hnear with rfl | ⟨e,he,rfl⟩
    · exact (hin' _ ((mem_circuitTrace_iff hper).mpr ⟨0,rfl⟩)).2
    · exact (hin' e he).1
  have htouch := circuitTrace_head_of_incident hper (show ∃ e ∈ circuitTrace
      ((rotateConfig^[turn.val]) ω) ((Dart.rotate^[turn.val]) tag), e.tail = near ∨ e.head = near by
    change near ∈ walkVertices e.tail L at hnear
    simp only [walkVertices,List.mem_cons,List.mem_map] at hnear
    rcases hnear with h | ⟨e,he,heq⟩
    · exact ⟨_,(mem_circuitTrace_iff hper).mpr ⟨0,rfl⟩,Or.inl h.symm⟩
    · exact ⟨e,he,Or.inr heq⟩)
  exact ⟨⟨turn,near,far,walk,hp,hper,hN,hne,htouch,hw,hwOn,hin',
    (fun d hd ↦ ⟨(hmin _ ((circuitTrace_walk hper).dart_endpoints_mem_walkVertices hd).1),
      (hmin _ ((circuitTrace_walk hper).dart_endpoints_mem_walkVertices hd).2)⟩),
    by linarith only [hz,hspan],by linarith only [hz,hsep]⟩⟩

abbrev field (C : RetainedContactChart ω tag mark r v) := (rotateConfig^[C.turn.val]) ω
abbrev start (C : RetainedContactChart ω tag mark r v) := (Dart.rotate^[C.turn.val]) tag
abbrev cut (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :=
  transportSupportCut r C.near (transportRouteUnit v k)

noncomputable def returns (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :
    LowerGridReturns (C.cut k) C.field C.near (transportRouteUnit v k) :=
  lowerReturnSupply _ _ _ _

theorem confined (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :
    ∀ d ∈ circuitTrace C.field C.start, d.head ∈ C.cut k ∧ d.tail ∈ C.cut k :=
  transportCircuit_confined_support_cut (by unfold transportRouteUnit; positivity) C.near C.inside
    (fun d hd ↦ ⟨(C.lower d hd).2,(C.lower d hd).1⟩)

theorem span_unit (C : RetainedContactChart ω tag mark r v) (hv : 530 ≤ v) (k : Fin 256) :
    C.near.2 + 16 * (transportRouteUnit v k : ℤ) ≤ C.far.2 := by
  have h := transportCircuit_unit_le_span v hv k
  exact_mod_cast (show (C.near.2 : ℝ) + 16 * transportRouteUnit v k ≤ C.far.2 by
    linarith only [h,C.span,show (0 : ℝ) ≤ 2^v by positivity])

/-- The retained route list is computed from the raw first-erasure
contacts. It excludes sampled tiles and every common active vertex. -/
noncomputable def retainedReturns {ι : Type*} (C : RetainedContactChart ω tag mark r v)
    (k : Fin 256) (tile : ι → NominationTile) (S : ℝ) (z : ι ⊕ ι → ℝ) (active : Finset Vertex) :
    Finset (C.returns k).returns :=
  Finset.univ.filter fun ret ↦
    (∀ base, contactWith ((circuitTrace C.field C.start).map Dart.head).toFinset
      (indexedArrivals (ret.val.trace C.field).dropLast) = some base →
      ∀ i, S < z (.inl i) → base.site ∉ (tile i).sites) ∧
    ¬ ∃ x ∈ active ∩ ((circuitTrace C.field C.start).map Dart.head).toFinset,
      x ∈ ((ret.val.trace C.field).map Dart.head).toFinset

/-- The exact good-catalog and good-startup tests leave a positive
fraction of the actual selected return routes in the chosen chart. -/
theorem retainedReturns_card_of_good {ι : Type*} (C : RetainedContactChart ω tag mark r v)
    (tile : ι → NominationTile) (htile : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (S : ℝ) (z : ι ⊕ ι → ℝ) (active : Finset Vertex) {K : ℝ}
    (hcount : ∀ k, K ≤ ((C.returns k).returns.card : ℝ))
    (hclock : z ∉ badTransportStartupSection tile C.field C.start v C.near C.cut C.returns S)
    (hcap : ((circuitActiveHeads active (circuitTrace C.field C.start)).length : ℝ) ≤ K/4) :
    ∃ k : Fin 256, K/4 ≤ ((C.retainedReturns k tile S z active).card : ℝ) := by
  simp only [badTransportStartupSection,Set.mem_setOf_eq,not_forall,not_le] at hclock
  obtain ⟨k,hk⟩ := hclock
  exact ⟨k,transportFirstContacts_retained_of_success tile htile (C.returns k)
    (by unfold transportRouteUnit; positivity) C.start C.periodic (C.confined k) S z (hcount k) hk hcap⟩

end RetainedContactChart

end Lorentz.Transport
