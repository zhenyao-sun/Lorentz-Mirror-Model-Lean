module

public import Lorentz.Transport.OrientedContactInverse
public import Lorentz.Transport.RetainedContactChart

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Function
open scoped Classical

namespace RetainedContactChart

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}

/-- An actual rounded return, projected to the original physical
window. Its contact describes both surviving circuit ports and the
other passage's two stopped exits without rotating the energy graph. -/
theorem pullbackPhysicalReturn (C : RetainedContactChart ω tag mark r v)
    (k : Fin 256) (ret : (C.returns k).returns) (base : Arrival)
    (hfirst : contactWith ((circuitTrace C.field C.start).map Dart.head).toFinset
      (indexedArrivals ((ret.val.trace C.field).dropLast)) = some base) :
    ∃ (cut : Finset Vertex) (st : CutStub cut) (a b : Dart),
      b ∈ circuitTrace ω tag ∧ a ∈ st.trace ω ∧ successor ω a ∈ st.trace ω ∧
      b.head = a.head ∧ (rotateVertex^[C.turn.val]) b.head = base.site ∧
      Disjoint (TraceSegment.support (st.trace ω)) (TraceSegment.support (circuitTrace ω tag)) := by
  let cut := (C.cut k).image (rotateVertex.symm^[C.turn.val])
  have hVL : Function.LeftInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) _
  have hVR : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have hcut (y : Vertex) : y ∈ cut ↔ (rotateVertex^[C.turn.val]) y ∈ C.cut k := by
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      simpa only [hVR z] using hz
    · intro hy
      exact Finset.mem_image.mpr ⟨_,hy,hVL y⟩
  obtain ⟨st,_,hMap⟩ := pullbackCutStub_trace C.turn.val hcut ret.val ω
  obtain ⟨hr,hB⟩ := transportFirstContact_mem ret.val base hfirst
  obtain ⟨r₁,hR,ha⟩ := List.mem_map.mp (hMap ▸ List.mem_of_mem_dropLast hr)
  obtain ⟨_,_,hSplit⟩ := terminal_trace_split_at ret.val C.field base.dart hr
  have hnext : successor C.field base.dart ∈ ret.val.trace C.field := by
    rw [hSplit]
    simp
  obtain ⟨r₂,hn,he⟩ := List.mem_map.mp (hMap ▸ hnext)
  have hSucc : successor ω r₁ ∈ st.trace ω := by
    have ht : (Dart.rotate^[C.turn.val]) (successor ω r₁) = (Dart.rotate^[C.turn.val]) r₂ := by
      change (Dart.rotate^[C.turn.val]) ((successor ω)^[1] r₁) = _
      rw [← rotate_successor_iterate,ha,iterate_one,he]
    exact ((rotateDart_injective.iterate _) ht).symm ▸ hn
  obtain ⟨b₁,hb₁,hB₁⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
  have htrace := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (htrace ▸ hb₁)
  have hhead : (rotateVertex^[C.turn.val]) b.head = base.site := by
    simpa only [iterated_rotatedDart_head] using hB₁
  have hCenter : b.head = r₁.head := hVL.injective (hhead.trans
    (by simpa only [Arrival.site,iterated_rotatedDart_head] using (congrArg Dart.head ha).symm))
  have hconf (a : Dart) (ha : a ∈ circuitTrace ω tag) : a.head ∈ cut ∧ a.tail ∈ cut := by
    have ht := C.confined k ((Dart.rotate^[C.turn.val]) a) (htrace.symm ▸ List.mem_map_of_mem ha)
    rw [iterated_rotatedDart_head,iterated_rotatedDart_tail] at ht
    exact ⟨(hcut _).mpr ht.1,(hcut _).mpr ht.2⟩
  exact ⟨cut,st,r₁,b,hb,hR,hSucc,hCenter,hhead,
    circuitTrace_disjoint_terminal ω tag C.periodic_original st hconf⟩

theorem chartHead_near_dist (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (y : Vertex)
    (hy : ∃ d ∈ circuitTrace ω tag, d.head = y) :
    |(((rotateVertex^[C.turn.val]) y).2 : ℝ) - C.near.2| ≤ 2 * (2 : ℝ)^v := by
  obtain ⟨e,he,hy⟩ := hy
  obtain ⟨f,hf,hnear⟩ := C.near_touch
  have hmap := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (hmap ▸ hf)
  rw [iterated_rotatedDart_head] at hnear
  have hePt : e.head.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole he (t := 1) (by norm_num)
  have hgPt : g.head.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole hg (t := 1) (by norm_num)
  have hdist := (supdist_le_euclidean _ _).trans (hb.2 _ hePt _ hgPt).le
  have hy' : dist ((rotateVertex^[C.turn.val]) y).toPoint C.near.toPoint ≤ (2 : ℝ)^(v+1) := by
    rw [← hnear,rotateVertex_dist_iterate,← hy]
    exact hdist
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,pow_succ'] at hy'
  exact (le_max_right _ _).trans hy'

theorem chartVertex_row_le (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (z : Vertex)
    (hz : ∃ e ∈ circuitTrace C.field C.start, e.head = z) :
    (z.2 : ℝ) ≤ C.near.2 + 2 * (2 : ℝ)^v := by
  obtain ⟨e,he,rfl⟩ := hz
  have htrace := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (htrace ▸ he)
  have hd' := (abs_le.mp (C.chartHead_near_dist hb d.head ⟨d,hd,rfl⟩)).2
  rw [iterated_rotatedDart_head]
  linarith only [hd']

/-- Both switched fields are actual physical completions of the same
retained contact. Their inverses at every circuit passage are registered
in the full four-normal catalogue, in the original coordinates. -/
theorem registerBothPhysicalOutputs (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (k : Fin 256) (ret : (C.returns k).returns) :
    ∃ (w : Vertex) (p₁ p₂ : Pairing) (base : Arrival),
      contactWith ((circuitTrace C.field C.start).map Dart.head).toFinset
        (indexedArrivals ((ret.val.trace C.field).dropLast)) = some base ∧
      base.site = (rotateVertex^[C.turn.val]) w ∧
      p₁ ≠ ω w ∧ p₂ ≠ ω w ∧ p₁ ≠ p₂ ∧
      (∃ e ∈ circuitTrace ω tag, e.head = w) ∧
      ∀ y, y ≠ w → (∃ e ∈ circuitTrace ω tag, e.head = y) →
        ω ∈ orientedPassageCandidates r v (switch ω w p₁) y ∧
        ω ∈ orientedPassageCandidates r v (switch ω w p₂) y := by
  let u := transportRouteUnit v k
  let depth := halfIntegerCut .vertical (lowerSupportRow C.near.2 u + 12 * (u : ℤ))
  have hLevel : depth.level = (lowerSupportRow C.near.2 u : ℝ) + 12 * (u : ℝ) + 1/2 := by
    unfold depth halfIntegerCut
    push_cast
    ring
  obtain ⟨base,a,b,pre,post,middle,p₁,p₂,hfirst,hBase,_,hp₁,hp₂,hne,_,_,_,_,_,_,_,_,_,_,_,hmarked⟩ :=
    transportReturn_register_two_outputs (C.returns k) (by unfold transportRouteUnit; positivity)
      C.start C.periodic (C.confined k) C.walk C.walk_ends C.walk_on
      (fun e h ↦ C.lower e (C.walk_on e h)) (C.span_unit hv k) ret depth rfl hLevel
  let V := rotateVertex^[C.turn.val]
  let P := Pairing.swapTurns^[C.turn.val]
  have hV : Function.LeftInverse (rotateVertex.symm^[C.turn.val]) V :=
    Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) _
  have hVR : Function.RightInverse (rotateVertex.symm^[C.turn.val]) V :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have hPR : Function.RightInverse (Pairing.swapTurns.symm^[C.turn.val]) P :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply Pairing.swapTurns) _
  let w := (rotateVertex.symm^[C.turn.val]) a.head
  let q₁ := (Pairing.swapTurns.symm^[C.turn.val]) p₁
  let q₂ := (Pairing.swapTurns.symm^[C.turn.val]) p₂
  have hw : V w = a.head := hVR a.head
  have hq₁ : P q₁ = p₁ := hPR p₁
  have hq₂ : P q₂ = p₂ := hPR p₂
  have hfield : C.field a.head = P (ω w) := hw ▸ rotateConfig_apply_iterate _ _ _
  have ht : Periodic ω tag := C.periodic_original
  have hmap := (circuitTrace_rotate_iterate_of_periodic ht C.turn.val).2
  have ha : ∃ d ∈ circuitTrace C.field C.start, d.head = a.head := by
    have hh := List.find?_some hfirst
    obtain ⟨d,hd,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp (of_decide_eq_true hh))
    exact ⟨d,hd,by simpa [Arrival.site,hBase] using hEq⟩
  obtain ⟨a₀,ha₀,hA⟩ := ha
  obtain ⟨a₁,ha₁,rfl⟩ := List.mem_map.mp (hmap ▸ ha₀)
  refine ⟨w,q₁,q₂,base,hfirst,by simpa only [Arrival.site,hBase] using hw.symm,
    fun h ↦ hp₁ (hq₁.symm.trans ((congrArg P h).trans hfield.symm)),
    fun h ↦ hp₂ (hq₂.symm.trans ((congrArg P h).trans hfield.symm)),
    fun h ↦ hne (by rw [← hq₁,← hq₂,h]),⟨a₁,ha₁,hV.injective (by simpa only [iterated_rotatedDart_head,hw] using hA)⟩,?_⟩
  intro y hneY hy
  obtain ⟨d,hd,hdY⟩ := hy
  have hY : ∃ e ∈ circuitTrace C.field C.start, e.head = V y :=
    ⟨(Dart.rotate^[C.turn.val]) d, hmap.symm ▸ List.mem_map_of_mem hd,by rw [iterated_rotatedDart_head,hdY]⟩
  have hne' : V y ≠ a.head := fun h ↦ hneY (hV.injective (h.trans hw.symm))
  have hdist := chartHead_near_dist C hb y ⟨d,hd,hdY⟩
  obtain ⟨h₁,h₂⟩ := hmarked.2.2 (V y) hne' hY
  constructor
  · apply mem_orientedPassageCandidates _ _ _ _ _ C.turn
    rw [rotateConfig_switch_iterate,show (rotateVertex^[C.turn.val]) w = a.head from hw,
      show (Pairing.swapTurns^[C.turn.val]) q₁ = p₁ from hq₁]
    exact mem_transportPassageCandidates r v hv k C.near (V y) hdist _ _ h₁
  · apply mem_orientedPassageCandidates _ _ _ _ _ C.turn
    rw [rotateConfig_switch_iterate,show (rotateVertex^[C.turn.val]) w = a.head from hw,
      show (Pairing.swapTurns^[C.turn.val]) q₂ = p₂ from hq₂]
    exact mem_transportPassageCandidates r v hv k C.near (V y) hdist _ _ h₂

/-- A retained actual return supplies two switches at an unsampled
physical site of the old circuit. The structural output inverses are
registered at every other circuit head in either completion. -/
theorem registerBothRetainedPhysicalOutputs {ι : Type*}
    (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (tile : ι → NominationTile) (S : ℝ) (t : ι ⊕ ι → ℝ) (active : Finset Vertex)
    (k : Fin 256) (ret : (C.returns k).returns)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val]))) :
    ∃ (w : Vertex) (p₁ p₂ : Pairing),
      p₁ ≠ ω w ∧ p₂ ≠ ω w ∧ p₁ ≠ p₂ ∧ (∃ e ∈ circuitTrace ω tag, e.head = w) ∧
      (∀ i, S < t (.inl i) → w ∉ (tile i).sites) ∧
      w ∉ active ∧
      ∀ y, (∃ e ∈ circuitTrace ω tag, e.head = y) → y ∈ active →
        ω ∈ orientedPassageCandidates r v (switch ω w p₁) y ∧
        ω ∈ orientedPassageCandidates r v (switch ω w p₂) y := by
  obtain ⟨w,p₁,p₂,base,hBase,hSite,h₁,h₂,hne,hw,hm⟩ := C.registerBothPhysicalOutputs hb hv k ret
  obtain ⟨_,hSample,hCommon⟩ := Finset.mem_filter.mp hret
  have hTile (i : ι) (hi : S < t (.inl i)) : w ∉ (tile i).sites := by
    intro hh
    exact hSample base hBase i hi (hSite ▸ (mem_iteratedRotateContactTile_sites _ _ _).mpr hh)
  have hActive : w ∉ active := by
    intro ha
    obtain ⟨hReturn,hCircuit⟩ := transportFirstContact_mem ret.val base hBase
    apply hCommon
    refine ⟨base.site,Finset.mem_inter.mpr ⟨?_,hCircuit⟩,?_⟩
    · exact Finset.mem_image.mpr ⟨w,ha,hSite.symm⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨base.dart,List.mem_of_mem_dropLast hReturn,rfl⟩)
  exact ⟨w,p₁,p₂,h₁,h₂,hne,hw,hTile,hActive,
    fun y hy hyA ↦ hm y (fun h ↦ hActive (h ▸ hyA)) hy⟩

end RetainedContactChart

end Lorentz.Transport
