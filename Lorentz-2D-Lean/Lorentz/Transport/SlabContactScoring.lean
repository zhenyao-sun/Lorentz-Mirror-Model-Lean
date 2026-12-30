module

public import Lorentz.Transport.RetainedContactCharges
public import Lorentz.Transport.RetainedSlabReturns
public import Lorentz.Transport.RetainedTraceActive

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Network Network.ExposedWire Network.PhysicalEnergy Function
open scoped Classical

/-- A single finite response envelope covers all physical fields and
active subsets of a fixed cut. The energy graph reads only that cut,
so the bound also applies when the completion includes a padded field. -/
theorem exists_uniform_responseBinScale (inside : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) :
    ∃ B : ℕ, ∀ active : Finset Vertex, active ⊆ inside → ∀ ω : Config,
      ∀ i j : ExposedVertex inside active,
        32 * (1 + responseResistance geo axis ω hweak i j) ≤ responseBinScale B := by
  let keys := Σ record : (inside → Pairing) × ↥inside.powerset,
    ExposedVertex inside record.2.val × ExposedVertex inside record.2.val
  let base : Config := fun _ ↦ .straight
  let score (x : keys) := 32 * (1 + responseResistance geo axis (fill inside base x.1.1) hweak x.2.1 x.2.2)
  let upper := ∑ x : keys, max 0 (score x)
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt upper (show (1 : ℝ) < 2 by norm_num)
  refine ⟨B,?_⟩
  intro active hactive ω i j
  let s : keys := ⟨⟨fun v ↦ ω v,⟨active,Finset.mem_powerset.mpr hactive⟩⟩,(i,j)⟩
  have hagree (x : Vertex) (hx : x ∈ spliceInterior inside active) : ω x = fill inside base s.1.1 x := by
    have hi : x ∈ inside := (Finset.mem_sdiff.mp hx).1
    simp [Exposure.fill,hi,s]
  rw [responseResistance_eq_of_visible hagree]
  have hsum : max 0 (score s) ≤ upper :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ _)
  calc
    _ ≤ _ := (le_max_right _ _).trans hsum
    _ ≤ (2 : ℝ)^B := hB.le
    _ ≤ _ := by unfold responseBinScale; exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Reversing a closed arc at an inactive contact interchanges its
first and last active heads. The last dart of either orientation
returns to the inactive contact and contributes no extra endpoint. -/
theorem ContactActiveEndpoints.reverse {active : Finset Vertex} {L : List Dart} {l r : Vertex}
    (ω : Config) (hfollow : TraceSegment.follows ω L)
    (hfirst : ∃ a, L.head? = some a ∧ a.tail ∉ active)
    (hlast : ∃ a, L.getLast? = some a ∧ a.head ∉ active)
    (hend : ContactActiveEndpoints active L l r) :
    ContactActiveEndpoints active (L.reverse.map Dart.reverse) r l := by
  obtain ⟨lo,hi,hl,hr,hlo,hhi,hbefore,hafter⟩ := hend
  obtain ⟨a,ha,ha₀⟩ := hfirst
  obtain ⟨b,hb,hb₀⟩ := hlast
  let R := L.reverse.map Dart.reverse
  have hlen : R.length = L.length := by simp [R]
  have hsize : 0 < L.length := Nat.zero_lt_of_lt lo.isLt
  have hlastEq : L[L.length - 1]'(by omega) = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb
    exact hb
  have hfirstEq : L[0]'hsize = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsize, Option.some.injEq] at ha
    exact ha
  have hnotLast (i : Fin L.length) (h : (L.get i).head ∈ active) : i.val < L.length - 1 := by
    by_contra! hi'
    have he : i.val = L.length - 1 := by have := i.isLt; omega
    have hd : L.get i = b := (congrArg L.get (Fin.ext he)).trans hlastEq
    exact hb₀ (hd ▸ h)
  have hloLt := hnotLast lo hlo
  have hhiLt := hnotLast hi hhi
  let loR : Fin R.length := ⟨L.length - 2 - hi.val, by rw [hlen]; omega⟩
  let hiR : Fin R.length := ⟨L.length - 2 - lo.val, by rw [hlen]; omega⟩
  have hRdart (k : Fin R.length) :
      R.get k = (L[L.length - 1 - k.val]'(by have := k.isLt; omega)).reverse := by
    change R[k.val] = _
    rw [show R[k.val] = (L.reverse[k.val]'(by simpa [R] using k.isLt)).reverse from List.getElem_map Dart.reverse]
    rw [List.getElem_reverse]
  have hRhead (k : Fin R.length) (hk : k.val < L.length - 1) :
      (R.get k).head = (L[L.length - 2 - k.val]'(by omega)).head := by
    have hstep := (List.isChain_iff_getElem.mp hfollow) (L.length - 2 - k.val) (by omega)
    have he : L.length - 1 - k.val = L.length - 2 - k.val + 1 := by omega
    have hstep' : L[L.length - 1 - k.val]'(by omega) =
        successor ω (L[L.length - 2 - k.val]'(by omega)) :=
      (congrArg L.get (Fin.ext he)).trans hstep.symm
    rw [hRdart, hstep', Dart.head_reverse, successor_tail]
  have hLoR : (R.get loR).head = (L.get hi).head := by
    rw [hRhead loR (by dsimp [loR]; omega)]
    exact congrArg (fun i : Fin L.length ↦ (L.get i).head) (Fin.ext (by dsimp [loR]; omega))
  have hHiR : (R.get hiR).head = (L.get lo).head := by
    rw [hRhead hiR (by dsimp [hiR]; omega)]
    exact congrArg (fun i : Fin L.length ↦ (L.get i).head) (Fin.ext (by dsimp [hiR]; omega))
  change ContactActiveEndpoints active R r l
  refine ⟨loR,hiR,hLoR.trans hr,hHiR.trans hl,hLoR.symm ▸ hhi,hHiR.symm ▸ hlo,?_,?_⟩
  · intro k hk
    have hk' : k.val < L.length - 2 - hi.val := hk
    rw [hRhead k (by omega)]
    exact hafter ⟨_,by omega⟩ (by change hi.val < L.length - 2 - k.val; omega)
  · intro k hk
    have hk' : L.length - 2 - lo.val < k.val := hk
    by_cases h : k.val < L.length - 1
    · rw [hRhead k h]
      exact hbefore ⟨_,by omega⟩ (by change L.length - 2 - k.val < lo.val; omega)
    · have hkLen := k.isLt
      have he : L.length - 1 - k.val = 0 := by omega
      have hD : L[L.length - 1 - k.val]'(by omega) = a := (congrArg L.get (Fin.ext he)).trans hfirstEq
      rw [hRdart,hD,Dart.head_reverse]
      exact ha₀

namespace RetainedContactChart.SlabContact

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}
variable {C : RetainedContactChart ω tag mark r v} {k : Fin 256} {ret : (C.returns k).returns}
variable {inside active : Finset Vertex}

/-- Physical forms of the three sections at this contact. The first
and last circuit darts have their inactive contact as common end. -/
theorem physicalSections (U : SlabContact C k ret) :
    let ψ := turnDartEquiv C.turn.val
    let a := ψ.symm U.returnDart
    let b := ψ.symm U.circuitDart
    let mid := U.middle.map ψ.symm
    U.physicalPrefix = U.pre.map ψ.symm ++ [a] ∧
    U.physicalSuffix = successor ω a :: U.post.map ψ.symm ∧
    U.physicalCircuit = (successor ω b :: mid) ++ [b] ∧
    b.head = a.head ∧ a.head = U.physicalSite := by
  intro ψ a b mid
  have hrot (d : Dart) : ψ.symm (successor C.field d) = successor ω (ψ.symm d) := by
    apply ψ.injective
    have h := (rotate_successor_iterate C.turn.val 1 ω (ψ.symm d)).symm
    rw [iterate_one,iterate_one] at h
    change ψ (successor ω (ψ.symm d)) = successor C.field (ψ (ψ.symm d)) at h
    rw [Equiv.apply_symm_apply] at h
    simpa only [Equiv.apply_symm_apply] using h.symm
  have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  refine ⟨by simp [physicalPrefix,a,ψ],by simp [physicalSuffix,hrot,a,ψ],?_,?_,?_⟩
  · unfold physicalCircuit mid b
    rw [List.map_append,List.map_cons,List.map_cons,List.map_nil,hrot]
  · apply rotateVertex.injective.iterate C.turn.val
    rw [← iterated_rotatedDart_head,← iterated_rotatedDart_head]
    change (ψ b).head = (ψ a).head
    rw [ψ.apply_symm_apply,ψ.apply_symm_apply,U.same_head]
  · apply rotateVertex.injective.iterate C.turn.val
    rw [← iterated_rotatedDart_head]
    change (ψ a).head = (rotateVertex^[C.turn.val]) U.physicalSite
    rw [ψ.apply_symm_apply]
    exact (hV _).symm

/-- The actual clock retention test excludes the physical insertion
site and every common active arrival with the old return. -/
theorem physicalRetainedMask {ι : Type*} (U : SlabContact C k ret) (tile : ι → NominationTile)
    (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val]))) :
    U.physicalSite ∉ active ∧
    (∀ i, S < t (.inl i) → U.physicalSite ∉ (tile i).sites) ∧
    (∀ e ∈ U.physicalCircuit, e.head ∈ active →
      ∀ f ∈ U.physicalPrefix ++ U.physicalSuffix, f.head ≠ e.head) := by
  obtain ⟨_,hmask,hCommon⟩ := Finset.mem_filter.mp hret
  let V := rotateVertex^[C.turn.val]
  let ψ := turnDartEquiv C.turn.val
  have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) V :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have hBase : U.base.site = V U.physicalSite := by
    change U.base.dart.head = V U.physicalSite
    rw [U.base_eq]
    exact (hV _).symm
  refine ⟨?_,?_,?_⟩
  · intro hx
    obtain ⟨hr,hc⟩ := transportFirstContact_mem ret.val U.base U.firstContact
    exact hCommon ⟨U.base.site,Finset.mem_inter.mpr ⟨hBase ▸ Finset.mem_image_of_mem _ hx,hc⟩,
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_mem_dropLast hr))⟩
  · intro i hi h
    exact hmask U.base U.firstContact i hi (hBase ▸ (mem_iteratedRotateContactTile_sites _ _ _).mpr h)
  · intro e he ha f hf hfe
    obtain ⟨d,hd,hde⟩ := List.mem_map.mp he
    have hdHead : d.head = V e.head := by
      change d.head = (rotateVertex^[C.turn.val]) e.head
      rw [← iterated_rotatedDart_head,← turnDartEquiv_apply,← hde,ψ.apply_symm_apply]
    have hf' : f ∈ (U.slabStub.val.trace C.field).map ψ.symm := by
      rw [U.old_split,List.map_append]
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hf
        refine List.mem_append.mpr ?_
        rcases List.mem_append.mp hg with hg | hg
        · exact Or.inl (List.mem_map.mpr ⟨g,hg,hgf⟩)
        · exact Or.inr (List.mem_map.mpr ⟨g,List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hg)),hgf⟩)
      · obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hf
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g,List.mem_cons_of_mem _ hg,hgf⟩))
    obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hf'
    have hgHead : g.head = V f.head := by
      change g.head = (rotateVertex^[C.turn.val]) f.head
      rw [← iterated_rotatedDart_head,← turnDartEquiv_apply,← hgf,ψ.apply_symm_apply]
    have hdg : d.head = g.head := by rw [hdHead,hgHead,hfe]
    rw [U.old_trace] at hg
    exact hCommon ⟨d.head,Finset.mem_inter.mpr ⟨hdHead ▸ Finset.mem_image_of_mem _ ha,
        List.mem_toFinset.mpr (List.mem_map_of_mem (U.actual_circuit d hd))⟩,
      hdg ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hg)⟩

/-- The old circuit's actual active arrivals remain distinct and fit
the cap in both recorded directions. Both orientations avoid the
active vertices already observed in either outside portion. -/
theorem physicalActiveGaps {ι : Type*} (U : SlabContact C k ret) (tile : ι → NominationTile)
    (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (hunique : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (cap : ℕ) (hcap : (circuitActiveHeads active (circuitTrace ω tag)).length ≤ cap) :
    let L := U.physicalCircuit
    let R := L.reverse.map Dart.reverse
    let post := U.physicalSuffix.reverse.map Dart.reverse
    (∀ P ∈ ({L,R} : Finset (List Dart)),
      ((activeArrivals active P).map Dart.head).Nodup ∧ (activeArrivals active P).length ≤ cap ∧
      (∀ d ∈ activeArrivals active P, d.head ∉ ((activeArrivals active U.physicalPrefix).map Dart.head).toFinset) ∧
      (∀ d ∈ activeArrivals active P, d.head ∉ ((activeArrivals active post).map Dart.head).toFinset)) := by
  intro L R post
  obtain ⟨hx,_,havoid⟩ := U.physicalRetainedMask tile S t hret
  obtain ⟨_,_,hL,hsite,hsite'⟩ := U.physicalSections
  obtain ⟨hb₀,htrace⟩ := U.physicalCircuit_eq_circuitTrace
  obtain ⟨_,_,hm,hf⟩ := circuitTrace_after_contact C.periodic_original hb₀
  have hfollow : TraceSegment.follows ω L := by
    change TraceSegment.follows ω U.physicalCircuit
    rw [htrace]
    exact (List.isChain_append.mp hf).1
  have hperm : L.Perm (circuitTrace ω tag) := by
    change U.physicalCircuit.Perm _
    rw [htrace]
    exact (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (circuitTrace_bond_nodup _ _))
      (List.Nodup.of_map _ (circuitTrace_bond_nodup _ _))).mpr hm
  have hActiveL : (circuitActiveHeads active L).Perm (circuitActiveHeads active (circuitTrace ω tag)) :=
    (hperm.map Dart.head).filter (fun x ↦ decide (x ∈ active))
  have hR : circuitActiveHeads active R = (circuitActiveHeads active L).reverse := by
    change circuitActiveHeads active (U.physicalCircuit.reverse.map Dart.reverse) =
      (circuitActiveHeads active U.physicalCircuit).reverse
    rw [hL]
    change TraceSegment.follows ω U.physicalCircuit at hfollow
    rw [hL] at hfollow
    exact reversedContactCycle_activeHeads _ _ _ _ (by rwa [hsite,hsite']) hfollow
  obtain ⟨st,_,hOld⟩ := U.physicalOldTrace
  intro P hP
  have hMem (x : Vertex) : x ∈ circuitActiveHeads active P ↔ x ∈ circuitActiveHeads active L := by
    rcases Finset.mem_insert.mp hP with rfl | hP'
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hP'
      rw [hR,List.mem_reverse]
  have hCounts : (circuitActiveHeads active P).Nodup ∧ (circuitActiveHeads active P).length ≤ cap := by
    have hCountsL : (circuitActiveHeads active L).Nodup ∧ (circuitActiveHeads active L).length ≤ cap :=
      ⟨hActiveL.nodup_iff.mpr hunique,hActiveL.length_eq.trans_le hcap⟩
    rcases Finset.mem_insert.mp hP with rfl | hP'
    · exact hCountsL
    · obtain rfl := Finset.mem_singleton.mp hP'
      simpa only [hR,List.nodup_reverse,List.length_reverse] using hCountsL
  have hlen : (activeArrivals active P).length = (circuitActiveHeads active P).length := by
    rw [← map_activeArrivals_eq_circuitActiveHeads,List.length_map]
  refine ⟨(map_activeArrivals_eq_circuitActiveHeads active P).symm ▸ hCounts.1,hlen.trans_le hCounts.2,?_,?_⟩
  · intro d hd h
    obtain ⟨f,hf,hfd⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hD : d.head ∈ circuitActiveHeads active P := by
      rw [← map_activeArrivals_eq_circuitActiveHeads]
      exact List.mem_map_of_mem hd
    obtain ⟨hA,e,he,hed⟩ := mem_circuitActiveHeads.mp ((hMem _).mp hD)
    exact havoid e he (hed.symm ▸ hA) f (List.mem_append_left _ (activeArrivals_mem.mp hf).1) (hfd.trans hed.symm)
  · intro d hd h
    obtain ⟨f,hf,hfd⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (activeArrivals_mem.mp hf).1
    have hgd : g.tail = d.head := by simpa only [Dart.head_reverse] using hfd
    have hD : d.head ∈ circuitActiveHeads active P := by
      rw [← map_activeArrivals_eq_circuitActiveHeads]
      exact List.mem_map_of_mem hd
    obtain ⟨hA,e,he,hed⟩ := mem_circuitActiveHeads.mp ((hMem _).mp hD)
    have hgC := U.physicalCircuit_contained hb hv e he
    have hgTail : g.tail ∈ orientedDepthSlab r v C.turn k (C.row k) := hgd ▸ (hed ▸ hgC.2.1)
    have hGold : g ∈ st.trace ω := hOld ▸ List.mem_append_right _ (List.mem_reverse.mp hg)
    obtain ⟨f,hf,hfg⟩ := terminalTrace_head_of_inside_tail st ω hGold hgTail
    exact havoid e he (hed.symm ▸ hA) f (hOld ▸ hf) (hfg.trans (hgd.trans hed.symm))

private theorem depthStraddles_reverse (depth : CutLine) (e : Dart) :
    depth.Straddles e.reverse ↔ depth.Straddles e := by
  unfold CutLine.Straddles
  rw [Dart.head_reverse,show e.reverse.tail = e.head by rfl]
  exact or_comm

set_option maxHeartbeats 600000 in
/-- In either physical switch, the two registered depth-stub scores
pay the actual voltage gap between the first and last active arrivals
of that insertion, with one additional marked-star term. -/
theorem physicalVoltageGap {ι : Type*} (U : SlabContact C k ret) (tile : ι → NominationTile)
    (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (hin : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (hunique : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (cap : ℕ)
    (hcap : (circuitActiveHeads active (circuitTrace ω tag)).length ≤ cap)
    (region : Set Point) (hregion : ∀ e ∈ circuitTrace ω tag, ∀ z ∈ Set.Icc (0 : ℝ) 1, e.point z ∈ region)
    (l r' : Active inside active)
    (hend : ContactActiveEndpoints active U.physicalCircuit l.val r'.val)
    (st : CutStub (orientedDepthSlab r v C.turn k (C.row k)))
    (dir : Bool)
    (htrace : let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
              let P := if dir then U.physicalCircuit.reverse.map Dart.reverse else U.physicalCircuit
              st.trace η = U.physicalPrefix ++ P ++ U.physicalSuffix) :
    let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
    let depth := orientedSlabDepth v C.turn k (C.row k)
    let u := minimizer (inside := inside) (active := active) geo axis η
    (u (.inl (.inl l)) - u (.inl (.inl r'))) ^ 2 ≤
      3 * (completedDepthStubScore inside active geo axis st depth region cap η +
        completedDepthStubScore inside active geo axis (reverseStub st η) depth region cap η +
        ∑ y ∈ contactArcHeads inside active (circuitTrace ω tag), activeStar η u y) := by
  intro η depth u
  let L := U.physicalCircuit
  let R := L.reverse.map Dart.reverse
  let P := if dir then R else L
  have hP : P ∈ ({L,R} : Finset (List Dart)) := by cases dir <;> simp [P]
  have hrevP : P.reverse.map Dart.reverse ∈ ({L,R} : Finset (List Dart)) := by
    cases dir <;> simp [P,R,List.map_reverse,List.map_map,Function.comp_def,Dart.reverse_reverse]
  obtain ⟨hN,hLen,hDisL,_⟩ := U.physicalActiveGaps tile S t hret hb hv hunique cap hcap P hP
  obtain ⟨hNR,hLenR,_,hDisR⟩ := U.physicalActiveGaps tile S t hret hb hv hunique cap hcap _ hrevP
  have htrace' : st.trace η = U.physicalPrefix ++ P ++ U.physicalSuffix := htrace
  have hfollow : TraceSegment.follows η P := by
    have h := st.trace_follows η
    rw [htrace'] at h
    exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
  obtain ⟨hPre,hPost,hDeep⟩ := U.physicalDepthCrossing
  have hcross : ∃ d ∈ P, depth.Straddles d := by
    obtain ⟨d,hd,hs⟩ := hDeep
    cases dir
    · exact ⟨d,hd,hs⟩
    · exact ⟨d.reverse,List.mem_map_of_mem (List.mem_reverse.mpr hd),(depthStraddles_reverse _ _).mpr hs⟩
  have hmem (e : Dart) (he : e ∈ P) : ∃ d ∈ L, e = d ∨ e = d.reverse := by
    cases dir
    · exact ⟨e,he,Or.inl rfl⟩
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      exact ⟨d,List.mem_reverse.mp hd,Or.inr rfl⟩
  have hInside (e : Dart) (he : e ∈ P) :
      e.head ∈ inside ∩ orientedDepthSlab r v C.turn k (C.row k) ∧
      e.tail ∈ inside ∩ orientedDepthSlab r v C.turn k (C.row k) := by
    obtain ⟨d,hd,heq | heq⟩ := hmem e he
    · subst e
      obtain ⟨hD,hH,hT⟩ := U.physicalCircuit_contained hb hv d hd
      exact ⟨Finset.mem_inter.mpr ⟨(hin d hD).1,hH⟩,Finset.mem_inter.mpr ⟨(hin d hD).2,hT⟩⟩
    · subst e
      rw [Dart.head_reverse,show d.reverse.tail = d.head by rfl]
      obtain ⟨hD,hH,hT⟩ := U.physicalCircuit_contained hb hv d hd
      exact ⟨Finset.mem_inter.mpr ⟨(hin d hD).2,hT⟩,Finset.mem_inter.mpr ⟨(hin d hD).1,hH⟩⟩
  have hReg (e : Dart) (he : e ∈ P) (hs : depth.Straddles e) :
      ∃ z ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (e.point z) = depth.level ∧ e.point z ∈ region := by
    obtain ⟨z,hz,hcross⟩ := (depth.straddles_iff_exists_crossing e).mp hs
    refine ⟨z,hz,hcross,?_⟩
    obtain ⟨d,hd,heq | heq⟩ := hmem e he
    · subst e
      exact hregion d (U.physicalCircuit_contained hb hv d hd).1 z ⟨hz.1.le,hz.2.le⟩
    · subst e
      rw [← show 1 - (1 - z) = z by ring, Dart.point_reverse]
      exact hregion d (U.physicalCircuit_contained hb hv d hd).1 _ ⟨by linarith [hz.2],by linarith [hz.1]⟩
  let left := if dir then r' else l
  let right := if dir then l else r'
  have hends : ContactActiveEndpoints active P left.val right.val := by
    cases dir
    · exact hend
    · obtain ⟨_,_,hL,hsite,hsite'⟩ := U.physicalSections
      obtain ⟨hb₀,ht⟩ := U.physicalCircuit_eq_circuitTrace
      obtain ⟨_,_,_,hf⟩ := circuitTrace_after_contact C.periodic_original hb₀
      have hfollowOld : TraceSegment.follows ω L := by change TraceSegment.follows ω U.physicalCircuit; rw [ht]; exact (List.isChain_append.mp hf).1
      have hn := (U.physicalRetainedMask tile S t hret).1
      apply ContactActiveEndpoints.reverse ω hfollowOld _ _ hend
      · refine ⟨successor ω ((turnDartEquiv C.turn.val).symm U.circuitDart),?_,?_⟩
        · change U.physicalCircuit.head? = _
          rw [hL]
          rfl
        · rw [successor_tail,hsite,hsite']
          exact hn
      · refine ⟨(turnDartEquiv C.turn.val).symm U.circuitDart,?_,?_⟩
        · change U.physicalCircuit.getLast? = _
          rw [hL]
          exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
        · rw [hsite,hsite']
          exact hn
  have hHead (y : Active inside active) (hy : y ∈ contactArcHeads inside active P) :
      y ∈ contactArcHeads inside active (circuitTrace ω tag) := by
    obtain ⟨e,he,hy⟩ := (contactArcHeads_mem_iff P y).mp hy
    obtain ⟨d,hd,heq | heq⟩ := hmem e he
    · subst e
      exact (contactArcHeads_mem_iff _ _).mpr ⟨d,(U.physicalCircuit_contained hb hv d hd).1,hy⟩
    · subst e
      exact (contactArcHeads_mem_iff _ _).mpr (circuitTrace_head_of_incident C.periodic_original
        ⟨d,(U.physicalCircuit_contained hb hv d hd).1,Or.inl (by simpa only [Dart.head_reverse] using hy)⟩)
  obtain ⟨lo,hi,hlo,hhi,hloA,hhiA,hbefore,hafter⟩ := hends
  have hp : 0 < P.length := Nat.zero_lt_of_lt lo.isLt
  let first := P[0]'hp
  have hf : P.head? = some first := by rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hp]
  have hg := completedDepth_gap_le_registered_scores st depth region geo axis η cap _ P _ first
    htrace' hf hfollow hPre hPost hcross hReg hInside hDisL hDisR hN hNR hLen hLenR lo hi hloA hhiA hbefore hafter
  dsimp only at hg
  have heLeft : (⟨(P.get lo).head,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hInside _ (List.get_mem _ _)).1).1,hloA⟩⟩ :
      Active inside active) = left := Subtype.ext hlo
  have heRight : (⟨(P.get hi).head,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hInside _ (List.get_mem _ _)).1).1,hhiA⟩⟩ :
      Active inside active) = right := Subtype.ext hhi
  rw [heLeft,heRight] at hg
  have hsq : (u (.inl (.inl left)) - u (.inl (.inl right))) ^ 2 =
      (u (.inl (.inl l)) - u (.inl (.inl r'))) ^ 2 := by cases dir <;> simp only [left,right,Bool.false_eq_true,if_false,if_true] <;> ring
  change (u (.inl (.inl left)) - u (.inl (.inl right))) ^ 2 ≤ _ at hg
  rw [hsq] at hg
  apply hg.trans
  gcongr
  · intro y _ _
    unfold activeStar stepSq
    positivity
  · exact hHead

set_option maxHeartbeats 950000 in
/-- The same physical completed fields pay the original star charge.
The open case uses each output's fixed inward depth scores and stops
its electrical response at the corresponding physical endpoints. -/
theorem physicalTwoOutputCharge {ι : Type*} (U : SlabContact C k ret) (tile : ι → NominationTile)
    (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (hin : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (hunique : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (hpositive : 0 < (circuitActiveHeads active (circuitTrace ω tag)).length)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (cap : ℕ) (hcap : (circuitActiveHeads active (circuitTrace ω tag)).length ≤ cap)
    (region : Set Point) (hregion : ∀ e ∈ circuitTrace ω tag, ∀ z ∈ Set.Icc (0 : ℝ) 1, e.point z ∈ region)
    (B : ℕ) (hB : ∀ (dir : Bool) (i j : ExposedVertex inside active),
      let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
      32 * (1 + responseResistance geo axis η hweak i j) ≤ responseBinScale B) :
    let depth := orientedSlabDepth v C.turn k (C.row k)
    let η₁ := switch ω U.physicalSite (physicalPairing (C := C) U.pairing₁)
    let η₂ := switch ω U.physicalSite (physicalPairing (C := C) U.pairing₂)
    let P := contactArcHeads inside active (circuitTrace ω tag)
    let stars (η : Config) := ∑ y ∈ P, activeStar η (minimizer geo axis η) y
    let stubs (η : Config) (st : CutStub (orientedDepthSlab r v C.turn k (C.row k))) :=
      completedDepthStubScore inside active geo axis st depth region cap η +
        completedDepthStubScore inside active geo axis (reverseStub st η) depth region cap η
    let heads (η : Config) := ∑ y ∈ P, completedResponseHeadScore inside active geo axis hweak cap B η y.val
    ∃ st : CutStub (orientedDepthSlab r v C.turn k (C.row k)),
      (turnDartEquiv C.turn.val) st.dart = U.slabStub.val.dart ∧
      stars ω ≤ 10624608 * (stars η₁ + stars η₂ + stubs η₁ st + stubs η₂ st + heads η₁ + heads η₂) := by
  intro depth η₁ η₂ P stars stubs heads
  let ψ := turnDartEquiv C.turn.val
  let a := ψ.symm U.returnDart
  let b := ψ.symm U.circuitDart
  let pair₁ := physicalPairing (C := C) U.pairing₁
  let pair₂ := physicalPairing (C := C) U.pairing₂
  obtain ⟨st,hs,hb₀,ha,ha',hsame,hsite,hDis⟩ := U.physicalOldContact hb hv
  obtain ⟨st',hs',_,ht₁,ht₂⟩ := U.physicalThreeTraces
  have heq : st' = st := by
    cases st
    cases st'
    congr 1
    exact ψ.injective (hs'.trans hs.symm)
  subst st'
  obtain ⟨hR,_,_⟩ := U.physicalRetainedMask tile S t hret
  have hw : b.head = U.physicalSite := hsame.trans hsite
  have hx : b.head ∉ active := hw.symm ▸ hR
  let c₁ := (ω b.head).mate b.direction.opposite
  let c₂ := a.direction.opposite
  have hind (e : Dart) (he : e ∈ circuitTrace ω tag) := (hin e he).1
  obtain ⟨_,_,_,hne,hsep,_⟩ := retainedCircuit_rotated_arc (active := active)
    ω tag C.periodic_original st b a hb₀ ha ha' hsame hind hDis hunique hpositive
  let p₁ := contactPairingAt (ω b.head) c₁ c₂ 1
  let p₂ := contactPairingAt (ω b.head) c₁ c₂ 2
  have hAlt : p₁ ≠ ω b.head ∧ p₂ ≠ ω b.head ∧ p₁ ≠ p₂ :=
    contactPairingAt_alt _ _ _ hne hsep
  have hp₁ : pair₁ ≠ ω b.head := by simpa only [hw] using U.physicalPairing_ne_old _ U.different₁
  have hp₂ : pair₂ ≠ ω b.head := by simpa only [hw] using U.physicalPairing_ne_old _ U.different₂
  have hp : pair₁ ≠ pair₂ := fun h ↦ U.two_distinct ((Pairing.swapTurns.symm.injective.iterate C.turn.val) h)
  have hpairs : (p₁ = pair₁ ∧ p₂ = pair₂) ∨ (p₁ = pair₂ ∧ p₂ = pair₁) := by
    rcases other_pairing_cases _ pair₁ pair₂ p₁ hp₁ hp₂ hp hAlt.1 with h | h
    · exact Or.inl ⟨h,(other_pairing_cases _ _ _ _ hp₁ hp₂ hp hAlt.2.1).resolve_left
        (fun hh ↦ hAlt.2.2 (h.trans hh.symm))⟩
    · exact Or.inr ⟨h,(other_pairing_cases _ _ _ _ hp₁ hp₂ hp hAlt.2.1).resolve_right
        (fun hh ↦ hAlt.2.2 (h.trans hh.symm))⟩
  have hcharge := retainedCircuit_physical_charges geo axis ω tag C.periodic_original hweak
    st b a hb₀ ha ha' hsame hind hDis hunique hpositive hx
  dsimp only at hcharge
  let out₁ := switch ω b.head p₁
  let out₂ := switch ω b.head p₂
  have hOutputs : (out₁ = η₁ ∧ out₂ = η₂) ∨ (out₁ = η₂ ∧ out₂ = η₁) := by
    rcases hpairs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨by unfold out₁ η₁; rw [h₁,hw],by unfold out₂ η₂; rw [h₂,hw]⟩
    · exact Or.inr ⟨by unfold out₁ η₂; rw [h₁,hw],by unfold out₂ η₁; rw [h₂,hw]⟩
  have hstar (η : Config) : 0 ≤ stars η := by
    unfold stars
    exact Finset.sum_nonneg fun y _ ↦ by unfold activeStar stepSq; positivity
  have hstubs (η : Config) : 0 ≤ stubs η st :=
    add_nonneg (completedDepthStubScore_nonneg ..) (completedDepthStubScore_nonneg ..)
  have hheads (η : Config) : 0 ≤ heads η :=
    Finset.sum_nonneg fun y _ ↦ completedResponseHeadScore_nonneg _ _ _ _ _ _ _ _ _
  refine ⟨st,hs,?_⟩
  rcases hcharge with hclosed | hopen
  · change stars ω = stars out₁ at hclosed
    rcases hOutputs with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;> rw [h₁] at hclosed <;>
      linarith only [hclosed,hstar η₁,hstar η₂,hstubs η₁,hstubs η₂,hheads η₁,hheads η₂]
  · obtain ⟨arc₁,arc₂,l,r',Y,hL,hR,hY,hLen₁,hLen₂,h₁L,h₁R,h₂L,h₂R,hEnd,hFold₁,hFold₂,hCost⟩ := hopen
    have hEnd' : ContactActiveEndpoints active U.physicalCircuit l.val r'.val :=
      U.physicalCircuit_eq_circuitTrace.2.symm ▸ hEnd
    have hGap (dir : Bool) : let η := if dir then η₂ else η₁
        let u := minimizer (inside := inside) (active := active) geo axis η
        (u (.inl (.inl l)) - u (.inl (.inl r'))) ^ 2 ≤ 3 * (stubs η st + stars η) := by
      cases dir
      · exact U.physicalVoltageGap tile S t hret hb hv hin hunique geo axis cap hcap region hregion l r' hEnd' st false ht₁
      · exact U.physicalVoltageGap tile S t hret hb hv hin hunique geo axis cap hcap region hregion l r' hEnd' st true ht₂
    have hB' (i j : ExposedVertex inside active) (η : Config) (h : η = η₁ ∨ η = η₂) :
        32 * (1 + responseResistance geo axis η hweak i j) ≤ responseBinScale B := by
      rcases h with rfl | rfl
      · exact hB false i j
      · exact hB true i j
    have hPay (η : Config) (arc : PhysicalResponseArc (inside := inside) (active := active) η (completionColors η))
        (hη : η = η₁ ∨ η = η₂) (hAL : (ExposedWire.exterior η).arrive arc.left = .inl l)
        (hAR : (ExposedWire.exterior η).arrive arc.right = .inl r')
        (hlen : arc.length + 1 = (circuitActiveHeads active (circuitTrace ω tag)).length)
        (hFold : ContactArcFoldWitness geo axis η hweak arc Y) :
        physicalArcResponse geo axis η hweak arc Y ≤ 2 * heads η := by
      have hLeft := hFold arc.left (Finset.mem_insert_self _ _)
      have hRight := hFold arc.right (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hWitness := hLeft
      obtain ⟨i,_,hi⟩ := hWitness
      have hUpper := hi.trans (hB' _ _ _ hη)
      have hLen : arc.length ≤ cap + 1 := by omega
      have hpay := physicalArcResponse_le_completedHeads geo axis η hweak cap B arc l r' hAL hAR hY hUpper hLen hLeft hRight
      have hOne (y : Active inside active) (hy : y ∈ P) :
          completedResponseHeadScore inside active geo axis hweak cap B η y.val ≤ heads η :=
        Finset.single_le_sum (fun _ _ ↦ completedResponseHeadScore_nonneg ..) hy
      exact hpay.trans (by linarith only [hOne l hL,hOne r' hR])
    have hr₁ := hPay out₁ arc₁ (hOutputs.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)) h₁L h₁R hLen₁ hFold₁
    have hr₂ := hPay out₂ arc₂ (hOutputs.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)) h₂L h₂R hLen₂ hFold₂
    have hBound : stars ω ≤ 2656152 *
        (contactArcStarGap geo axis out₁ P l r' + contactArcStarGap geo axis out₂ P l r' + 2 * heads out₁ + 2 * heads out₂) :=
      hCost.trans (by linarith only [hr₁,hr₂])
    have hg₁ := hGap false
    have hg₂ := hGap true
    change (minimizer geo axis η₁ (.inl (.inl l)) - minimizer geo axis η₁ (.inl (.inl r'))) ^ 2 ≤
      3 * (stubs η₁ st + stars η₁) at hg₁
    change (minimizer geo axis η₂ (.inl (.inl l)) - minimizer geo axis η₂ (.inl (.inl r'))) ^ 2 ≤
      3 * (stubs η₂ st + stars η₂) at hg₂
    rcases hOutputs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hBound <;>
      unfold contactArcStarGap at hBound <;>
      linarith only [hBound,hg₁,hg₂,hstubs η₁,hstubs η₂,hheads η₁,hheads η₂]

/-- The canonical physical inward stub for a registered retained
return. It is the same in both output fields. -/
noncomputable def physicalScoringStub (U : SlabContact C k ret) :
    CutStub (orientedDepthSlab r v C.turn k (C.row k)) :=
  U.physicalThreeTraces.choose

theorem physicalScoringStub_dart (U : SlabContact C k ret) :
    (turnDartEquiv C.turn.val) U.physicalScoringStub.dart = U.slabStub.val.dart :=
  U.physicalThreeTraces.choose_spec.1

/-- The charge recorded at one actual physical switched output. -/
noncomputable def outputScore (U : SlabContact C k ret) (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (cap B : ℕ) (region : Set Point) (dir : Bool) : ℝ :=
  let depth := orientedSlabDepth v C.turn k (C.row k)
  let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
  let P := contactArcHeads inside active (circuitTrace ω tag)
  let st := U.physicalScoringStub
  (∑ y ∈ P, activeStar η (minimizer geo axis η) y) +
    (completedDepthStubScore inside active geo axis st depth region cap η +
      completedDepthStubScore inside active geo axis (reverseStub st η) depth region cap η) +
    ∑ y ∈ P, completedResponseHeadScore inside active geo axis hweak cap B η y.val

end RetainedContactChart.SlabContact

namespace RetainedContactChart

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ} {inside active : Finset Vertex}

/-- Averaging over the real retained returns pays the input circuit
with its two completed-output lists. The contacts in the sum have
distinct physical switch sites. -/
theorem retainedCircuitCharge_average {ι : Type*} (C : RetainedContactChart ω tag mark r v)
    (tile : ι → NominationTile) (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (hin : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (hunique : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (hpositive : 0 < (circuitActiveHeads active (circuitTrace ω tag)).length)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (cap : ℕ) (hcap : (circuitActiveHeads active (circuitTrace ω tag)).length ≤ cap)
    (region : Set Point) (hregion : ∀ e ∈ circuitTrace ω tag, ∀ z ∈ Set.Icc (0 : ℝ) 1, e.point z ∈ region)
    (B : ℕ) (hB : ∀ η : Config, ∀ i j : ExposedVertex inside active,
      32 * (1 + responseResistance geo axis η hweak i j) ≤ responseBinScale B)
    (k : Fin 256) (m : ℝ)
    (hm : m/4 ≤ ((C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val]))).card : ℝ)) :
    let returns := C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val]))
    let U (ret : (C.returns k).returns) := Classical.choice (C.exists_slabContact hb hv k ret)
    let stars := ∑ y ∈ contactArcHeads inside active (circuitTrace ω tag), activeStar ω (minimizer geo axis ω) y
    Set.InjOn (fun ret ↦ (U ret).physicalSite) returns ∧
    m * stars ≤ 42498432 * ∑ ret ∈ returns,
      ((U ret).outputScore inside active geo axis hweak cap B region false +
        (U ret).outputScore inside active geo axis hweak cap B region true) := by
  intro returns U stars
  refine ⟨(fun a _ b _ h ↦ (U a).return_eq_of_physicalSite_eq (U b) h),?_⟩
  have hNonneg : 0 ≤ stars := Finset.sum_nonneg fun _ _ ↦ by unfold activeStar stepSq; positivity
  have hEach (ret) (hr : ret ∈ returns) :
      stars ≤ 10624608 * ((U ret).outputScore inside active geo axis hweak cap B region false +
        (U ret).outputScore inside active geo axis hweak cap B region true) := by
    obtain ⟨st,hst,h⟩ := (U ret).physicalTwoOutputCharge tile S t hr hb hv hin hunique hpositive
      geo axis hweak cap hcap region hregion B (fun dir i j ↦ hB _ i j)
    have he : st = (U ret).physicalScoringStub := by
      have h' := (U ret).physicalScoringStub_dart
      generalize (U ret).physicalScoringStub = ss at h' ⊢
      cases st
      cases ss
      congr 1
      exact (turnDartEquiv C.turn.val).injective (hst.trans h'.symm)
    subst st
    simp only [SlabContact.outputScore,Bool.false_eq_true,ite_false,ite_true]
    dsimp only at h
    linarith only [h]
  have hSum := Finset.sum_le_sum hEach
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hSum
  have hcard := mul_le_mul_of_nonneg_right hm hNonneg
  linarith only [hcard,hSum]

end RetainedContactChart

end Lorentz.Transport
