module

public import Lorentz.Transport.RetainedDepthGap

@[expose] public section

namespace Lorentz.Transport

open Function Exposure Surgery Geometry Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem depthFindIdx_le_of_crossing (depth : CutLine) (L : List Dart)
    (k : Fin L.length) (hk : depth.Straddles (L.get k)) :
    L.findIdx (fun d ↦ decide (depth.Straddles d)) ≤ k.val := by
  by_contra! h
  have hn := List.not_of_lt_findIdx (p := fun d ↦ decide (depth.Straddles d)) h
  have htrue : decide (depth.Straddles L[k.val]) = true := decide_eq_true hk
  rw [htrue] at hn
  contradiction

private theorem depthDrop_findIndex (depth : CutLine) (L : List Dart) :
    L.dropWhile (fun d ↦ !decide (depth.Straddles d)) =
      L.drop (L.findIdx fun d ↦ decide (depth.Straddles d)) := by
  rw [List.dropWhile_eq_drop_findIdx_not]
  simp

private theorem physicalForward_nextOrderedHead (base η : Config)
    (hfield : ∀ x ∈ spliceInterior inside active, base x = η x)
    (e : Dart) (he : e.head ∈ inside ∩ active)
    (k : ℕ) (hbefore : ∀ j < k, ((successor η)^[j+1] e).head ∈ spliceInterior inside active)
    (hn : ((successor η)^[k+1] e).head ∈ inside ∩ active) :
    actualForward base (depthIncomingIncidence base e he) (completionColors η (.inl ⟨e.head,he⟩)) =
      depthIncomingIncidence base ((successor η)^[k+1] e) hn := by
  have h := congrArg TraceNetwork.State.dart
    (depthIncomingIncidence_step_eq_of_next_active base η hfield e he ∅ (Finset.notMem_empty _) k hbefore hn)
  have hf : (portTrace base).trace.freshHead ⟨depthIncomingIncidence base e he,∅⟩ = some (.inl ⟨e.head,he⟩) := by
    simp [TraceNetwork.freshHead, portTrace, activeHead, depthIncomingIncidence_arrive base e he]
  simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim] at h
  change actualForward base (depthIncomingIncidence base e he) (completionColors η (.inl ⟨e.head,he⟩)) = _ at h
  exact h

/-- The first and last physical depth crossings determine the two split
ranks of the ordered active visits. The only step between the lists,
when their ranks coincide, is one actual ordinary wire. -/
theorem retainedDepth_ranks_and_wire {cut : Finset Vertex} (stub : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (cap : ℕ) (L : List Dart) (first : Dart)
    (hfirst : L.head? = some first)
    (hfollow : TraceSegment.follows (fill (inside ∩ active) base x) L)
    (hinside : ∀ f ∈ L, f.head ∈ inside)
    (hcross : ∃ d ∈ L, depth.Straddles d)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ k : Fin L.length, k < lo → (L.get k).head ∉ active)
    (hafter : ∀ k : Fin L.length, hi < k → (L.get k).head ∉ active)
    (hleft : let η := fill (inside ∩ active) base x
      List.IsPrefix (activeArrivals active (L.dropWhile fun d ↦ !decide (depth.Straddles d)))
        (depthFreshHeads depth region active (inside ∩ cut) cap (stub.trace η)))
    (hright : let η := fill (inside ∩ active) base x
      List.IsPrefix (activeArrivals active ((L.reverse.map Dart.reverse).dropWhile fun d ↦ !decide (depth.Straddles d)))
        (depthFreshHeads depth region active (inside ∩ cut) cap ((reverseStub stub η).trace η))) :
    let η := fill (inside ∩ active) base x
    ∃ (walk : ℕ → Active inside active) (n i j : ℕ),
      (walk 0).val = (L.get lo).head ∧ (walk n).val = (L.get hi).head ∧ i ≤ j ∧ j ≤ n+1 ∧
      (∀ k ≤ n, ∃ d ∈ L, d.head = (walk k).val) ∧
      (∀ k, i ≤ k → k ≤ n → ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
        (stub.trace η), d.head = (walk k).val) ∧
      (∀ k, k < j → ∃ d ∈ depthFreshHeads depth region active (inside ∩ cut) cap
        ((reverseStub stub η).trace η), d.head = (walk k).val) ∧
      (i = j → 0 < i → i ≤ n → ∃ d : Incidence (Wires inside active base),
        (exterior base).depart d = .inl (walk (i-1)) ∧ (exterior base).arrive d = .inl (walk i)) := by
  intro η
  let R := L.reverse.map Dart.reverse
  let cross (d : Dart) := decide (depth.Straddles d)
  let α := L.findIdx cross
  let ρ := R.findIdx cross
  let β := L.length - 1 - ρ
  have hlenR : R.length = L.length := by simp [R]
  have hρ : ρ < R.length := by
    apply List.findIdx_lt_length_of_exists
    obtain ⟨d,hd,hd'⟩ := hcross
    refine ⟨d.reverse,List.mem_map_of_mem (List.mem_reverse.mpr hd),?_⟩
    unfold cross
    simp only [decide_eq_true_eq]
    unfold CutLine.Straddles at hd' ⊢
    rw [Dart.head_reverse,show d.reverse.tail = d.head from rfl,or_comm]
    exact hd'
  have hρ' : ρ < L.length := hlenR ▸ hρ
  have hβ : β < L.length := by dsimp [β]; omega
  have hβCross : depth.Straddles L[β] := by
    have h := @List.findIdx_getElem _ cross R hρ
    change cross R[ρ] = true at h
    rw [show R[ρ] = (L.reverse[ρ]'(by simpa [R] using hρ)).reverse from List.getElem_map Dart.reverse,
      List.getElem_reverse] at h
    have hc : depth.Straddles (L[β]'hβ).reverse := of_decide_eq_true h
    unfold CutLine.Straddles at hc ⊢
    rw [Dart.head_reverse,show (L[β]'hβ).reverse.tail = (L[β]'hβ).head from rfl,or_comm] at hc
    exact hc
  have hαβ : α ≤ β := depthFindIdx_le_of_crossing depth L ⟨β,hβ⟩ hβCross
  let S := Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active
  have loS : lo ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo⟩
  have hiS : hi ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhi⟩
  let n := S.card-1
  have hn : S.card = n+1 := by
    have hp := Finset.card_pos.mpr ⟨lo,loS⟩
    dsimp [n]
    omega
  let order := S.orderIsoOfFin hn
  let pos (k : Fin (n+1)) := (order k).val
  have hpos (k : Fin (n+1)) : pos k ∈ S := (order k).property
  have hordered : StrictMono pos := fun i j h ↦ order.strictMono h
  have hzero : pos 0 = lo := by
    obtain ⟨j,hj⟩ := order.surjective ⟨lo,loS⟩
    have hj' : pos j = lo := congrArg Subtype.val hj
    apply le_antisymm
    · rw [← hj']
      exact hordered.monotone (Fin.zero_le j)
    · exact le_of_not_gt (fun h ↦ hbefore _ h ((Finset.mem_filter.mp (hpos 0)).2))
  have hlast : pos (Fin.last n) = hi := by
    obtain ⟨j,hj⟩ := order.surjective ⟨hi,hiS⟩
    have hj' : pos j = hi := congrArg Subtype.val hj
    apply le_antisymm
    · exact le_of_not_gt (fun h ↦ hafter _ h ((Finset.mem_filter.mp (hpos (Fin.last n))).2))
    · rw [← hj']
      exact hordered.monotone (Fin.le_last j)
  let head (k : Fin (n+1)) : Active inside active :=
    ⟨(L.get (pos k)).head,Finset.mem_inter.mpr
      ⟨hinside _ (List.get_mem _ _),(Finset.mem_filter.mp (hpos k)).2⟩⟩
  let walk (k : ℕ) : Active inside active :=
    if h : k < n+1 then head ⟨k,h⟩ else head 0
  let V := List.ofFn pos
  let I := V.findIdx fun k ↦ decide (α ≤ k.val)
  let J := V.findIdx fun k ↦ decide (β ≤ k.val)
  have hVlen : V.length = n+1 := List.length_ofFn
  have hI (k : ℕ) (hk : k ≤ n) (hIk : I ≤ k) : α ≤ (pos ⟨k,by omega⟩).val := by
    have hIlt : I < V.length := by omega
    have hf : α ≤ (pos ⟨I,by omega⟩).val := by
      have he := @List.findIdx_getElem _ (fun p : Fin L.length ↦ decide (α ≤ p.val)) V hIlt
      simpa only [V,List.getElem_ofFn,decide_eq_true_eq] using he
    exact hf.trans (hordered.monotone hIk)
  have hJ (k : ℕ) (hJk : k < J) (hk : k < n+1) : (pos ⟨k,hk⟩).val < β := by
    have hn := List.not_of_lt_findIdx (p := fun p : Fin L.length ↦ decide (β ≤ p.val)) hJk
    simpa only [V,List.getElem_ofFn,decide_eq_false_iff_not,not_le] using hn
  have hJle : J ≤ n+1 := List.findIdx_le_length.trans hVlen.le
  have hIJ : I ≤ J := by
    by_contra! hj
    have hIle : I ≤ n+1 := List.findIdx_le_length.trans hVlen.le
    have hJlt : J < V.length := by omega
    have he := @List.findIdx_getElem _ (fun p : Fin L.length ↦ decide (β ≤ p.val)) V hJlt
    have hle : β ≤ (pos ⟨J,by omega⟩).val := by
      simpa only [V,List.getElem_ofFn,decide_eq_true_eq] using he
    have hfalse := List.not_of_lt_findIdx (p := fun p : Fin L.length ↦ decide (α ≤ p.val)) hj
    have hn : ¬ α ≤ (pos ⟨J,by omega⟩).val := by
      simpa only [V,List.getElem_ofFn,decide_eq_false_iff_not] using hfalse
    exact hn (hαβ.trans hle)
  have hwalk (k : Fin (n+1)) : walk k.val = head k := dite_eq_left k.isLt
  refine ⟨walk,n,I,J,?_,?_,hIJ,hJle,?_,?_,?_,?_⟩
  · change (walk (0 : Fin (n+1)).val).val = _
    rw [hwalk 0]
    exact congrArg (fun i : Fin L.length ↦ (L.get i).head) hzero
  · change (walk (Fin.last n).val).val = _
    rw [hwalk (Fin.last n)]
    exact congrArg (fun i : Fin L.length ↦ (L.get i).head) hlast
  · intro k hk
    let p : Fin (n+1) := ⟨k,by omega⟩
    refine ⟨L.get (pos p),List.get_mem _ _,?_⟩
    rw [hwalk p]
  · intro k hik hk
    let p : Fin (n+1) := ⟨k,by omega⟩
    let e := L.get (pos p)
    have hm : e ∈ L.dropWhile (fun d ↦ !decide (depth.Straddles d)) := by
      rw [depthDrop_findIndex]
      have ha : α ≤ (pos p).val := hI k hk hik
      let ix := (pos p).val - α
      have hix : ix < (L.drop α).length := by
        rw [List.length_drop]
        have := (pos p).isLt
        dsimp [ix]
        omega
      refine List.mem_iff_getElem.mpr ⟨ix,hix,?_⟩
      rw [List.getElem_drop]
      change L.get ⟨α+ix,_⟩ = L.get (pos p)
      exact congrArg L.get (Fin.ext (by dsimp [ix]; omega))
    refine ⟨e,hleft.subset (activeArrivals_mem.mpr ⟨hm,(Finset.mem_filter.mp (hpos p)).2⟩),?_⟩
    rw [hwalk p]
  · intro k hkj
    let p : Fin (n+1) := ⟨k, hkj.trans_le hJle⟩
    let b := (pos p).val
    have hb : b < β := hJ k hkj p.isLt
    have hb' : b + 1 < L.length := by omega
    let e := (L[b+1]'hb').reverse
    have hm : e ∈ R.dropWhile (fun d ↦ !decide (depth.Straddles d)) := by
      rw [depthDrop_findIndex]
      let ix := R.length - 2 - b - ρ
      have hix : ix < (R.drop ρ).length := by
        rw [List.length_drop,hlenR]
        dsimp [ix]
        rw [hlenR]
        omega
      refine List.mem_iff_getElem.mpr ⟨ix,hix,?_⟩
      rw [List.getElem_drop]
      change R[ρ+ix] = e
      rw [show R[ρ+ix] = (L.reverse[ρ+ix]'(by simpa [R] using
        (show ρ+ix < R.length by rw [hlenR]; dsimp [ix]; rw [hlenR]; omega))).reverse from List.getElem_map Dart.reverse]
      rw [List.getElem_reverse]
      exact congrArg (fun i : Fin L.length ↦ (L.get i).reverse) (Fin.ext (by dsimp [ix]; rw [hlenR]; omega))
    have hstep := (List.isChain_iff_getElem.mp hfollow) b hb'
    have he : e.head = (head p).val := by
      change ((L[b+1]'hb').reverse).head = L[b].head
      rw [← hstep,Dart.head_reverse,successor_tail]
    have he' : e.head ∈ active := he.symm ▸ (Finset.mem_inter.mp (head p).property).2
    exact ⟨e,hright.subset (activeArrivals_mem.mpr ⟨hm,he'⟩),he.trans (congrArg Subtype.val (hwalk p)).symm⟩
  · intro _ hIpos hIle
    let p : Fin (n+1) := ⟨I-1,by omega⟩
    let q : Fin (n+1) := ⟨I,by omega⟩
    have hpq : p < q := by change I-1 < I; omega
    let u := (pos p).val
    let v := (pos q).val
    have huv : u < v := hordered hpq
    let gap := v-u-1
    have hgap : u+(gap+1) = v := by dsimp [gap]; omega
    let e := L.get (pos p)
    let f := L.get (pos q)
    have he : e.head ∈ inside ∩ active := (head p).property
    have hf : f.head ∈ inside ∩ active := (head q).property
    have hreplay (k : ℕ) (hk : u+k < L.length) :
        (successor η)^[k] e = L[u+k]'hk := by
      change (successor η)^[k] L[u] = _
      rw [follows_getElem_iterate η first L hfirst hfollow,
        follows_getElem_iterate η first L hfirst hfollow,Nat.add_comm u,iterate_add_apply]
    have hfinal : (successor η)^[gap+1] e = f := by
      rw [hreplay _ (hgap ▸ (pos q).isLt)]
      exact congrArg L.get (Fin.ext hgap)
    have hinter (k : ℕ) (hk : k < gap) :
        ((successor η)^[k+1] e).head ∈ spliceInterior inside active := by
      have hl : u+k+1 < v := by dsimp [gap] at hk; omega
      let t : Fin L.length := ⟨u+(k+1), by have := (pos q).isLt; omega⟩
      rw [hreplay (k+1) t.isLt]
      refine Finset.mem_sdiff.mpr ⟨hinside _ (List.getElem_mem t.isLt),?_⟩
      intro ht
      obtain ⟨z,hz⟩ := order.surjective ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
      have hzt : pos z = t := congrArg Subtype.val hz
      have hlt₁ : p < z := by
        apply lt_of_not_ge
        intro hle
        have h := hordered.monotone hle
        rw [hzt] at h
        change u+(k+1) ≤ u at h
        omega
      have hlt₂ : z < q := by
        apply lt_of_not_ge
        intro hle
        have h := hordered.monotone hle
        rw [hzt] at h
        change v ≤ u+(k+1) at h
        omega
      have hp' : I-1 < z.val := hlt₁
      have hq' : z.val < I := hlt₂
      omega
    have hfield (y : Vertex) (hy : y ∈ spliceInterior inside active) : base y = η y :=
      (fill_visible _ _ _ (fun hh ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hh).2)).symm
    let inc := depthIncomingIncidence base f hf
    have hforward := physicalForward_nextOrderedHead base η hfield e he gap hinter (hfinal.symm ▸ hf)
    have hforward' : actualForward base (depthIncomingIncidence base e he)
        (completionColors η (.inl (head p))) = inc := by
      have hInc (a b : Dart) (ha : a.head ∈ inside ∩ active) (hb : b.head ∈ inside ∩ active)
          (heq : a = b) : depthIncomingIncidence base a ha = depthIncomingIncidence base b hb := by
        subst b
        rfl
      exact hforward.trans (hInc _ _ _ _ hfinal)
    have hA : (exterior base).arrive (depthIncomingIncidence base e he) = .inl (head p) :=
      depthIncomingIncidence_arrive base e he
    refine ⟨inc,?_,?_⟩
    · rw [hwalk p,← hforward']
      exact physicalForward_depart base hA _
    · rw [hwalk q]
      exact depthIncomingIncidence_arrive base f hf

/-- The endpoint gap of the completed insertion is paid by the two
actual inward scans and, in the split-wire case, the same physical
star sum that is already registered along the inserted circuit. -/
theorem retainedDepth_gap_le_physical_scores {cut : Finset Vertex} (stub : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (u : LabelVertex inside active → ℝ) (cap : ℕ) (pre L post : List Dart) (first : Dart)
    (htrace : stub.trace (fill (inside ∩ active) base x) = pre ++ L ++ post)
    (hfirst : L.head? = some first)
    (hfollow : TraceSegment.follows (fill (inside ∩ active) base x) L)
    (hshallowPre : ∀ d ∈ pre, ¬ depth.Straddles d)
    (hshallowPost : ∀ d ∈ post, ¬ depth.Straddles d)
    (hcross : ∃ d ∈ L, depth.Straddles d)
    (hregion : ∀ d ∈ L, depth.Straddles d →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region)
    (hinside : ∀ d ∈ L, d.head ∈ inside ∩ cut ∧ d.tail ∈ inside ∩ cut)
    (hdisL : ∀ d ∈ activeArrivals active L, d.head ∉ ((activeArrivals active pre).map Dart.head).toFinset)
    (hdisR : ∀ d ∈ activeArrivals active (L.reverse.map Dart.reverse),
      d.head ∉ ((activeArrivals active (post.reverse.map Dart.reverse)).map Dart.head).toFinset)
    (hnodupL : ((activeArrivals active L).map Dart.head).Nodup)
    (hnodupR : ((activeArrivals active (L.reverse.map Dart.reverse)).map Dart.head).Nodup)
    (hcapL : (activeArrivals active L).length ≤ cap)
    (hcapR : (activeArrivals active (L.reverse.map Dart.reverse)).length ≤ cap)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ k : Fin L.length, k < lo → (L.get k).head ∉ active)
    (hafter : ∀ k : Fin L.length, hi < k → (L.get k).head ∉ active) :
    let η := fill (inside ∩ active) base x
    let l : Active inside active := ⟨(L.get lo).head,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hinside _ (List.get_mem _ _)).1).1,hlo⟩⟩
    let r : Active inside active := ⟨(L.get hi).head,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hinside _ (List.get_mem _ _)).1).1,hhi⟩⟩
    let score (a : CutStub cut) := (depthScoreChargeAt base cut (fun w ↦ u (.inl w)) cap
      (physicalDepthEntry a depth region base x) (completionColors η)).score
    (u (.inl (.inl l)) - u (.inl (.inl r))) ^ 2 ≤
      3 * (score stub + score (reverseStub stub η) +
        ∑ k ∈ contactArcHeads inside active L, activeStar base u k) := by
  intro η l r score
  obtain ⟨hleft,hright⟩ := depthFreshHeads_contains_both_inserted_tails stub η depth region active
    (inside ∩ cut) cap pre L post htrace hshallowPre hshallowPost hcross hregion hinside hdisL hdisR
    hnodupL hnodupR hcapL hcapR
  obtain ⟨walk,n,i,j,hwL,hwR,hij,hj,hw,hfront,hback,hbridge⟩ := retainedDepth_ranks_and_wire
    stub depth region base x cap L first hfirst hfollow (fun d hd ↦ (Finset.mem_inter.mp (hinside d hd).1).1)
    hcross lo hi hlo hhi hbefore hafter hleft hright
  have hl : walk 0 = l := Subtype.ext hwL
  have hr : walk n = r := Subtype.ext hwR
  have h := physicalDepthEndpoint_gap_le_scores stub (reverseStub stub η) depth region base x u
    walk cap hij hj hfront hback hbridge
  rw [hl,hr] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (by norm_num))
  have hnon (k : Active inside active) : 0 ≤ activeStar base u k := by
    unfold activeStar
    exact Finset.sum_nonneg (fun _ _ ↦
      add_nonneg (by split <;> simp [stepSq, sq_nonneg]) (by split <;> simp [stepSq, sq_nonneg]))
  split
  · rename_i hk
    have hm : walk (i-1) ∈ contactArcHeads inside active L :=
      (contactArcHeads_mem_iff L _).mpr (hw (i-1) (by omega))
    exact Finset.single_le_sum (fun a _ ↦ hnon a) hm
  · exact Finset.sum_nonneg (fun k _ ↦ hnon k)

end Lorentz.Transport
