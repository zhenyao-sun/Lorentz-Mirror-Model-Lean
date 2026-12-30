module

public import Lorentz.Transport.ContactTraversal
public import Lorentz.Transport.CircuitCost
public import Lorentz.RouteSplice

@[expose] public section

namespace Lorentz.Transport

open Function Exposure Network Network.ExposedWire Surgery
open Network.PhysicalEnergy (Active)
open scoped Classical

variable {inside active : Finset Vertex}

/-- Sort the active positions of the physical inserted list and replay
the exact contracted walk in each direction. The two entering wires
are certified by the first and last physical active visits. -/
theorem physicalResponseArc_exists_of_followed_list (ω : Config)
    (left right : Incidence (Wires inside active ω)) (L : List Dart) (start : Dart)
    (hfirst : L.head? = some start) (hfollow : TraceSegment.follows ω L)
    (hinside : ∀ d ∈ L, d.head ∈ inside)
    (hunique : (circuitActiveHeads active L).Nodup)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ i : Fin L.length, i < lo → (L.get i).head ∉ active)
    (hafter : ∀ i : Fin L.length, hi < i → (L.get i).head ∉ active)
    (hleft : (endEquiv ω left).lastDart ω = L.get lo)
    (hright : (endEquiv ω right).lastDart ω = (successor ω (L.get hi)).reverse) :
    ∃ arc : PhysicalResponseArc ω (completionColors ω),
      arc.left = left ∧ arc.right = right ∧
      arc.length + 1 = (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card ∧
      ∀ w : Active inside active, (∃ d ∈ L, d.head = w.val) →
        (∃ j ≤ arc.length, responseArrival ω left (completionColors ω) j = .inl w) ∧
        (∃ j ≤ arc.length, responseArrival ω right (completionColors ω) j = .inl w) := by
  let S := Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active
  have loS : lo ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo⟩
  have hiS : hi ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhi⟩
  obtain ⟨n,hn⟩ : ∃ n, S.card = n + 1 := by
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨lo,loS⟩
    exact ⟨S.card-1,by omega⟩
  let order := S.orderIsoOfFin hn
  let pos (j : Fin (n+1)) := (order j).val
  let hit (j : Fin (n+1)) := L.get (pos j)
  have hpos (j : Fin (n+1)) : pos j ∈ S := (order j).property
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
  have hin (j : Fin (n+1)) : (hit j).head ∈ inside ∩ active :=
    Finset.mem_inter.mpr ⟨hinside _ (List.get_mem _ _), (Finset.mem_filter.mp (hpos j)).2⟩
  have hdist : Function.Injective (fun j ↦ (hit j).head) := by
    let headAt (i : Fin L.length) := (L.get i).head
    have hpair : ((L.map Dart.head).filter fun v ↦ decide (v ∈ active)).Nodup := hunique
    have hidx : ∀ (i j : Fin L.length), i < j → i ∈ S → j ∈ S → headAt i ≠ headAt j := by
      intro i j hij hsi hsj he
      have htake : List.Sublist [L.get i] (L.take (i.val+1)) := by
        apply List.singleton_sublist.mpr
        have hp : i.val < (L.take (i.val+1)).length := by
          rw [List.length_take]
          exact lt_min (by omega) i.isLt
        exact List.mem_iff_getElem.mpr ⟨i.val,hp,by simp⟩
      have hdrop : List.Sublist [L.get j] (L.drop (i.val+1)) := by
        have h : i.val < j.val := hij
        apply List.singleton_sublist.mpr
        have hp : j.val-(i.val+1) < (L.drop (i.val+1)).length := by
          rw [List.length_drop]
          have := j.isLt
          omega
        refine List.mem_iff_getElem.mpr ⟨j.val-(i.val+1),hp,?_⟩
        rw [List.getElem_drop]
        change L.get ⟨i.val+1+(j.val-(i.val+1)), _⟩ = L.get j
        have hindex : i.val+1+(j.val-(i.val+1)) = j.val := by omega
        exact congrArg L.get (Fin.ext hindex)
      have hsub : List.Sublist [headAt i, headAt j] (L.map Dart.head) := by
        simpa [headAt] using ((htake.append hdrop).map Dart.head)
      have hsub' := hsub.filter (fun v ↦ decide (v ∈ active))
      have hi' : headAt i ∈ active := (Finset.mem_filter.mp hsi).2
      have hj' : headAt j ∈ active := (Finset.mem_filter.mp hsj).2
      have hn := hpair.sublist hsub'
      simp only [List.filter_cons, decide_eq_true_eq, hi', hj', ite_true, List.filter_nil,
        he, List.nodup_cons, List.mem_singleton, not_true_eq_false, false_and] at hn
    intro i j he
    obtain hlt | rfl | hgt := lt_trichotomy i j
    · exact (hidx _ _ (hordered hlt) (hpos _) (hpos _) he).elim
    · rfl
    · exact (hidx _ _ (hordered hgt) (hpos _) (hpos _) he.symm).elim
  let gap (j : Fin n) := (pos j.succ).val - (pos j.castSucc).val - 1
  have hlt (j : Fin n) : (pos j.castSucc).val < (pos j.succ).val :=
    hordered Fin.castSucc_lt_succ
  have hreplay (j : Fin n) (k : ℕ) (hlen : (pos j.castSucc).val + k < L.length) :
      (successor ω)^[k] (hit j.castSucc) = L[(pos j.castSucc).val+k] := by
    rw [show hit j.castSucc = L[(pos j.castSucc).val] from rfl,
      follows_getElem_iterate ω start L hfirst hfollow,
      follows_getElem_iterate ω start L hfirst hfollow, Nat.add_comm (pos j.castSucc).val,
      iterate_add_apply]
  have hnext (j : Fin n) : hit j.succ = (successor ω)^[gap j + 1] (hit j.castSucc) := by
    have he : (pos j.castSucc).val + (gap j + 1) = (pos j.succ).val := by
      dsimp [gap]
      have := hlt j
      omega
    rw [hreplay _ _ (he ▸ (pos j.succ).isLt)]
    exact congrArg L.get (Fin.ext he.symm)
  have hbetween (j : Fin n) (k : ℕ) (hk : k < gap j) :
      ((successor ω)^[k+1] (hit j.castSucc)).head ∈ spliceInterior inside active := by
    have hlt' : (pos j.castSucc).val + (k + 1) < (pos j.succ).val := by
      dsimp [gap] at hk
      omega
    let i : Fin L.length := ⟨(pos j.castSucc).val + (k+1),hlt'.trans (pos j.succ).isLt⟩
    rw [hreplay _ _ i.isLt]
    refine Finset.mem_sdiff.mpr ⟨hinside _ (List.getElem_mem i.isLt),?_⟩
    intro hi'
    have hiS' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩
    obtain ⟨b,hb⟩ := order.surjective ⟨i,hiS'⟩
    have hb' : pos b = i := congrArg Subtype.val hb
    have h₁ : j.castSucc < b := by
      apply lt_of_not_ge
      intro h
      have hle := hordered.monotone h
      rw [hb'] at hle
      change (pos j.castSucc).val + (k+1) ≤ (pos j.castSucc).val at hle
      omega
    have h₂ : b < j.succ := by
      apply lt_of_not_ge
      intro h
      have hle := hordered.monotone h
      rw [hb'] at hle
      exact (Nat.not_le_of_lt hlt') hle
    have h₁' : j.val < b.val := h₁
    have h₂' : b.val < j.val + 1 := h₂
    omega
  have hstart : (endEquiv ω left).lastDart ω = hit 0 := by simpa [hit,hzero] using hleft
  have hfinish : (endEquiv ω right).lastDart ω = (successor ω (hit (Fin.last n))).reverse := by
    simpa [hit,hlast] using hright
  obtain ⟨arc,hL,hR,hLen,hF,hB⟩ := physicalResponseArc_exists_of_ordered_hits ω left right
    n hit hin hdist gap hnext hbetween hstart hfinish
  refine ⟨arc,hL,hR,by rw [hLen,← hn],?_⟩
  intro w hw
  obtain ⟨e,he,hw⟩ := hw
  obtain ⟨i,hi'⟩ := List.mem_iff_get.mp he
  have hiS' : i ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [hi',hw]; exact (Finset.mem_inter.mp w.property).2⟩
  obtain ⟨j,hj⟩ := order.surjective ⟨i,hiS'⟩
  have hj' : pos j = i := congrArg Subtype.val hj
  have heq : (⟨(hit j).head,hin j⟩ : Active inside active) = w :=
    Subtype.ext ((congrArg Dart.head (congrArg L.get hj')).trans ((congrArg Dart.head hi').trans hw))
  rw [hLen]
  exact ⟨⟨j.val,by omega,(hF j).trans (congrArg Sum.inl heq)⟩,
    ⟨n-j.val,Nat.sub_le _ _,(hB j).trans (congrArg Sum.inl heq)⟩⟩

/-- The first active visit from a contact is the actual stop dart of
the switched incoming ordinary wire. The earlier part of the inserted
physical passage is in the temporary contact cut's interior. -/
theorem contactIncoming_lastDart_of_first_hit (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction) (q : Fin 3)
    (d : Direction) (L : List Dart) (i : Fin L.length)
    (hfirst : L.head? = some ⟨x,d⟩)
    (hfollow : TraceSegment.follows (switch ω x (contactPairingAt (ω x) a c q)) L)
    (hbefore : ∀ j : Fin L.length, j < i → (L.get j).head ∈ spliceInterior inside (insert x active))
    (hstop : (L.get i).head ∈ active) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    (endEquiv η (contactIncoming ω x hx hopen a c q d)).lastDart η = L.get i := by
  intro η
  let spoke : WireEnd inside (insert x active) := contactSpoke x hx d
  have hlast : spoke.lastDart η = L.get i := by
    change spoke.lastDart η = L[i.val]
    rw [follows_getElem_iterate η spoke.dart L hfirst hfollow i.val i.isLt]
    apply depth_wire_lastDart_of_firstStop η η spoke i.val (fun _ _ ↦ rfl)
    · intro j hj
      have hlen : j < L.length := hj.trans i.isLt
      rw [← follows_getElem_iterate η spoke.dart L hfirst hfollow j hlen]
      exact hbefore ⟨j,hlen⟩ hj
    · rw [← follows_getElem_iterate η spoke.dart L hfirst hfollow i.val i.isLt]
      exact fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hstop)
  have hcong : spoke.other ω = spoke.other η := by
    apply other_agree_inactive
    intro v hv
    have hvx : v ≠ x := by
      intro he
      subst v
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_self _ _)
    exact (switch_eq_of_ne ω x v _ hvx).symm
  have hmatch : (endEquiv η (contactIncoming ω x hx hopen a c q d)).other η =
      contactOuterPort ω x hx hopen d := by
    unfold contactIncoming
    rw [endEquiv_reverse, WireEnd.other_other, contactOutputPort_end]
  have hend := congrArg (fun z : WireEnd inside active ↦ z.dart.reverse) hmatch
  change ((endEquiv η (contactIncoming ω x hx hopen a c q d)).lastDart η).reverse.reverse =
    (spoke.other ω).dart.reverse at hend
  rw [Dart.reverse_reverse, hcong] at hend
  have hfinish : (spoke.other η).dart.reverse = L.get i := by
    change (spoke.lastDart η).reverse.reverse = _
    rwa [Dart.reverse_reverse]
  exact hend.trans hfinish

/-- A followed insertion which visits the inactive contact only at its
end gives both named incoming response walks in the switched graph.
Neither fixed start needs to be inferred from a pairing at an active
vertex. -/
theorem physicalResponseArc_exists_of_contact_trace (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c d e : Direction) (q : Fin 3) (L : List Dart)
    (hfirst : L.head? = some ⟨x,d⟩) (hlast : L.getLast? = some (Dart.mk x e).reverse)
    (hfollow : TraceSegment.follows (switch ω x (contactPairingAt (ω x) a c q)) L)
    (hinside : ∀ f ∈ L, f.head ∈ inside)
    (hcontact : ∀ (i : Fin L.length), i.val < L.length - 1 → (L.get i).head ≠ x)
    (hunique : (circuitActiveHeads active L).Nodup)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ i : Fin L.length, i < lo → (L.get i).head ∉ active)
    (hafter : ∀ i : Fin L.length, hi < i → (L.get i).head ∉ active) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    let left := contactIncoming ω x hx hopen a c q d
    let right := contactIncoming ω x hx hopen a c q e
    ∃ arc : PhysicalResponseArc η (completionColors η),
      arc.left = left ∧ arc.right = right ∧
      arc.length + 1 = (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card ∧
      (∀ l : Active inside active, l.val = (L.get lo).head →
        endVertex (contactOuterPort ω x hx hopen d) = .inl l) ∧
      (∀ r : Active inside active, r.val = (L.get hi).head →
        endVertex (contactOuterPort ω x hx hopen e) = .inl r) ∧
      ∀ w : Active inside active, (∃ f ∈ L, f.head = w.val) →
        (∃ j ≤ arc.length, responseArrival η left (completionColors η) j = .inl w) ∧
        (∃ j ≤ arc.length, responseArrival η right (completionColors η) j = .inl w) := by
  intro η left right
  let R := L.reverse.map Dart.reverse
  have hlen : R.length = L.length := by simp [R]
  have hsize : 0 < L.length := Nat.zero_lt_of_lt lo.isLt
  have hend : L[L.length - 1]'(by omega) = (Dart.mk x e).reverse := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
    exact hlast
  have hnotLast (i : Fin L.length) (h : (L.get i).head ∈ active) : i.val < L.length - 1 := by
    by_contra! hi'
    have he : i.val = L.length - 1 := by have := i.isLt; omega
    have hd : L.get i = (Dart.mk x e).reverse := (congrArg L.get (Fin.ext he)).trans hend
    rw [hd, Dart.head_reverse] at h
    exact hnot h
  have hlastHi := hnotLast hi hhi
  let ri : Fin R.length := ⟨L.length - 2 - hi.val, by rw [hlen]; omega⟩
  have hRfirst : R.head? = some ⟨x,e⟩ := by simp [R, hlast]
  have hRfollow : TraceSegment.follows η R := follows_reverse η L hfollow
  have hRstep (k : Fin R.length) (hk : k.val < L.length - 1) :
      R.get k = (successor η (L[L.length - 2 - k.val]'(by omega))).reverse := by
    have hstep := (List.isChain_iff_getElem.mp hfollow) (L.length - 2 - k.val) (by omega)
    change R[k.val] = _
    rw [show R[k.val] = (L.reverse[k.val]'(by simpa [R] using k.isLt)).reverse from List.getElem_map Dart.reverse]
    rw [List.getElem_reverse, hstep]
    have he : L.length - 1 - k.val = L.length - 2 - k.val + 1 := by omega
    exact congrArg (fun i : Fin L.length ↦ (L.get i).reverse) (Fin.ext he)
  have hri : R.get ri = (successor η (L.get hi)).reverse := by
    rw [hRstep ri (by dsimp [ri]; omega)]
    have hindex : L.length - 2 - ri.val = hi.val := by dsimp [ri]; omega
    exact congrArg (fun i : Fin L.length ↦ (successor η (L.get i)).reverse) (Fin.ext hindex)
  have hRbefore (j : Fin R.length) (hj : j < ri) :
      (R.get j).head ∈ spliceInterior inside (insert x active) := by
    have hj' : j.val < L.length - 2 - hi.val := hj
    have hindex : hi.val < L.length - 2 - j.val := by omega
    let i : Fin L.length := ⟨L.length - 2 - j.val,by omega⟩
    rw [hRstep j (by omega), Dart.head_reverse, successor_tail]
    change (L.get i).head ∈ spliceInterior inside (insert x active)
    exact Finset.mem_sdiff.mpr ⟨hinside _ (List.get_mem _ _),
      fun h ↦ (Finset.mem_insert.mp h).elim (hcontact i (by dsimp [i]; omega)) (hafter i hindex)⟩
  have hRstop : (R.get ri).head ∈ active := by simpa only [hri, Dart.head_reverse, successor_tail] using hhi
  have hLbefore (j : Fin L.length) (hj : j < lo) :
      (L.get j).head ∈ spliceInterior inside (insert x active) :=
    Finset.mem_sdiff.mpr ⟨hinside _ (List.get_mem _ _), fun h ↦ (Finset.mem_insert.mp h).elim
      (hcontact j ((show j.val < lo.val from hj).trans (hnotLast lo hlo))) (hbefore _ hj)⟩
  have hL := contactIncoming_lastDart_of_first_hit ω x hx hopen a c q d L lo hfirst hfollow hLbefore hlo
  have hR := contactIncoming_lastDart_of_first_hit ω x hx hopen a c q e R ri hRfirst hRfollow hRbefore hRstop
  obtain ⟨arc, hA, hB, hlenArc, hvisit⟩ := physicalResponseArc_exists_of_followed_list η left right L ⟨x,d⟩ hfirst hfollow hinside
    hunique lo hi hlo hhi hbefore hafter hL (hR.trans hri)
  refine ⟨arc, hA, hB, hlenArc, ?_, ?_, hvisit⟩
  · intro l hl
    rw [← (contactIncoming_locations ω x hx hnot hopen a c q d).1, arrive_exterior,
      endVertex_eq_inl_iff]
    change ((endEquiv η left).lastDart η).head = l.val
    exact (congrArg Dart.head hL).trans hl.symm
  · intro r hr
    rw [← (contactIncoming_locations ω x hx hnot hopen a c q e).1, arrive_exterior,
      endVertex_eq_inl_iff]
    change ((endEquiv η right).lastDart η).head = r.val
    rw [hR, hri, Dart.head_reverse, successor_tail, hr]

end Lorentz.Transport
