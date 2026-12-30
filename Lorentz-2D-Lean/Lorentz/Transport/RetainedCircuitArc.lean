module

public import Lorentz.Transport.ContactArcCharge
public import Lorentz.Transport.ContactClosed

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Geometry Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

theorem card_activeTracePositions (active : Finset Vertex) (L : List Dart) :
    (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card =
      (circuitActiveHeads active L).length := by
  induction L with
  | nil => simp [circuitActiveHeads]
  | cons d L ih =>
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    change (∑ i : Fin (L.length + 1), if ((d :: L).get i).head ∈ active then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter] at ih
    by_cases hd : d.head ∈ active
    · simpa [circuitActiveHeads,hd,Nat.add_comm] using congrArg (fun n : ℕ ↦ n + 1) ih
    · simpa [circuitActiveHeads,hd] using ih

theorem contactSpoke_first_active_stop (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (d : Direction) (L : List Dart) (hfirst : L.head? = some ⟨x,d⟩)
    (hfollow : TraceSegment.follows ω L)
    (hinside : ∀ f ∈ L, f.head ∈ inside)
    (hcontact : ∀ i : Fin L.length, i.val < L.length - 1 → (L.get i).head ≠ x)
    (i : Fin L.length) (hi : i.val < L.length - 1) (hiA : (L.get i).head ∈ active)
    (hbefore : ∀ j : Fin L.length, j < i → (L.get j).head ∉ active) :
    ((contactSpoke (active := active) x hx d).other ω).dart.tail = (L.get i).head := by
  let spoke : WireEnd inside (insert x active) := contactSpoke x hx d
  have hstop : spoke.lastDart ω = L.get i := by
    change spoke.lastDart ω = L[i.val]
    rw [follows_getElem_iterate ω spoke.dart L hfirst hfollow i.val i.isLt]
    apply depth_wire_lastDart_of_firstStop ω ω spoke i.val (fun _ _ ↦ rfl)
    · intro j hj
      have hlen : j < L.length := hj.trans i.isLt
      rw [← follows_getElem_iterate ω spoke.dart L hfirst hfollow j hlen]
      exact Finset.mem_sdiff.mpr ⟨hinside _ (List.getElem_mem hlen), fun h ↦ (Finset.mem_insert.mp h).elim
        (hcontact ⟨j,hlen⟩ (hj.trans hi)) (hbefore ⟨j,hlen⟩ hj)⟩
    · rw [← follows_getElem_iterate ω spoke.dart L hfirst hfollow i.val i.isLt]
      exact fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hiA)
  exact congrArg Dart.head hstop

/-- A contact between a terminal return and a contained circuit can be
read from its two disjoint bond supports. Rotate the actual circuit
to the contact and retain the exact active projection and its length. -/
theorem retainedCircuit_rotated_arc {cut : Finset Vertex} (ω : Config) (tag : Dart) (hperiod : Periodic ω tag)
    (st : CutStub cut) (b r : Dart) (hb : b ∈ circuitTrace ω tag)
    (hr : r ∈ st.trace ω) (hrnext : successor ω r ∈ st.trace ω)
    (hcontact : b.head = r.head) (hin : ∀ f ∈ circuitTrace ω tag, f.head ∈ inside)
    (hdis : Disjoint (TraceSegment.support (st.trace ω)) (TraceSegment.support (circuitTrace ω tag)))
    (hnodup : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (hpositive : 0 < (circuitActiveHeads active (circuitTrace ω tag)).length) :
    let x := b.head
    let a := (ω x).mate b.direction.opposite
    let c := r.direction.opposite
    ∃ (L : List Dart) (lo hi : Fin L.length),
      a ≠ c ∧ (ω x).mate a ≠ c ∧
      L = circuitTrace ω (successor ω b) ∧
      L.head? = some ⟨x,a⟩ ∧ L.getLast? = some (Dart.mk x ((ω x).mate a)).reverse ∧
      TraceSegment.follows ω L ∧ (∀ f ∈ L, f.head ∈ inside) ∧
      (∀ i : Fin L.length, i.val < L.length - 1 → (L.get i).head ≠ x) ∧
      (circuitActiveHeads active L).Nodup ∧
      (circuitActiveHeads active L).length = (circuitActiveHeads active (circuitTrace ω tag)).length ∧
      (∀ v, v ∈ circuitActiveHeads active L ↔ v ∈ circuitActiveHeads active (circuitTrace ω tag)) ∧
      (L.get lo).head ∈ active ∧ (L.get hi).head ∈ active ∧
      (∀ i : Fin L.length, i < lo → (L.get i).head ∉ active) ∧
      (∀ i : Fin L.length, hi < i → (L.get i).head ∉ active) := by
  intro x a c
  obtain ⟨middle,htrace,hmem,hclosed⟩ := circuitTrace_after_contact hperiod hb
  let L := (successor ω b :: middle) ++ [b]
  have htrace' : circuitTrace ω (successor ω b) = L := htrace
  have hmemL (d : Dart) : d ∈ L ↔ d ∈ circuitTrace ω tag := by
    rw [← htrace']
    exact hmem d
  have hnodupL : (L.map Dart.bond).Nodup := by
    rw [← htrace']
    exact circuitTrace_bond_nodup ω (successor ω b)
  have hper : L.Perm (circuitTrace ω tag) :=
    (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ hnodupL)
      (List.Nodup.of_map _ (circuitTrace_bond_nodup ω tag))).mpr hmemL
  have hperAct : (circuitActiveHeads active L).Perm (circuitActiveHeads active (circuitTrace ω tag)) :=
    (hper.map Dart.head).filter (fun v ↦ decide (v ∈ active))
  have hL : TraceSegment.follows ω L := (List.isChain_append.mp (htrace ▸ hclosed)).1
  have hdisL : Disjoint (TraceSegment.support L) (TraceSegment.support (st.trace ω)) := by
    have hs : TraceSegment.support L = TraceSegment.support (circuitTrace ω tag) := by
      ext f
      simpa only [TraceSegment.support, List.mem_toFinset, List.mem_map, hmemL]
    rw [hs]
    exact hdis.symm
  have hb' : b ∈ L := by simp [L]
  have hn' : successor ω b ∈ L := by simp [L]
  obtain ⟨hsep,hne⟩ := contact_port_hypotheses_of_disjoint ω L (st.trace ω) b r hb' hn' hr hcontact hdisL
  have hLlast : L.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨successor ω b :: middle,rfl⟩
  have hca (i : Fin L.length) (hi : i.val < L.length - 1) : (L.get i).head ≠ x := by
    intro he
    have hm : L.get i ∈ L := List.get_mem _ _
    have hd := contact_unique_left_arrival ω L (st.trace ω) b r (L.get i) hb' hn' hr hrnext
      hm hcontact he hnodupL hdisL
    let j : Fin L.length := ⟨L.length-1,by have := i.isLt; omega⟩
    have hj : L.get j = b := by
      have hlast := hLlast
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem j.isLt, Option.some.injEq] at hlast
      exact hlast
    have hidx := (List.Nodup.of_map _ hnodupL).injective_get (hd.trans hj.symm)
    exact (Nat.ne_of_lt hi) (congrArg Fin.val hidx)
  let A := Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active
  have hA : A.Nonempty := Finset.card_pos.mp (by
    change 0 < (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card
    rw [card_activeTracePositions, hperAct.length_eq]
    exact hpositive)
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : (L.get lo).head ∈ active := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
  have hhi : (L.get hi).head ∈ active := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
  have hbefore (i : Fin L.length) (hi : i < lo) : (L.get i).head ∉ active := by
    intro h
    exact (lt_irrefl _ (hi.trans_le (Finset.min'_le A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))))
  have hafter (i : Fin L.length) (h : hi < i) : (L.get i).head ∉ active := by
    intro hm
    exact (lt_irrefl _ (h.trans_le (Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))))
  have hlast : b = (Dart.mk x ((ω x).mate a)).reverse := by
    rw [show (ω x).mate a = b.direction.opposite from (ω x).mate_mate _]
    exact (Dart.ext rfl rfl : b.reverse = Dart.mk x b.direction.opposite).symm ▸ (Dart.reverse_reverse b).symm
  refine ⟨L,lo,hi,hne,?_,htrace'.symm,?_,?_,hL,fun f hf ↦ hin f ((hmemL f).mp hf),hca,
    hperAct.nodup_iff.mpr hnodup,hperAct.length_eq,(fun _ ↦ hperAct.mem_iff),hlo,hhi,hbefore,hafter⟩
  · exact ((ω x).mate_mate _).trans_ne hsep
  · rfl
  · exact hLlast.trans (congrArg some hlast)

/-- Both circuit spokes survive the temporary inactive contact cut.
The far spoke is read on the reversed physical list. -/
theorem contactCircuitSpokes_survive (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (a e : Direction) (L : List Dart) (hfirst : L.head? = some ⟨x,a⟩)
    (hlast : L.getLast? = some (Dart.mk x e).reverse)
    (hfollow : TraceSegment.follows ω L)
    (hinside : ∀ f ∈ L, f.head ∈ inside)
    (hcontact : ∀ i : Fin L.length, i.val < L.length - 1 → (L.get i).head ≠ x)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ i : Fin L.length, i < lo → (L.get i).head ∉ active)
    (hafter : ∀ i : Fin L.length, hi < i → (L.get i).head ∉ active) :
    ((contactSpoke (active := active) x hx a).other ω).dart.tail ≠ x ∧
      ((contactSpoke (active := active) x hx e).other ω).dart.tail ≠ x := by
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
  refine ⟨(contactSpoke_first_active_stop ω x hx a L hfirst hfollow hinside hcontact lo
    (hnotLast lo hlo) hlo hbefore).trans_ne (hcontact lo (hnotLast lo hlo)),?_⟩
  have hlastHi := hnotLast hi hhi
  let ri : Fin R.length := ⟨L.length - 2 - hi.val, by rw [hlen]; omega⟩
  have hRfirst : R.head? = some ⟨x,e⟩ := by simp [R, hlast]
  have hRfollow : TraceSegment.follows ω R := follows_reverse ω L hfollow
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
  have hRinside (f : Dart) (hf : f ∈ R) : f.head ∈ inside := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    by_cases he : i.val < L.length - 1
    · rw [hRhead i he]
      exact hinside _ (List.getElem_mem _)
    · have hlenI := i.isLt
      have hi' : L.length - 1 - i.val = 0 := by omega
      have hhead : L[0]'hsize = ⟨x,a⟩ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsize, Option.some.injEq] at hfirst
        exact hfirst
      have heq : L[L.length - 1 - i.val]'(by omega) = L[0]'hsize := congrArg L.get (Fin.ext hi')
      rw [hRdart,heq,hhead,Dart.head_reverse]
      exact hx
  have hRcontact (k : Fin R.length) (hk : k.val < R.length - 1) : (R.get k).head ≠ x := by
    rw [hRhead k (by omega)]
    let i : Fin L.length := ⟨L.length - 2 - k.val,by omega⟩
    exact hcontact i (by dsimp [i]; omega)
  have hri : ri.val < R.length - 1 := by
    dsimp [ri]
    omega
  have hrHead : (R.get ri).head = (L.get hi).head := by
    rw [hRhead ri (by omega)]
    have he : L.length - 2 - ri.val = hi.val := by dsimp [ri]; omega
    exact congrArg (fun i : Fin L.length ↦ (L.get i).head) (Fin.ext he)
  have hRbefore (k : Fin R.length) (hk : k < ri) : (R.get k).head ∉ active := by
    have hkv : k.val < L.length - 2 - hi.val := hk
    rw [hRhead k (by omega)]
    exact hafter ⟨_,by omega⟩ (by change hi.val < L.length - 2 - k.val; omega)
  exact (contactSpoke_first_active_stop ω x hx e R hRfirst hRfollow hRinside hRcontact ri hri
    (hrHead.symm ▸ hhi) hRbefore).trans_ne (hRcontact ri hri)

/-- First and last active heads on a fixed directed physical arc. -/
def ContactActiveEndpoints (active : Finset Vertex) (L : List Dart) (l r : Vertex) : Prop :=
  ∃ lo hi : Fin L.length,
    (L.get lo).head = l ∧ (L.get hi).head = r ∧
    (L.get lo).head ∈ active ∧ (L.get hi).head ∈ active ∧
    (∀ i : Fin L.length, i < lo → (L.get i).head ∉ active) ∧
    (∀ i : Fin L.length, hi < i → (L.get i).head ∉ active)

/-- The actual old circuit selects its physical output scores. The two
open-spoke outputs carry the exact stopped response charges. In the
closed-passage case the entire old star sum is charged to one output. -/
theorem retainedCircuit_physical_charges {cut : Finset Vertex} (geo : PhysicalEnergy.Geometry)
    (axis : Bool) (ω : Config) (tag : Dart) (hperiod : Periodic ω tag) (hweak : 0 < geo.weak)
    (st : CutStub cut) (b r : Dart) (hb : b ∈ circuitTrace ω tag)
    (hr : r ∈ st.trace ω) (hrnext : successor ω r ∈ st.trace ω)
    (hcontact : b.head = r.head) (hin : ∀ f ∈ circuitTrace ω tag, f.head ∈ inside)
    (hdis : Disjoint (TraceSegment.support (st.trace ω)) (TraceSegment.support (circuitTrace ω tag)))
    (hnodup : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (hpositive : 0 < (circuitActiveHeads active (circuitTrace ω tag)).length)
    (hnot : b.head ∉ active) :
    let x := b.head
    let a := (ω x).mate b.direction.opposite
    let c := r.direction.opposite
    let η (q : Fin 3) := switch ω x (contactPairingAt (ω x) a c q)
    let P := contactArcHeads inside active (circuitTrace ω tag)
    (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) =
      (∑ k ∈ P, activeStar (η 1) (minimizer geo axis (η 1)) k) ∨
    ∃ (arc₁ : PhysicalResponseArc (η 1) (completionColors (η 1)))
      (arc₂ : PhysicalResponseArc (η 2) (completionColors (η 2)))
      (l r : Active inside active) (Y : ℝ),
      l ∈ P ∧ r ∈ P ∧ 0 ≤ Y ∧
      arc₁.length + 1 = (circuitActiveHeads active (circuitTrace ω tag)).length ∧
      arc₂.length + 1 = (circuitActiveHeads active (circuitTrace ω tag)).length ∧
      (exterior (η 1)).arrive arc₁.left = .inl l ∧
      (exterior (η 1)).arrive arc₁.right = .inl r ∧
      (exterior (η 2)).arrive arc₂.left = .inl l ∧
      (exterior (η 2)).arrive arc₂.right = .inl r ∧
      ContactActiveEndpoints active (circuitTrace ω (successor ω b)) l.val r.val ∧
      ContactArcFoldWitness geo axis (η 1) hweak arc₁ Y ∧
      ContactArcFoldWitness geo axis (η 2) hweak arc₂ Y ∧
      (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) ≤ 2656152 *
        (contactArcStarGap geo axis (η 1) P l r + contactArcStarGap geo axis (η 2) P l r +
          physicalArcResponse geo axis (η 1) hweak arc₁ Y +
          physicalArcResponse geo axis (η 2) hweak arc₂ Y) := by
  intro x a c η P
  have hx : x ∈ inside := hin b hb
  obtain ⟨L,lo,hi,hne,hsep,htrace,hfirst,hlast,hfollow,hinside,hcontactL,hunique,hlen,hproj,hlo,hhi,hbefore,hafter⟩ :=
    retainedCircuit_rotated_arc (active := active) ω tag hperiod st b r hb hr hrnext hcontact hin hdis hnodup hpositive
  have hP : contactArcHeads inside active L = P := by
    ext k
    rw [show P = contactArcHeads inside active (circuitTrace ω tag) from rfl]
    rw [contactArcHeads_mem_iff,contactArcHeads_mem_iff]
    have ha : k.val ∈ active := (Finset.mem_inter.mp k.property).2
    simpa only [mem_circuitActiveHeads,ha,true_and] using hproj k.val
  obtain ⟨ha,hb'⟩ := contactCircuitSpokes_survive ω x hx hnot a ((ω x).mate a) L hfirst hlast
    hfollow hinside hcontactL lo hi hlo hhi hbefore hafter
  rcases contact_open_or_closed ω x hx a c hne hsep ha hb' with hopen | hclosed
  · right
    obtain ⟨arc₁,arc₂,hArc₁,hArc₂,hY,hcost⟩ := contactArc_charge_on_followed_circuit
      geo axis ω x hx hnot hweak hopen a c hne hsep L hfirst hlast hfollow hinside hcontactL
      hunique lo hi hlo hhi hbefore hafter
    let l : Active inside active := ⟨(L.get lo).head,Finset.mem_inter.mpr ⟨hinside _ (List.get_mem _ _),hlo⟩⟩
    let r' : Active inside active := ⟨(L.get hi).head,Finset.mem_inter.mpr ⟨hinside _ (List.get_mem _ _),hhi⟩⟩
    let Y := contactFoldLoad geo axis ω x hx hnot hweak hopen a c hne hsep (contactArcHeads inside active L)
    have hl' : l ∈ P := hP ▸ (contactArcHeads_mem_iff L l).mpr ⟨_,List.get_mem _ _,rfl⟩
    have hr' : r' ∈ P := hP ▸ (contactArcHeads_mem_iff L r').mpr ⟨_,List.get_mem _ _,rfl⟩
    have hEyes (q : Fin 3) : endVertex (contactOuterPort ω x hx hopen a) = .inl l ∧
        endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)) = .inl r' := by
      obtain ⟨arc,_,_,_,hL,hR,_⟩ := physicalResponseArc_exists_of_contact_trace ω x hx hnot hopen
        a c a ((ω x).mate a) q L hfirst hlast
        (follows_switch_of_avoids ω x _ L hfollow (fun f hf ↦ by
          obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
          have hcut : i < L.length - 1 := by simpa using hi
          have hL : i < L.length := by omega
          rw [List.getElem_dropLast] at he
          exact he ▸ hcontactL ⟨i,hL⟩ hcut))
        hinside hcontactL hunique lo hi hlo hhi hbefore hafter
      exact ⟨hL l rfl,hR r' rfl⟩
    have hlen₁ := hArc₁.length_eq.trans ((card_activeTracePositions active L).trans hlen)
    have hlen₂ := hArc₂.length_eq.trans ((card_activeTracePositions active L).trans hlen)
    have hA₁L : (exterior (η 1)).arrive arc₁.left = .inl l := by
      rw [hArc₁.left_eq]
      exact (contactIncoming_locations ω x hx hnot hopen a c 1 a).1.trans (hEyes 1).1
    have hA₁R : (exterior (η 1)).arrive arc₁.right = .inl r' := by
      rw [hArc₁.right_eq]
      exact (contactIncoming_locations ω x hx hnot hopen a c 1 ((ω x).mate a)).1.trans (hEyes 1).2
    have hA₂L : (exterior (η 2)).arrive arc₂.left = .inl l := by
      rw [hArc₂.left_eq]
      exact (contactIncoming_locations ω x hx hnot hopen a c 2 a).1.trans (hEyes 2).1
    have hA₂R : (exterior (η 2)).arrive arc₂.right = .inl r' := by
      rw [hArc₂.right_eq]
      exact (contactIncoming_locations ω x hx hnot hopen a c 2 ((ω x).mate a)).1.trans (hEyes 2).2
    have hend : ContactActiveEndpoints active (circuitTrace ω (successor ω b)) l.val r'.val :=
      htrace ▸ ⟨lo,hi,rfl,rfl,hlo,hhi,hbefore,hafter⟩
    refine ⟨arc₁,arc₂,l,r',Y,hl',hr',hY,hlen₁,hlen₂,hA₁L,hA₁R,hA₂L,hA₂R,
      hend,hArc₁.fold_witness,hArc₂.fold_witness,?_⟩
    change _ ≤ 2656152 * (_ + _ + physicalArcResponse geo axis (η 1) hweak arc₁ Y +
      physicalArcResponse geo axis (η 2) hweak arc₂ Y)
    change (∑ k ∈ contactArcHeads inside active L, activeStar ω (minimizer geo axis ω) k) ≤
      2656152 * (contactArcStarGap geo axis (η 1) (contactArcHeads inside active L) l r' +
        contactArcStarGap geo axis (η 2) (contactArcHeads inside active L) l r' +
        physicalArcResponse geo axis (η 1) hweak arc₁ Y +
        physicalArcResponse geo axis (η 2) hweak arc₂ Y) at hcost
    rw [hP] at hcost
    exact hcost
  · left
    exact contactClosed_arc_stars geo axis hweak ω x hx hnot a c hne hsep ha hb' hclosed _ P

end Lorentz.Transport
