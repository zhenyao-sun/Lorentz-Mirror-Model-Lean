module

public import Lorentz.Transport.ContactPorts
public import Lorentz.Transport.SelectedContacts

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery Function

private theorem oldRayPrefix_of_followed {ω : Config} {w : Vertex} {r : ℝ} {dir : Direction}
    (l : List Dart) (hfirst : l.head? = some ⟨w,dir⟩)
    (hfollow : TraceSegment.follows ω l) (region : Finset Vertex)
    (hmem : ∀ d ∈ l, d.head ∈ region)
    (havoid : ∀ d ∈ l, d.head ≠ w) (hfar : ∃ d ∈ l, 2*r < dist w.toPoint d.head.toPoint) :
    ∃ k : ℕ, 2*r < dist w.toPoint ((successor ω)^[k] (⟨w,dir⟩ : Dart)).head.toPoint ∧
      (∀ j < k, ((successor ω)^[j] (⟨w,dir⟩ : Dart)).head ≠ w) ∧
      ∀ j < k, ((successor ω)^[j] (⟨w,dir⟩ : Dart)).head ∈ region := by
  obtain ⟨d,hd,hdist⟩ := hfar
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem hd
  rw [follows_getElem_iterate ω _ l hfirst hfollow] at he
  refine ⟨k,he.symm ▸ hdist,?_,?_⟩
  · intro j hj
    rw [← follows_getElem_iterate ω _ l hfirst hfollow j (hj.trans hk)]
    exact havoid _ (List.getElem_mem _)
  · intro j hj
    rw [← follows_getElem_iterate ω _ l hfirst hfollow j (hj.trans hk)]
    exact hmem _ (List.getElem_mem _)

private theorem followed_tail_ne_of_predecessor {ω : Config} {w : Vertex}
    (l : List Dart) (h : TraceSegment.follows ω l) (d : Dart) (hd : d ∈ l)
    (hfirst : ∀ e, l.head? = some e → e.tail ≠ w)
    (hprev : ∀ j (hj : j+1 < l.length), (l[j]'(by omega)).head ≠ w) :
    d.tail ≠ w := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hd
  cases i with
  | zero =>
    exact hfirst d (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi,he])
  | succ i =>
    have hs := List.isChain_iff_getElem.mp h i hi
    rw [he] at hs
    have ht := (successor_tail ω l[i]).symm.trans (congrArg Dart.tail hs)
    exact ht ▸ hprev i hi

/-- The four old rays are obtained by following the two actual
bond-disjoint paths in both directions from their common contact.
The circuit's far witness is an endpoint of an interior dart, so both
ray prefixes reach it before returning. The return's two fixed outer
endpoints are the far witnesses on the other passage. -/
theorem contactPortPrefixes_of_split {ω : Config} (a b : Dart) (pre post middle : List Dart) (r : ℝ)
    (hR : TraceSegment.follows ω (pre ++ a :: successor ω a :: post))
    (hC : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hRN : ((pre ++ a :: successor ω a :: post).map Dart.bond).Nodup)
    (hCN : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (pre ++ a :: successor ω a :: post))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (hfarC : ∃ d ∈ middle, 2*r < dist a.head.toPoint d.head.toPoint ∧
      2*r < dist a.head.toPoint d.tail.toPoint)
    (hfarR : ∃ d ∈ successor ω a :: post, 2*r < dist a.head.toPoint d.head.toPoint)
    (hfarL : ∃ d ∈ pre ++ [a], 2*r < dist a.head.toPoint d.tail.toPoint)
    (hstart : ∀ d, (pre ++ [a]).head? = some d → d.tail ≠ a.head) :
    let C := (successor ω b :: middle) ++ [b]
    let L := pre ++ a :: successor ω a :: post
    Nonempty (ContactPortPrefixes ω a.head r b.direction.opposite
      ((C.map Dart.head).toFinset ∪ (C.map Dart.tail).toFinset)
      ((L.map Dart.head).toFinset ∪ (L.map Dart.tail).toFinset)) := by
  classical
  intro C L
  let w := a.head
  let Rf := successor ω a :: post
  let Rb := (pre ++ [a]).reverse.map Dart.reverse
  let Cf := successor ω b :: middle
  let Cb := (middle ++ [b]).reverse.map Dart.reverse
  let CR := (C.map Dart.head).toFinset ∪ (C.map Dart.tail).toFinset
  let LR := (L.map Dart.head).toFinset ∪ (L.map Dart.tail).toFinset
  have ha : a ∈ L := by simp [L]
  have has : successor ω a ∈ L := by simp [L]
  have hb : b ∈ C := by simp [C]
  have hbs : successor ω b ∈ C := by simp [C]
  have huniqR (d : Dart) (hd : d ∈ L) (hw : d.head = w) : d = a :=
    contact_unique_left_arrival ω L C a b d ha has hb hbs hd hh hw hRN hdis
  have huniqC (d : Dart) (hd : d ∈ C) (hw : d.head = w) : d = b :=
    contact_unique_left_arrival ω C L b a d hb hbs ha has hd hh.symm (hw.trans hh) hCN hdis.symm
  have hsR (d : Dart) (hd : d ∈ Rf) : d ∈ L := List.mem_append_right _ (List.mem_cons_of_mem _ hd)
  have hsL (d : Dart) (hd : d ∈ pre ++ [a]) : d ∈ L := by
    rw [show L = (pre ++ [a]) ++ Rf by simp [L,Rf]]
    exact List.mem_append_left _ hd
  have hsC (d : Dart) (hd : d ∈ Cf) : d ∈ C := List.mem_append_left _ hd
  have hsB (d : Dart) (hd : d ∈ middle ++ [b]) : d ∈ C := by simpa [C] using List.mem_cons_of_mem (successor ω b) hd
  have hnRf (d : Dart) (hd : d ∈ Rf) : d.head ≠ w := by
    intro hw
    have he := huniqR d (hsR d hd) hw
    change (L.map Dart.bond).Nodup at hRN
    rw [show L = pre ++ a :: Rf from rfl, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hRN
    exact hRN.2.1.1 (he ▸ List.mem_map_of_mem (f := Dart.bond) hd)
  have hnCf (d : Dart) (hd : d ∈ Cf) : d.head ≠ w := by
    intro hw
    have he := huniqC d (hsC d hd) hw
    change (C.map Dart.bond).Nodup at hCN
    rw [show C = Cf ++ [b] from rfl, List.map_append, List.nodup_append] at hCN
    exact hCN.2.2 d.bond (List.mem_map_of_mem hd) b.bond (by simp) (congrArg Dart.bond he)
  have hEqR : L = (pre ++ [a]) ++ Rf := by simp [L,Rf]
  have hEqC : C = successor ω b :: (middle ++ [b]) := by rfl
  have hfollowRf : TraceSegment.follows ω Rf :=
    (List.isChain_append.mp (hEqR ▸ hR : TraceSegment.follows ω ((pre ++ [a]) ++ Rf))).2.1
  have hfollowCf : TraceSegment.follows ω Cf := (List.isChain_append.mp hC).1
  have hpre : TraceSegment.follows ω (pre ++ [a]) :=
    (List.isChain_append.mp (hEqR ▸ hR : TraceSegment.follows ω ((pre ++ [a]) ++ Rf))).1
  have hfollowRb : TraceSegment.follows ω Rb := follows_reverse ω _ hpre
  have hfollowCb : TraceSegment.follows ω Cb := by
    apply follows_reverse
    exact List.IsChain.tail (hEqC ▸ hC : TraceSegment.follows ω (successor ω b :: (middle ++ [b])))
  have htR (d : Dart) (hd : d ∈ pre ++ [a]) : d.tail ≠ w := by
    apply followed_tail_ne_of_predecessor _ hpre d hd hstart
    intro j hj he
    have hlen : j < pre.length := by simpa using (show j+1 < (pre ++ [a]).length from hj)
    have hu := huniqR (pre[j]'hlen) (hsL _ (List.mem_append_left _ (List.getElem_mem hlen)))
      (by simpa only [List.getElem_append_left hlen] using he)
    have hnd : (L.map Dart.bond).Nodup := hRN
    rw [hEqR, List.map_append, List.nodup_append, List.map_append, List.nodup_append] at hnd
    exact hnd.1.2.2 _ (List.mem_map_of_mem (List.getElem_mem hlen)) a.bond (by simp) (congrArg Dart.bond hu)
  have htC (d : Dart) (hd : d ∈ middle ++ [b]) : d.tail ≠ w := by
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hd
    have hsucc : j+1 < C.length := by simpa [hEqC] using hj
    have hprev : j < Cf.length := by simpa [Cf] using Nat.lt_succ_of_le (by simpa using hj)
    have hstep := List.isChain_iff_getElem.mp hC j hsucc
    have ht : C[j+1] = d := by simpa only [hEqC,List.getElem_cons_succ] using he
    have hdprev : C[j] = Cf[j] := List.getElem_append_left hprev
    rw [ht,hdprev] at hstep
    have htail := (successor_tail ω Cf[j]).symm.trans (congrArg Dart.tail hstep)
    exact htail ▸ hnCf _ (List.getElem_mem hprev)
  have hmCf (d : Dart) (hd : d ∈ Cf) : d.head ∈ CR :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (hsC d hd)))
  have hmRf (d : Dart) (hd : d ∈ Rf) : d.head ∈ LR :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (hsR d hd)))
  have hmCb (d : Dart) (hd : d ∈ Cb) : d.head ∈ CR := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [Dart.head_reverse]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (hsB e (List.mem_reverse.mp he))))
  have hmRb (d : Dart) (hd : d ∈ Rb) : d.head ∈ LR := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [Dart.head_reverse]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (hsL e (List.mem_reverse.mp he))))
  have hnRb (d : Dart) (hd : d ∈ Rb) : d.head ≠ w := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [Dart.head_reverse]
    exact htR e (List.mem_reverse.mp he)
  have hnCb (d : Dart) (hd : d ∈ Cb) : d.head ≠ w := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [Dart.head_reverse]
    exact htC e (List.mem_reverse.mp he)
  have farCf : ∃ d ∈ Cf, 2*r < dist w.toPoint d.head.toPoint := by
    obtain ⟨d,hd,hf,_⟩ := hfarC
    exact ⟨d,List.mem_cons_of_mem _ hd,hf⟩
  have farCb : ∃ d ∈ Cb, 2*r < dist w.toPoint d.head.toPoint := by
    obtain ⟨d,hd,_,hf⟩ := hfarC
    exact ⟨d.reverse, List.mem_map_of_mem (f := Dart.reverse) (List.mem_reverse.mpr (List.mem_append_left _ hd)),
      by rwa [Dart.head_reverse]⟩
  have farRb : ∃ d ∈ Rb, 2*r < dist w.toPoint d.head.toPoint := by
    obtain ⟨d,hd,hf⟩ := hfarL
    exact ⟨d.reverse,List.mem_map_of_mem (f := Dart.reverse) (List.mem_reverse.mpr hd),by rwa [Dart.head_reverse]⟩
  let ac := b.direction.opposite
  let ar := a.direction.opposite
  let bc := (ω w).mate ac
  let br := (ω w).mate ar
  have hCf : Cf.head? = some ⟨w,bc⟩ := by
    change some (successor ω b) = _
    congr 1
    apply Dart.ext ((successor_tail ω b).trans hh.symm)
    change (ω b.head).mate ac = (ω a.head).mate ac
    rw [hh]
  have hCb : Cb.head? = some ⟨w,ac⟩ := by
    simp only [Cb,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.map_cons,List.head?_cons]
    congr 1
    exact Dart.ext hh.symm rfl
  have hRf : Rf.head? = some ⟨w,br⟩ := rfl
  have hRb : Rb.head? = some ⟨w,ar⟩ := by
    simp [Rb,w,ar]
    rfl
  obtain ⟨rcf,hcf₁,hcf₂,hcf₃⟩ :=
    oldRayPrefix_of_followed Cf hCf hfollowCf CR hmCf hnCf farCf
  obtain ⟨rcb,hcb₁,hcb₂,hcb₃⟩ :=
    oldRayPrefix_of_followed Cb hCb hfollowCb CR hmCb hnCb farCb
  obtain ⟨rrf,hrf₁,hrf₂,hrf₃⟩ :=
    oldRayPrefix_of_followed Rf hRf hfollowRf LR hmRf hnRf hfarR
  obtain ⟨rrb,hrb₁,hrb₂,hrb₃⟩ :=
    oldRayPrefix_of_followed Rb hRb hfollowRb LR hmRb hnRb farRb
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ω L C a b ha has hb hh hdis
  have hAcBr : br ≠ ac := hsep
  have hArBc : ar ≠ bc := by
    intro he
    apply hAcBr
    have hm := congrArg (ω w).mate he
    simpa [br,bc,Pairing.mate_mate] using hm
  have hBrBc : br ≠ bc := by
    intro he
    apply hne
    simpa [br,bc,Pairing.mate_mate] using congrArg (ω w).mate he
  have hports (d : Direction) : d = ar ∨ d = ac ∨ d = br ∨ d = bc :=
    contact_consumes_ports (ω w) ar ac hne hsep d
  have hall (d : Direction) : ∃ k, 2*r < dist w.toPoint ((successor ω)^[k] (⟨w,d⟩ : Dart)).head.toPoint ∧
      (∀ j < k, ((successor ω)^[j] (⟨w,d⟩ : Dart)).head ≠ w) ∧
      ∀ j < k, let x := ((successor ω)^[j] (⟨w,d⟩ : Dart)).head
        (d = ac ∨ d = bc → x ∈ CR) ∧ (¬ (d = ac ∨ d = bc) → x ∈ LR) := by
    rcases hports d with rfl | rfl | rfl | rfl
    · exact ⟨rrb,hrb₁,hrb₂,fun j hj ↦ ⟨fun h ↦ (h.elim hne hArBc).elim,fun _ ↦ hrb₃ j hj⟩⟩
    · exact ⟨rcb,hcb₁,hcb₂,fun j hj ↦ ⟨fun _ ↦ hcb₃ j hj,fun h ↦ (h (Or.inl rfl)).elim⟩⟩
    · exact ⟨rrf,hrf₁,hrf₂,fun j hj ↦ ⟨fun h ↦ (h.elim hAcBr hBrBc).elim,fun _ ↦ hrf₃ j hj⟩⟩
    · exact ⟨rcf,hcf₁,hcf₂,fun j hj ↦ ⟨fun _ ↦ hcf₃ j hj,fun h ↦ (h (Or.inr rfl)).elim⟩⟩
  choose k hk hno hm using hall
  exact ⟨⟨k,hk,hno,hm⟩⟩

private theorem vertical_dist_bound (x y : Vertex) :
    |(x.2 : ℝ) - y.2| ≤ dist x.toPoint y.toPoint := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_right _ _

/-- The genuine rounded terminal return and the marked deep circuit bond
supply the four physical old-port exit certificates at every large-branch
inspection radius. The two return rays stop at their fixed supporting row. -/
theorem contactPortPrefixes_of_registeredReturn {cut : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns cut ω near s) (hs : 0 < s) (ret : R.returns)
    (a b : Dart) (pre post middle : List Dart) (radius : ℝ)
    (hrad : 2 * radius < (s : ℝ))
    (htrace : ret.val.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcycleN : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hh : a.head = b.head)
    (hmin : near.2 ≤ b.head.2)
    (hdis : Disjoint (TraceSegment.support (ret.val.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (depth : CutLine) (haxis : depth.axis = .vertical)
    (hlevel : depth.level = (lowerSupportRow near.2 s : ℝ) + 12 * s + 1 / 2)
    (hdeep : ∃ d ∈ middle, depth.Straddles d) :
    let C := (successor ω b :: middle) ++ [b]
    let L := ret.val.trace ω
    Nonempty (ContactPortPrefixes ω a.head radius b.direction.opposite
      ((C.map Dart.head).toFinset ∪ (C.map Dart.tail).toFinset)
      ((L.map Dart.head).toFinset ∪ (L.map Dart.tail).toFinset)) := by
  intro C L
  have hfollow := ret.val.trace_follows ω
  have hnodup := ret.val.trace_bond_nodup ω
  rw [htrace] at hfollow hnodup hdis
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hrow : (s : ℝ) < (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) := by
    exact_mod_cast (lowerSupportRow_margin near.2 s hs).1
  have hnear : (near.2 : ℝ) ≤ a.head.2 := by
    rw [hh]
    exact_mod_cast hmin
  have hlineFar (x : Vertex) (hx : x.2 = lowerSupportRow near.2 s) :
      2*radius < dist a.head.toPoint x.toPoint := by
    apply lt_of_lt_of_le _ (vertical_dist_bound _ _)
    rw [abs_of_nonneg (by rw [hx]; exact sub_nonneg.mpr (by linarith only [hrow,hnear,hs₁])), hx]
    linarith only [hrad,hrow,hnear]
  have ha : a ∈ ret.val.trace ω := by simp [htrace]
  have haRow := transportReturn_vertex_row_le R ret a ha a.head (Or.inr rfl)
  have hdeeper (x : Vertex) (hx : depth.level - 1 < (x.2 : ℝ)) :
      2*radius < dist a.head.toPoint x.toPoint := by
    have hneg : (a.head.2 : ℝ) - x.2 < 0 := by
      rw [hlevel] at hx
      linarith only [haRow,hx,hs₁]
    apply lt_of_lt_of_le _ (vertical_dist_bound _ _)
    rw [abs_of_neg hneg]
    rw [hlevel] at hx
    linarith only [hrad,haRow,hx,hs₁]
  have hfarc : ∃ d ∈ middle, 2*radius < dist a.head.toPoint d.head.toPoint ∧
      2*radius < dist a.head.toPoint d.tail.toPoint := by
    obtain ⟨d,hd,hdeep⟩ := hdeep
    unfold CutLine.Straddles at hdeep
    rw [haxis] at hdeep
    change (((d.tail.2 : ℝ) < depth.level ∧ depth.level < (d.head.2 : ℝ)) ∨
      ((d.head.2 : ℝ) < depth.level ∧ depth.level < (d.tail.2 : ℝ))) at hdeep
    obtain ⟨hhstep,htstep⟩ := transport_dart_row_step d
    refine ⟨d,hd,hdeeper _ ?_,hdeeper _ ?_⟩
    · rcases hdeep with hh | ht
      · linarith only [hh.2]
      · linarith only [ht.2,htstep]
    · rcases hdeep with hh | ht
      · linarith only [hh.2,hhstep]
      · linarith only [ht.2]
  have hl := R.last_eq ret
  rw [htrace, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
  have hl' : (successor ω a :: post).getLast? = some (R.last ret) := by
    simpa only [List.getLast?_cons_cons] using hl
  have hright : ∃ d ∈ successor ω a :: post, 2*radius < dist a.head.toPoint d.head.toPoint := by
    obtain ⟨rest,hrest⟩ := List.getLast?_eq_some_iff.mp hl'
    refine ⟨R.last ret,?_,hlineFar _ (R.finish_row ret)⟩
    rw [hrest]
    simp
  have hhead := terminal_head?_eq ret.val ω
  rw [htrace, show pre ++ a :: successor ω a :: post = (pre ++ [a]) ++ (successor ω a :: post) by simp,
    List.head?_append_of_ne_nil _ (by simp : pre ++ [a] ≠ [])] at hhead
  have hleft : ∃ d ∈ pre ++ [a], 2*radius < dist a.head.toPoint d.tail.toPoint := by
    obtain ⟨rest,hrest⟩ := List.head?_eq_some_iff.mp hhead
    refine ⟨ret.val.dart,?_,hlineFar _ (R.start_row ret)⟩
    rw [hrest]
    simp
  have hstart (d : Dart) (hd : (pre ++ [a]).head? = some d) : d.tail ≠ a.head := by
    have he : d = ret.val.dart := Option.some.inj (hd.symm.trans hhead)
    subst d
    intro he
    rw [← he, R.start_row ret] at hnear
    linarith only [hrow,hnear,hs₁]
  dsimp only [L]
  rw [htrace]
  exact contactPortPrefixes_of_split a b pre post middle radius hfollow hcycle hnodup hcycleN
    hh hdis hfarc hright hleft hstart

end Lorentz.Transport
