import LorentzMirror.Escape.Coefficient.ReturnGeometry

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

private theorem closed_one_axis_trail_absurd {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    {u : Site d} (w : (compressedGraph s η N).Walk u u) (hw : w.IsTrail)
    (hL : 0 < w.length) (i : Fin d)
    (haxis : ∀ j < w.length, walkAxis w (compressedGraph_axisAligned hη) hd j = i) : False := by
  have hn := Walk.not_nil_iff_lt_length.mpr hL
  have h₂ : 1 < w.length := by
    by_contra! h
    have he : w.length = 1 := by omega
    have ha := Walk.adj_snd hn
    exact ha.ne (by rw [show w.snd = w.getVert w.length by simp [he],Walk.getVert_length])
  have hfirst' : w.snd i < u i := by
    simpa using compressedTrail_down_first hη hfirst hd w hw i hL le_rfl
      (fun j _ hj => haxis j hj) (by simp)
  have hlast' : w.penultimate i < u i := by
    simpa using compressedTrail_down_last hη hfirst hd w hw i hL le_rfl
      (fun j _ hj => haxis j hj) (by simp)
  have he := compressedGraph_ray_unique hη hfirst (Walk.adj_snd hn)
    (Walk.adj_penultimate hn).symm hfirst' hlast'
  have ha : 0 < w.edges.length := by simpa using hL
  have hb : w.length-1 < w.edges.length := by rw [Walk.length_edges]; omega
  have hh : w.edges[0] = w.edges[w.length-1] := by
    rw [Walk.getElem_edges ha,Walk.getElem_edges hb,
      show w.length-1+1=w.length by omega, Walk.getVert_zero, Walk.getVert_length]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,he⟩)
  have h := List.nodup_iff_injective_getElem.mp hw.edges_nodup
    (show (fun k : Fin w.edges.length => w.edges[k.val]) ⟨0,ha⟩ =
      (fun k : Fin w.edges.length => w.edges[k.val]) ⟨w.length-1,hb⟩ from hh)
  have hc : 0 = w.length-1 := congrArg Fin.val h
  omega

private theorem one_axis_ear_hits_cycle {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (c : RootedCycle (compressedGraph s η N)) (hc : deficit c.2.val.support.toFinset = 2)
    (e : EarWalk (compressedGraph s η N)) (hw : e.2.2.val.IsTrail)
    (h₁ : e.1 ∈ cycleVertices c) (h₂ : e.2.1 ∈ cycleVertices c)
    (ha : (axesOf e.2.2.val (compressedGraph_axisAligned hη) hd).card = 1) :
    ∃ a ∈ cycleEdges c, a ∈ earEdges e := by
  classical
  obtain ⟨u,v,w,hlen,_⟩ := e
  let hG := compressedGraph_axisAligned hη (s := s) (N := N)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha
  have haxis (j : ℕ) (hj : j < w.length) : walkAxis w hG hd j = i := by
    have hm : walkAxis w hG hd j ∈ axesOf w hG hd :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    rw [hi] at hm
    exact Finset.mem_singleton.mp hm
  have hoff (k : Fin d) (hk : k ≠ i) : v k = u k := by
    have he := fixed_to_end w.getVert (walkAxis w hG hd)
      (fun _ hj => walkAxis_off w hG hd hj) k 0 (Nat.zero_le w.length)
      (fun j _ hj he => hk (he.symm.trans (haxis j hj)))
    simpa using he
  have hn := Walk.not_nil_iff_lt_length.mpr hlen
  rcases lt_trichotomy (v i) (u i) with hlu | heu | huv
  · obtain ⟨x,hx,hxi,hxe⟩ := saturatedCycle_down_edge hη hfirst hd c hc h₁ h₂ i hoff hlu
    have hfirst' : w.snd i < u i := by
      simpa using compressedTrail_down_first hη hfirst hd w hw i hlen le_rfl
        (fun j _ hj => haxis j hj) (by simpa using hlu.le)
    have he := compressedGraph_ray_unique hη hfirst (Walk.adj_snd hn) hx hfirst' hxi
    refine ⟨s(u,x),hxe,?_⟩
    change s(u,x) ∈ w.edges
    apply (Walk.mk_mem_edges_iff_exists w).mpr
    exact ⟨0,hlen,by simp [he]⟩
  · have he : u = v := funext fun k => by
      by_cases hk : k = i
      · subst k; exact heu.symm
      · exact (hoff k hk).symm
    subst v
    exact (closed_one_axis_trail_absurd hη hfirst hd w hw hlen i haxis).elim
  · obtain ⟨x,hx,hxi,hxe⟩ := saturatedCycle_down_edge hη hfirst hd c hc h₂ h₁ i
      (fun k hk => (hoff k hk).symm) huv
    have hlast' : w.penultimate i < v i := by
      simpa using compressedTrail_down_last hη hfirst hd w hw i hlen le_rfl
        (fun j _ hj => haxis j hj) (by simpa using huv.le)
    have he := compressedGraph_ray_unique hη hfirst (Walk.adj_penultimate hn).symm hx hlast' hxi
    refine ⟨s(v,x),hxe,?_⟩
    change s(v,x) ∈ w.edges
    apply (Walk.mk_mem_edges_iff_exists w).mpr
    refine ⟨w.length-1,by omega,?_⟩
    rw [show w.length-1+1=w.length by omega,Walk.getVert_length]
    exact Sym2.eq_iff.mpr (Or.inr ⟨he,rfl⟩)

theorem saturatedCycle_no_ears {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (c : RootedCycle (compressedGraph s η N)) (hc : deficit c.2.val.support.toFinset = 2)
    (es : List (EarWalk (compressedGraph s η N))) (he : AttachedEars _ (cycleVertices c) es)
    (hn : (cycleEdges c + (es.map earEdges).sum).Nodup)
    (ha : ∀ e ∈ es, (axesOf e.2.2.val (compressedGraph_axisAligned hη) hd).card = 1) :
    es = [] := by
  cases he with
  | nil => rfl
  | @cons _ e es h₁ h₂ _ _ =>
    have hm := Multiset.nodup_add.mp hn
    have hsum : (earEdges e + (es.map earEdges).sum).Nodup := hm.2.1
    have hw : e.2.2.val.IsTrail := ⟨(Multiset.nodup_add.mp hsum).1⟩
    obtain ⟨a,hac,hae⟩ := one_axis_ear_hits_cycle hη hfirst hd c hc e hw h₁ h₂
      (ha e List.mem_cons_self)
    exact ((Multiset.disjoint_left.mp hm.2.2) hac
      (show a ∈ earEdges e + (es.map earEdges).sum from Multiset.mem_add.mpr (Or.inl hae))).elim


private theorem tail_support_toFinset {G : SimpleGraph (Site d)} {u : Site d}
    (w : G.Walk u u) (hn : ¬w.Nil) : w.support.tail.toFinset = w.support.toFinset := by
  classical
  ext x
  simp only [List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · cases w with
    | nil => exact (hn (by simp)).elim
    | cons h p =>
      simp only [Walk.support_cons,List.tail_cons,List.mem_cons]
      rintro (rfl | h)
      · exact Walk.end_mem_support p
      · exact h

private theorem cycle_of_cycle_edges {G : SimpleGraph (Site d)} {u : Site d}
    (w : G.Walk u u) (hw : w.IsTrail) (hn : ¬w.Nil) (c : RootedCycle G)
    (he : (w.edges : Multiset (Sym2 (Site d))) = cycleEdges c) : w.IsCycle := by
  classical
  have hc : ¬c.2.val.Nil := c.2.property.not_nil
  have hs := support_eq_fold_of_ear_edges w hn c []
    (show (w.edges : Multiset (Sym2 (Site d))) = cycleEdges c + ([].map earEdges).sum by simpa)
  have hs' : w.support.toFinset = c.2.val.support.toFinset := hs
  have he' : w.length = c.2.val.length := by
    have h := congrArg Multiset.card he
    simpa [cycleEdges] using h
  have hc' := c.2.property.support_nodup
  have hcard := List.toFinset_card_of_nodup hc'
  rw [tail_support_toFinset c.2.val hc, List.length_tail, Walk.length_support] at hcard
  have hw' : w.support.tail.toFinset.card = w.support.tail.length := by
    rw [tail_support_toFinset w hn,hs',List.length_tail,Walk.length_support,he']
    exact hcard
  refine ⟨⟨hw,fun h => hn (h ▸ (by simp : (Walk.nil : G.Walk u u).Nil))⟩,?_⟩
  have hm : (↑w.support.tail : Multiset (Site d)).toFinset.card =
      (↑w.support.tail : Multiset (Site d)).card := by
    simpa only [List.toFinset_coe, Multiset.coe_card] using hw'
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hm

/-- An actual short return outside the exceptional event is a simple
compressed cycle, with two axes and distinct tagged arrival coordinates. -/
theorem goodShortReturn_compressed_isCycle {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    {p : ℝ} (hη : ValidMarks η) (hN : 0 < N) (hcut : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hgood : η ∉ badShortExploration s p) :
    ∃ he : compressedPoint s η N (compressedLength s η N) = compressedPoint s η N 0,
      let w := (compressedWalk s η N hη).copy rfl he
      w.IsCycle ∧ (axesOf w (compressedGraph_axisAligned hη) hd).card = 2 ∧
        Set.InjOn (fun j =>
          let i := walkAxis w (compressedGraph_axisAligned hη) hd j
          (i,w.getVert (j+1) i)) (Finset.range w.length : Set ℕ) := by
  classical
  have he : compressedPoint s η N (compressedLength s η N) = compressedPoint s η N 0 := by
    unfold compressedPoint
    rw [compressedTime_last,compressedTime_zero,hret]
    rfl
  let w := (compressedWalk s η N hη).copy rfl he
  have hw : w.IsTrail := by simpa [w] using compressedWalk_isTrail hη hfirst
  have hlen := congrArg List.length (indexedWalk_edges (compressedPoint s η N)
    (compressedLength s η N) (fun j hj => compressedGraph_adj hη hj) 0
    (compressedLength s η N) (by omega))
  have hwl : w.length = compressedLength s η N := by simpa [w,compressedWalk] using hlen
  have hn : ¬w.Nil := by
    rw [← Walk.length_eq_zero_iff,hwl]
    exact (compressed_length_pos hN).ne'
  obtain ⟨c,_,es,ha,he',_,hc,_,hears⟩ :=
    goodShortReturn_saturated_cycle hη hN hcut hret hfirst hd hgood
  have hwe : (w.edges : Multiset (Sym2 (Site d))) = cycleEdges c + (es.map earEdges).sum := by
    simpa [w] using he'
  have hn' : (cycleEdges c + (es.map earEdges).sum).Nodup := hwe ▸ hw.edges_nodup
  have hz := saturatedCycle_no_ears hη hfirst hd c hc es ha hn' hears
  subst es
  have hs := support_eq_fold_of_ear_edges w hn c [] hwe
  have hdef : deficit w.support.toFinset = 2 := by
    rw [hs,List.foldl_nil]
    exact hc
  have hwc := cycle_of_cycle_edges w hw hn c (by simpa using hwe)
  have haxes := compressedCycle_two_axes hη hfirst hd ⟨_,w,hwc⟩
  have hle := cycle_deficit_ge w hwc (compressedGraph_axisAligned hη) hd
  have heq : (axesOf w (compressedGraph_axisAligned hη) hd).card = 2 := by
    change 2 ≤ (axesOf w (compressedGraph_axisAligned hη) hd).card at haxes
    omega
  exact ⟨he,hwc,heq,cycle_arrival_injective_of_deficit_eq w hwc _ hd (by simp [hdef,heq])⟩

end

end LorentzMirror.Escape.Coefficient
