import LorentzMirror.Escape.Coefficient.PhysicalRays
import LorentzMirror.Escape.Coefficient.CycleSaturation

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- Off the rare exploration event, the actual compressed trail has a
saturated two-axis base cycle and its remaining ears each use one axis. -/
theorem goodShortReturn_saturated_cycle {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    {p : ℝ} (hη : ValidMarks η) (hN : 0 < N) (hcut : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (hgood : η ∉ badShortExploration s p) :
    ∃ c : RootedCycle (compressedGraph s η N),
      c.2.val.edges.head? = (compressedWalk s η N hη).edges.head? ∧
      ∃ es : List (EarWalk (compressedGraph s η N)), AttachedEars _ (cycleVertices c) es ∧
        ((compressedWalk s η N hη).edges : Multiset (Sym2 (Site d))) =
          cycleEdges c + (es.map earEdges).sum ∧
        (axesOf c.2.val (compressedGraph_axisAligned hη) hd).card = 2 ∧
        deficit c.2.val.support.toFinset = 2 ∧
        Set.InjOn (fun j =>
          let i := walkAxis c.2.val (compressedGraph_axisAligned hη) hd j
          (i,c.2.val.getVert (j+1) i)) (Finset.range c.2.val.length : Set ℕ) ∧
        ∀ e ∈ es, (axesOf e.2.2.val (compressedGraph_axisAligned hη) hd).card = 1 := by
  have hm := few_coincidences_off_badShort hη hgood hcut hret hfirst
  obtain ⟨c,hc,es,ha,he,h⟩ := compressedReturn_small_deficit hη hN hret hfirst hd hm
  obtain ⟨haxes,hdef,hears⟩ := h (compressedCycle_two_axes hη hfirst hd c)
  exact ⟨c,hc,es,ha,he,haxes,hdef,
    cycle_arrival_injective_of_deficit_eq c.2.val c.2.property _ hd (hdef.trans (congrArg (fun n : ℕ => (n : ℤ)) haxes.symm)),
    hears⟩

/-- A strict local maximum along one coordinate is impossible along a
compressed trail, because the two incident edges would share its ray. -/
theorem compressedTrail_no_peak {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s)
    {u v : Site d} (w : (compressedGraph s η N).Walk u v) (hw : w.IsTrail)
    (i : Fin d) (j : ℕ) (hj : j+1 < w.length)
    (hleft : w.getVert j i < w.getVert (j+1) i)
    (hright : w.getVert (j+2) i < w.getVert (j+1) i) : False := by
  have he := compressedGraph_ray_unique hη hfirst
    (w.adj_getVert_succ (i := j) (by omega)).symm (w.adj_getVert_succ hj) hleft hright
  have hJ : j < w.edges.length := by rw [Walk.length_edges]; omega
  have hK : j+1 < w.edges.length := by rwa [Walk.length_edges]
  have hedge : w.edges[j] = w.edges[j+1] := by
    rw [Walk.getElem_edges hJ,Walk.getElem_edges hK]
    exact Sym2.eq_iff.mpr (Or.inr ⟨he,rfl⟩)
  have h := List.nodup_iff_injective_getElem.mp hw.edges_nodup
    (show (fun k : Fin w.edges.length => w.edges[k.val]) ⟨j,hJ⟩ =
      (fun k : Fin w.edges.length => w.edges[k.val]) ⟨j+1,hK⟩ from hedge)
  have hh := congrArg Fin.val h
  simp at hh


private theorem coordinate_step_ne {G : SimpleGraph (Site d)} {u v : Site d}
    (w : G.Walk u v) (hG : AxisAligned G) (hd : 0 < d) (i : Fin d)
    (j : ℕ) (hj : j < w.length) (hi : walkAxis w hG hd j = i) :
    w.getVert (j+1) i ≠ w.getVert j i := by
  intro he
  apply (w.adj_getVert_succ hj).ne
  ext k
  by_cases hk : k = i
  · subst k
    exact he.symm
  · exact (walkAxis_off w hG hd hj k (by simpa only [hi] using hk)).symm

/-- When a single-axis subtrail ends at or below its starting coordinate,
its first segment goes in the negative direction. -/
theorem compressedTrail_down_first {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    {u v : Site d} (w : (compressedGraph s η N).Walk u v) (hw : w.IsTrail)
    (i : Fin d) {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (haxis : ∀ j, a ≤ j → j < b → walkAxis w (compressedGraph_axisAligned hη) hd j = i)
    (hend : w.getVert b i ≤ w.getVert a i) : w.getVert (a+1) i < w.getVert a i := by
  by_contra! h
  have hne (j : ℕ) (ha : a ≤ j) (hj : j < b) := coordinate_step_ne w
    (compressedGraph_axisAligned hη) hd i j (hj.trans_le hb) (haxis j ha hj)
  have hup : ∀ j, a ≤ j → j < b → w.getVert j i < w.getVert (j+1) i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun hb' => lt_of_le_of_ne h (hne _ le_rfl hb').symm
    | succ j hj ih =>
      intro hjb
      refine lt_of_le_of_ne (le_of_not_gt fun hdown => ?_) (hne _ (by omega) hjb).symm
      exact compressedTrail_no_peak hη hfirst w hw i j (hjb.trans_le hb) (ih (by omega)) hdown
  have hle (j : ℕ) (hj : a+1 ≤ j) (hjb : j ≤ b) : w.getVert (a+1) i ≤ w.getVert j i := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans (hup j (by omega) (by omega)).le
  exact (not_lt_of_ge hend) ((hup a le_rfl hab).trans_le (hle b (by omega) le_rfl))


/-- If the end is at or above the beginning of a single-axis subtrail, the
segment entering the end comes from below. -/
theorem compressedTrail_down_last {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    {u v : Site d} (w : (compressedGraph s η N).Walk u v) (hw : w.IsTrail)
    (i : Fin d) {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (haxis : ∀ j, a ≤ j → j < b → walkAxis w (compressedGraph_axisAligned hη) hd j = i)
    (hend : w.getVert a i ≤ w.getVert b i) : w.getVert (b-1) i < w.getVert b i := by
  by_contra! h
  have hne (j : ℕ) (ha : a ≤ j) (hj : j < b) := coordinate_step_ne w
    (compressedGraph_axisAligned hη) hd i j (hj.trans_le hb) (haxis j ha hj)
  have hlast : w.getVert b i < w.getVert (b-1) i := by
    apply lt_of_le_of_ne h
    simpa only [show b-1+1=b by omega] using hne (b-1) (by omega) (by omega)
  have hdown : ∀ n j, b - j = n → a ≤ j → j < b →
      w.getVert (j+1) i < w.getVert j i := by
    intro n
    induction n with
    | zero => intro j hn ha hj; omega
    | succ n ih =>
      intro j hn ha hj
      by_cases he : j+1 = b
      · rwa [he,show j = b-1 by omega]
      · have hs : j+1 < b := by omega
        have hnext := ih (j+1) (by omega) (by omega) hs
        refine lt_of_le_of_ne (le_of_not_gt fun hup => ?_) (hne j ha hj)
        exact compressedTrail_no_peak hη hfirst w hw i j (hs.trans_le hb) hup hnext
  have hle (j : ℕ) (hj : a ≤ j) (hjb : j ≤ b) : w.getVert j i ≤ w.getVert a i := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (hdown _ j rfl hj (by omega)).le.trans (ih (by omega))
  exact (not_lt_of_ge hend) (hlast.trans_le (hle (b-1) (by omega) (by omega)))


/-- Two collinear vertices of a saturated physical cycle share a single
cyclic run. In particular the higher vertex has a cycle edge toward the lower. -/
theorem saturatedCycle_down_edge {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s) (hd : 0 < d)
    (c : RootedCycle (compressedGraph s η N)) (hc : deficit c.2.val.support.toFinset = 2)
    {u v : Site d} (hu : u ∈ c.2.val.support) (hv : v ∈ c.2.val.support)
    (i : Fin d) (hoff : ∀ k ≠ i, v k = u k) (hlo : v i < u i) :
    ∃ x, (compressedGraph s η N).Adj u x ∧ x i < u i ∧ s(u,x) ∈ c.2.val.edges := by
  classical
  let G := compressedGraph s η N
  let ha : AxisAligned G := compressedGraph_axisAligned hη
  let w := c.2.val.rotate u hu
  have hw : w.IsCycle := c.2.property.rotate hu
  have hs : w.support.toFinset = c.2.val.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact Walk.mem_support_rotate_iff _ _ _
  have hdef : deficit w.support.toFinset = 2 := by rw [hs]; exact hc
  let A := axesOf w ha hd
  have hA : A.card = 2 := by
    have h₁ := compressedCycle_two_axes hη hfirst hd ⟨u,w,hw⟩
    have h₂ := cycle_deficit_ge w hw ha hd
    change 2 ≤ A.card at h₁
    change (A.card : ℤ) ≤ _ at h₂
    omega
  have hinj := cycle_arrival_injective_of_deficit_eq w hw ha hd
    (show deficit w.support.toFinset = (A.card : ℤ) by simp [hdef,hA])
  have hv' : v ∈ w.support := (Walk.mem_support_rotate_iff _ _ _).mpr hv
  obtain ⟨b,hbv,hb⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
  have hbe : w.getVert b i < w.getVert 0 i := by simpa [hbv] using hlo
  have hb₀ : 0 < b := by
    by_contra! he
    have hbz : b = 0 := by omega
    exact (lt_irrefl _) (by simpa only [hbz] using hbe)
  have hbL : b < w.length := by
    refine lt_of_le_of_ne hb fun he => ?_
    exact (lt_irrefl (u i)) (by simpa [he] using hbe)
  have hi : i ∈ A := by
    by_contra h
    have he := fixed_to_end w.getVert (walkAxis w ha hd)
      (L := b) (fun _ hj => walkAxis_off w ha hd (hj.trans_le hb))
      i 0 (Nat.zero_le _) (fun j _ hj he => h
        (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (hj.trans_le hb),he⟩))
    exact hbe.ne he
  obtain ⟨k,hk,hki⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) i
  have hall (j : ℕ) (hj : j < w.length) (hj' : walkAxis w ha hd j ≠ k) :
      walkAxis w ha hd j = i := by
    have hA' : {i,k} = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hk⟩)
      (by simp [hA,hki.symm])
    have hm : walkAxis w ha hd j ∈ A :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    rw [← hA',Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_right hj'
  have hclose : w.getVert w.length = w.getVert 0 := by simp
  have hbv' : w.getVert 0 k = w.getVert b k := by simpa [hbv] using (hoff k hki).symm
  have hArc := cyclic_coordinate_block w.getVert (walkAxis w ha hd) hclose
    (fun j hj => walkAxis_off w ha hd hj) hinj (Nat.zero_le b) hb k hbv'
  have hperm := (c.2.val.rotate_edges u hu).perm
  rcases hArc with hArc | hArc
  · have hd' := compressedTrail_down_first hη hfirst hd w hw.isTrail i hb₀ hb
      (fun j hj₀ hj => hall j (hj.trans_le hb) (hArc j hj₀ hj)) hbe.le
    refine ⟨w.snd,Walk.adj_snd hw.not_nil,by simpa using hd',?_⟩
    apply hperm.mem_iff.mp
    apply (Walk.mk_mem_edges_iff_exists w).mpr
    exact ⟨0, by omega,by simp⟩
  · have hd' := compressedTrail_down_last hη hfirst hd w hw.isTrail i hbL le_rfl
      (fun j hj hjL => hall j hjL (hArc j hjL (Or.inr hj))) (by simpa using hbe.le)
    refine ⟨w.penultimate,(Walk.adj_penultimate hw.not_nil).symm,by simpa using hd',?_⟩
    apply hperm.mem_iff.mp
    apply (Walk.mk_mem_edges_iff_exists w).mpr
    refine ⟨w.length-1,by omega,?_⟩
    rw [show w.length-1+1=w.length by omega,Walk.getVert_length,Sym2.eq_swap]

end

end LorentzMirror.Escape.Coefficient
