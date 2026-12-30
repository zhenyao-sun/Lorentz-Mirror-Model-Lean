import LorentzMirror.Escape.Coefficient.PhysicalDeficit

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

noncomputable section

private theorem scaled_port_of_negative {v : Port d} {i : Fin d} {n : ℕ}
    (h : (n • v.displacement) i < 0) : v = (i,false) := by
  obtain ⟨j,b⟩ := v
  by_cases hij : i = j
  · subst j
    cases b
    · rfl
    · simp [Port.displacement] at h
      omega
  · simp [Port.displacement, hij] at h

/-- An incident segment determines a physical departure bond at its endpoint,
with the reversed last bond used when the segment arrives at that endpoint. -/
private theorem incident_departure {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) {j : ℕ} (hj : j < compressedLength s η N)
    {u v : Site d} (he : s(u,v) = s(compressedPoint s η N j, compressedPoint s η N (j+1))) :
    ∃ t : ℕ, compressedTime s η N j ≤ t ∧ t < compressedTime s η N (j+1) ∧
      ∃ port : Port d, physicalBond (walk s η t) = physicalBond (u,port) ∧
        v = u + (compressedTime s η N (j+1) - compressedTime s η N j) • port.displacement := by
  have ht := compressedTime_lt s η N (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
  change compressedTime s η N j < compressedTime s η N (j+1) at ht
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,le_rfl,ht,_,rfl,compressedPoint_step hη hj⟩
  · refine ⟨compressedTime s η N (j+1)-1,by omega,by omega,(walk s η (compressedTime s η N j)).2.opposite,?_,?_⟩
    · rw [← physicalBond_reverseState, compressed_last_orientation hη hj]
    · rw [Port.displacement_opposite, smul_neg]
      exact eq_add_neg_of_add_eq (compressedPoint_step hη hj).symm

/-- The compressed physical graph has at most one incident segment extending
from a vertex in the negative direction of a given coordinate. -/
theorem compressedGraph_ray_unique {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s)
    {u v w : Site d} {i : Fin d}
    (hv : (compressedGraph s η N).Adj u v) (hw : (compressedGraph s η N).Adj u w)
    (hvi : v i < u i) (hwi : w i < u i) : v = w := by
  have hvne := hv.ne
  rw [compressedGraph, SimpleGraph.fromEdgeSet_adj] at hv hw
  obtain ⟨⟨j,hj,hje⟩,_⟩ := hv
  obtain ⟨⟨k,hk,hke⟩,_⟩ := hw
  obtain ⟨t,ht₁,ht₂,a,hta,hva⟩ := incident_departure hη hj hje
  obtain ⟨q,hq₁,hq₂,b,hqb,hwa⟩ := incident_departure hη hk hke
  have hport (v : Site d) (a : Port d) (n : ℕ)
      (he : v = u + n • a.displacement) (hi : v i < u i) : a = (i,false) := by
    apply scaled_port_of_negative (n := n)
    rw [he, Pi.add_apply] at hi
    omega
  have ha := hport v a _ hva hvi
  have hb := hport w b _ hwa hwi
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ compressedLength s η N) :
      compressedTime s η N i ≤ compressedTime s η N j := by
    rcases hij.lt_or_eq with h | rfl
    · exact (compressedTime_lt s η N h hj).le
    · exact le_rfl
  have ht : t < N := (ht₂.trans_le (hmono _ _ (Nat.succ_le_of_lt hj) le_rfl)).trans_le
    (compressedTime_last s η N).le
  have hq : q < N := (hq₂.trans_le (hmono _ _ (Nat.succ_le_of_lt hk) le_rfl)).trans_le
    (compressedTime_last s η N).le
  have he : t = q := physicalBond_inj_before_return (matchingField η) s N hfirst
    (Finset.mem_range.mpr ht) (Finset.mem_range.mpr hq)
    (by change physicalBond (walk s η t) = physicalBond (walk s η q); rw [hta,hqb,ha,hb])
  have hjk : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · have := hmono (j+1) k (by omega) hk.le
      omega
    · exact h
    · have := hmono (k+1) j (by omega) hj.le
      omega
  subst k
  exact (Sym2.eq_iff.mp (hje.trans hke.symm)).elim (fun h => h.2)
    (fun h => (hvne h.2.symm).elim)

/-- A simple cycle in the compressed physical graph uses at least two axes.
A maximum vertex of a one-axis cycle would have two negative-ray edges. -/
theorem compressedCycle_two_axes {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s)
    (hd : 0 < d) (c : RootedCycle (compressedGraph s η N)) :
    2 ≤ (axesOf c.2.val (compressedGraph_axisAligned hη) hd).card := by
  classical
  let w := c.2.val
  let ha := compressedGraph_axisAligned hη (s := s) (N := N)
  let i := walkAxis w ha hd 0
  have hn : 3 ≤ w.length := c.2.property.three_le_length
  by_contra! hc
  have hi : i ∈ axesOf w ha hd :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have he : ∀ j < w.length, walkAxis w ha hd j = i := by
    intro j hj
    by_contra h
    exact (not_le_of_gt hc) (Finset.one_lt_card_iff.mpr
      ⟨walkAxis w ha hd j,i,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,hi,h⟩)
  have hcoord (k : Fin d) (hk : k ≠ i) (j : ℕ) (hj : j ≤ w.length) :
      w.getVert j k = c.1 k := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      rw [walkAxis_off w ha hd (j := j) (by omega) k (by rwa [he j (by omega)])]
      exact ih (by omega)
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image w.support.toFinset (fun v => v i)
    ⟨c.1,List.mem_toFinset.mpr (by simpa only [Walk.getVert_zero] using Walk.getVert_mem_support w 0)⟩
  let p := w.rotate u (List.mem_toFinset.mp hu)
  have hp : p.IsCycle := c.2.property.rotate _
  have hpn : ¬p.Nil := hp.isCircuit.not_nil
  have hneg (v : Site d) (hv : v ∈ p.support) (huv : u ≠ v) : v i < u i := by
    have hvw := (Walk.mem_support_rotate_iff w u _).mp hv
    refine lt_of_le_of_ne (hm _ (List.mem_toFinset.mpr hvw)) ?_
    intro hx
    apply huv
    obtain ⟨a,ha',hal⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hu)
    obtain ⟨b,hb',hbl⟩ := Walk.mem_support_iff_exists_getVert.mp hvw
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hx.symm
    · rw [← ha', ← hb', hcoord k hk a hal, hcoord k hk b hbl]
  have hl := Walk.adj_snd hpn
  have hr := (Walk.adj_penultimate hpn).symm
  exact hp.snd_ne_penultimate (compressedGraph_ray_unique hη hfirst hl hr
    (hneg p.snd (Walk.getVert_mem_support p _) hl.ne)
    (hneg p.penultimate (Walk.getVert_mem_support p _) hr.ne))

end

end LorentzMirror.Escape.Coefficient
