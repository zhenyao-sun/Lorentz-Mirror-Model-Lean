module

public import Lorentz.CanonicalRankSwitch

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.BackwardMoments

/-- The physical tag of a selected rank occurs on its represented middle
crossing in the original left-to-right orientation. -/
theorem rankTag_mem_selected_middle {u cap : ℕ} {ω : Config} {i : Fin cap} {tag : Dart}
    (hsel : selected u cap ω i) (htag : rankTag u cap ω i = some tag) :
    ∃ a : CutStub (smallCut u), ∃ m : CutStub (middleCut u),
      representative u cap ω i = some a ∧ stripCrosses u ω m ∧ chosenSmall u cap ω m = some a ∧
      centralBond tag ∧ tag ∈ a.trace ω ∧ tag ∈ m.trace ω := by
  obtain ⟨a,m,ha,hm,hpick⟩ := hsel
  have ht : tagOf ω a = some tag := by
    simpa [rankTag, ha] using htag
  have hcentral : centralBond tag := by simpa [tagOf] using (List.find?_some ht)
  have hmem : tag ∈ a.trace ω := List.mem_of_find?_eq_some ht
  exact ⟨a,m,ha,hm,hpick,hcentral,hmem,(chosenSmall_infix hpick).mem hmem⟩

private theorem middleCrossing_ne_reverse {u : ℕ} {ω : Config} (m n : CutStub (middleCut u))
    (hm : stripCrosses u ω m) (hn : stripCrosses u ω n) : m ≠ reverseStub n ω := by
  intro he
  obtain ⟨last,hLast,hx⟩ := hn.1.2
  have hD : m.dart = last.reverse := by
    rw [he, reverseStub_dart_of_last n ω last hLast]
  have h₁ := hm.1.1
  rw [hD] at h₁
  have hpos : (0 : ℤ) < ((2 ^ u : ℕ) : ℤ) + 1 := by positivity
  change last.head.1 = -((2 ^ u : ℕ) : ℤ) - 1 at h₁
  rw [hx] at h₁
  linarith

/-- Two distinct selected ranks have disjoint represented middle traces.
This includes the underlying tag bonds, regardless of orientation. -/
theorem selected_middle_disjoint {u cap : ℕ} {ω : Config} {i j : Fin cap}
    {a b : CutStub (smallCut u)} {m n : CutStub (middleCut u)} (hne : i ≠ j)
    (hi : representative u cap ω i = some a) (hj : representative u cap ω j = some b)
    (hm : stripCrosses u ω m) (hn : stripCrosses u ω n)
    (hmi : chosenSmall u cap ω m = some a) (hnj : chosenSmall u cap ω n = some b) :
    Disjoint (TraceSegment.support (m.trace ω)) (TraceSegment.support (n.trace ω)) := by
  apply terminalSupports_disjoint ω m n ?_ (middleCrossing_ne_reverse m n hm hn)
  intro he
  rw [he] at hmi
  have he' := Option.some.inj (hmi.symm.trans hnj)
  exact hne (representative_rank_unique hi (he'.symm ▸ hj))

/-- The central tag belongs to the interior of the canonical rank cut
as soon as its radius is at least one. -/
theorem selected_rankTag_in_smallCut {u cap : ℕ} {ω : Config} {i : Fin cap} {tag : Dart}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (hsel : selected u cap ω i)
    (htag : rankTag u cap ω i = some tag) : tag.tail ∈ smallCut u ∧ tag.head ∈ smallCut u := by
  obtain ⟨a,_,ha,_,_,hc,hmem,_⟩ := rankTag_mem_selected_middle hsel htag
  obtain ⟨k,hk,hD⟩ := List.getElem_of_mem hmem
  have hle : k ≤ a.exitIndex ω := by simpa using hk
  rw [a.trace_getElem] at hD
  have hn : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, iterate_zero_apply] at hD
    have hcross := (representative_crosses ha).1
    rw [hD, hc.1] at hcross
    omega
  have ht : tag.tail ∈ smallCut u := hD ▸ Lorentz.Surgery.CutStub.iterate_tail_inside a ω k hn hle
  have hy : tag.head.2 = tag.tail.2 := by
    rcases dart_same_x_or_same_y tag with h | h
    · exact (by rw [hc.1, hc.2] at h; omega)
    · exact h.symm
  refine ⟨ht, ?_⟩
  simp only [smallCut, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at ht ⊢
  rw [hy, hc.2]
  exact ⟨by omega, by omega, ht.2.2⟩

private theorem smallCut_subset_outerCut {u v : ℕ} (huv : u ≤ v) : smallCut u ⊆ outerCut v := by
  intro x hx
  have hpow : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
  have hrad : 2^u/8 ≤ 2 * (2 : ℕ)^v := (Nat.div_le_self _ _).trans (by omega)
  have hrad' : ((2 ^ u / 8 : ℕ) : ℤ) ≤ ((2 * 2 ^ v : ℕ) : ℤ) := by exact_mod_cast hrad
  simp only [smallCut, outerCut, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hx ⊢
  omega

/-- A selected lost rank has a genuine confined circuit with its tag in the
protected square. The tag endpoints are supplied by the canonical geometry. -/
theorem rankLoss_has_small_tag_and_confined_circuit {u v cap : ℕ} {ω : Config} {i : Fin cap}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (huv : u ≤ v) (hloss : ω ∈ rankLoss u v cap i) :
    ∃ tag, rankTag u cap ω i = some tag ∧ tag.head ∈ smallCut u ∧ Periodic ω tag ∧
      ∀ d ∈ circuitTrace ω tag, d.head ∈ outerCut v ∧ d.tail ∈ outerCut v := by
  obtain ⟨tag,ht⟩ := selected_hasTag hloss.1
  obtain ⟨htail,hhead⟩ := selected_rankTag_in_smallCut hu hloss.1 ht
  exact ⟨tag,ht,hhead,rankLoss_has_confined_circuit hloss ht
    (smallCut_subset_outerCut huv htail) (smallCut_subset_outerCut huv hhead)⟩

private theorem trace_subset_circuit_of_mark {inside : Finset Vertex} {ω : Config}
    (m : CutStub inside) {tag : Dart} (hp : Periodic ω tag) (ht : tag ∈ m.trace ω) :
    ∀ d ∈ m.trace ω, d ∈ circuitTrace ω tag := by
  let F := successor ω
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ht
  rw [m.trace_getElem] at he
  obtain ⟨p,hp₀,hpTag⟩ := hp
  have hpStart : IsPeriodicPt F p m.dart := by
    apply (F.injective.iterate i)
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
    rw [he, hpTag]
  have hpBig := hpStart.const_mul i
  change F^[i*p] m.dart = m.dart at hpBig
  have hle : i ≤ i*p := Nat.le_mul_of_pos_right i hp₀
  have hr : F^[i*p-i] tag = m.dart := by
    rw [← he, ← iterate_add_apply, Nat.sub_add_cancel hle]
    exact hpBig
  intro d hd
  obtain ⟨j,hj,he'⟩ := List.getElem_of_mem hd
  rw [m.trace_getElem] at he'
  apply (mem_circuitTrace_iff ⟨p,hp₀,hpTag⟩).mpr
  refine ⟨j + (i*p-i), ?_⟩
  rw [iterate_add_apply, hr]
  exact he'

/-- The circuit of a lost canonical rank reaches both sides of the middle
square. Its actual trace contains the entire represented middle crossing. -/
theorem rankLoss_circuit_spans_middle {u v cap : ℕ} {ω : Config} {i : Fin cap}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (huv : u ≤ v) (hloss : ω ∈ rankLoss u v cap i) :
    ∃ tag, rankTag u cap ω i = some tag ∧ tag.head ∈ smallCut u ∧ Periodic ω tag ∧
      (∀ d ∈ circuitTrace ω tag, d.head ∈ outerCut v ∧ d.tail ∈ outerCut v) ∧
      ∃ first ∈ circuitTrace ω tag, ∃ last ∈ circuitTrace ω tag,
        first.tail.1 = -((2 ^ u : ℕ) : ℤ)-1 ∧ last.head.1 = ((2 ^ u : ℕ) : ℤ)+1 := by
  obtain ⟨tag,ht,hsmall,hp,hconf⟩ := rankLoss_has_small_tag_and_confined_circuit hu huv hloss
  obtain ⟨_,m,_,hm,_,_,_,hmTag⟩ := rankTag_mem_selected_middle hloss.1 ht
  have hsub := trace_subset_circuit_of_mark m hp hmTag
  obtain ⟨last,hLast,hx⟩ := hm.1.2
  have hfirst : m.dart ∈ m.trace ω := List.mem_of_head? (terminal_head?_eq m ω)
  have hlast : last ∈ m.trace ω := List.mem_of_getLast? (Option.mem_def.mp hLast)
  exact ⟨tag,ht,hsmall,hp,hconf,m.dart,hsub _ hfirst,last,hsub _ hlast,hm.1.1,hx⟩

private theorem support_reverseStub_eq {inside : Finset Vertex} (ω : Config) (a : CutStub inside) :
    TraceSegment.support ((reverseStub a ω).trace ω) = TraceSegment.support (a.trace ω) := by
  unfold TraceSegment.support
  rw [reverseStub_trace, List.map_map]
  have h : Dart.bond ∘ Dart.reverse = Dart.bond := funext Dart.bond_reverse
  rw [h, List.map_reverse, List.toFinset_reverse]

/-- No single middle-cut terminal can contain marked darts from two distinct
selected middle crossings, even if the marks are read with either orientation. -/
theorem disjoint_middle_no_shared_terminal {u : ℕ} {ω : Config}
    (m n t : CutStub (middleCut u)) {tag₁ tag₂ : Dart}
    (hm : tag₁ ∈ m.trace ω) (hn : tag₂ ∈ n.trace ω)
    (hD : Disjoint (TraceSegment.support (m.trace ω)) (TraceSegment.support (n.trace ω)))
    (h₁ : tag₁.bond ∈ TraceSegment.support (t.trace ω))
    (h₂ : tag₂.bond ∈ TraceSegment.support (t.trace ω)) : False := by
  obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h₁)
  have hEq := eq_or_reverse_of_shared_bond ω t m d tag₁ hd hm he
  have hsame : TraceSegment.support (t.trace ω) = TraceSegment.support (m.trace ω) := by
    rcases hEq with rfl | ht
    · rfl
    · rw [ht, support_reverseStub_eq]
  exact Finset.disjoint_left.mp hD (hsame ▸ h₂)
    (List.mem_toFinset.mpr (List.mem_map_of_mem hn))

/-- Along any ordered interval between two marks from disjoint middle paths,
there is a dart with an endpoint outside the middle cut. -/
theorem two_marks_leave_middleCut {u v : ℕ} {ω : Config}
    (hsub : middleCut u ⊆ outerCut v) (outer : CutStub (outerCut v))
    (m n : CutStub (middleCut u)) {tag₁ tag₂ : Dart}
    (hm : tag₁ ∈ m.trace ω) (hn : tag₂ ∈ n.trace ω)
    (hD : Disjoint (TraceSegment.support (m.trace ω)) (TraceSegment.support (n.trace ω)))
    {i j : ℕ} (hij : i < j)
    (h₁ : ((successor ω)^[i] outer.dart).bond = tag₁.bond)
    (h₂ : ((successor ω)^[j] outer.dart).bond = tag₂.bond) :
    ∃ k, i ≤ k ∧ k ≤ j ∧
      (((successor ω)^[k] outer.dart).tail ∉ middleCut u ∨ ((successor ω)^[k] outer.dart).head ∉ middleCut u) := by
  by_contra! h
  obtain ⟨t,lead,middle,tail,htrace⟩ := terminal_marked_interval_in_restricted_cut hsub outer ω i j hij
    (fun k hi hj ↦ h k hi hj)
  have hfirst : (successor ω)^[i] outer.dart ∈ t.trace ω := by rw [htrace]; simp
  have hlast : (successor ω)^[j] outer.dart ∈ t.trace ω := by rw [htrace]; simp
  exact disjoint_middle_no_shared_terminal m n t hm hn hD
    (h₁ ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hfirst))
    (h₂ ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hlast))

/-- The marked interval of a canonical rank collision reaches outside the
middle square, no matter which orientation the outer terminal is recorded in. -/
theorem rankCollision_marks_leave_middleCut {u v cap : ℕ} {ω : Config} {i j : Fin cap}
    (huv : u ≤ v) (hne : i ≠ j) (hCollision : ω ∈ rankCollision u v cap i j) :
    ∃ (outer : CutStub (outerCut v)) (tag₁ tag₂ : Dart) (p r : ℕ),
      rankTag u cap ω i = some tag₁ ∧ rankTag u cap ω j = some tag₂ ∧ p < r ∧
      r < (outer.trace ω).length ∧
      ((((successor ω)^[p] outer.dart).bond = tag₁.bond ∧
        ((successor ω)^[r] outer.dart).bond = tag₂.bond) ∨
       (((successor ω)^[p] outer.dart).bond = tag₂.bond ∧
        ((successor ω)^[r] outer.dart).bond = tag₁.bond)) ∧
      ∃ k, p ≤ k ∧ k ≤ r ∧
        (((successor ω)^[k] outer.dart).tail ∉ middleCut u ∨ ((successor ω)^[k] outer.dart).head ∉ middleCut u) := by
  obtain ⟨outer,⟨_,hsel₁,tag₁,ht₁,hb₁⟩,⟨_,hsel₂,tag₂,ht₂,hb₂⟩⟩ := hCollision
  obtain ⟨a,m,ha,hm,hmi,_,_,hmTag⟩ := rankTag_mem_selected_middle hsel₁ ht₁
  obtain ⟨b,n,hb,hn,hnj,_,_,hnTag⟩ := rankTag_mem_selected_middle hsel₂ ht₂
  have hD := selected_middle_disjoint hne ha hb hm hn hmi hnj
  obtain ⟨d,hd,hDtag⟩ := List.mem_map.mp (List.mem_toFinset.mp hb₁)
  obtain ⟨e,he,hEtag⟩ := List.mem_map.mp (List.mem_toFinset.mp hb₂)
  obtain ⟨p,hp,hpd⟩ := List.getElem_of_mem hd
  obtain ⟨r,hr,hre⟩ := List.getElem_of_mem he
  rw [outer.trace_getElem] at hpd hre
  have h₁ : ((successor ω)^[p] outer.dart).bond = tag₁.bond := hpd ▸ hDtag
  have h₂ : ((successor ω)^[r] outer.dart).bond = tag₂.bond := hre ▸ hEtag
  have hpr : p ≠ r := by
    intro h
    rw [h] at h₁
    have heq := h₁.symm.trans h₂
    exact Finset.disjoint_left.mp hD (heq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmTag))
      (List.mem_toFinset.mpr (List.mem_map_of_mem hnTag))
  have hsub : middleCut u ⊆ outerCut v := by
    intro z hz
    have hpow : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
    have hcast : ((2 ^ u : ℕ) : ℤ) ≤ ((2 * 2 ^ v : ℕ) : ℤ) := by exact_mod_cast (show 2^u ≤ 2 * (2 : ℕ)^v by omega)
    simp only [middleCut, outerCut, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hz ⊢
    omega
  rcases lt_or_gt_of_ne hpr with hlt | hlt
  · exact ⟨outer,tag₁,tag₂,p,r,ht₁,ht₂,hlt,hr,Or.inl ⟨h₁,h₂⟩,
      two_marks_leave_middleCut hsub outer m n hmTag hnTag hD hlt h₁ h₂⟩
  · exact ⟨outer,tag₁,tag₂,r,p,ht₁,ht₂,hlt,hp,Or.inr ⟨h₂,h₁⟩,
      two_marks_leave_middleCut hsub outer n m hnTag hmTag hD.symm hlt h₂ h₁⟩

end Lorentz.Geometry
