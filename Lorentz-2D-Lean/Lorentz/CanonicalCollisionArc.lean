module

public import Lorentz.WestRankReturns
public import Lorentz.MarkedSupportInterval
public import Lorentz.ScalePieces

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.BackwardMoments

/-- The actual ordered finite arc between the two physical tags of a
canonical collision. The arc lies in the outer cut, has both marks in the
small cut, and has an endpoint of a bond outside the middle cut. -/
structure CanonicalCollisionArc (u v cap : ℕ) (ω : Config) (i j : Fin cap) where
  tagI : Dart
  tagJ : Dart
  rankI : rankTag u cap ω i = some tagI
  rankJ : rankTag u cap ω j = some tagJ
  first : Dart
  last : Dart
  tags : (first.bond = tagI.bond ∧ last.bond = tagJ.bond) ∨
    (first.bond = tagJ.bond ∧ last.bond = tagI.bond)
  middle : List Dart
  follows : TraceSegment.follows ω (first :: middle ++ [last])
  firstSmall : first.tail ∈ smallCut u ∧ first.head ∈ smallCut u
  lastSmall : last.tail ∈ smallCut u ∧ last.head ∈ smallCut u
  confined : ∀ d ∈ first :: middle ++ [last], d.tail ∈ outerCut v ∧ d.head ∈ outerCut v
  leaves : ∃ d ∈ first :: middle ++ [last], d.tail ∉ middleCut u ∨ d.head ∉ middleCut u

private theorem endpoint_mem_of_same_bond {inside : Finset Vertex} {d e : Dart}
    (he : d.bond = e.bond) (hh : e.tail ∈ inside ∧ e.head ∈ inside) :
    d.tail ∈ inside ∧ d.head ∈ inside := by
  rcases (Dart.bond_eq_iff d e).mp he with rfl | rfl
  · exact hh
  · exact ⟨hh.2,by simpa [Dart.head_reverse] using hh.1⟩

private theorem smallCut_subset_outer (u v : ℕ) (huv : u ≤ v) : smallCut u ⊆ outerCut v := by
  have hpow : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
  apply square_mono
  exact (Nat.div_le_self _ _).trans (by omega)

/-- Extract the ordered marked segment from the actual outer terminal of
a canonical collision, keeping all visits and the bond orientations. -/
theorem exists_canonicalCollisionArc {u v cap : ℕ} {ω : Config} {i j : Fin cap}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (huv : u ≤ v) (hne : i ≠ j)
    (hCollision : ω ∈ rankCollision u v cap i j) : Nonempty (CanonicalCollisionArc u v cap ω i j) := by
  obtain ⟨outer,tagI,tagJ,p,r,hI,hJ,hpr,hr,hTags,k,hpk,hkr,hOutside⟩ :=
    rankCollision_marks_leave_middleCut huv hne hCollision
  obtain ⟨_,hi,hj⟩ := hCollision
  have hIin := selected_rankTag_in_smallCut hu hi.2.1 hI
  have hJin := selected_rankTag_in_smallCut hu hj.2.1 hJ
  let F := successor ω
  let e := outer.dart
  let t := outer.trace ω
  let first := F^[p] e
  let last := F^[r] e
  have hFirstSmall : first.tail ∈ smallCut u ∧ first.head ∈ smallCut u :=
    hTags.elim (fun h ↦ endpoint_mem_of_same_bond h.1 hIin) (fun h ↦ endpoint_mem_of_same_bond h.1 hJin)
  have hLastSmall : last.tail ∈ smallCut u ∧ last.head ∈ smallCut u :=
    hTags.elim (fun h ↦ endpoint_mem_of_same_bond h.2 hJin) (fun h ↦ endpoint_mem_of_same_bond h.2 hIin)
  have hp₀ : 0 < p := by
    by_contra! hz
    have hh := hFirstSmall.1
    change (F^[p] e).tail ∈ smallCut u at hh
    rw [Nat.eq_zero_of_le_zero hz, iterate_zero_apply] at hh
    exact outer.tail_outside (smallCut_subset_outer u v huv hh)
  have hr₀ : r < outer.exitIndex ω := by
    have hr₁ : r ≤ outer.exitIndex ω := by simpa using hr
    by_contra! hn
    have hh := hLastSmall.2
    change (F^[r] e).head ∈ smallCut u at hh
    rw [le_antisymm hr₁ hn] at hh
    exact outer.head_exitIndex ω (smallCut_subset_outer u v huv hh)
  let l := dartInterval t p (r+1)
  have hj' : r+1 ≤ t.length := hr
  have hLen : l.length = r+1-p := dartInterval_length t hj'
  have hHead : l.head? = some first := dartInterval_head?_eq ω e t
    (terminal_head?_eq outer ω) (outer.trace_follows ω) (by omega) hj'
  have hAt (j : ℕ) (hj : j < l.length) : l[j] = F^[p+j] e := by
    rw [dartInterval_getElem t hj' hj, outer.trace_getElem]
  have hLast : l.getLast? = some last := by
    have hk' : r-p < l.length := by omega
    have he : l.length - 1 = r-p := by omega
    rw [List.getLast?_eq_getElem?, he, List.getElem?_eq_getElem hk', hAt, Nat.add_sub_of_le hpr.le]
  have he : l = l.dropLast ++ [last] := (List.dropLast_append_getLast? _ hLast).symm
  have hne₀ : l.dropLast ≠ [] := by
    intro hz
    have hz' : l.dropLast.length = 0 := by rw [hz]; rfl
    rw [List.length_dropLast] at hz'
    omega
  obtain ⟨f,middle,hm⟩ := List.exists_cons_of_ne_nil hne₀
  have hh : f = first := by
    have he' : l.head? = some f := by rw [he,hm]; rfl
    exact Option.some.inj (he'.symm.trans hHead)
  subst f
  have hl : l = first :: middle ++ [last] := by rw [he,hm]
  have hConf (d) (hd : d ∈ l) : d.tail ∈ outerCut v ∧ d.head ∈ outerCut v := by
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hd
    rw [hAt j hj] at he
    have hlt : p+j < outer.exitIndex ω := by omega
    exact ⟨he ▸ Lorentz.Surgery.CutStub.iterate_tail_inside outer ω (p+j) (by omega) hlt.le,
      he ▸ outer.head_before_exitIndex ω hlt⟩
  have hLeave : ∃ d ∈ l, d.tail ∉ middleCut u ∨ d.head ∉ middleCut u := by
    have hk' : k-p < l.length := by omega
    have he := hAt (k-p) hk'
    rw [Nat.add_sub_of_le hpk] at he
    exact ⟨F^[k] e,he ▸ List.getElem_mem hk',hOutside⟩
  exact ⟨⟨tagI,tagJ,hI,hJ,first,last,hTags,middle,
    hl ▸ follows_dartInterval ω (outer.trace_follows ω) p (r+1),hFirstSmall,hLastSmall,hl ▸ hConf,hl ▸ hLeave⟩⟩

end Lorentz.Geometry
