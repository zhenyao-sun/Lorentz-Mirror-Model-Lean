module

public import Lorentz.RootedRouteCapture

@[expose] public section

namespace Lorentz.Geometry

open Surgery Function

/-- A terminal trace on an outer cut gives a terminal trace on an inner
cut when its two exterior sides cannot meet in one step. The new trace
is a contiguous part of the old trace, with both inner boundary darts. -/
theorem terminal_innerCut_between_exterior_sides {whole inside : Finset Vertex}
    (ω : Config) (a : CutStub whole) (left right : Vertex → Prop)
    (hclass : ∀ x, x ∉ inside ↔ left x ∨ right x)
    (hne : ∀ x, left x → ¬ right x)
    (hsep : ∀ d ∈ a.trace ω, left d.tail → ¬ right d.head)
    (hu : left a.dart.tail)
    (hv : right (reverseStub a ω).dart.tail) :
    ∃ b : CutStub inside, (b.trace ω).IsInfix (a.trace ω) ∧
      left b.dart.tail ∧ right (reverseStub b ω).dart.tail := by
  classical
  let f (n : ℕ) := ((successor ω)^[n] a.dart).tail
  let hi : ∃ j, right (f j) :=
    ⟨a.exitIndex ω+1,by
      simp only [f,iterate_succ_apply',successor_tail]
      exact hv⟩
  let j := Nat.find hi
  have hj : right (f j) := Nat.find_spec hi
  have hjle : j ≤ a.exitIndex ω+1 := by
    apply Nat.find_min'
    simp only [f,iterate_succ_apply',successor_tail]
    exact hv
  have hj0 : 0 < j := by
    by_contra! hn
    have hjz : j = 0 := by omega
    rw [hjz] at hj
    exact hne _ hu (by simpa [f] using hj)
  let F := (Finset.range j).filter fun k => left (f k)
  have hF : F.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj0,by simpa [f] using hu⟩⟩
  let i := F.max' hF
  have him := Finset.max'_mem F hF
  have hi' : i < j ∧ left (f i) := by
    have hh := Finset.mem_filter.mp him
    exact ⟨Finset.mem_range.mp hh.1,hh.2⟩
  have hstep (k : ℕ) : ((successor ω)^[k] a.dart).head = f (k+1) := by
    simp only [f,iterate_succ_apply',successor_tail]
  have hgap : i+1 < j := by
    by_contra! hx
    have he : j = i+1 := by omega
    have hiT : i < (a.trace ω).length := by
      rw [a.trace_length]
      omega
    have hd : ((successor ω)^[i] a.dart) ∈ a.trace ω := by
      rw [← a.trace_getElem ω i hiT]
      exact List.getElem_mem hiT
    exact hsep _ hd hi'.2 (by rw [hstep,← he]; exact hj)
  have hinside (k : ℕ) (hk : i < k) (hk' : k < j) : f k ∈ inside := by
    by_contra hn
    rcases (hclass _).mp hn with hl | hr
    · have hh : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk',hl⟩
      exact (not_le_of_gt hk) (Finset.le_max' F _ hh)
    · exact (Nat.find_min hi hk') hr
  let b : CutStub inside :=
    ⟨(successor ω)^[i] a.dart,
      by rw [hstep]; exact hinside (i+1) (by omega) hgap,
      (hclass _).mpr (Or.inl hi'.2)⟩
  have hiter (k : ℕ) : (successor ω)^[k] b.dart = (successor ω)^[k+i] a.dart := by
    change (successor ω)^[k] ((successor ω)^[i] a.dart) = _
    rw [Function.iterate_add_apply]
  have hexit : b.exitIndex ω = j-i-1 := by
    apply le_antisymm
    · apply Nat.find_min'
      rw [hiter,hstep,show j-i-1+i+1 = j by omega]
      exact (hclass _).mpr (Or.inr hj)
    · by_contra! h
      have hb := b.head_exitIndex ω
      rw [hiter,hstep] at hb
      exact hb (hinside _ (by omega) (by omega))
  have hright : right (reverseStub b ω).dart.tail := by
    change right ((successor ω)^[b.exitIndex ω] b.dart).head
    rw [hiter,hstep,hexit,show j-i-1+i+1 = j by omega]
    exact hj
  have hList : b.trace ω = ((a.trace ω).drop i).take (j-i) := by
    apply List.ext_getElem
    · have hji : j-i ≤ (a.trace ω).length-i := by simp; omega
      simp only [CutStub.trace_length,hexit,List.length_take,List.length_drop,Nat.min_eq_left hji]
      omega
    · intro k hk hk'
      rw [b.trace_getElem,hiter,List.getElem_take,List.getElem_drop,a.trace_getElem,add_comm i k]
  refine ⟨b,?_,hi'.2,hright⟩
  rw [hList]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

end Lorentz.Geometry
