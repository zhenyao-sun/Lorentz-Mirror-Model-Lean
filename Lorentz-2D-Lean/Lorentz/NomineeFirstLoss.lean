module

public import Lorentz.BlankArms
public import Lorentz.ArmCollisionSums.Arms
public import Lorentz.ExposureEntrance

@[expose] public section

namespace Lorentz.Exposure

open Function Lorentz.Surgery Lorentz.ArmCollisionSums

/-- The two presentations of four blank arms agree. The wire stops at
the same first return used by the finite nomination event. -/
theorem fourBlankArms_iff_no_returnWithin {inside : Finset Vertex} (ω : Config)
    (x : Vertex) (hx : x ∈ inside) :
    FourBlankArms inside ω x hx ↔ ¬ ReturnWithin ω x (inside : Set Vertex) (fun _ ↦ True) := by
  constructor
  · intro h hR
    obtain ⟨d,n,hn,hstay,_⟩ := hR
    let a : WireEnd inside {x} :=
      ⟨⟨x,d⟩,fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp),Or.inl hx⟩
    have hs (j : ℕ) (hj : j < n) : ((successor ω)^[j] a.dart).head ∈ spliceInterior inside {x} :=
      Finset.mem_sdiff.mpr ⟨(hstay j hj).1,by simpa using (hstay j hj).2⟩
    have hout : ((successor ω)^[n] a.dart).head ∉ spliceInterior inside {x} := by
      change ((successor ω)^[n] a.dart).head = x at hn
      rw [hn]
      exact a.atStop
    have heq : a.stopIndex ω = n := by
      apply le_antisymm
      · by_contra! hlt
        exact hout (a.head_before_stopIndex ω hlt)
      · by_contra! hlt
        have he := a.lastDart_head_stop ω
        rw [a.lastDart_eq_at_stopIndex] at he
        exact he (hs _ hlt)
    have hlast : (a.lastDart ω).head = x := by rw [a.lastDart_eq_at_stopIndex,heq]; exact hn
    exact h d (hlast.symm ▸ hx)
  · intro h d
    let a : WireEnd inside {x} :=
      ⟨⟨x,d⟩,fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp),Or.inl hx⟩
    change (a.lastDart ω).head ∉ inside
    intro hi
    have he : (a.lastDart ω).head = x := by
      by_contra! hne
      exact a.lastDart_head_stop ω (Finset.mem_sdiff.mpr ⟨hi,by simpa using hne⟩)
    apply h
    refine ⟨d,a.stopIndex ω,?_,?_,trivial⟩
    · rwa [← a.lastDart_eq_at_stopIndex]
    · intro i hi
      obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp (a.head_before_stopIndex ω hi)
      exact ⟨hm,by simpa using hne⟩

/-- A first arm loss supplies a true port-to-port segment with a vertex
outside the earlier square. It can be read with the nominated site blank. -/
theorem firstBlankReturn_has_outer_vertex (ω : Config) (x : Vertex) (v : ℕ)
    (hbefore : ¬ blankReturn ω x v) (hafter : blankReturn ω x (v+1)) :
    ∃ (d : Direction) (n : ℕ),
      let start : Dart := ⟨x,d⟩
      ((successor ω)^[n] start).head = x ∧
      (∀ i < n, ((successor ω)^[i] start).head ∈ square x (2^(v+1)) ∧
        ((successor ω)^[i] start).head ≠ x) ∧
      ∃ i < n, ((successor ω)^[i] start).head ∉ square x (2^v) := by
  obtain ⟨d,n,hend,hstay,_⟩ := hafter
  refine ⟨d,n,hend,hstay,?_⟩
  by_contra! hinside
  exact hbefore ⟨d,n,hend,fun i hi ↦ ⟨hinside i hi,(hstay i hi).2⟩,trivial⟩

end Lorentz.Exposure
