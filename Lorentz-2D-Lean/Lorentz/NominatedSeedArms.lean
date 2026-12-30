module

public import Lorentz.NominatedArmGeometry
public import Lorentz.NominationSquare

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Surgery Geometry Function
open scoped Classical

/-- A common read by four distinct outer terminal stubs excludes all
blank-port returns confined inside that outer cut. -/
theorem no_blankReturn_of_four_terminal_reads {inside : Finset Vertex}
    {ω : Config} {x : Vertex} {v : ℕ} (stub : RectSide → CutStub inside)
    (hinj : Injective stub) (hread : ∀ s, x ∈ (stub s).readSites ω)
    (hcut : square x (2 ^ v) ⊆ inside) : ¬ blankReturn ω x v := by
  intro h
  obtain ⟨dir, n, hc, hi, _⟩ := h
  let A : BlankPortArc ω x v := ⟨dir, n, hc, hi⟩
  obtain ⟨s, j, hj, hh, hd⟩ := four_window_arrival_for_port ω x stub hinj hread A.last.direction
  have he : (successor ω)^[j] (stub s).dart = A.last := by
    have hr : ((successor ω)^[j] (stub s).dart).reverse = A.last.reverse :=
      Dart.ext (hh.trans A.close.symm) (congrArg Direction.opposite hd)
    simpa using congrArg Dart.reverse hr
  have hfirst (k : ℕ) (hk : k < j) : ((successor ω)^[k] (stub s).dart).head ≠ x := by
    intro h
    obtain ⟨i, _, hu⟩ := four_window_unique_arrival ω x stub hinj hread s
    have e₁ := hu k ⟨hk.trans hj, h⟩
    have e₂ := hu j ⟨hj, hh⟩
    omega
  let ω' := switch ω x A.closure
  have hj' : j < (stub s).exitIndex ω' :=
    (trace_prefix_update_through_first (stub s) ω x A.closure hj hfirst).1
  have hterminal : A.last ∈ (stub s).trace ω' := by
    have hidx : j < ((stub s).trace ω').length := by simpa using hj'.le
    refine List.mem_iff_getElem.mpr ⟨j, hidx, ?_⟩
    rw [CutStub.trace_getElem]
    exact (iterate_update_through_first (stub s) ω x A.closure hfirst j le_rfl).trans he
  have hcircuit : A.last ∈ circuitTrace ω' A.first := by
    rw [show circuitTrace ω' A.first = _ from A.completed_trace]
    exact List.mem_ofFn.mpr ⟨⟨A.n, by omega⟩, rfl⟩
  have hdis := circuitTrace_disjoint_terminal ω' A.first A.completed_periodic (stub s)
    fun d hd ↦ ⟨hcut (A.completed_confined d hd).1, hcut (A.completed_confined d hd).2⟩
  exact Finset.disjoint_left.mp hdis
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨A.last, hterminal, rfl⟩))
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨A.last, hcircuit, rfl⟩))

/-- Four labelled terminal arrivals determine the outer stub at each
window. The labels can be read from the fixed outer window catalog. -/
theorem eq_of_four_terminal_reads {inside : Finset Vertex} {ω : Config} {x : Vertex}
    (label : CutStub inside → RectSide) (S T : RectSide → CutStub inside)
    (hS : Injective S) (hreadS : ∀ s, x ∈ (S s).readSites ω)
    (hreadT : ∀ s, x ∈ (T s).readSites ω)
    (hlabelS : ∀ s, label (S s) = s) (hlabelT : ∀ s, label (T s) = s) :
    S = T := by
  funext s
  obtain ⟨j, hj, hx⟩ := Finset.mem_image.mp (hreadT s)
  let f := (successor ω)^[j] (T s).dart
  obtain ⟨t, n, hn, hh, hd⟩ := four_window_arrival_for_port ω x S hS hreadS f.direction
  let e := (successor ω)^[n] (S t).dart
  have he : e = f := by
    have hr : e.reverse = f.reverse := Dart.ext (hh.trans hx.symm) (congrArg Direction.opposite hd)
    simpa using congrArg Dart.reverse hr
  have ha := recoverLocalStub_eq ω (S t) hn.le
  have hb := recoverLocalStub_eq ω (T s) (Finset.mem_range.mp hj).le
  change recoverLocalStub inside ω e = some (S t) at ha
  change recoverLocalStub inside ω f = some (T s) at hb
  rw [he, hb] at ha
  have hst : S t = T s := (Option.some.inj ha).symm
  have hes : t = s := by rw [← hlabelS t, hst, hlabelT]
  simpa [hes] using hst

/-- Each certified horizontal-vertical pair contributes a distinct
nomination with four blank arms to the smaller cut. -/
theorem crossingPairs_le_fourArmChoices {inside : Finset Vertex} {ω : Config}
    {α β : Type*} (H : Finset α) (V : Finset β) (Q : NominationSquare) (cap v : ℕ)
    (left : α → CutStub inside) (bottom : β → CutStub inside)
    (hleft : Injective left) (hbottom : Injective bottom)
    (label : CutStub inside → RectSide)
    (x : α × β → Vertex) (stub : α × β → RectSide → CutStub inside)
    (hinj : ∀ p ∈ H ×ˢ V, Injective (stub p))
    (hleft' : ∀ p ∈ H ×ˢ V, stub p .left = left p.1)
    (hbottom' : ∀ p ∈ H ×ˢ V, stub p .bottom = bottom p.2)
    (hlabel : ∀ p ∈ H ×ˢ V, ∀ s, label (stub p s) = s)
    (hread : ∀ p ∈ H ×ˢ V, ∀ s, x p ∈ (stub p s).readSites ω)
    (hcut : ∀ p ∈ H ×ˢ V, square (x p) (2 ^ v) ⊆ inside)
    (hchoice : ∀ p ∈ H ×ˢ V, Q.isChoice cap ω (x p)) :
    H.card * V.card ≤ ((Q.choices cap ω).filter fun y ↦ ¬ blankReturn ω y v).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn x
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Q.mem_choices cap ω _).mpr (hchoice p hp),
      no_blankReturn_of_four_terminal_reads (stub p) (hinj p hp) (hread p hp) (hcut p hp)⟩
  · intro p hp q hq h
    have hm := eq_of_four_terminal_reads label (stub p) (stub q) (hinj p hp)
      (hread p hp) (fun s ↦ h ▸ hread q hq s) (hlabel p hp) (hlabel q hq)
    exact Prod.ext (hleft ((hleft' p hp).symm.trans ((congrFun hm .left).trans (hleft' q hq))))
      (hbottom ((hbottom' p hp).symm.trans ((congrFun hm .bottom).trans (hbottom' q hq))))

end Lorentz.ArmCollisionSums
