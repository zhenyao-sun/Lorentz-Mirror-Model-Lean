module

public import Lorentz.Transport.CircuitGeometry

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery
open scoped Classical

private theorem circuitActiveHeads_toFinset (active : Finset Vertex) (path : List Dart) :
    (circuitActiveHeads active path).toFinset = active ∩ (path.map Dart.head).toFinset := by
  ext x
  simp [mem_circuitActiveHeads]

/-- The exact lower-return test has the promised number of retained
terminal traces on a successful startup unit. The active cap is applied
only to the active projection of the actual physical circuit. -/
theorem transportReturn_retained_count_of_mask {cut active : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns cut ω near s) (hs : 0 < s) (tag : Dart) (hp : Periodic ω tag)
    (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ cut ∧ d.tail ∈ cut)
    (sampled : R.returns → Prop)
    {mass : ℝ} (hmass : mass ≤ (R.returns.card : ℝ))
    (hclock : 2 * ((Finset.univ : Finset R.returns).filter sampled).card < R.returns.card)
    (hcap : ((circuitActiveHeads active (circuitTrace ω tag)).length : ℝ) ≤ mass/4) :
    mass/4 ≤ ((Finset.univ : Finset R.returns).filter fun ret ↦
      ¬ sampled ret ∧
      ¬ ∃ x ∈ active ∩ ((circuitTrace ω tag).map Dart.head).toFinset,
        x ∈ ((ret.val.trace ω).map Dart.head).toFinset).card := by
  classical
  have htag : tag ∈ circuitTrace ω tag :=
    (mem_circuitTrace_iff hp).mpr ⟨0,rfl⟩
  obtain ⟨middle,hC,hmem,hclosed⟩ := circuitTrace_after_contact hp htag
  let C := (successor ω tag :: middle) ++ [tag]
  have hfollow : TraceSegment.follows ω C := by
    rw [hC] at hclosed
    exact (List.isChain_append.mp hclosed).1
  have hc (d : Dart) (hd : d ∈ C) : d ∈ circuitTrace ω tag := (hmem d).mp (hC ▸ hd)
  have hheads : (C.map Dart.head).toFinset = ((circuitTrace ω tag).map Dart.head).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d,hc d hd,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      have hd' := (hmem d).mpr hd
      rw [hC] at hd'
      exact ⟨d,hd',rfl⟩
  have hmass' : mass ≤ ((Finset.univ : Finset R.returns).card : ℝ) := by simpa using hmass
  have hclock' : 2 * ((Finset.univ : Finset R.returns).filter sampled).card < (Finset.univ : Finset R.returns).card := by
    simpa using hclock
  have hcount : ((active ∩ (C.map Dart.head).toFinset).card : ℝ) ≤ mass/4 := by
    rw [hheads, ← circuitActiveHeads_toFinset]
    have hlen : ((circuitActiveHeads active (circuitTrace ω tag)).toFinset.card : ℝ) ≤
        (circuitActiveHeads active (circuitTrace ω tag)).length := by
      exact_mod_cast List.toFinset_card_le (circuitActiveHeads active (circuitTrace ω tag))
    exact hlen.trans hcap
  have hdis (ret : R.returns) : Disjoint (TraceSegment.support C)
      (TraceSegment.support (ret.val.trace ω)) := by
    apply (circuitTrace_disjoint_terminal ω tag hp ret.val hconfined).symm.mono_left
    intro bond hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (hc d hd))
  have hout := retainedContact_count_of_mask_success Finset.univ Subtype.val ω tag middle active sampled
    hmass' hclock' hcount hfollow (fun d hd ↦ (hconfined d (hc d hd)).1)
    (fun ret _ ↦ hdis ret) (fun a _ b _ hab ↦ R.disjoint hs a b hab)
  dsimp only at hout
  rw [Finset.filter_filter, ← show (C.map Dart.head).toFinset =
     (((successor ω tag :: middle) ++ [tag]).map Dart.head).toFinset from rfl, hheads] at hout
  exact hout

/-- The exact lower-return test has the promised number of retained
terminal traces on a successful startup unit. The active cap is applied
only to the active projection of the actual physical circuit. -/
theorem transportReturn_retained_count {cut active : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns cut ω near s) (hs : 0 < s) (tag : Dart) (hp : Periodic ω tag)
    (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ cut ∧ d.tail ∈ cut)
    {ι : Type*} (owner : R.returns → ι) (S : ℝ) (clock : ι ⊕ ι → ℝ)
    {mass : ℝ} (hmass : mass ≤ (R.returns.card : ℝ))
    (hclock : 2 * potentialContacts Finset.univ owner S clock < R.returns.card)
    (hcap : ((circuitActiveHeads active (circuitTrace ω tag)).length : ℝ) ≤ mass/4) :
    mass/4 ≤ ((Finset.univ : Finset R.returns).filter fun ret ↦
      ¬ S < clock (.inl (owner ret)) ∧
      ¬ ∃ x ∈ active ∩ ((circuitTrace ω tag).map Dart.head).toFinset,
        x ∈ ((ret.val.trace ω).map Dart.head).toFinset).card := by
  exact transportReturn_retained_count_of_mask R hs tag hp hconfined
    (fun ret ↦ S < clock (.inl (owner ret))) hmass hclock hcap

end Lorentz.Transport
