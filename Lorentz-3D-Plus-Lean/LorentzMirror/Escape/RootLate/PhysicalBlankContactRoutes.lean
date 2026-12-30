import LorentzMirror.Escape.RootLate.PhysicalContactGraph
import Mathlib.Data.List.ChainOfFn

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))

/-- The labelled physical trace up to the specified time, with every
intermediate arrow from the original frozen assignment. -/
theorem physicalLabelTrace {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (s : B.Label) (n : ℕ)
    (hkeep : ∀ k, 0 < k → k < n → physicalBond (stateAt ω (B.travel s) k) ∈ keptBonds region cuts)
    (hhead : n = 0 ∨ B.graph.head s ≠ none) :
    ∃ a : Fin (n+1) → B.Label, a 0 = s ∧
      (∀ k, B.travel (a k) = stateAt ω (B.travel s) k.val) ∧
      ∀ (k : Fin n), P.next B.graph (a k.castSucc) = some (a k.succ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => s,rfl,?_,Fin.elim0⟩
    intro k
    have hk := k.isLt
    have he : k.val = 0 := by omega
    rw [he,stateAt_zero]
  | succ n ih =>
    have hsource := hhead.resolve_left (Nat.succ_ne_zero n)
    have hhead' : n = 0 ∨ B.graph.head s ≠ none := Or.inr hsource
    obtain ⟨a,ha,htrace,hnext⟩ := ih
      (fun k hk hkn => hkeep k hk (hkn.trans (Nat.lt_succ_self n))) hhead'
    have hend : B.graph.head (a (Fin.last n)) ≠ none := by
      by_cases hz : n = 0
      · subst n
        have he : a (Fin.last 0) = s := ha
        rwa [he]
      · intro h
        obtain ⟨o,he,ho⟩ := B.head_eq_none_iff.mp h
        apply ho
        rw [← show B.travel (Sum.inl o) = o.val from rfl,← he,htrace]
        exact hkeep n (Nat.pos_of_ne_zero hz) (Nat.lt_succ_self n)
    cases hb : P.next B.graph (a (Fin.last n)) with
    | none => exact False.elim (hend (B.next_eq_none_iff.mp hb))
    | some b =>
      let f : Fin (n+2) → B.Label := Fin.snoc a b
      refine ⟨f,?_,?_,?_⟩
      · have he : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
        dsimp only [f]
        rw [he,Fin.snoc_castSucc]
        exact ha
      · intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · dsimp only [f]
          rw [Fin.snoc_last,B.next_travel hP hb,htrace]
          exact (stateAt_succ ω (B.travel s) n).symm
        · dsimp only [f]
          rw [Fin.snoc_castSucc]
          exact htrace j
      · intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · change P.next B.graph (f (Fin.last n).castSucc) = some (f (Fin.last (n+1)))
          dsimp only [f]
          rwa [Fin.snoc_last,Fin.snoc_castSucc]
        · change P.next B.graph (f j.castSucc.castSucc) = some (f j.succ.castSucc)
          dsimp only [f]
          rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
          exact hnext j

/-- A straight frozen trace whose intervening arrival sites are
blank is pinned in the actual report, independently of all
unrevealed matches at its marked endpoints. -/
theorem physicalLabelTrace_reports {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P)
    (hblank : ∀ i : region, flags i = false → ω i.val = Matching.straight d)
    {n : ℕ} (a : Fin (n+1) → B.Label)
    (hnext : ∀ (k : Fin n), P.next B.graph (a k.castSucc) = some (a k.succ))
    (harrival : ∀ (k : Fin n) (h : B.graph.head (a k.castSucc) ≠ none),
      flags ⟨(B.arrivalPort ⟨a k.castSucc,h⟩).val.1,
        (B.arrivalPort ⟨a k.castSucc,h⟩).property.1⟩ = false) :
    (List.ofFn a).IsChain (B.graph.PinnedNext (B.physicalReports flags known)) := by
  apply List.isChain_ofFn.mpr
  intro t ht
  let k : Fin n := ⟨t,by omega⟩
  change B.graph.PinnedNext (B.physicalReports flags known) (a k.castSucc) (a k.succ)
  let x := a k.castSucc
  have hh : B.graph.head x ≠ none := by
    intro h
    have hs := (B.next_eq_none_iff (P := P)).mpr h
    rw [hnext k] at hs
    cases hs
  have hp := B.pinnedNext_of_blank_arrival flags known ω P hP hblank ⟨x,hh⟩ (harrival k hh)
  have hn : (P.pair ⟨x,hh⟩).val = a k.succ := by
    have h := hnext k
    change P.next B.graph x = some (a k.succ) at h
    rw [ArrowGraph.DirectedAssignment.next,dite_eq_right hh] at h
    exact Option.some.inj h
  rwa [hn] at hp

end LorentzMirror.Retention.BoxOrientation
