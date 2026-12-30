import LorentzMirror.Escape.RootLate.FinitePathObservation
import LorentzMirror.Escape.Retention.PhysicalAssignments
import LorentzMirror.Escape.Retention.PathMass

open scoped Classical

namespace LorentzMirror.Retention.ArrowGraph

/-- Every assigned physical label has an upstream source in the finite
acyclic assignment. -/
theorem exists_source_follows {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : ArrowGraph V E) (P : G.DirectedAssignment) (hP : P.Acyclic G) (a : E) :
    ∃ b : {b : E // G.tail b = none}, P.Follows G b.val a := by
  let ancestors := Finset.univ.filter fun b => P.Follows G b a
  have hn : ancestors.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image ancestors (fun b => Nat.find (hP b)) hn
  have hbPath := (Finset.mem_filter.mp hb).2
  by_cases ht : G.tail b = none
  · exact ⟨⟨b,ht⟩,hbPath⟩
  let c := P.pair.symm ⟨b,ht⟩
  have hc : P.next G c.val = some b := by
    unfold DirectedAssignment.next
    rw [dif_neg c.property]
    exact congrArg (fun x : G.Departure => some x.val) (P.pair.apply_symm_apply ⟨b,ht⟩)
  have hcA : c.val ∈ ancestors := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbPath.head hc⟩
  exact False.elim ((sinkHeight_lt hP hc).not_ge (hmax c.val hcA))

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Escape.RootLate

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)

theorem follows_travel_time {ω : Environment d} {P : B.graph.DirectedAssignment} (hP : B.Realizes ω P)
    {a b : B.Label} (h : P.Follows B.graph a b) :
    ∃ n, stateAt ω (B.travel a) n = B.travel b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hnext ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by rw [stateAt_succ,hn,← B.next_travel hP hnext]⟩

/-- A labelled path to a sink, starting from a physical source, is
the actual traversal between the two boundary half-bonds. -/
theorem source_endsAt_traversal {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (a : B.Entry) {b : B.Label}
    (h : EndsAt (P.next B.graph) (Sum.inr a) b) :
    ∃ (n : ℕ) (out : B.Out), b = Sum.inl out ∧
      stateAt ω (reverseState a.val.val) n = out.val ∧
      TerminalTraversal ω (keptBonds region cuts) (reverseState a.val.val) n ∧
      ∀ c, P.Follows B.graph (Sum.inr a) c → physicalBond (B.travel c) ∈ keptBonds region cuts →
        ∃ k, 0 < k ∧ k < n ∧ stateAt ω (reverseState a.val.val) k = B.travel c := by
  suffices chain : ∀ {x y : B.Label}, EndsAt (P.next B.graph) x y →
      ∃ (n : ℕ) (out : B.Out), y = Sum.inl out ∧ stateAt ω (B.travel x) n = out.val ∧
        physicalBond out.val ∉ keptBonds region cuts ∧
        (n = 0 ↔ P.next B.graph x = none) ∧
        (∀ k, 0 < k → k < n → physicalBond (stateAt ω (B.travel x) k) ∈ keptBonds region cuts) ∧
        ∀ c, P.Follows B.graph x c → ∃ k ≤ n, stateAt ω (B.travel x) k = B.travel c ∧
          (k = 0 → c = x) ∧ (k = n → c = y) by
    obtain ⟨n,out,hb,he,ho,hzero,hi,hobs⟩ := chain h
    have hn : 0 < n := by
      by_contra! hz
      have hnone := (B.next_eq_none_iff).mp (hzero.mp (Nat.eq_zero_of_le_zero hz))
      change some a.val.val.1 = none at hnone
      cases hnone
    have hentry : physicalBond (reverseState a.val.val) ∉ keptBonds region cuts := by
      simpa only [physicalBond_reverseState] using a.property
    refine ⟨n,out,hb,he,⟨hentry,hn,he.symm ▸ ho,hi⟩,?_⟩
    intro c hpath hkept
    obtain ⟨k,hkn,hpos,hbegin,hend⟩ := hobs c hpath
    have hk : 0 < k := by
      by_contra! hz
      exact hentry (by simpa only [hbegin (Nat.eq_zero_of_le_zero hz),travel] using hkept)
    have hk' : k < n := by
      by_contra! hz
      exact ho (by simpa only [hend (hkn.antisymm hz),hb,travel] using hkept)
    exact ⟨k,hk,hk',hpos⟩
  intro x y hy
  induction hy with
  | terminal hh =>
    obtain ⟨out,hx,ho⟩ := B.head_eq_none_iff.mp (B.next_eq_none_iff.mp hh)
    refine ⟨0,out,hx,by simp [hx,travel],ho,by simp [hh],by omega,?_⟩
    intro c hc
    cases hc using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,le_rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    | head hac _ _ => rw [hh] at hac; cases hac
  | @step x z y hxz hy ih =>
    obtain ⟨n,out,hy,he,ho,hzero,hi,hobs⟩ := ih
    have hs : stateAt ω (B.travel x) 1 = B.travel z := (B.next_travel hP hxz).symm
    refine ⟨1+n,out,hy,by rwa [Retention.stateAt_add,hs],ho,by simp [hxz],?_,?_⟩
    · intro k hk hkn
      have hsplit : k = 1+(k-1) := by omega
      rw [hsplit,Retention.stateAt_add,hs]
      by_cases hz : k = 1
      · have hnonzero : 0 < n := by omega
        obtain ⟨z',rfl⟩ := B.next_is_out hxz
        by_contra hnot
        have hnone : P.next B.graph (Sum.inl z') = none :=
          B.next_eq_none_iff.mpr (B.head_eq_none_iff.mpr ⟨z',rfl,by
          simpa only [hz,Nat.sub_self,stateAt_zero,travel] using hnot⟩)
        exact hnonzero.ne' (hzero.mpr hnone)
      · exact hi _ (by omega) (by omega)
    · intro c hc
      cases hc using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0,by omega,rfl,fun _ => rfl,by omega⟩
      | head hnext htail _ =>
        have heq := Option.some.inj (hxz.symm.trans hnext)
        obtain ⟨k,hkn,hk,_,hend⟩ := hobs c (heq.symm ▸ htail)
        exact ⟨1+k,by omega,by rwa [Retention.stateAt_add,hs],by omega,
          fun heq => hend (by omega)⟩

/-- Distinct original terminal labels with observed interior contacts
produce both actual terminal-prefix witnesses and mutually disconnected
finite-box active paths under the same physical matching field. -/
theorem physicalLabels_terminalContacts {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (hA : P.Acyclic B.graph) {I : Type*} [Fintype I]
    (x : I → B.Label) (observed : Finset (State d))
    (hkept : ∀ i, physicalBond (B.travel (x i)) ∈ keptBonds region cuts)
    (hobs : ∀ i, B.travel (x i) ∈ observed)
    (hterm : Function.Injective (fun i => B.graph.terminalOf P hA (x i))) :
    ∃ s : I ↪ BoxTerminal region cuts,
      (∀ i, ∃ k < terminalLength ω (keptBonds_finite region cuts) (s i).val,
        stateAt ω (s i).val.val k = B.travel (x i)) ∧
      ObservesPaths ω (keptBonds region cuts) observed (Fintype.card I) := by
  have hex (i : I) := B.graph.exists_source_follows P hA (x i)
  have ha' (i : I) : ∃ a : B.Entry, P.Follows B.graph (Sum.inr a) (x i) := by
    obtain ⟨⟨a,htail⟩,hpath⟩ := hex i
    cases a with
    | inl z => cases htail
    | inr z => exact ⟨z,hpath⟩
  choose a ha using ha'
  let b (i : I) := B.graph.terminalOf P hA (x i)
  have hb (i : I) : EndsAt (P.next B.graph) (Sum.inr (a i)) (b i) := by
    have he := (B.graph.terminalOf_eq_iff P hA).mpr (Or.inl (ha i))
    change B.graph.terminalOf P hA (Sum.inr (a i)) = b i at he
    rw [← he]
    exact B.graph.terminalOf_spec P hA _
  have htrace (i : I) := B.source_endsAt_traversal hP (a i) (hb i)
  choose n out hbOut hOut htrav hhit using htrace
  let s (i : I) : BoxTerminal region cuts :=
    ⟨⟨reverseState (a i).val.val,by simpa only [physicalBond_reverseState] using (a i).property⟩,
      by simpa only [reverseState_reverseState] using (a i).val.property.1⟩
  have hs : Function.Injective s := by
    intro i j he
    have hval : (a i).val.val = (a j).val.val := by
      have hh := congrArg (fun q : BoxTerminal region cuts => reverseState q.val.val) he
      simpa only [s,reverseState_reverseState] using hh
    have ha' : a i = a j := Subtype.ext (Subtype.ext hval)
    exact hterm ((hb i).unique (ha'.symm ▸ hb j))
  have ht (i : I) := hhit i (x i) (ha i) (hkept i)
  choose hit hhit0 hhitn hhid using ht
  have hnum (i : I) : terminalLength ω (keptBonds_finite region cuts) (s i).val = n i :=
    (terminalLength_spec ω (keptBonds_finite region cuts) (s i).val).length_unique (htrav i)
  refine ⟨⟨s,hs⟩,fun i => ⟨hit i,by
    change hit i < terminalLength ω (keptBonds_finite region cuts) (s i).val
    rw [hnum]
    exact hhitn i,hhid i⟩,?_⟩
  let e := (Fintype.equivFin I).symm
  refine observesPaths_of_terminalTraversals ω (keptBonds region cuts) observed (Fintype.card I)
    (fun i => (s (e i)).val.val) (fun i => n (e i)) (fun i => hit (e i))
    (fun i => htrav (e i)) (fun i => ⟨hhit0 (e i),hhitn (e i),?_⟩) ?_
  · rw [hhid (e i)]
    exact hobs (e i)
  · intro i j hij
    refine ⟨fun h => hij (e.injective (hs (Subtype.ext (Subtype.ext h)))),?_⟩
    intro he
    change reverseState (a (e i)).val.val =
      reverseState (stateAt ω (reverseState (a (e j)).val.val) (n (e j))) at he
    rw [hOut (e j)] at he
    have hs' := congrArg reverseState he
    rw [reverseState_reverseState,reverseState_reverseState] at hs'
    exact (a (e i)).val.property.2.2 (hs'.symm ▸ (out (e j)).property.2.2)

end LorentzMirror.Retention.BoxOrientation
