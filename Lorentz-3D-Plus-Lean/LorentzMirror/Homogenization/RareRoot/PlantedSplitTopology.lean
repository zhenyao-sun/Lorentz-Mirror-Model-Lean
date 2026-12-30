import LorentzMirror.Homogenization.RareRoot.PlantedReturnSurgery
import LorentzMirror.Homogenization.RareRoot.PlantedSplitIncidence
import LorentzMirror.Homogenization.RareRoot.SplitEnergyGlue

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Inputs for the actual chart: the original nonreturning root, the
original-core first hits, and the same rank and fair sign tape. -/
structure PlantedChartInput (ω : Environment d) (K : Set (Site d)) (root : State d) where
  escapes : Nonreturning ω root
  firstHit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K
  rank : State d → ℕ
  rank_injective : Function.Injective rank
  bits : State d → Bool

namespace PlantedChartInput

variable {ω : Environment d} {K : Set (Site d)} {root : State d}
variable (P : PlantedChartInput ω K root)

noncomputable def graph := plantedSplitArrows ω K root P.escapes
  P.firstHit P.rank P.rank_injective P.bits

abbrev Arrow := {a : PlantedDart ω K root // plantedDartForward P.rank P.bits ω root a.val = true}

noncomputable def mate := plantedMate ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits

theorem mate_involutive : Function.Involutive P.mate :=
  plantedMatePair_involutive ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits

theorem mate_flip (a : PlantedDart ω K root) :
    plantedDartForward P.rank P.bits ω root (P.mate a).val =
      !plantedDartForward P.rank P.bits ω root a.val :=
  (plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits a).property.2

theorem mate_of_return (a t : PlantedDart ω K root) (m : ℕ)
    (h : namedReturn ω (plantedSingleCut root) K a.val = some (m,t.val)) :
    P.mate a = t := by
  have he := (plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits a).property.1
  exact Subtype.ext (congrArg Prod.snd (Option.some.inj (he.symm.trans h)))

theorem exists_arrow_pair (a t : PlantedDart ω K root) (ht : P.mate a = t) :
    ∃ e : P.Arrow, (e.val = a ∧ P.mate e.val = t) ∨ (e.val = t ∧ P.mate e.val = a) := by
  by_cases h : plantedDartForward P.rank P.bits ω root a.val = true
  · exact ⟨⟨a,h⟩,Or.inl ⟨rfl,ht⟩⟩
  · have hp := P.mate_flip a
    rw [ht, show plantedDartForward P.rank P.bits ω root a.val = false from Bool.eq_false_iff.mpr h] at hp
    refine ⟨⟨t,hp⟩,Or.inr ⟨rfl,?_⟩⟩
    change P.mate t = a
    exact (congrArg P.mate ht.symm).trans (P.mate_involutive a)

theorem undirected_of_return (a t : PlantedDart ω K root) (m : ℕ)
    (h : namedReturn ω (plantedSingleCut root) K a.val = some (m,t.val)) :
    P.graph.Undirected (plantedDartOwner ω K root a) (plantedDartOwner ω K root t) := by
  obtain ⟨e,he | he⟩ := P.exists_arrow_pair a t (P.mate_of_return a t m h)
  · exact ⟨e,Or.inl ⟨congrArg (plantedDartOwner ω K root) he.1,congrArg (plantedDartOwner ω K root) he.2⟩⟩
  · exact ⟨e,Or.inr ⟨congrArg (plantedDartOwner ω K root) he.1,congrArg (plantedDartOwner ω K root) he.2⟩⟩

include P in
private theorem hit_exists (a : State d) (ha : Nonreturning ω a) :
    ∃ m, (stateAt ω a (m+1)).1 ∈ K := by
  obtain ⟨n,hn,hK⟩ := P.firstHit a ha
  exact ⟨n-1,by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hK⟩

noncomputable def hitIndex (a : State d) (ha : Nonreturning ω a) : ℕ :=
  Nat.find (P.hit_exists a ha)

theorem hitIndex_spec (a : State d) (ha : Nonreturning ω a) :
    (stateAt ω a (P.hitIndex a ha+1)).1 ∈ K := Nat.find_spec (P.hit_exists a ha)

theorem hitIndex_before (a : State d) (ha : Nonreturning ω a) (k : ℕ)
    (hk : 0 < k) (hkm : k ≤ P.hitIndex a ha) : (stateAt ω a k).1 ∉ K := by
  intro he
  exact Nat.find_min (P.hit_exists a ha) (show k-1 < P.hitIndex a ha by omega)
    (by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using he)

noncomputable def rootEndPort (s : Bool) : State d :=
  let a := reverseState (plantedTerminalName root s)
  let ha : Nonreturning ω a := by
    cases s
    · exact (nonreturning_reverse_iff ω root).mpr P.escapes
    · simpa [a,plantedTerminalName,reverseState_reverseState] using P.escapes
  reverseState (stateAt ω a (P.hitIndex a ha))

theorem rootEnd_core (s : Bool) : (P.rootEndPort s).1 ∈ K := by
  unfold rootEndPort
  rw [← planted_stateAt_site_succ]
  exact P.hitIndex_spec _ _

noncomputable def rootEnd (s : Bool) : K := ⟨(P.rootEndPort s).1,P.rootEnd_core s⟩

private theorem rootEnd_nonreturning (s : Bool) : Nonreturning ω (P.rootEndPort s) := by
  unfold rootEndPort
  apply (nonreturning_reverse_iff ω _).mpr
  apply (nonreturning_stateAt_iff ω _ _).mpr
  cases s
  · exact (nonreturning_reverse_iff ω root).mpr P.escapes
  · simpa [plantedTerminalName,reverseState_reverseState] using P.escapes

noncomputable def rootEndDart (s : Bool) : PlantedDart ω K root :=
  ⟨.inl (P.rootEndPort s),P.rootEnd_core s,P.rootEnd_nonreturning s⟩

theorem rootSurgery :
    let m₀ := P.hitIndex (reverseState root) ((nonreturning_reverse_iff ω root).mpr P.escapes)
    let m₁ := P.hitIndex root P.escapes
    namedReturn ω (plantedSingleCut root) K (.inr root) = some (m₀+1,.inl (P.rootEndPort false)) ∧
    namedReturn ω (plantedSingleCut root) K (.inr (reverseState root)) = some (m₁+1,.inl (P.rootEndPort true)) ∧
    namedReturn ω (fun _ => false) K (.inl (P.rootEndPort false)) =
      some (m₀+m₁+1,.inl (P.rootEndPort true)) ∧
    namedReturn ω (fun _ => false) K (.inl (P.rootEndPort true)) =
      some (m₀+m₁+1,.inl (P.rootEndPort false)) := by
  intro m₀ m₁
  have hrev := (nonreturning_reverse_iff ω root).mpr P.escapes
  simpa only [rootEndPort,plantedTerminalName,Bool.false_eq_true,if_false,if_true,
    reverseState_reverseState] using plantedNamedReturns_glue ω K root P.escapes m₀ m₁
    (P.hitIndex_before (reverseState root) hrev) (P.hitIndex_before root P.escapes)
    (P.hitIndex_spec (reverseState root) hrev) (P.hitIndex_spec root P.escapes)

theorem rootHalf_incidence (s : Bool) :
    P.graph.Undirected (.inl (P.rootEnd s)) (.inr s) := by
  let terminal := plantedTerminalDart ω K root s
  let dest := P.rootEndDart s
  have hret : ∃ m, namedReturn ω (plantedSingleCut root) K terminal.val = some (m,dest.val) := by
    cases s
    · exact ⟨_,P.rootSurgery.1⟩
    · exact ⟨_,P.rootSurgery.2.1⟩
  obtain ⟨m,hm⟩ := hret
  have hadj := P.undirected_of_return terminal dest m hm
  rw [show plantedDartOwner ω K root terminal = .inr s from plantedDartOwner_terminal ω K root s,
    show plantedDartOwner ω K root dest = .inl (P.rootEnd s) from rfl] at hadj
  obtain ⟨e,he | he⟩ := hadj
  · exact ⟨e,Or.inr he⟩
  · exact ⟨e,Or.inl he⟩

/-- Original active named returns cover precisely the unchanged
core jumps and the two orderings of the single deleted jump. -/
theorem originalReturn_split_cases (a b : State d) (ha : OriginalActiveReturn ω K (a,b)) :
    (a = P.rootEndPort false ∧ b = P.rootEndPort true) ∨
    (a = P.rootEndPort true ∧ b = P.rootEndPort false) ∨
    ∃ m, namedReturn ω (plantedSingleCut root) K (.inl a) = some (m,.inl b) ∧
      b.1 ∈ K ∧ Nonreturning ω b := by
  obtain ⟨haK,haN,j,hj⟩ := ha
  let m := P.hitIndex a haN
  have hu := namedReturn_of_frozen_firstHit ω (fun _ => false) K a m
    (fun _ _ => rfl) (P.hitIndex_before a haN) (P.hitIndex_spec a haN)
  let b' := reverseState (stateAt ω a m)
  have hb : b = b' :=
    Sum.inl.inj (congrArg Prod.snd (Option.some.inj (hj.symm.trans hu)))
  have hs := P.rootSurgery
  have h₀ : ∀ m n : ℕ, m+n+1 = (m+1)+(n+1)-1 := by omega
  have hd := plantedNamedReturn_unchanged_or_deleted ω K root (P.rootEndPort false) (P.rootEndPort true)
    _ _ hs.1 hs.2.1 (by rw [← h₀]; exact hs.2.2.1) (by rw [← h₀]; exact hs.2.2.2)
    a haK m (P.hitIndex_before a haN) (P.hitIndex_spec a haN)
  rcases hd with hk | h₀ | h₁
  · refine Or.inr (Or.inr ⟨m+1,by simpa [hb,b'] using hk, ?_, ?_⟩)
    · rw [hb]
      change (reverseState (stateAt ω a m)).1 ∈ K
      rw [← planted_stateAt_site_succ]
      exact P.hitIndex_spec a haN
    · rw [hb]
      exact (nonreturning_reverse_iff ω _).mpr ((nonreturning_stateAt_iff ω a m).mpr haN)
  · exact Or.inl ⟨h₀.1,hb.trans h₀.2⟩
  · exact Or.inr (Or.inl ⟨h₁.1,hb.trans h₁.2⟩)

/-- Site chart read on the same named darts as the actual split graph.
Its stars use the limiting nonreturning activity, including rays that
never meet the single surviving cut. -/
noncomputable def walkChart : PortWalkChart d where
  outgoing x := Finset.univ.filter fun p =>
    x ∈ K ∧ Nonreturning ω (x,p) ∧ plantedOrbitForward P.rank P.bits ω root (x,p) = true
  jumpEnd a := ((namedReturn ω (plantedSingleCut root) K (.inl a)).map Prod.snd).getD (.inl a)

theorem mem_walkChart_outgoing (x : K) (p : Port d) :
    p ∈ P.walkChart.outgoing x.val ↔
      ∃ e ∈ P.graph.outArrows (.inl x), e.val.val = .inl (x.val,p) := by
  have he := plantedSplit_outgoingPort_iff ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits x p
  refine (show p ∈ P.walkChart.outgoing x.val ↔ _ from ?_).trans he.symm
  simp [walkChart,x.property]

theorem walkChart_jumpEnd (e : P.Arrow) (a : State d)
    (he : e.val.val = .inl a) :
    P.walkChart.jumpEnd a = (P.mate e.val).val := by
  let r := plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits e.val
  have hh : namedReturn ω (plantedSingleCut root) K (.inl a) =
      some (r.val.1,(P.mate e.val).val) :=
    (congrArg (namedReturn ω (plantedSingleCut root) K) he.symm).trans r.property.1
  simp [walkChart,hh]

theorem source_reachable
    (hconn : ∀ x ∈ K, Relation.ReflTransGen (OriginalNamedAdj ω K) (P.rootEnd false).val x) :
    ∀ v, ∃ s, P.graph.source s ∧ Relation.ReflTransGen P.graph.Undirected v s := by
  apply originalNamedCore_split_reachesSource ω K P.graph (P.rootEnd false) (P.rootEnd true)
    hconn _ (P.rootHalf_incidence false) (P.rootHalf_incidence true)
    (plantedSplit_degree_ge ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits).2
  have hkeep (x y : K) (a b : State d) (hactive : OriginalActiveReturn ω K (a,b))
      (hx : x.val = a.1) (hy : y.val = b.1) :
      P.graph.Undirected (.inl x) (.inl y) ∨
        (x = P.rootEnd false ∧ y = P.rootEnd true) ∨
        (x = P.rootEnd true ∧ y = P.rootEnd false) := by
    rcases P.originalReturn_split_cases a b hactive with h₀ | h₁ | ⟨m,hm,hb,hn⟩
    · exact Or.inr (Or.inl ⟨Subtype.ext (hx.trans (congrArg Prod.fst h₀.1)),
        Subtype.ext (hy.trans (congrArg Prod.fst h₀.2))⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext (hx.trans (congrArg Prod.fst h₁.1)),
        Subtype.ext (hy.trans (congrArg Prod.fst h₁.2))⟩)
    · let da : PlantedDart ω K root := ⟨.inl a,hactive.1,hactive.2.1⟩
      let db : PlantedDart ω K root := ⟨.inl b,hb,hn⟩
      have hadj := P.undirected_of_return da db m hm
      change P.graph.Undirected (.inl (⟨a.1,hactive.1⟩ : K)) (.inl (⟨b.1,hb⟩ : K)) at hadj
      have hxa : (⟨a.1,hactive.1⟩ : K) = x := Subtype.ext hx.symm
      have hyb : (⟨b.1,hb⟩ : K) = y := Subtype.ext hy.symm
      exact Or.inl (hxa ▸ hyb ▸ hadj)
  intro x y hxy
  obtain ⟨a,b,j,ha,_,hn,hj,hx | hx⟩ := hxy
  · exact hkeep x y a b ⟨ha,hn,j,hj⟩ hx.1 hx.2
  · rcases hkeep y x a b ⟨ha,hn,j,hj⟩ hx.1 hx.2 with h | h | h
    · obtain ⟨e,he | he⟩ := h
      · exact Or.inl ⟨e,Or.inr he⟩
      · exact Or.inl ⟨e,Or.inl he⟩
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)

def physicalDartPort : PhysicalDart d → State d := Sum.elim id id

noncomputable def arrowPortNames (e : P.Arrow) : State d × State d :=
  (physicalDartPort e.val.val, physicalDartPort (P.mate e.val).val)

def internalArrow (e : P.Arrow) : Prop :=
  ∃ a b : State d, e.val.val = .inl a ∧ (P.mate e.val).val = .inl b

theorem originalActiveReturn_port_coverage (p : State d × State d)
    (hp : OriginalActiveReturn ω K p) :
    p = (P.rootEndPort false,P.rootEndPort true) ∨
    p = (P.rootEndPort false,P.rootEndPort true).swap ∨
    ∃ e : P.Arrow, P.internalArrow e ∧ (p = P.arrowPortNames e ∨ p = (P.arrowPortNames e).swap) := by
  rcases P.originalReturn_split_cases p.1 p.2 hp with h₀ | h₁ | ⟨m,hm,hb,hn⟩
  · exact Or.inl (Prod.ext h₀.1 h₀.2)
  · exact Or.inr (Or.inl (Prod.ext h₁.1 h₁.2))
  · let a : PlantedDart ω K root := ⟨.inl p.1,hp.1,hp.2.1⟩
    let b : PlantedDart ω K root := ⟨.inl p.2,hb,hn⟩
    obtain ⟨e, he | he⟩ := P.exists_arrow_pair a b (P.mate_of_return a b m hm)
    · refine Or.inr (Or.inr ⟨e,⟨p.1,p.2,congrArg Subtype.val he.1,congrArg Subtype.val he.2⟩,Or.inl ?_⟩)
      unfold arrowPortNames
      rw [he.2,he.1]
      rfl
    · refine Or.inr (Or.inr ⟨e,⟨p.2,p.1,congrArg Subtype.val he.1,congrArg Subtype.val he.2⟩,Or.inr ?_⟩)
      unfold arrowPortNames
      rw [he.2,he.1]
      rfl

theorem originalAxialEnergyBound (u : Site d → ℂ) (f : K ⊕ Bool → ℂ) (C energy : ℝ)
    (hC : ∀ x, ‖u x‖ ≤ C) (hf : ∀ x : K, f (.inl x) = u x.val)
    (henergy : ∀ S : Finset P.Arrow,
      (∑ e ∈ S, ‖f (P.graph.tail e) - f (P.graph.head e)‖^2) ≤ energy) :
    OriginalAxialEnergyBound ω K u (2*energy + 8*C^2) := by
  apply originalAxialEnergyBound_of_split P.graph ω K u f C energy hC
    (P.rootEndPort false,P.rootEndPort true) P.arrowPortNames P.internalArrow P.originalActiveReturn_port_coverage _ henergy
  intro e he
  obtain ⟨a,b,ha,hb⟩ := he
  have hcore₁ := e.val.property
  have hcore₂ := (P.mate e.val).property
  rw [ha] at hcore₁
  rw [hb] at hcore₂
  change u (physicalDartPort e.val.val).1 = f (plantedDartOwner ω K root e.val) ∧
    u (physicalDartPort (P.mate e.val).val).1 = f (plantedDartOwner ω K root (P.mate e.val))
  have hda : e.val = ⟨.inl a,hcore₁⟩ := Subtype.ext ha
  have hdb : P.mate e.val = ⟨.inl b,hcore₂⟩ := Subtype.ext hb
  rw [hdb,hda]
  exact ⟨(hf ⟨a.1,hcore₁.1⟩).symm,(hf ⟨b.1,hcore₂.1⟩).symm⟩

/-- Physical forward names are injective even when an edge shares
both of its site endpoints with another edge. -/
theorem arrow_named_injective : Function.Injective (fun e : P.Arrow => e.val.val) :=
  fun a b he => Subtype.ext (Subtype.ext he)

theorem no_sinks
    (hconn : ∀ x ∈ K, Relation.ReflTransGen (OriginalNamedAdj ω K) (P.rootEnd false).val x) :
    ∀ v, (P.graph.outArrows v).Nonempty :=
  splitRoot_no_sinks P.graph
    (plantedSplit_degree_ge ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits).1
    (P.source_reachable hconn)

end PlantedChartInput
end LorentzMirror.Homogenization
