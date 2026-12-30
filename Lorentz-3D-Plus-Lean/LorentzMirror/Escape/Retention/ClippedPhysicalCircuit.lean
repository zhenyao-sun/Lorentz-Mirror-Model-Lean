import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport
import LorentzMirror.Escape.Retention.PhysicalPlaneDefectSurvival
import LorentzMirror.Escape.Retention.ActivityMask

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

private abbrev physical (a : Σ j, ClippedGrid (width j)) :=
  clippedSite (lower a.1) (positive a.1) a.2

private theorem clippedPort_positive_eq (f : Fin d → Bool) (hf : ∀ i, f i = true)
    (v : Port d) : clippedPort f v = v := by
  rcases v with ⟨i,s⟩
  simp [clippedPort,hf]

private theorem boundaryPhysicalState_of_positive
    (hs : ∀ j i, positive j i = true) (a : BoundaryLabel width) :
    boundaryPhysicalState lower positive a = (physical (lower := lower) (positive := positive) a.1,a.2) := by
  apply Prod.ext
  · rfl
  · exact clippedPort_positive_eq (positive a.1.1) (hs _) a.2

private theorem boundaryPositive_inj
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (physical (width := width) (lower := lower) (positive := positive))) :
    Function.Injective (boundaryPhysicalState (width := width) lower positive) := by
  intro a b he
  rw [boundaryPhysicalState_of_positive hs,boundaryPhysicalState_of_positive hs] at he
  exact Prod.ext (hg (congrArg (fun t : State d => t.1) he)) (congrArg (fun t : State d => t.2) he)

private theorem exteriorReturnPort_site (ω : Environment d) (x : State d) {n : ℕ} (hn : 0 < n) :
    (exteriorReturnPort ω x n).1 = (stateAt ω x n).1 := by
  unfold exteriorReturnPort
  conv_rhs => rw [← show n-1+1 = n by omega,stateAt_succ]
  rfl

/-- The filled clipped transition reads exactly the first physical
arrival back inside the erased union, before querying that matching. -/
theorem fromPhysicalExterior_move_of_firstReturn
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (physical (width := width) (lower := lower) (positive := positive)))
    (ω : Environment d) (ambient : Set (Site d)) (a b : BoundaryLabel width) (n : ℕ)
    (hr : IsFirstExteriorReturn ω (clippedUnionPhysicalInterior (width := width) lower positive)
      (boundaryPhysicalState lower positive a) n)
    (hport : exteriorReturnPort ω (boundaryPhysicalState lower positive a) n =
      boundaryPhysicalState lower positive b)
    (hkeep : ∀ t, 0 < t → t < n → (stateAt ω (boundaryPhysicalState lower positive a) t).1 ∈ ambient) :
    (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks.move a = some b := by
  let report := fromPhysicalExterior lower positive ω ambient hg
  let decode := boundaryPhysicalState (width := width) lower positive
  let P := physical (width := width) (lower := lower) (positive := positive)
  have hsite : (stateAt ω (decode a) n).1 = P b.1 := by
    rw [← exteriorReturnPort_site ω _ hr.1,hport,boundaryPhysicalState_of_positive hs]
  have hrev : reverseState (decode b) = stateAt ω (decode a) (n-1) := by
    have hh := congrArg reverseState hport
    simpa [exteriorReturnPort,decode] using hh.symm
  by_cases ha : ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)
  · have hb : ClippedBoundary (lower b.1.1) (positive b.1.1) (b.1.2,b.2) := by
      rintro ⟨z,hz⟩
      have hz' : (stateAt ω (decode a) (n-1)).1 = P ⟨b.1.1,z⟩ := by
        rw [← hrev]
        dsimp only [decode]
        rw [boundaryPhysicalState_of_positive hs]
        change P b.1+b.2.displacement = _
        simpa only [clippedPort_positive_eq _ (hs _) _] using hz.symm
      by_cases hn : n = 1
      · have ha' : a.1 = ⟨b.1.1,z⟩ := by
          apply hg
          rw [hn] at hz'
          simpa [decode,boundaryPhysicalState_of_positive hs] using hz'
        have hj' := congrArg (fun z : Σ j, ClippedGrid (width j) => z.1) ha'
        have hj : a.1.1 = b.1.1 := hj'
        rcases a with ⟨⟨j,u⟩,v⟩
        rcases b with ⟨⟨l,y⟩,w⟩
        dsimp at hj
        subst l
        apply ha
        refine ⟨y,?_⟩
        rw [hn,stateAt_succ] at hsite
        simp only [decode,stateAt_zero,boundaryPhysicalState,step] at hsite
        exact hsite.symm
      · exact hr.2.2 (n-1) (by have := hr.1; omega) (by have := hr.1; omega)
          (hz'.symm ▸ Set.mem_range_self (⟨b.1.1,z⟩ : Σ j, ClippedGrid (width j)))
    rw [report.exteriorLinks_move_boundary a ha]
    exact (fromPhysicalExterior_link_iff lower positive ω ambient hg a b).mpr
      ⟨ha,hb,⟨Set.mem_range_self a.1,n,hr,hport,hkeep⟩⟩
  · unfold ClippedBoundary at ha
    push Not at ha
    obtain ⟨y,hy⟩ := ha
    have hfirst : (stateAt ω (decode a) 1).1 ∈
        clippedUnionPhysicalInterior (width := width) lower positive := by
      refine ⟨⟨a.1.1,y⟩,?_⟩
      exact hy
    have hn : n = 1 := by
      by_contra hn
      exact (hr.2.2 1 (by omega) (by have := hr.1; omega) hfirst)
    have hb : (⟨⟨a.1.1,y⟩,a.2.opposite⟩ : BoundaryLabel width) = b := by
      apply boundaryPositive_inj hs hg
      have hh := hport
      rw [hn] at hh
      change reverseState (decode a) = decode b at hh
      change decode (⟨a.1.1,y⟩,a.2.opposite) = decode b
      rw [← hh]
      dsimp only [decode]
      rw [boundaryPhysicalState_of_positive hs,boundaryPhysicalState_of_positive hs]
      apply Prod.ext
      · simpa only [reverseState,clippedPort_positive_eq _ (hs _) _] using hy
      · rfl
    rw [← hb]
    exact report.exteriorLinks_move_same_box _ _ _ _ hy

private def outgoingState (ω : Environment d) (a : BoundaryLabel width) : State d :=
  let z := physical (lower := lower) (positive := positive) a.1
  (z,ω z a.2)

private theorem outgoingState_injective (ω : Environment d)
    (hg : Function.Injective (physical (width := width) (lower := lower) (positive := positive))) :
    Function.Injective (outgoingState (width := width) (lower := lower) (positive := positive) ω) := by
  intro a b he
  have hsite := hg (congrArg Prod.fst he)
  obtain ⟨x,v⟩ := a
  obtain ⟨y,w⟩ := b
  change x = y at hsite
  subst y
  apply Prod.ext
  · rfl
  · exact (ω _).property.1.injective (congrArg (fun z : State d => z.2) he)

/-- A positive physical route between two interior incoming states
contracts to a positive number of actual exterior-linked decisions. -/
theorem frozen_iterate_of_physical_path
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (physical (width := width) (lower := lower) (positive := positive)))
    (ω : Environment d) (ambient : Set (Site d)) (T : ℕ) (a b : BoundaryLabel width)
    (hfinal : stateAt ω (outgoingState (lower := lower) (positive := positive) ω a) T =
      outgoingState (lower := lower) (positive := positive) ω b)
    (hkeep : ∀ t < T, (stateAt ω (outgoingState (lower := lower) (positive := positive) ω a) t).1 ∈ ambient) :
    ∃ N, (0 < T → 0 < N) ∧
      (frozenProbeStep (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks
        (physical (lower := lower) (positive := positive)) ω)^[N] (some a) = some b := by
  let P := physical (width := width) (lower := lower) (positive := positive)
  let depart := outgoingState (width := width) (lower := lower) (positive := positive) ω
  let decode := boundaryPhysicalState (width := width) lower positive
  let stepC := frozenProbeStep (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks P ω
  let region := clippedUnionPhysicalInterior (width := width) lower positive
  change stateAt ω (depart a) T = depart b at hfinal
  change (∀ t < T, (stateAt ω (depart a) t).1 ∈ ambient) at hkeep
  change ∃ N, (0 < T → 0 < N) ∧ stepC^[N] (some a) = some b
  induction T using Nat.strong_induction_on generalizing a b with
  | h T ih =>
      by_cases hT : T = 0
      · subst T
        have hab : a = b := outgoingState_injective ω hg hfinal
        exact ⟨0,by omega,congrArg some hab⟩
      · have hTp : 0 < T := by omega
        have hex : ∃ t, 0 < t ∧ (stateAt ω (depart a) t).1 ∈ region :=
          ⟨T,hTp,by rw [hfinal]; exact Set.mem_range_self b.1⟩
        let t := Nat.find hex
        have ht := Nat.find_spec hex
        have htT : t ≤ T := Nat.find_min' hex ⟨hTp,by rw [hfinal]; exact Set.mem_range_self b.1⟩
        have hr : IsFirstExteriorReturn ω region (depart a) t :=
          ⟨ht.1,ht.2,fun k hk hkt hm => (Nat.find_min hex hkt) ⟨hk,hm⟩⟩
        obtain ⟨z,hz⟩ := ht.2
        let middle : BoundaryLabel width := (z,(exteriorReturnPort ω (depart a) t).2)
        have hport : exteriorReturnPort ω (depart a) t = boundaryPhysicalState lower positive middle := by
          rw [boundaryPhysicalState_of_positive hs]
          exact Prod.ext ((exteriorReturnPort_site ω _ ht.1).trans hz.symm) rfl
        have hdep : boundaryPhysicalState lower positive (a.1,ω (P a.1) a.2) = depart a :=
          boundaryPhysicalState_of_positive hs _
        have hnext : stepC (some a) = some middle := by
          unfold stepC frozenProbeStep
          change (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks.move
            (a.1,ω (P a.1) a.2) = some middle
          apply fromPhysicalExterior_move_of_firstReturn hs hg ω ambient _ _ t
          · simpa only [hdep] using hr
          · simpa only [hdep] using hport
          · rw [hdep]
            exact fun k _ hk => hkeep k (lt_of_lt_of_le hk htT)
        have hphysical : stateAt ω (depart a) t = depart middle := by
          have he := hport
          rw [boundaryPhysicalState_of_positive hs] at he
          have ht' : t-1+1 = t := by have := ht.1; omega
          conv_lhs => rw [← ht',stateAt_succ]
          change step ω (stateAt ω (depart a) (t-1)) = depart middle
          have hs' := congrArg Prod.fst he
          have hv' := congrArg Prod.snd he
          apply Prod.ext
          · exact hs'
          · change ω (exteriorReturnPort ω (depart a) t).1
              (exteriorReturnPort ω (depart a) t).2 = ω (P middle.1) middle.2
            rw [hs',hv']
        have hremaining : stateAt ω (depart middle) (T-t) = depart b := by
          rw [← hphysical,← stateAt_add,show t+(T-t) = T by omega,hfinal]
        have hambient (u : ℕ) (hu : u < T-t) : (stateAt ω (depart middle) u).1 ∈ ambient := by
          rw [← hphysical,← stateAt_add]
          exact hkeep _ (by omega)
        obtain ⟨N,_,hN⟩ := ih (T-t) (by have := ht.1; omega) middle b hremaining hambient
        exact ⟨N+1,by omega,by rw [Function.iterate_succ_apply,hnext,hN]⟩

/-- Inactive physical incidences in a finite kept ambient volume
are actual circuits of the clipped exterior probe. -/
theorem inactive_implies_frozenCircuit
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (physical (width := width) (lower := lower) (positive := positive)))
    (ω : Environment d) (ambient : Set (Site d)) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (hkept : ∀ s, physicalBond s ∈ kept → s.1 ∈ ambient)
    (a : BoundaryLabel width)
    (hI : ¬Active ω kept (boundaryPhysicalState lower positive a)) :
    frozenProbeCircuit (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks
      (physical (lower := lower) (positive := positive)) ω a := by
  let s := boundaryPhysicalState lower positive a
  let depart := outgoingState (lower := lower) (positive := positive) ω a
  have he : step ω (reverseState s) = depart := by
    unfold s
    rw [boundaryPhysicalState_of_positive hs,step_reverseState_eq_localMate]
    rfl
  have hd : ¬Active ω kept depart := by
    rw [← he,active_step_iff ω hf,active_reverseState]
    exact hI
  obtain ⟨T,hT,hreturn,hstay⟩ := (inactive_iff_internal_circuit ω hf depart).mp hd
  obtain ⟨N,hN,hn⟩ := frozen_iterate_of_physical_path hs hg ω ambient T a a hreturn
    (fun t ht => hkept _ (hstay t ht))
  exact ⟨N,hN hT,hn⟩

end LorentzMirror.Retention.ClippedUnionExterior
