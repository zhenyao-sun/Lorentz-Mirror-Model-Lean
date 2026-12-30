import LorentzMirror.Homogenization.InfiniteWalkChart
import LorentzMirror.Escape.Retention.Trail

open Filter MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention
open Function

variable {d : ℕ}

/-- A full route takes its shared bit at the smaller-ranked terminal.
The reverse orientation uses the opposite value of this same bit. -/
def sharedPathForward (rank : State d → ℕ) (bits : State d → Bool) (left right : State d) : Bool :=
  if rank left < rank right then bits left else !bits right

theorem sharedPathForward_reverse (rank : State d → ℕ) (bits : State d → Bool)
    (hinj : Function.Injective rank) {s t : State d} (hne : s ≠ t) :
    sharedPathForward rank bits t s = !sharedPathForward rank bits s t := by
  rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with he | he
  · simp [sharedPathForward, he, not_lt_of_gt he]
  · simp [sharedPathForward, he, not_lt_of_gt he]

def namedDartState : PhysicalDart d → State d := Sum.elim id id

noncomputable def fullJumpTerminalName (V : CutVolume d) (ω : Environment d)
    (e : V.Jump ω ∅) : State d :=
  namedDartState (finiteDartName V e.val.val)

theorem fullJumpTerminalName_injective (V : CutVolume d) (ω : Environment d) :
    Function.Injective (fullJumpTerminalName V ω) := by
  intro a b h
  obtain ⟨s,hs⟩ := V.emptyCore_jump_is_terminal ω a
  obtain ⟨t,ht⟩ := V.emptyCore_jump_is_terminal ω b
  have he : finiteDartName V a.val.val = finiteDartName V b.val.val := by
    change namedDartState (finiteDartName V a.val.val) = namedDartState (finiteDartName V b.val.val) at h
    rw [hs,ht] at h ⊢
    exact congrArg Sum.inr h
  exact Subtype.ext (Subtype.ext (finiteDartName_injective V he))

/-- Realize opposite path signs with two actual physical terminal names,
so that labels do not change when a witnessed route fits another box. -/
noncomputable def sharedPhysicalPathSigns (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hinj : Function.Injective rank)
    (bits : State d → Bool) : V.PathSigns ω where
  forward e := sharedPathForward rank bits (fullJumpTerminalName V ω e)
    (fullJumpTerminalName V ω (V.reverseJump ω ∅ e))
  opposite_forward e := by
    rw [V.reverseJump_reverseJump]
    exact sharedPathForward_reverse rank bits hinj
      (fun h => V.reverseJump_ne ω ∅ e ((fullJumpTerminalName_injective V ω h).symm))

/-- An oriented jump on a witnessed full path carries the same common
bit in any finite volume that reproduces that physical terminal trace. -/
theorem forward_eq_sharedPathForward_of_witness
    (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (rank : State d → ℕ) (hinj : Function.Injective rank) (bits : State d → Bool)
    (a : V.Jump ω core) (e : V.Jump ω ∅)
    (s t : State d) (k m : ℕ) (hk : k < m) (hm : 0 < m)
    (hstart : finiteDartName V e.val.val = .inr s)
    (hvisit : (namedStep ω V.cut ∅)^[k] (.inr s) = finiteDartName V a.val.val)
    (hend : (namedStep ω V.cut ∅)^[m] (.inr s) = .inr t)
    (hnear : ∀ j < m, ∀ x, (namedStep ω V.cut ∅)^[j] (.inr s) = .inl x →
      (reverseState x).1 ∈ V.sites)
    (hprev : ∀ j, 0 < j → j < m →
      namedTurn ω ∅ ((namedStep ω V.cut ∅)^[j] (.inr s)) ≠
        (namedStep ω V.cut ∅)^[j] (.inr s)) :
    (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hinj bits)).forward a =
      sharedPathForward rank bits s t := by
  have hcore (j : ℕ) (_ : j ≤ m) :
      physicalDartSite ((namedStep ω V.cut ∅)^[j] (finiteDartName V e.val.val)) ∈
        (∅ : Finset (Site d)) ↔
        physicalDartSite ((namedStep ω V.cut ∅)^[j] (finiteDartName V e.val.val)) ∈
          (∅ : Set (Site d)) := by simp
  have hn := finiteFirstReturn_name_eq_of_witness V ω ∅ ∅ e m hm
    (by rw [hstart]; exact hnear) hcore
    (by rw [hstart,hend]; rfl) (by rw [hstart]; exact hprev)
  have hAt := finiteNamedIterate_eq V ω ∅ ∅ e.val m
    (by rw [hstart]; exact hnear) hcore k hk.le
  rw [hstart,hvisit] at hAt
  have hat : ((V.alternating ω ∅).step^[k] e.val) = a.val :=
    Subtype.ext (finiteDartName_injective V hAt)
  have hEntry := V.pathEntry_eq_of_route ω a.val e (hn.1 ▸ hk) hat
  unfold CutVolume.orientationFromSigns sharedPhysicalPathSigns
  dsimp only
  rw [hEntry]
  unfold fullJumpTerminalName
  rw [hstart]
  have hRev := hn.2
  rw [hstart,hend] at hRev
  change finiteDartName V (V.reverseJump ω ∅ e).val.val = .inr t at hRev
  rw [hRev]
  rfl

/-- A complete named, fully paired terminal trace through one outward
physical dart. The index records its direction along the terminal path. -/
structure FullNamedPathWitness (ω : Environment d) (cut : PhysicalBond d → Bool)
    (a : State d) where
  first : State d
  last : State d
  firstCut : cut (physicalBond first) = true
  lastCut : cut (physicalBond last) = true
  length : ℕ
  index : ℕ
  positive : 0 < length
  onPath : index < length
  visit : (namedStep ω cut ∅)^[index] (.inr first) = .inl a
  finish : (namedStep ω cut ∅)^[length] (.inr first) = .inr last
  noEarlier : ∀ k, 0 < k → k < length →
    namedTurn ω ∅ ((namedStep ω cut ∅)^[k] (.inr first)) ≠ (namedStep ω cut ∅)^[k] (.inr first)

theorem active_step_any_kept (ω : Environment d) (K : Set (PhysicalBond d))
    (a : State d) (h : Retention.Active ω K a) : Retention.Active ω K (step ω a) := by
  have he : step ω (reverseState (step ω a)) = reverseState a := by
    rw [reverseState_step, step_previous]
  rcases h with ⟨n,hn⟩ | ⟨n,hn⟩
  · cases n with
    | zero =>
      refine Or.inr ⟨1, ?_⟩
      change physicalBond (step ω (reverseState (step ω a))) ∉ K
      rw [he, physicalBond_reverseState]
      exact hn
    | succ n => exact Or.inl ⟨n, by rw [Nat.add_comm n 1,stateAt_add] at hn; exact hn⟩
  · refine Or.inr ⟨1 + n, ?_⟩
    rw [stateAt_add]
    change physicalBond (stateAt ω (step ω (reverseState (step ω a))) n) ∉ K
    rw [he]
    exact hn

private theorem named_terminal_visit (ω : Environment d) (cut : PhysicalBond d → Bool)
    (b : State d) {m : ℕ}
    (h : TerminalTraversal ω (infiniteKept cut) (reverseState b) m)
    {k : ℕ} (hk : 0 < k) (hle : k ≤ m) :
    (namedStep ω cut ∅)^[k] (.inr b) = .inl (stateAt ω (reverseState b) k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      rw [Nat.zero_add, Function.iterate_one]
      rcases b with ⟨x,v⟩
      change namedStep ω cut ∅ (.inr (x,v)) = .inl (step ω (reverseState (x,v)))
      simp [namedStep, namedCross, namedTurn, step, reverseState]
    · have hi := ih (by omega) (by omega)
      have hcut := (physicalBond_mem_infiniteKept _ _).mp (h.interior k (by omega) (by omega))
      rw [Function.iterate_succ_apply', hi, stateAt_succ]
      generalize hh : stateAt ω (reverseState b) k = x at hcut ⊢
      simp [namedStep, namedCross, namedTurn, hcut, step, reverseState]

/-- A finite forward terminal traversal with a specified visit produces
the two exact terminal labels and the intervening physical departure. -/
noncomputable def fullNamedPathWitness_of_traversal (ω : Environment d) (cut : PhysicalBond d → Bool)
    (b : State d) {m k : ℕ} (h : TerminalTraversal ω (infiniteKept cut) (reverseState b) m)
    (hk : 0 < k) (hle : k ≤ m) :
    FullNamedPathWitness ω cut (stateAt ω (reverseState b) k) := by
  let t := stateAt ω (reverseState b) m
  have hb : cut (physicalBond b) = true := by
    simpa [physicalBond_mem_infiniteKept] using h.entry
  have ht : cut (physicalBond t) = true := by
    simpa [physicalBond_mem_infiniteKept, t] using h.exit
  refine ⟨b,t,hb,ht,m + 1,k,by omega,by omega,
    named_terminal_visit ω cut b h hk hle,?_,?_⟩
  · rw [Function.iterate_succ_apply', named_terminal_visit ω cut b h h.positive le_rfl]
    change namedStep ω cut ∅ (.inl t) = .inr t
    simp [namedStep, namedCross, namedTurn, ht]
  · intro i hi hm
    rw [named_terminal_visit ω cut b h hi (by omega)]
    simp [namedTurn]
    exact fun he => (ω _).property.2 _ (congrArg Prod.snd he)

/-- At positive cut rate every active outward dart lies on a complete
finite path between the two actual physical cut terminals. -/
theorem all_active_fullNamedPathWitness_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, Retention.Active ω (infiniteKept cut) a →
      Nonempty (FullNamedPathWitness ω cut a) := by
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hpos,
    all_cut_terminals_have_traversal_ae ω rate hpos] with cut hEsc hTerms a ha
  let rev := step ω (reverseState a)
  have hRevActive : Retention.Active ω (infiniteKept cut) rev :=
    active_step_any_kept ω _ _ ((Retention.active_reverseState ω _ a).mpr ha)
  have hExists : ∃ n, cut (physicalBond (stateAt ω rev n)) = true := by
    by_cases he : Nonreturning ω rev
    · obtain ⟨n, _, hn⟩ := (hEsc rev he).1 0
      exact ⟨n,hn⟩
    · exact forward_cut_of_returning_active ω cut rev he hRevActive
  let n := Nat.find hExists
  let b := stateAt ω rev n
  have hb : cut (physicalBond b) = true := Nat.find_spec hExists
  have hb' : cut (physicalBond (reverseState b)) = true := by simpa using hb
  obtain ⟨m,hm⟩ := hTerms (reverseState b) hb'
  have hvisit : stateAt ω (reverseState b) (n + 1) = a := by
    rw [stateAt_succ]
    change step ω (stateAt ω (reverseState (stateAt ω rev n)) n) = a
    rw [Retention.stateAt_reverse_end, show rev = step ω (reverseState a) by rfl,
      reverseState_step, reverseState_reverseState, step_previous]
  have hlen : n + 1 ≤ m := by
    by_contra! hlt
    have hm' : m ≤ n := by omega
    have hpair : stateAt ω (reverseState b) m = reverseState (stateAt ω rev (n - m)) := by
      have hr := Retention.stateAt_reverse_end ω (stateAt ω rev (n - m)) m
      rwa [← stateAt_add, Nat.sub_add_cancel hm'] at hr
    have hcut : cut (physicalBond (stateAt ω rev (n - m))) = true := by
      have he : cut (physicalBond (stateAt ω (reverseState b) m)) = true := by
        simpa [physicalBond_mem_infiniteKept] using hm.exit
      rwa [hpair, physicalBond_reverseState] at he
    exact Nat.find_min hExists (by have := hm.positive; omega : n - m < n) hcut
  exact ⟨hvisit ▸ fullNamedPathWitness_of_traversal ω cut b hm (Nat.succ_pos n) hlen⟩

/-- A chosen fully paired witness specifies the infinite orientation of
an active physical dart by the common bit at its terminal pair. -/
noncomputable def sharedInfiniteForward (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) (bits : State d → Bool) (a : State d) : Bool :=
  if h : Nonempty (FullNamedPathWitness ω cut a) then
    let w := Classical.choice h
    sharedPathForward rank bits w.first w.last
  else false


/-- Each completed path witness gives its sign on every sufficiently
large box that contains its finite trace, at any retained core. -/
theorem witness_eventually_sharedPhysicalForward
    (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) (hinj : Function.Injective rank) (bits : State d → Bool)
    (boxes : ℕ → Finset (Site d)) (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (a : State d) (w : FullNamedPathWitness ω cut a) :
    ∀ᶠ n in atTop, ∀ (core : Finset (Site d)) (e : (CutVolume.mk (boxes n) cut).Jump ω core),
      finiteDartName (CutVolume.mk (boxes n) cut) e.val.val = .inl a →
      ((CutVolume.mk (boxes n) cut).orientationFromSigns ω core
        (sharedPhysicalPathSigns (CutVolume.mk (boxes n) cut) ω rank hinj bits)).forward e =
        sharedPathForward rank bits w.first w.last := by
  have hnear (j : Fin w.length) :
      ∀ᶠ n in atTop, ∀ x, (namedStep ω cut ∅)^[j.val] (.inr w.first) = .inl x →
        (reverseState x).1 ∈ boxes n := by
    cases h : (namedStep ω cut ∅)^[j.val] (.inr w.first) with
    | inr t => exact Eventually.of_forall fun _ _ he => by contradiction
    | inl y =>
      filter_upwards [hbox (reverseState y).1] with n hn x hx
      exact (Sum.inl.inj hx) ▸ hn
  filter_upwards [hbox w.first.1, eventually_all.mpr hnear] with n hn he core e hname
  let V : CutVolume d := ⟨boxes n,cut⟩
  let t : V.Terminal := ⟨(⟨w.first.1,hn⟩,w.first.2),Or.inr w.firstCut⟩
  let j := V.terminalJump ω ∅ t
  have hj : finiteDartName V j.val.val = .inr w.first := rfl
  exact forward_eq_sharedPathForward_of_witness V ω core rank hinj bits e j
    w.first w.last w.index w.length w.onPath w.positive hj (w.visit.trans hname.symm)
    w.finish (fun k hk => he ⟨k,hk⟩) w.noEarlier

/-- Orientation of every named jump stabilizes on the common terminal
bits. Terminal witnesses are finite irrespective of the retained core. -/
theorem eventually_sharedPhysicalForward (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) (hinj : Function.Injective rank) (bits : State d → Bool)
    (boxes cores : ℕ → Finset (Site d))
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hactive : ∀ a, ∀ᶠ n in atTop,
      Retention.Active ω (Retention.keptBonds (boxes n) (cutSet cut)) a ↔
        Retention.Active ω (infiniteKept cut) a)
    (hwitness : ∀ a, Retention.Active ω (infiniteKept cut) a →
      Nonempty (FullNamedPathWitness ω cut a))
    (a : State d) :
    ∀ᶠ n in atTop, ∀ e : (CutVolume.mk (boxes n) cut).Jump ω (cores n),
      finiteDartName (CutVolume.mk (boxes n) cut) e.val.val = .inl a →
      ((CutVolume.mk (boxes n) cut).orientationFromSigns ω (cores n)
        (sharedPhysicalPathSigns (CutVolume.mk (boxes n) cut) ω rank hinj bits)).forward e =
        sharedInfiniteForward ω cut rank bits a := by
  by_cases ha : Retention.Active ω (infiniteKept cut) a
  · let w := Classical.choice (hwitness a ha)
    filter_upwards [witness_eventually_sharedPhysicalForward ω cut rank hinj bits boxes hbox a w]
      with n hn e hname
    unfold sharedInfiniteForward
    rw [dite_eq_left (hwitness a ha)]
    exact hn _ e hname
  · filter_upwards [hactive a] with n hn e he
    exact (ha (hn.mp (jump_name_site_facts (CutVolume.mk (boxes n) cut) ω (cores n) e a he).2)).elim

/-- At fixed positive cut rate the actual finite outgoing stars and their
labelled return heads converge under the common path bits, once local
retained-core membership agrees with the ambient limiting hierarchy. -/
theorem physicalPortWalkChart_eventually_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hinj : Function.Injective rank)
    (bits : State d → Bool) (boxes : ℕ → Finset (Site d))
    (core : (PhysicalBond d → Bool) → ℕ → Finset (Site d))
    (K : (PhysicalBond d → Bool) → Set (Site d))
    (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcore : ∀ᵐ cut ∂latticeCutLaw d rate, ∀ x, ∀ᶠ n in atTop, x ∈ core cut n ↔ x ∈ K cut) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let A := infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits)
      let Aₙ n := physicalPortWalkChart (CutVolume.mk (boxes n) cut) ω (core cut n)
        ((CutVolume.mk (boxes n) cut).orientationFromSigns ω (core cut n)
          (sharedPhysicalPathSigns (CutVolume.mk (boxes n) cut) ω rank hinj bits))
      (∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x) ∧
        (∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p)) := by
  filter_upwards [hcore, eventually_boxActivity_iff_ae ω rate hpos boxes hbox,
    all_active_fullNamedPathWitness_ae ω rate hpos, all_active_namedFirstReturns_ae ω rate hpos]
    with cut hk ha hw hr
  exact physicalPortWalkChart_eventually ω cut (K cut) (sharedInfiniteForward ω cut rank bits)
    boxes (core cut) _ hbox hk ha
    (eventually_sharedPhysicalForward ω cut rank hinj bits boxes (core cut) hbox ha hw)
    (fun a h => hr a h (K cut))

end LorentzMirror.Homogenization
