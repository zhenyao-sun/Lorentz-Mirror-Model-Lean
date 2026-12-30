import LorentzMirror.Homogenization.RareRoot.PlantedPhysicalPairs
import LorentzMirror.Homogenization.RareRoot.NamedDartIncidence
import LorentzMirror.Homogenization.RareRoot.OriginalCoreConnected

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

abbrev PlantedDart (ω : Environment d) (K : Set (Site d)) (root : State d) :=
  {a : PhysicalDart d // PlantedDartValid ω K root a}

def plantedTerminalName (root : State d) (s : Bool) : State d :=
  if s then reverseState root else root

theorem plantedTerminalName_injective (root : State d) :
    Function.Injective (plantedTerminalName root) := by
  intro a b h
  cases a <;> cases b <;> simp_all [plantedTerminalName, reverseState_ne root]
  exact (reverseState_ne root) h.symm

def plantedTerminalDart (ω : Environment d) (K : Set (Site d)) (root : State d) (s : Bool) :
    PlantedDart ω K root :=
  ⟨.inr (plantedTerminalName root s), by cases s <;> simp [PlantedDartValid,plantedTerminalName,physicalBond_reverseState]⟩

def plantedCoreDart (ω : Environment d) (K : Set (Site d)) (root : State d) (x : K) :
    {p : Port d // Nonreturning ω (x.val,p)} ↪ PlantedDart ω K root where
  toFun p := ⟨.inl (x.val,p.val),x.property,p.property⟩
  inj' p q he := Subtype.ext (congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val he)))

noncomputable def plantedDartOwner (ω : Environment d) (K : Set (Site d)) (root : State d)
    (a : PlantedDart ω K root) : K ⊕ Bool :=
  match a with
  | ⟨.inl p,hp⟩ => .inl ⟨p.1,hp.1⟩
  | ⟨.inr t,_⟩ => .inr (decide (t ≠ root))

@[simp] theorem plantedDartOwner_core (ω : Environment d) (K : Set (Site d)) (root : State d)
    (x : K) (p : {p : Port d // Nonreturning ω (x.val,p)}) :
    plantedDartOwner ω K root (plantedCoreDart ω K root x p) = .inl x := rfl

@[simp] theorem plantedDartOwner_terminal (ω : Environment d) (K : Set (Site d)) (root : State d) (s : Bool) :
    plantedDartOwner ω K root (plantedTerminalDart ω K root s) = .inr s := by
  cases s <;> simp [plantedDartOwner,plantedTerminalDart,plantedTerminalName,reverseState_ne root]

/-- Full finite physical incidence before choosing the forward member of
each return pair. A terminal has one distinct slot, even when both
terminal returns meet the same core vertex. -/
noncomputable def plantedDartSlots (ω : Environment d) (K : Set (Site d)) (root : State d) :
    (K ⊕ Bool) → Finset (PlantedDart ω K root)
  | .inl x => Finset.univ.map (plantedCoreDart ω K root x)
  | .inr s => {plantedTerminalDart ω K root s}

theorem mem_plantedDartSlots (ω : Environment d) (K : Set (Site d)) (root : State d)
    (a : PlantedDart ω K root) (v : K ⊕ Bool) :
    a ∈ plantedDartSlots ω K root v ↔ plantedDartOwner ω K root a = v := by
  cases v with
  | inl x =>
      constructor
      · intro ha
        obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
        exact plantedDartOwner_core ω K root x p
      · intro ha
        obtain ⟨a,hd⟩ := a
        cases a with
        | inl p =>
            change Sum.inl (⟨p.1,hd.1⟩ : K) = Sum.inl x at ha
            cases Sum.inl.inj ha
            exact Finset.mem_map.mpr ⟨⟨p.2,hd.2⟩,Finset.mem_univ _,rfl⟩
        | inr t => exact (Sum.inr_ne_inl ha).elim
  | inr s =>
      constructor
      · intro ha
        rw [plantedDartSlots,Finset.mem_singleton] at ha
        rw [ha,plantedDartOwner_terminal]
      · intro ha
        obtain ⟨a,hd⟩ := a
        cases a with
        | inl p => exact (Sum.inl_ne_inr ha).elim
        | inr t =>
            have hhalf := (plantedSingleCut_half root t).mp ((plantedSingleCut_eq_true _ _).mpr hd)
            rcases hhalf with he | he
            · subst t
              change plantedDartOwner ω K root (plantedTerminalDart ω K root false) = .inr s at ha
              rw [plantedDartOwner_terminal] at ha
              cases Sum.inr.inj ha
              exact Finset.mem_singleton_self _
            · subst t
              change plantedDartOwner ω K root (plantedTerminalDart ω K root true) = .inr s at ha
              rw [plantedDartOwner_terminal] at ha
              cases Sum.inr.inj ha
              exact Finset.mem_singleton_self _

/-- The mates below are read by the same named first return used in
the physical walk chart. -/
noncomputable def plantedMatePair (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : PlantedDart ω K root) :
    {p : ℕ × PlantedDart ω K root //
      namedReturn ω (plantedSingleCut root) K a.val = some (p.1,p.2.val) ∧
      plantedDartForward rank bits ω root p.2.val = !plantedDartForward rank bits ω root a.val} :=
  let hw := plantedNamedReturn_valid_opposite ω K root hroot hhit rank hr bits a.val a.property
  ⟨(hw.choose,⟨hw.choose_spec.choose,hw.choose_spec.choose_spec.2.1⟩),
    hw.choose_spec.choose_spec.1,hw.choose_spec.choose_spec.2.2⟩

theorem plantedMatePair_involutive (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    Function.Involutive (fun a => (plantedMatePair ω K root hroot hhit rank hr bits a).val.2) := by
  intro a
  let read := plantedMatePair ω K root hroot hhit rank hr bits
  let p := read a
  have hv : ∀ t, a.val = .inr t → plantedSingleCut root (physicalBond t) = true := by
    intro t ht
    have hp := a.property
    rw [ht] at hp
    exact (plantedSingleCut_eq_true _ _).mpr hp
  have hreverse := namedReturn_reverse ω (plantedSingleCut root) K a.val p.val.2.val
    p.val.1 hv (plantedDartValid_fixed a.val a.property) p.property.1
  have he := Option.some.inj ((read p.val.2).property.1.symm.trans hreverse)
  exact Subtype.ext (congrArg Prod.snd he)

noncomputable def plantedMate (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    Equiv.Perm (PlantedDart ω K root) :=
  let read := plantedMatePair ω K root hroot hhit rank hr bits
  let hinv := plantedMatePair_involutive ω K root hroot hhit rank hr bits
  ⟨fun a => (read a).val.2,fun a => (read a).val.2,hinv,hinv⟩

/-- The actual one-cut split-incidence graph. The arrow label is its
physical forward dart, represented with its validity proof. -/
noncomputable def plantedSplitArrows (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :=
  namedDartIncidence (plantedDartOwner ω K root) (plantedDartSlots ω K root)
    (plantedMate ω K root hroot hhit rank hr bits)
    (plantedMatePair_involutive ω K root hroot hhit rank hr bits)
    (fun a => plantedDartForward rank bits ω root a.val) (mem_plantedDartSlots ω K root)

theorem plantedSplit_outgoingPort_iff (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (x : K) (p : Port d) :
    (∃ a ∈ (plantedSplitArrows ω K root hroot hhit rank hr bits).outArrows (.inl x),
      a.val.val = .inl (x.val,p)) ↔
    Nonreturning ω (x.val,p) ∧ plantedOrbitForward rank bits ω root (x.val,p) = true := by
  constructor
  · rintro ⟨a,_,ha⟩
    have hp := a.val.property
    have hf := a.property
    change plantedDartForward rank bits ω root a.val.val = true at hf
    rw [ha] at hp hf
    exact ⟨hp.2,hf⟩
  · rintro ⟨hp,hf⟩
    let dart := plantedCoreDart ω K root x ⟨p,hp⟩
    let a : {a : PlantedDart ω K root // plantedDartForward rank bits ω root a.val = true} := ⟨dart,hf⟩
    refine ⟨a, (LocallyFiniteArrows.mem_outArrows _ _ _).mpr ?_, rfl⟩
    exact plantedDartOwner_core ω K root x ⟨p,hp⟩

private theorem plantedCoreMatching_nonreturning (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) : Nonreturning ω (a.1,ω a.1 a.2) := by
  rw [stateAtInt_matchPort, nonreturning_reverse_iff]
  change Nonreturning ω (previous ω a)
  rw [← nonreturning_step_iff ω (previous ω a),step_previous]
  exact ha

set_option maxHeartbeats 1200000 in
/-- The local matching bijects the two physical port signs at every
retained core site. Each terminal supplies a single outgoing half. -/
theorem plantedSplit_exact_degrees (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    let G := plantedSplitArrows ω K root hroot hhit rank hr bits
    (∀ x : K, (G.outArrows (.inl x)).card = (G.inArrows (.inl x)).card) ∧
    (∀ s : Bool, (G.outArrows (.inr s)).card = 1 ∧ (G.inArrows (.inr s)).card = 0) := by
  intro G
  let forward (a : PlantedDart ω K root) := plantedDartForward rank bits ω root a.val
  let mate := plantedMate ω K root hroot hhit rank hr bits
  have hmate (a : PlantedDart ω K root) : forward (mate a) = !forward a :=
    (plantedMatePair ω K root hroot hhit rank hr bits a).property.2
  have hrev := (nonreturning_reverse_iff ω root).mpr hroot
  let turn (a : PlantedDart ω K root) : PlantedDart ω K root :=
    match a with
    | ⟨.inl p,hp⟩ => ⟨.inl (p.1,ω p.1 p.2),hp.1,plantedCoreMatching_nonreturning ω p hp.2⟩
    | ⟨.inr t,ht⟩ => ⟨.inr t,ht⟩
  refine ⟨fun x => ?_,fun s => ?_⟩
  · have hturn (a : PlantedDart ω K root) (ha : a ∈ plantedDartSlots ω K root (.inl x)) :
        turn (turn a) = a := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
      apply Subtype.ext
      change Sum.inl (x.val,ω x.val (ω x.val p.val)) = Sum.inl (x.val,p.val)
      simp [Matching.apply_apply]
    have hstay (a : PlantedDart ω K root) (ha : a ∈ plantedDartSlots ω K root (.inl x)) :
        turn a ∈ plantedDartSlots ω K root (.inl x) := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_map.mpr ⟨⟨ω x.val p.val,plantedCoreMatching_nonreturning ω
        (x.val,p.val) p.property⟩,Finset.mem_univ _,rfl⟩
    have hsign (a : PlantedDart ω K root) (ha : a ∈ plantedDartSlots ω K root (.inl x)) :
        forward (turn a) = !forward a := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
      exact plantedOrbitForward_matching_flip rank hr bits ω root (x.val,p.val) hroot hrev
    exact namedDartIncidence_balanced_at_pairing (plantedDartOwner ω K root)
      (plantedDartSlots ω K root) mate (plantedMatePair_involutive ω K root hroot hhit rank hr bits)
      forward (mem_plantedDartSlots ω K root) hmate (.inl x) turn hturn hstay hsign
  · exact namedDartIncidence_source_at_singleton (plantedDartOwner ω K root)
      (plantedDartSlots ω K root) mate (plantedMatePair_involutive ω K root hroot hhit rank hr bits)
      forward (mem_plantedDartSlots ω K root) hmate (.inr s) (plantedTerminalDart ω K root s) rfl rfl

theorem plantedSplit_degree_ge (ω : Environment d) (K : Set (Site d)) (root : State d)
    (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    let G := plantedSplitArrows ω K root hroot hhit rank hr bits
    (∀ v, (G.inArrows v).card ≤ (G.outArrows v).card) ∧ (∀ s : Bool,G.source (.inr s)) := by
  intro G
  obtain ⟨hcore,hsrc⟩ := plantedSplit_exact_degrees ω K root hroot hhit rank hr bits
  refine ⟨fun v => ?_,fun s => ?_⟩
  · cases v with
    | inl x => exact (hcore x).ge
    | inr s =>
        have hh := hsrc s
        change (G.outArrows (.inr s)).card = 1 ∧ (G.inArrows (.inr s)).card = 0 at hh
        omega
  · change (G.inArrows (.inr s)).card < (G.outArrows (.inr s)).card
    have h := hsrc s
    change (G.outArrows (.inr s)).card = 1 ∧ (G.inArrows (.inr s)).card = 0 at h
    omega

end LorentzMirror.Homogenization
