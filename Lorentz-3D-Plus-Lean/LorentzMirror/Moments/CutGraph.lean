import LorentzMirror.Foundation.Model
import LorentzMirror.Moments.FirstReturn
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Sum

namespace LorentzMirror.Moments

/-- The outer boundary stops crossing bonds, and each internal cut stops both
of its half-bonds. The cut label is indexed by the unordered physical bond. -/
structure CutVolume (d : ℕ) where
  sites : Finset (Site d)
  cut : PhysicalBond d → Bool

namespace CutVolume

variable {d : ℕ} (V : CutVolume d)

abbrev PortAt := {x : Site d // x ∈ V.sites} × Port d

def PortAt.state (a : V.PortAt) : State d := (a.1.val, a.2)

def PortAt.neighbor (a : V.PortAt) : Site d := a.1.val + a.2.displacement

def IsTerminated (a : V.PortAt) : Prop :=
  a.neighbor ∉ V.sites ∨ V.cut (physicalBond a.state) = true

abbrev Terminal := {a : V.PortAt // V.IsTerminated a}

/-- Site darts and terminal darts are distinct. In particular a cut's two
terminals have the same midpoint and different port labels. -/
abbrev Dart := V.PortAt ⊕ V.Terminal

noncomputable instance : Fintype V.Terminal := Fintype.ofFinite _

@[simp] theorem PortAt.neighbor_reverse (a : V.PortAt) (h : a.neighbor ∈ V.sites) :
    PortAt.neighbor (V := V) (⟨a.neighbor, h⟩, a.2.opposite) = a.1.val := by
  simp [PortAt.neighbor]

private theorem not_terminated_reverse (a : V.PortAt) (h : ¬ V.IsTerminated a)
    (hm : a.neighbor ∈ V.sites) :
    ¬ V.IsTerminated (⟨a.neighbor, hm⟩, a.2.opposite) := by
  have hb : V.cut (physicalBond a.state) ≠ true := fun hc => h (Or.inr hc)
  intro ht
  rcases ht with hn | hc
  · apply hn
    rw [PortAt.neighbor_reverse V a hm]
    exact a.1.property
  · change V.cut (physicalBond (reverseState a.state)) = true at hc
    rw [physicalBond_reverseState] at hc
    exact hb hc

/-- Traverse the elementary piece at a dart, either a whole uncut bond or one
half-bond to its terminal. -/
noncomputable def cross (a : V.Dart) : V.Dart := by
  classical
  exact match a with
  | Sum.inl x =>
    if h : V.IsTerminated x then Sum.inr ⟨x, h⟩
    else Sum.inl (⟨x.neighbor, Classical.byContradiction (fun hn => h (Or.inl hn))⟩,
      x.2.opposite)
  | Sum.inr x => Sum.inl x.val

theorem cross_involutive : Function.Involutive V.cross := by
  classical
  intro a
  cases a with
  | inr x => simp [cross, x.property]
  | inl x =>
    by_cases hx : V.IsTerminated x
    · simp [cross, hx]
    · have hm : x.neighbor ∈ V.sites := by by_contra hn; exact hx (Or.inl hn)
      simp only [cross, dite_eq_right hx, dite_eq_right (V.not_terminated_reverse x hx hm)]
      congr 1
      exact Prod.ext (Subtype.ext (PortAt.neighbor_reverse V x hm)) (Port.opposite_opposite x.2)

theorem cross_ne (a : V.Dart) : V.cross a ≠ a := by
  classical
  cases a with
  | inr => simp [cross]
  | inl x =>
    by_cases ht : V.IsTerminated x
    · simp [cross, ht]
    · intro h
      simp only [cross, dite_eq_right ht, Sum.inl.injEq] at h
      exact Port.opposite_ne x.2 (congrArg Prod.snd h)

def scatter (ω : Environment d) : V.Dart → V.Dart
  | Sum.inl x => Sum.inl (x.1, ω x.1.val x.2)
  | Sum.inr x => Sum.inr x

theorem scatter_involutive (ω : Environment d) : Function.Involutive (V.scatter ω) := by
  intro a
  cases a <;> simp [scatter]

/-- Connectivity in the physical, fully paired system before revealing core
pairings. Only components meeting a terminal enter the compressed graph. -/
def Joined (ω : Environment d) (a b : V.Dart) : Prop :=
  V.cross a = b ∨ V.scatter ω a = b

def Active (ω : Environment d) (a : V.Dart) : Prop :=
  ∃ t : V.Terminal, Relation.ReflTransGen (V.Joined ω) a (Sum.inr t)

theorem terminal_active (ω : Environment d) (t : V.Terminal) :
    V.Active ω (Sum.inr t) := ⟨t, .refl⟩

theorem active_of_joined (ω : Environment d) {a b : V.Dart}
    (h : V.Joined ω a b) : V.Active ω b → V.Active ω a :=
  fun ⟨t, ht⟩ => ⟨t, ht.head h⟩

theorem joined_symm (ω : Environment d) {a b : V.Dart} (h : V.Joined ω a b) :
    V.Joined ω b a := by
  rcases h with h | h
  · subst b
    exact Or.inl (V.cross_involutive a)
  · subst b
    exact Or.inr (V.scatter_involutive ω a)

@[simp] theorem active_cross (ω : Environment d) (a : V.Dart) :
    V.Active ω (V.cross a) ↔ V.Active ω a := by
  have h : V.Joined ω a (V.cross a) := Or.inl rfl
  exact ⟨V.active_of_joined ω h, V.active_of_joined ω (V.joined_symm ω h)⟩

@[simp] theorem active_scatter (ω : Environment d) (a : V.Dart) :
    V.Active ω (V.scatter ω a) ↔ V.Active ω a := by
  have h : V.Joined ω a (V.scatter ω a) := Or.inr rfl
  exact ⟨V.active_of_joined ω h, V.active_of_joined ω (V.joined_symm ω h)⟩

/-- Freeze the pairings outside the chosen core. At a retained site the
elementary traversal stops on arrival, before using its hidden pairing. -/
noncomputable def exposedTurn (ω : Environment d) (core : Finset (Site d)) :
    V.Dart → V.Dart := by
  classical
  exact fun a => match a with
  | Sum.inl x => if x.1.val ∈ core then a else V.scatter ω a
  | Sum.inr _ => a

theorem exposedTurn_involutive (ω : Environment d) (core : Finset (Site d)) :
    Function.Involutive (V.exposedTurn ω core) := by
  classical
  intro a
  cases a with
  | inr => rfl
  | inl x =>
    by_cases hx : x.1.val ∈ core <;> simp [exposedTurn, hx, scatter]

@[simp] theorem active_exposedTurn (ω : Environment d) (core : Finset (Site d)) (a : V.Dart) :
    V.Active ω (V.exposedTurn ω core a) ↔ V.Active ω a := by
  classical
  cases a with
  | inr => rfl
  | inl x =>
    by_cases hx : x.1.val ∈ core
    · simp [exposedTurn, hx]
    · simpa only [exposedTurn, ite_eq_right hx] using V.active_scatter ω (Sum.inl x)

abbrev ActiveDart (ω : Environment d) := {a : V.Dart // V.Active ω a}

noncomputable def alternating (ω : Environment d) (core : Finset (Site d)) :
    Alternating (V.ActiveDart ω) where
  cross a := ⟨V.cross a.val, (V.active_cross ω a.val).2 a.property⟩
  turn a := ⟨V.exposedTurn ω core a.val, (V.active_exposedTurn ω core a.val).2 a.property⟩
  cross_involutive a := Subtype.ext (V.cross_involutive a.val)
  turn_involutive a := Subtype.ext (V.exposedTurn_involutive ω core a.val)

/-- Label of an oriented jump. The same unoriented route has two endpoint darts.
Core loops and parallel jumps retain their labels. -/
abbrev Jump (ω : Environment d) (core : Finset (Site d)) := (V.alternating ω core).Stop

noncomputable instance (ω : Environment d) (core : Finset (Site d)) :
    Fintype (V.Jump ω core) := Fintype.ofFinite _

noncomputable def reverseJump (ω : Environment d) (core : Finset (Site d)) :
    V.Jump ω core → V.Jump ω core := (V.alternating ω core).opposite

@[simp] theorem reverseJump_reverseJump (ω : Environment d) (core : Finset (Site d))
    (e : V.Jump ω core) : V.reverseJump ω core (V.reverseJump ω core e) = e :=
  (V.alternating ω core).opposite_opposite e

theorem reverseJump_ne (ω : Environment d) (core : Finset (Site d))
    (e : V.Jump ω core) : V.reverseJump ω core e ≠ e :=
  (V.alternating ω core).opposite_ne
    (fun a h => V.cross_ne a.val (congrArg Subtype.val h)) e

/-- A terminal starts exactly one oriented route. -/
def terminalJump (ω : Environment d) (core : Finset (Site d)) (t : V.Terminal) :
    V.Jump ω core :=
  ⟨⟨Sum.inr t, V.terminal_active ω t⟩, rfl⟩

theorem terminalJump_unique (ω : Environment d) (core : Finset (Site d))
    (t : V.Terminal) (e : V.Jump ω core) (h : e.val.val = Sum.inr t) :
    e = V.terminalJump ω core t :=
  Subtype.ext (Subtype.ext h)

/-- The sequence of outward darts before each of the elementary crossings. -/
noncomputable def route (ω : Environment d) (core : Finset (Site d))
    (e : V.Jump ω core) :
    Fin ((V.alternating ω core).length e) → V.Dart :=
  fun i => (((V.alternating ω core).step)^[i.val] e.val).val

/-- Twice the position of a dart's endpoint, in lattice coordinates. -/
def endpointTwice : V.Dart → Site d
  | Sum.inl x => x.1.val + x.1.val
  | Sum.inr t => t.val.1.val + t.val.1.val + t.val.2.displacement

/-- Core sites or individual labelled terminals, including coincident cut tips. -/
abbrev Vertex := {x : Site d // x ∈ V.sites} ⊕ V.Terminal

def endpoint : V.Dart → V.Vertex
  | Sum.inl x => Sum.inl x.1
  | Sum.inr t => Sum.inr t

noncomputable def tail (ω : Environment d) (core : Finset (Site d)) (e : V.Jump ω core) :
    V.Vertex := V.endpoint e.val.val

noncomputable def head (ω : Environment d) (core : Finset (Site d)) (e : V.Jump ω core) :
    V.Vertex := V.tail ω core (V.reverseJump ω core e)

end CutVolume

end LorentzMirror.Moments
