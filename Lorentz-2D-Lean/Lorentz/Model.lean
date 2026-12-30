module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic

@[expose] public section

namespace Lorentz

abbrev Vertex := ℤ × ℤ

inductive Direction where
  | east | north | west | south
  deriving DecidableEq

instance : Fintype Direction where
  elems := {.east, .north, .west, .south}
  complete d := by cases d <;> simp

namespace Direction

def opposite : Direction → Direction
  | east => west
  | north => south
  | west => east
  | south => north

def quarterTurn : Direction → Direction
  | east => north
  | north => west
  | west => south
  | south => east

def step : Direction → Vertex
  | east => (1, 0)
  | north => (0, 1)
  | west => (-1, 0)
  | south => (0, -1)

@[simp] theorem opposite_opposite (d : Direction) : d.opposite.opposite = d := by
  cases d <;> rfl

@[simp] theorem step_opposite (d : Direction) : d.opposite.step = -d.step := by
  cases d <;> decide

end Direction

inductive Pairing where
  | straight | turnEN | turnES
  deriving DecidableEq

instance : Fintype Pairing where
  elems := {.straight, .turnEN, .turnES}
  complete p := by cases p <;> simp

namespace Pairing

def mate : Pairing → Direction → Direction
  | straight, d => d.opposite
  | turnEN, .east => .north
  | turnEN, .north => .east
  | turnEN, .west => .south
  | turnEN, .south => .west
  | turnES, .east => .south
  | turnES, .south => .east
  | turnES, .west => .north
  | turnES, .north => .west

@[simp] theorem mate_mate (p : Pairing) (d : Direction) : p.mate (p.mate d) = d := by
  cases p <;> cases d <;> rfl

theorem mate_ne (p : Pairing) (d : Direction) : p.mate d ≠ d := by
  cases p <;> cases d <;> decide

end Pairing

abbrev Config := Vertex → Pairing

@[ext] structure Dart where
  tail : Vertex
  direction : Direction
  deriving DecidableEq, Countable

namespace Dart

def head (e : Dart) : Vertex := e.tail + e.direction.step

def reverse (e : Dart) : Dart := ⟨e.head, e.direction.opposite⟩

@[simp] theorem head_reverse (e : Dart) : e.reverse.head = e.tail := by
  simp [head, reverse]

@[simp] theorem reverse_reverse (e : Dart) : e.reverse.reverse = e := by
  exact Dart.ext (head_reverse e) (Direction.opposite_opposite e.direction)

end Dart

def pairAtTail (ω : Config) (e : Dart) : Dart :=
  ⟨e.tail, (ω e.tail).mate e.direction⟩

@[simp] theorem pairAtTail_pairAtTail (ω : Config) (e : Dart) :
    pairAtTail ω (pairAtTail ω e) = e := by
  cases e
  simp [pairAtTail]

/-- Reverse the incoming dart, then use the pairing at its new tail. -/
def successor (ω : Config) : Dart ≃ Dart where
  toFun e := pairAtTail ω e.reverse
  invFun e := (pairAtTail ω e).reverse
  left_inv e := by simp
  right_inv e := by simp

@[simp] theorem successor_tail (ω : Config) (e : Dart) : (successor ω e).tail = e.head :=
  rfl

theorem reverse_successor (ω : Config) (e : Dart) :
    (successor ω e).reverse = (successor ω).symm e.reverse :=
  rfl

def orbit (ω : Config) (e : Dart) (n : ℤ) : Dart := (successor ω ^ n) e

def Periodic (ω : Config) (e : Dart) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (successor ω)^[n] e = e

def AllCircuits (ω : Config) : Prop := ∀ e : Dart, Periodic ω e

end Lorentz

namespace Lorentz

open Function

theorem periodic_iff_finite_forwardOrbit (ω : Config) (e : Dart) :
    Periodic ω e ↔ (Set.range fun n : ℕ ↦ (successor ω)^[n] e).Finite := by
  constructor
  · rintro ⟨n, hn, he⟩
    have hp : IsPeriodicPt (successor ω) n e := he
    refine ((Set.finite_lt_nat n).image (fun k : ℕ ↦ (successor ω)^[k] e)).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k % n, Nat.mod_lt _ hn, hp.iterate_mod_apply k⟩
  · intro h
    let f (n : ℕ) : Dart := (successor ω)^[n] e
    let : Finite (Set.range f) := h.to_subtype
    obtain ⟨m, n, hmn, hsame⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨f k, ⟨k, rfl⟩⟩ : Set.range f))
    have collision : f m = f n := congrArg Subtype.val hsame
    clear hsame
    wlog hlt : m < n generalizing m n
    · exact this n m (Ne.symm hmn) collision.symm (by omega)
    have hs : (successor ω)^[n - m + m] e = (successor ω)^[m] e := by
      rw [Nat.sub_add_cancel hlt.le]
      exact collision.symm
    exact ⟨n - m, by omega, (iterate_add_eq_iterate (successor ω).injective).mp hs⟩

/-- Translating a configuration by pullback pairs the same translated ports. -/
def translateConfig (v : Vertex) (ω : Config) : Config := fun x ↦ ω (x + v)

def Dart.translate (v : Vertex) (e : Dart) : Dart := ⟨e.tail + v, e.direction⟩

theorem translate_successor (v : Vertex) (ω : Config) :
    Semiconj (Dart.translate v) (successor (translateConfig v ω)) (successor ω) := by
  intro e
  have hhead : (e.translate v).head = e.head + v := by
    simp [Dart.translate, Dart.head, add_right_comm]
  exact Dart.ext hhead.symm (by
    change (ω (e.head + v)).mate e.direction.opposite =
      (ω (e.translate v).head).mate e.direction.opposite
    rw [hhead])

def rotateVertex : Vertex ≃ Vertex where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp

def Pairing.swapTurns : Pairing ≃ Pairing where
  toFun
    | .straight => .straight
    | .turnEN => .turnES
    | .turnES => .turnEN
  invFun
    | .straight => .straight
    | .turnEN => .turnES
    | .turnES => .turnEN
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

def Dart.rotate (e : Dart) : Dart := ⟨rotateVertex e.tail, e.direction.quarterTurn⟩

def rotateConfig (ω : Config) : Config := fun x ↦ Pairing.swapTurns (ω (rotateVertex.symm x))

theorem rotate_successor (ω : Config) :
    Semiconj Dart.rotate (successor ω) (successor (rotateConfig ω)) := by
  intro e
  have hh : e.rotate.head = rotateVertex e.head := by
    rcases e with ⟨⟨x, y⟩, d⟩
    cases d <;> simp [Dart.rotate, Dart.head, rotateVertex, Direction.quarterTurn, Direction.step, add_comm]
  apply Dart.ext
  · exact hh.symm
  · change ((ω e.head).mate e.direction.opposite).quarterTurn =
      (Pairing.swapTurns (ω (rotateVertex.symm e.rotate.head))).mate e.direction.quarterTurn.opposite
    rw [hh, Equiv.symm_apply_apply]
    cases ω e.head <;> cases e.direction <;> rfl

theorem periodic_reverse (ω : Config) (e : Dart) : Periodic ω e.reverse ↔ Periodic ω e := by
  have forward : ∀ d : Dart, Periodic ω d → Periodic ω d.reverse := by
    intro d
    rintro ⟨n, hn, he⟩
    have hr : Semiconj Dart.reverse (successor ω) (successor ω).symm := reverse_successor ω
    have hi : ((successor ω).symm)^[n] d.reverse = d.reverse :=
      (hr.iterate_right n d).symm.trans (congrArg Dart.reverse he)
    refine ⟨n, hn, ?_⟩
    have hpow : (successor ω ^ n).symm d.reverse = d.reverse := by
      change ((successor ω ^ n)⁻¹ : Equiv.Perm Dart) d.reverse = d.reverse
      rw [← inv_pow]
      exact hi
    exact ((successor ω ^ n).symm_apply_eq.mp hpow).symm
  exact ⟨fun h ↦ by simpa using forward e.reverse h, forward e⟩

theorem Dart.reverse_ne (e : Dart) : e.reverse ≠ e := by
  rcases e with ⟨x, d⟩
  rintro h
  have hd := congrArg Dart.direction h
  change d.opposite = d at hd
  cases d <;> cases hd

theorem successor_ne_reverse (ω : Config) (e : Dart) : successor ω e ≠ e.reverse := by
  intro h
  exact (ω e.head).mate_ne e.direction.opposite (congrArg Dart.direction h)

/-- An orbit never traverses any of its bonds in the reverse direction. -/
theorem iterate_ne_reverse (ω : Config) (n : ℕ) (e : Dart) :
    (successor ω)^[n] e ≠ e.reverse := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    rcases n with _ | _ | n
    · exact fun h ↦ e.reverse_ne h.symm
    · exact successor_ne_reverse ω e
    · intro h
      have hmiddle : successor ω ((successor ω)^[n] (successor ω e)) =
          successor ω (successor ω e).reverse := by
        rw [reverse_successor, Equiv.apply_symm_apply, ← iterate_succ_apply (successor ω) n e,
          ← iterate_succ_apply' (successor ω) n.succ e]
        exact h
      exact ih n (by omega) (successor ω e) ((successor ω).injective hmiddle)

end Lorentz
