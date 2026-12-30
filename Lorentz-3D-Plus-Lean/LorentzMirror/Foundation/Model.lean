import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.CompleteLattice.Basic

namespace LorentzMirror

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Port (d : ℕ) := Fin d × Bool

namespace Port

def opposite (v : Port d) : Port d := (v.1, !v.2)

@[simp] theorem opposite_opposite (v : Port d) : opposite (opposite v) = v := by
  rcases v with ⟨i, b⟩
  cases b <;> rfl

theorem opposite_ne (v : Port d) : opposite v ≠ v := by
  rcases v with ⟨i, b⟩
  cases b <;> simp [opposite]

def displacement (v : Port d) : Site d :=
  fun i => if i = v.1 then (if v.2 then 1 else -1) else 0

@[simp] theorem displacement_opposite (v : Port d) :
    displacement (opposite v) = -displacement v := by
  rcases v with ⟨j, b⟩
  funext i
  by_cases h : i = j <;> cases b <;> simp [displacement, opposite, h]

theorem displacement_injective : Function.Injective (displacement (d := d)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := congrFun h i
  have hij : i = j := by
    by_contra hne
    cases b <;> simp [displacement, hne] at hi
  subst j
  cases b <;> cases c <;> simp_all [displacement]

theorem displacement_ne_zero (v : Port d) : displacement v ≠ 0 := by
  rcases v with ⟨i, b⟩
  intro h
  have hi := congrFun h i
  cases b <;> simp [displacement] at hi

def first (hd : 0 < d) : Port d := (⟨0, hd⟩, true)

end Port

/-- A perfect matching on the labelled ports of a site. -/
def Matching (d : ℕ) :=
  { f : Port d → Port d // Function.Involutive f ∧ ∀ v, f v ≠ v }

namespace Matching

instance : CoeFun (Matching d) (fun _ => Port d → Port d) := ⟨Subtype.val⟩

@[simp] theorem apply_apply (m : Matching d) (v : Port d) : m (m v) = v :=
  m.property.1 v

theorem apply_ne (m : Matching d) (v : Port d) : m v ≠ v :=
  m.property.2 v

def straight (d : ℕ) : Matching d :=
  ⟨Port.opposite, Port.opposite_opposite, Port.opposite_ne⟩

instance : Nonempty (Matching d) := ⟨straight d⟩

noncomputable instance : Fintype (Matching d) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

end Matching

abbrev Environment (d : ℕ) := Site d → Matching d
abbrev State (d : ℕ) := Site d × Port d

def root (hd : 0 < d) : State d := (0, Port.first hd)

/-- The matching is read at the arrival site. The field is fixed under iteration. -/
def step (ω : Environment d) (s : State d) : State d :=
  let y := s.1 + s.2.displacement
  (y, ω y s.2.opposite)

def previous (ω : Environment d) (s : State d) : State d :=
  let v := Port.opposite (ω s.1 s.2)
  (s.1 - v.displacement, v)

@[simp] theorem previous_step (ω : Environment d) (s : State d) :
    previous ω (step ω s) = s := by
  rcases s with ⟨x, v⟩
  simp [step, previous]

@[simp] theorem step_previous (ω : Environment d) (s : State d) :
    step ω (previous ω s) = s := by
  rcases s with ⟨x, v⟩
  simp [step, previous]

def stepEquiv (ω : Environment d) : State d ≃ State d where
  toFun := step ω
  invFun := previous ω
  left_inv := previous_step ω
  right_inv := step_previous ω

def stateAt (ω : Environment d) (s : State d) (n : ℕ) : State d :=
  (step ω)^[n] s

@[simp] theorem stateAt_zero (ω : Environment d) (s : State d) : stateAt ω s 0 = s :=
  rfl

theorem stateAt_succ (ω : Environment d) (s : State d) (n : ℕ) :
    stateAt ω s (n + 1) = step ω (stateAt ω s n) :=
  Function.iterate_succ_apply' _ _ _

def position (ω : Environment d) (hd : 0 < d) (n : ℕ) : Site d :=
  (stateAt ω (root hd) n).1

def velocity (ω : Environment d) (hd : 0 < d) (n : ℕ) : Port d :=
  (stateAt ω (root hd) n).2

/-- All positive return times of the whole directed state. -/
def returnTimes (ω : Environment d) (s : State d) : Set ℕ :=
  {n | 0 < n ∧ stateAt ω s n = s}

/-- No positive directed return to the specified state. -/
def Nonreturning (ω : Environment d) (s : State d) : Prop :=
  ∀ n : ℕ, 0 < n → stateAt ω s n ≠ s

def escapeEvent (hd : 0 < d) : Set (Environment d) :=
  {ω | Nonreturning ω (root hd)}

theorem nonreturning_step_iff (ω : Environment d) (s : State d) :
    Nonreturning ω (step ω s) ↔ Nonreturning ω s := by
  have commute (n : ℕ) : stateAt ω (step ω s) n = step ω (stateAt ω s n) :=
    (Function.iterate_succ_apply (step ω) n s).symm.trans
      (Function.iterate_succ_apply' (step ω) n s)
  have inj := (stepEquiv ω).injective
  constructor
  · intro h n hn he
    exact h n hn ((commute n).trans (congrArg (step ω) he))
  · intro h n hn he
    exact h n hn (inj ((commute n).symm.trans he))


/-- Orientation reversal of a directed physical bond. -/
def reverseState (s : State d) : State d := (s.1 + s.2.displacement, s.2.opposite)

@[simp] theorem reverseState_reverseState (s : State d) :
    reverseState (reverseState s) = s := by
  rcases s with ⟨x, v⟩
  simp [reverseState]

theorem reverseState_step (ω : Environment d) (s : State d) :
    reverseState (step ω s) = previous ω (reverseState s) := by
  rcases s with ⟨x, v⟩
  simp [reverseState, step, previous, sub_eq_add_neg]

/-- Unordered endpoints of a physical nearest-neighbor bond. -/
abbrev PhysicalBond (d : ℕ) := Sym2 (Site d)

def physicalBond (s : State d) : PhysicalBond d := s(s.1, s.1 + s.2.displacement)

@[simp] theorem physicalBond_reverseState (s : State d) :
    physicalBond (reverseState s) = physicalBond s := by
  rw [physicalBond, physicalBond]
  simp only [reverseState, Port.displacement_opposite, add_neg_cancel_right]
  exact Sym2.eq_swap

/-- A physical bond has exactly its two directed presentations. -/
theorem physicalBond_eq_iff {s t : State d} :
    physicalBond s = physicalBond t ↔ t = s ∨ t = reverseState s := by
  rcases s with ⟨x, v⟩
  rcases t with ⟨y, u⟩
  constructor
  · intro h
    change s(x, x + v.displacement) = s(y, y + u.displacement) at h
    rcases (Sym2.mk_eq_mk_iff (p := (x, x + v.displacement))
      (q := (y, y + u.displacement))).mp h with h | h
    · have hx : x = y := congrArg Prod.fst h
      subst y
      have hv : v = u := Port.displacement_injective
        (add_left_cancel (congrArg Prod.snd h))
      simp [hv]
    · have hy : x + v.displacement = y := congrArg Prod.snd h
      have hx : x = y + u.displacement := congrArg Prod.fst h
      right
      have he : v.displacement + u.displacement = 0 := by
        apply add_left_cancel (a := x)
        rw [← add_assoc, hy, ← hx, add_zero]
      have hu : u.displacement = -(v.displacement) := by
        calc
          u.displacement = -v.displacement + (v.displacement + u.displacement) := by
            simp [← add_assoc]
          _ = -v.displacement := by rw [he, add_zero]
      have hv : u = v.opposite := Port.displacement_injective (by simpa using hu)
      simp [reverseState, ← hy, hv]
  · rintro (h | h)
    · rw [h]
    · rw [h, physicalBond_reverseState]

/-- Least positive directed return time, with top for escape. -/
noncomputable def firstReturn (ω : Environment d) (s : State d) : ℕ∞ :=
  ⨅ n : {n : ℕ // n ∈ returnTimes ω s}, (n.1 : ℕ∞)

theorem firstReturn_eq_top_iff (ω : Environment d) (s : State d) :
    firstReturn ω s = ⊤ ↔ Nonreturning ω s := by
  simp only [firstReturn, iInf_eq_top, ENat.natCast_ne_top]
  constructor
  · intro h n hn he
    exact h ⟨n, hn, he⟩
  · intro h n
    exact h n n.property.1 n.property.2

end LorentzMirror
