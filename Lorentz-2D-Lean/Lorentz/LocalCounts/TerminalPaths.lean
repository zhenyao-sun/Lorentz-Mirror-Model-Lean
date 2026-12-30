module

public import Lorentz.Adaptive.Terminal

@[expose] public section

namespace Lorentz.LocalCounts

open Function
open scoped BigOperators
open Classical

variable {inside : Finset Vertex}

theorem stub_eq_of_dart_eq {a b : CutStub inside} (h : a.dart = b.dart) : a = b := by
  cases a
  cases b
  cases h
  rfl

def stubPort (a : CutStub inside) : inside × Direction :=
  (⟨a.dart.head, a.head_inside⟩, a.dart.direction)

theorem stubPort_injective : Injective (stubPort (inside := inside)) := by
  intro a b h
  have hh : a.dart.head = b.dart.head :=
    congrArg (fun t : inside × Direction => t.1.val) h
  have hd : a.dart.direction = b.dart.direction := congrArg Prod.snd h
  have hr : a.dart.reverse = b.dart.reverse :=
    Dart.ext hh (congrArg Direction.opposite hd)
  exact stub_eq_of_dart_eq (by simpa using congrArg Dart.reverse hr)

noncomputable instance : Fintype (CutStub inside) :=
  Fintype.ofInjective stubPort stubPort_injective

/-- The other inward start of a terminal path is the reverse of the outward crossing dart. -/
noncomputable def otherEnd (a : CutStub inside) (ω : Config) : CutStub inside where
  dart := ((successor ω)^[a.exitIndex ω] a.dart).reverse
  head_inside := by
    rw [Dart.head_reverse]
    have hn := a.exitIndex_pos ω
    rw [show a.exitIndex ω = a.exitIndex ω - 1 + 1 by omega, iterate_succ_apply',
      successor_tail]
    exact a.head_before_exitIndex ω (by omega)
  tail_outside := a.head_exitIndex ω

theorem iterate_otherEnd (a : CutStub inside) (ω : Config) (i : ℕ)
    (hi : i ≤ a.exitIndex ω) :
    (successor ω)^[i] (otherEnd a ω).dart =
      ((successor ω)^[a.exitIndex ω - i] a.dart).reverse := by
  induction i with
  | zero => simp [otherEnd]
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega)]
    let j := a.exitIndex ω - (i + 1)
    have hj : a.exitIndex ω - i = j + 1 := by dsimp [j]; omega
    rw [hj, iterate_succ_apply', reverse_successor, Equiv.apply_symm_apply]

@[simp] theorem exitIndex_otherEnd (a : CutStub inside) (ω : Config) :
    (otherEnd a ω).exitIndex ω = a.exitIndex ω := by
  have hlast :
      ((successor ω)^[a.exitIndex ω] (otherEnd a ω).dart).head ∉ inside := by
    simpa [iterate_otherEnd a ω _ le_rfl] using a.tail_outside
  have hle : (otherEnd a ω).exitIndex ω ≤ a.exitIndex ω := Nat.find_min' _ hlast
  apply le_antisymm hle
  by_contra! hlt
  have h := (otherEnd a ω).head_exitIndex ω
  rw [iterate_otherEnd a ω _ hle, Dart.head_reverse] at h
  let j := a.exitIndex ω - (otherEnd a ω).exitIndex ω - 1
  have hj : a.exitIndex ω - (otherEnd a ω).exitIndex ω = j + 1 := by dsimp [j]; omega
  rw [hj, iterate_succ_apply', successor_tail] at h
  exact h (a.head_before_exitIndex ω (by dsimp [j]; omega))

@[simp] theorem otherEnd_otherEnd (a : CutStub inside) (ω : Config) :
    otherEnd (otherEnd a ω) ω = a := by
  apply stub_eq_of_dart_eq
  change ((successor ω)^[(otherEnd a ω).exitIndex ω] (otherEnd a ω).dart).reverse = a.dart
  rw [exitIndex_otherEnd, iterate_otherEnd a ω _ le_rfl]
  simp

theorem otherEnd_ne (a : CutStub inside) (ω : Config) : otherEnd a ω ≠ a := by
  intro h
  have hd := congrArg (fun b : CutStub inside => b.dart.reverse) h
  exact iterate_ne_reverse ω _ _ (by simpa [otherEnd] using hd)

theorem trace_otherEnd (a : CutStub inside) (ω : Config) :
    (otherEnd a ω).trace ω = ((a.trace ω).reverse).map Dart.reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [CutStub.trace_getElem, List.getElem_map, List.getElem_reverse, CutStub.trace_getElem,
      iterate_otherEnd a ω i (by simpa using Nat.le_of_lt_succ (by simpa using hi))]
    congr 2
    simp

/-- Choose the smaller of the two inward starts of each selected unoriented terminal path. -/
noncomputable def unorientedCount (test : List Dart → Prop) (ω : Config) : ℕ :=
  (Finset.univ.filter fun a : CutStub inside =>
    test (a.trace ω) ∧
      (Fintype.equivFin (CutStub inside)) a < (Fintype.equivFin (CutStub inside)) (otherEnd a ω)).card

/-- The oriented trace count is exactly twice the unoriented count for a reversal-invariant test. -/
theorem orientedCount_eq_two_mul (test : List Dart → Prop)
    (htest : ∀ l, test (l.reverse.map Dart.reverse) ↔ test l) (ω : Config) :
    Adaptive.terminalCount (fun _ : CutStub inside => ()) (fun _ => inside) id
      (fun _ => test) ω = 2 * unorientedCount (inside := inside) test ω := by
  let rank := Fintype.equivFin (CutStub inside)
  let small (a : CutStub inside) := rank a < rank (otherEnd a ω)
  let selected : Finset (CutStub inside) := Finset.univ.filter fun a => test (a.trace ω)
  have hswap (a : CutStub inside) : small (otherEnd a ω) ↔ ¬small a := by
    change rank (otherEnd a ω) < rank (otherEnd (otherEnd a ω) ω) ↔ _
    rw [otherEnd_otherEnd]
    change rank (otherEnd a ω) < rank a ↔ ¬rank a < rank (otherEnd a ω)
    exact lt_iff_le_and_ne.trans <| (and_iff_left (fun hn => otherEnd_ne a ω (rank.injective hn))).trans not_lt.symm
  have hcard : (selected.filter small).card = (selected.filter fun a => ¬small a).card := by
    apply Finset.card_bij (fun a _ => otherEnd a ω)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨by simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, trace_otherEnd, htest] using ha.1,
        fun hs => ((hswap a).mp hs) ha.2⟩
    · intro a _ b _ hab
      simpa using congrArg (fun c => otherEnd c ω) hab
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨otherEnd b ω, Finset.mem_filter.mpr ⟨?_, (hswap b).mpr hb.2⟩, by simp⟩
      simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, trace_otherEnd, htest] using hb.1
  have hpart := Finset.card_filter_add_card_filter_not (s := selected) small
  have heq : (selected.filter small).card = unorientedCount (inside := inside) test ω := by
    unfold unorientedCount selected small rank
    rw [Finset.filter_filter]
  change selected.card = _
  omega

end Lorentz.LocalCounts
