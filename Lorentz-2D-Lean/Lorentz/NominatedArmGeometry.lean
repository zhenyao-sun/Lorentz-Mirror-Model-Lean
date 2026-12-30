module

public import Lorentz.ArmCollisionSums.Arms
public import Lorentz.SupportingLoss

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure Surgery Geometry Function

/-- The actual first return uses two distinct blank ports. Its completed
trace is the physical trajectory read up to its first return to the nominee. -/
structure BlankPortArc (ω : Config) (x : Vertex) (v : ℕ) where
  leave : Direction
  n : ℕ
  close : ((successor ω)^[n] (⟨x, leave⟩ : Dart)).head = x
  intermediate : ∀ j < n, ((successor ω)^[j] (⟨x, leave⟩ : Dart)).head ∈ square x (2 ^ v) ∧
    ((successor ω)^[j] (⟨x, leave⟩ : Dart)).head ≠ x

def BlankPortArc.first {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) : Dart :=
  ⟨x, A.leave⟩

def BlankPortArc.last {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) : Dart :=
  (successor ω)^[A.n] A.first

theorem BlankPortArc.ports_ne {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) :
    A.last.direction.opposite ≠ A.leave := by
  intro h
  have he : A.last.reverse = A.first := Dart.ext A.close h
  have hr : A.last = A.first.reverse := by simpa using congrArg Dart.reverse he
  exact iterate_ne_reverse ω A.n A.first hr

/-- A virtual matching of the two recorded ports closes precisely this
arc. It is used to run the circuit decoder while the physical pairing
at the nominee is still retained in the nomination law. -/
def BlankPortArc.closure {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) : Pairing :=
  pairingFor A.last.direction.opposite A.leave

theorem BlankPortArc.completed_iterate {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v)
    (j : ℕ) (hj : j ≤ A.n) :
    (successor (switch ω x A.closure))^[j] A.first = (successor ω)^[j] A.first := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
    exact successor_switch_eq_of_ne ω x A.closure _ (A.intermediate j (by omega)).2

theorem BlankPortArc.completed_periodic {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) :
    Periodic (switch ω x A.closure) A.first := by
  refine ⟨A.n + 1, by omega, ?_⟩
  rw [iterate_succ_apply', A.completed_iterate A.n le_rfl]
  exact successor_switch_at ω x A.closure A.last A.first A.close rfl
    (pairingFor_mate A.ports_ne)

theorem BlankPortArc.completed_minimal {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v)
    {j : ℕ} (hj : 0 < j) (hj' : j < A.n + 1) :
    (successor (switch ω x A.closure))^[j] A.first ≠ A.first := by
  intro h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [A.completed_iterate (i + 1) (by omega), iterate_succ_apply'] at h
  exact (A.intermediate i (by omega)).2 (congrArg Dart.tail h)

theorem exists_blankPortArc_of_firstLoss {ω : Config} {x : Vertex} {v : ℕ}
    (hno : ¬ blankReturn ω x v) (hyes : blankReturn ω x (v + 1)) :
    ∃ A : BlankPortArc ω x (v + 1), ∃ j < A.n,
      ((successor ω)^[j] A.first).head ∉ square x (2 ^ v) := by
  obtain ⟨dir, n, hc, hu, _⟩ := hyes
  let A : BlankPortArc ω x (v + 1) := ⟨dir, n, hc, hu⟩
  refine ⟨A, ?_⟩
  by_contra! h
  exact hno ⟨dir, n, hc, fun i hi ↦ ⟨h i hi, (hu i hi).2⟩, trivial⟩

theorem BlankPortArc.completed_trace {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v) :
    circuitTrace (switch ω x A.closure) A.first = dartPrefix ω A.first A.n := by
  have hpos := periodic_minimalPeriod_pos A.completed_periodic
  have hp : IsPeriodicPt (successor (switch ω x A.closure)) (A.n + 1) A.first := by
    change (successor (switch ω x A.closure))^[A.n + 1] A.first = A.first
    rw [iterate_succ_apply', A.completed_iterate A.n le_rfl]
    exact successor_switch_at ω x A.closure A.last A.first A.close rfl
      (pairingFor_mate A.ports_ne)
  have hlen : minimalPeriod (successor (switch ω x A.closure)) A.first = A.n + 1 := by
    apply (hp.minimalPeriod_le (Nat.succ_pos _)).antisymm
    by_contra! hlt
    exact A.completed_minimal hpos hlt (isPeriodicPt_minimalPeriod _ _)
  apply List.ext_getElem
  · simp [hlen, dartPrefix]
  · intro j hj hright
    have hj' : j ≤ A.n := by simp [dartPrefix] at hright; omega
    simp only [circuitTrace, List.getElem_map, List.getElem_range, dartPrefix, List.getElem_ofFn]
    exact A.completed_iterate j hj' 

theorem BlankPortArc.completed_confined {ω : Config} {x : Vertex} {v : ℕ}
    (A : BlankPortArc ω x v) :
    ∀ d ∈ circuitTrace (switch ω x A.closure) A.first,
      d.head ∈ square x (2 ^ v) ∧ d.tail ∈ square x (2 ^ v) := by
  rw [A.completed_trace]
  intro d hd
  obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_ofFn.mp hd
  change ((successor ω)^[j] A.first).head ∈ square x (2 ^ v) ∧
    ((successor ω)^[j] A.first).tail ∈ square x (2 ^ v)
  have hx : x ∈ square x (2 ^ v) := by simp
  constructor
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
    · exact (A.intermediate _ hlt).1
    · rw [he, show ((successor ω)^[A.n] A.first).head = x from A.close]
      exact hx
  · cases j with
    | zero => exact hx
    | succ k =>
      rw [iterate_succ_apply', successor_tail]
      exact (A.intermediate k (by omega)).1

/-- Decode a virtual closing circuit using the recorded blank ports,
then restore the physical pairing carried by the nominated output. -/
noncomputable def blankArcPortCandidates (cut : Finset Vertex) (out : Config)
    (nominee : Vertex) (leave enter : Direction) : Finset Config := by
  classical
  exact (circuitCandidatesAtLine cut (switch out nominee (pairingFor enter leave))
    ⟨nominee, leave⟩).image fun ω ↦ switch ω nominee (out nominee)

noncomputable def blankArcCandidates (cut : Finset Vertex) (out : Config)
    (nominee : Vertex) : Finset Config := by
  classical
  exact (Finset.univ : Finset (Direction × Direction)).biUnion fun p ↦
    blankArcPortCandidates cut out nominee p.1 p.2

theorem blankArcCandidates_card_le (cut : Finset Vertex) (out : Config) (nominee : Vertex) :
    (blankArcCandidates cut out nominee).card ≤ 64 := by
  classical
  refine (Finset.card_biUnion_le).trans ?_
  calc
    ∑ p : Direction × Direction, (blankArcPortCandidates cut out nominee p.1 p.2).card ≤
      ∑ _ : Direction × Direction, (4 : ℕ) :=
        Finset.sum_le_sum fun p _ ↦ Finset.card_image_le.trans
          (circuitCandidatesAtLine_card_le _ _ _)
    _ = 64 := by decide

/-- A support switch on the virtually closed arc is also a switch on
the original physical field. The inverse decodes the same nominee
and restores the actual matching read from the output at that site. -/
theorem BlankPortArc.switches {ω : Config} {x : Vertex} {v : ℕ} (A : BlankPortArc ω x v)
    {cut protect sites : Finset Vertex} (hcut : cut ⊆ sites) (hx : x ∈ protect)
    (supply : SupportingCircuitSupply cut protect (switch ω x A.closure) A.first) :
    ∃ contacts : Finset sites, contacts.card = supply.returns.card ∧
      ∀ y ∈ contacts, y.val ∉ protect ∧ ∃ p : Pairing, p ≠ ω y.val ∧
        ω ∈ blankArcCandidates cut (switch ω y.val p) x := by
  classical
  obtain ⟨contacts, hcard, hc⟩ := supply.switches hcut
  refine ⟨contacts, hcard, fun y hy ↦ ?_⟩
  obtain ⟨hout, p, hp, hback⟩ := hc y hy
  have hne : y.val ≠ x := fun he ↦ hout (he.symm ▸ hx)
  refine ⟨hout, p, ?_, ?_⟩
  · simpa only [switch_eq_of_ne _ _ _ _ hne] using hp
  · apply Finset.mem_biUnion.mpr
    refine ⟨(A.leave, A.last.direction.opposite), Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨switch ω x A.closure, ?_, ?_⟩
    · change switch ω x A.closure ∈ circuitCandidatesAtLine cut
        (switch (switch ω y.val p) x A.closure) A.first
      rw [switch_comm ω hne p A.closure]
      exact hback
    · rw [switch_eq_of_ne ω y.val x p hne.symm, switch_restore]


end Lorentz.ArmCollisionSums
