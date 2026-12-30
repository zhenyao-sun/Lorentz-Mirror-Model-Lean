module

public import Lorentz.UniqueRay

@[expose] public section

namespace Lorentz.UniqueRay

variable {Circuit : Type*} [Fintype Circuit]

/-- At a single retained passage, the two spare ports can be kept paired or
used as the entrance to an inserted circuit in either direction. -/
structure ContactPorts where
  incoming : Direction
  outgoing : Fin 3 → Direction
  distinct : Function.Injective outgoing
  noReturn : ∀ i, incoming ≠ outgoing i

def ContactPorts.pairing (ports : ContactPorts) (choice : Fin 3) : Pairing :=
  Surgery.pairingFor ports.incoming (ports.outgoing choice)

theorem ContactPorts.pairing_injective (ports : ContactPorts) :
    Function.Injective ports.pairing := by
  intro i j h
  apply ports.distinct
  simpa only [ContactPorts.pairing, Surgery.pairingFor_mate (ports.noReturn _)] using
    congrArg (fun b : Pairing ↦ b.mate ports.incoming) h

theorem ContactPorts.pairing_bijective (ports : ContactPorts) :
    Function.Bijective ports.pairing := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨ports.pairing_injective, by decide⟩

noncomputable def ContactData.earliestBase (data : ContactData Circuit) (flags : Finset Vertex)
    (c : ↥(data.eligible flags)) : Vertex :=
  Classical.choose (data.existsUnique_earliest c.property)

theorem ContactData.earliestBase_spec (data : ContactData Circuit) (flags : Finset Vertex)
    (c : ↥(data.eligible flags)) :
    data.earliestBase flags c ∈ data.contacts c ∧ data.earliestBase flags c ∈ flags ∧
      ∀ y ∈ data.contacts c, y ∈ flags → data.time (data.earliestBase flags c) ≤ data.time y :=
  (Classical.choose_spec (data.existsUnique_earliest c.property)).1

theorem ContactData.earliestBase_injective (data : ContactData Circuit) (flags : Finset Vertex) :
    Function.Injective (data.earliestBase flags) := by
  intro c d h
  by_contra! hne
  exact data.distinct_bases (fun he ↦ hne (Subtype.ext he))
    (data.earliestBase_spec flags c).1 (data.earliestBase_spec flags d).1 h

open scoped Classical in
/-- Reconstruct a selected filling by switching only the earliest flagged
base of each eligible circuit. The zero choice is separation when the
given contact ports describe the canonical continuation. -/
noncomputable def ContactData.reconstruct (data : ContactData Circuit) (flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config)
    (choice : InsertionChoice (data.eligible flags)) : Config :=
  fun x ↦ if h : ∃ c, data.earliestBase flags c = x then
    (ports (Classical.choose h)).pairing (choice (Classical.choose h))
  else canonical x

theorem ContactData.reconstruct_at_base (data : ContactData Circuit) (flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config)
    (choice : InsertionChoice (data.eligible flags)) (c : ↥(data.eligible flags)) :
    data.reconstruct flags ports canonical choice (data.earliestBase flags c) =
      (ports c).pairing (choice c) := by
  classical
  have h : ∃ d, data.earliestBase flags d = data.earliestBase flags c := ⟨c, rfl⟩
  unfold reconstruct
  rw [dite_eq_left h, data.earliestBase_injective flags (Classical.choose_spec h)]

theorem ContactData.reconstruct_agrees_unflagged (data : ContactData Circuit) (flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config)
    (choice : InsertionChoice (data.eligible flags)) {x : Vertex} (hx : x ∉ flags) :
    data.reconstruct flags ports canonical choice x = canonical x := by
  classical
  have hn : ¬∃ c, data.earliestBase flags c = x := by
    rintro ⟨c, rfl⟩
    exact hx (data.earliestBase_spec flags c).2.1
  simp [reconstruct, hn]

theorem ContactData.reconstruct_injective (data : ContactData Circuit) (flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config) :
    Function.Injective (data.reconstruct flags ports canonical) := by
  intro one two heq
  funext c
  apply (ports c).pairing_injective
  simpa only [data.reconstruct_at_base] using congrFun heq (data.earliestBase flags c)

theorem ContactData.reconstruct_fillingMass (data : ContactData Circuit) (sites flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config)
    (choice : InsertionChoice (data.eligible flags)) (q rate : ℝ) :
    fillingMass q rate sites flags (data.reconstruct flags ports canonical choice) =
      fillingMass q rate sites flags canonical :=
  fillingMass_eq_of_agree_unflagged fun _ _ hx ↦
    data.reconstruct_agrees_unflagged flags ports canonical choice hx

theorem ContactData.reconstruct_range (data : ContactData Circuit) (flags : Finset Vertex)
    (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config) :
    Set.range (data.reconstruct flags ports canonical) =
      {ω | ∀ x, (∀ c, data.earliestBase flags c ≠ x) → ω x = canonical x} := by
  classical
  ext ω
  constructor
  · rintro ⟨choice, rfl⟩ x hx
    simp [reconstruct, not_exists.mpr hx]
  · intro h
    have hmate (c : ↥(data.eligible flags)) :
        ∃ i, (ports c).pairing i = ω (data.earliestBase flags c) :=
      (ports c).pairing_bijective.surjective _
    refine ⟨fun c ↦ Classical.choose (hmate c), ?_⟩
    funext x
    by_cases hb : ∃ c, data.earliestBase flags c = x
    · obtain ⟨c, rfl⟩ := hb
      rw [data.reconstruct_at_base]
      exact Classical.choose_spec (hmate c)
    · rw [reconstruct, dite_eq_right hb]
      exact (h x (not_exists.mp hb)).symm

open scoped Classical in
noncomputable def ContactData.reconstructedFillings (data : ContactData Circuit)
    (flags : Finset Vertex) (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config) :
    Finset Config :=
  Finset.univ.map ⟨data.reconstruct flags ports canonical, data.reconstruct_injective _ _ _⟩

theorem ContactData.reconstructedFillings_card (data : ContactData Circuit)
    (flags : Finset Vertex) (ports : ↥(data.eligible flags) → ContactPorts) (canonical : Config) :
    (data.reconstructedFillings flags ports canonical).card = 3 ^ (data.eligible flags).card := by
  classical
  simp [reconstructedFillings]

theorem ContactData.reconstructedFillings_mass [DecidableEq Circuit] (data : ContactData Circuit)
    (sites flags : Finset Vertex) (ports : ↥(data.eligible flags) → ContactPorts)
    (canonical : Config) (q rate : ℝ) :
    (∑ ω ∈ data.reconstructedFillings flags ports canonical, fillingMass q rate sites flags ω) =
      fiberMass (data.eligible flags) (fillingMass q rate sites flags canonical) := by
  classical
  rw [reconstructedFillings, Finset.sum_map, fiberMass_eq]
  simp only [Function.Embedding.coeFn_mk, data.reconstruct_fillingMass]
  simp

/-- A circuit arc inserted at its sole visit to the chosen base follows the
updated field. The two local successor relations at the base account for
the entrance and the return. -/
theorem follows_insert_at_contact (ω : Config) (p : Pairing) (before middle after : List Dart)
    (incoming first last outgoing : Dart)
    (hpre : TraceSegment.follows ω (before ++ [incoming]))
    (hcircuit : TraceSegment.follows ω (first :: (middle ++ [last])))
    (hpost : TraceSegment.follows ω (outgoing :: after))
    (hpreAvoid : ∀ d ∈ (before ++ [incoming]).dropLast, d.head ≠ incoming.head)
    (hcirAvoid : ∀ d ∈ (first :: (middle ++ [last])).dropLast, d.head ≠ incoming.head)
    (hpostAvoid : ∀ d ∈ (outgoing :: after).dropLast, d.head ≠ incoming.head)
    (henter : first.tail = incoming.head) (hreturn : last.head = incoming.head)
    (hexit : outgoing.tail = incoming.head)
    (hfirst : p.mate incoming.direction.opposite = first.direction)
    (hsecond : p.mate last.direction.opposite = outgoing.direction) :
    TraceSegment.follows (Surgery.switch ω incoming.head p)
      (before ++ incoming :: first :: (middle ++ last :: outgoing :: after)) := by
  apply List.isChain_append_cons_cons.mpr
  refine ⟨Surgery.follows_switch_of_avoids ω _ p _ hpre hpreAvoid,
    Surgery.successor_switch_at ω _ p incoming first rfl henter hfirst, ?_⟩
  apply List.isChain_cons_append_cons_cons.mpr
  exact ⟨Surgery.follows_switch_of_avoids ω _ p _ hcircuit hcirAvoid,
    Surgery.successor_switch_at ω _ p last outgoing hreturn hexit hsecond,
    Surgery.follows_switch_of_avoids ω _ p _ hpost hpostAvoid⟩

theorem orbit_visit_only_two {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {x : Vertex} {i j k : ℤ} (hij : i ≠ j)
    (hi : (orbit ω e i).tail = x) (hj : (orbit ω e j).tail = x)
    (hk : (orbit ω e k).tail = x) : k = i ∨ k = j := by
  classical
  by_contra! h
  let visits := {l : ℤ | (orbit ω e l).tail = x}
  have hv : visits.Finite := by simpa [visits] using finite_orbit_visits he {x}
  have hsub : ({k, i, j} : Finset ℤ) ⊆ hv.toFinset := by
    intro l hl
    rw [hv.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard : ({k, i, j} : Finset ℤ).card = 3 := by
    simp [h.1, h.2, hij]
  have hle := Finset.card_le_card hsub
  have hvcard := card_orbit_visits_le_two he x
  change visits.ncard ≤ 2 at hvcard
  rw [Set.ncard_eq_toFinset_card visits hv] at hvcard
  omega

theorem distinct_gap_bases {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {i j k : ℤ} (hij : i < j) (hjk : j < k)
    (hfirst : (orbit ω e i).tail = (orbit ω e j).tail) :
    (orbit ω e i).tail ≠ (orbit ω e k).tail := by
  intro heq
  have hor := orbit_visit_only_two he hij.ne rfl hfirst.symm heq.symm
  omega

theorem follows_of_agree_on_transition_heads {ω residual : Config} {ds : List Dart}
    (hfollows : TraceSegment.follows ω ds)
    (hagree : ∀ d ∈ ds.dropLast, residual d.head = ω d.head) :
    TraceSegment.follows residual ds := by
  unfold TraceSegment.follows at *
  rw [List.isChain_iff_getElem] at *
  intro j hj
  let d := ds[j]'(by omega)
  have hj' : j < ds.dropLast.length := by simp; omega
  have hmem : d ∈ ds.dropLast := by
    simpa only [List.getElem_dropLast] using List.getElem_mem (l := ds.dropLast) (n := j) hj'
  have hstep : successor residual d = successor ω d := by
    change (⟨d.head, (residual d.head).mate d.direction.opposite⟩ : Dart) =
      ⟨d.head, (ω d.head).mate d.direction.opposite⟩
    rw [hagree d hmem]
  exact hstep.trans (hfollows j hj)

/-- If the spare ports close an omitted gap and the rest of the gap
follows the residual rule, the entire gap is a finite residual circuit. -/
theorem periodic_of_residual_gap {ω residual : Config} (first last : Dart) (middle : List Dart)
    (hfollow : TraceSegment.follows ω (first :: (middle ++ [last])))
    (hagree : ∀ d ∈ (first :: (middle ++ [last])).dropLast, residual d.head = ω d.head)
    (hsite : last.head = first.tail)
    (hclose : (residual last.head).mate last.direction.opposite = first.direction) :
    Periodic residual first := by
  let gap := first :: (middle ++ [last])
  have hfollow' : TraceSegment.follows residual gap :=
    follows_of_agree_on_transition_heads hfollow hagree
  have hstep : successor residual last = first := Dart.ext hsite hclose
  have hclosed : TraceSegment.follows residual (gap ++ [first]) := by
    apply List.IsChain.append hfollow' (List.IsChain.singleton _)
    intro a ha b hb
    have ha' : a = last := by
      rw [show gap = (first :: middle) ++ [last] from rfl, List.getLast?_concat] at ha
      simpa [eq_comm] using ha
    have hb' : b = first := by simpa [eq_comm] using hb
    rw [ha', hb', hstep]
  have hi : gap.length < (gap ++ [first]).length := by simp
  refine ⟨gap.length, by simp [gap], ?_⟩
  have hh := hclosed.iterate_eq_of_apply_eq gap.length hi
  change (successor residual)^[gap.length] first = (gap ++ [first])[gap.length]
    at hh
  rw [List.getElem_append_right (by omega)] at hh
  simpa using hh

theorem periodic_of_residual_gap_complement {ω residual : Config}
    (first last : Dart) (middle : List Dart) (incoming outgoing : Direction)
    (hfollow : TraceSegment.follows ω (first :: (middle ++ [last])))
    (hagree : ∀ d ∈ (first :: (middle ++ [last])).dropLast, residual d.head = ω d.head)
    (hsite : last.head = first.tail) (hpair : residual last.head = Surgery.pairingFor incoming outgoing)
    (hio : incoming ≠ outgoing)
    (hil : incoming ≠ last.direction.opposite) (hif : incoming ≠ first.direction)
    (hol : outgoing ≠ last.direction.opposite) (hof : outgoing ≠ first.direction)
    (hlf : last.direction.opposite ≠ first.direction) : Periodic residual first :=
  periodic_of_residual_gap first last middle hfollow hagree hsite
    (by rw [hpair]; exact Surgery.pairingFor_complement hio hil hif hol hof hlf)

end Lorentz.UniqueRay
