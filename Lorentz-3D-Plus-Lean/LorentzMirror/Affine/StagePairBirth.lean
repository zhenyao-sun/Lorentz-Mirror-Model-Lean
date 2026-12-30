import LorentzMirror.Affine.StageParentOrder
import LorentzMirror.Affine.FixedStageTrailTape

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ} {s : SearchState d}
variable (edge : StagePort s → StagePort s → Prop) (m : Fin s.idealSize → Matching d)

/-- Name a matching pair by its existing ideal pair representative at
the same stage. -/
noncomputable def stagePair (a : StagePort s) : StagePort s :=
  (a.1,pairLeader (m a.1) a.2)

@[simp] theorem stagePair_turn (a : StagePort s) :
    stagePair m (stageTurn m a) = stagePair m a :=
  Prod.ext rfl (pairLeader_mate (m a.1) a.2)

theorem stagePair_eq_port_or_turn (a : StagePort s) :
    stagePair m a = a ∨ stagePair m a = stageTurn m a := by
  rcases pairLeader_eq_self_or_mate (m a.1) a.2 with h | h
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Prod.ext rfl h)

@[simp] theorem stagePair_stagePair (a : StagePort s) :
    stagePair m (stagePair m a) = stagePair m a := by
  rcases stagePair_eq_port_or_turn m a with h | h
  · exact congrArg (stagePair m) h
  · conv_lhs => rw [h]
    exact stagePair_turn m a

/-- The pair is inherited precisely when it contains the unique incoming
incidence of the stage. Its predecessor is then the parent departure. -/
def PairPredecessor (a c : StagePort s) : Prop :=
  ∃ b, edge c b ∧ stagePair m b = stagePair m a

variable (hOrder : StageParentOrder edge)

include hOrder in
theorem PairPredecessor.earlier {a c : StagePort s} (h : PairPredecessor edge m a c) :
    c.1.val < a.1.val := by
  obtain ⟨b,hb,he⟩ := h
  have hb' := hOrder.earlier hb
  have hef := congrArg Prod.fst he
  change b.1 = a.1 at hef
  rwa [hef] at hb'

include hOrder in
theorem PairPredecessor.unique {a b c : StagePort s} (hb : PairPredecessor edge m a b)
    (hc : PairPredecessor edge m a c) : b = c := by
  obtain ⟨j,hj,hja⟩ := hb
  obtain ⟨k,hk,hka⟩ := hc
  have he := congrArg Prod.fst (hja.trans hka.symm)
  change j.1 = k.1 at he
  exact (hOrder.incoming_unique hj hk he).1

/-- Recursively find the first local pair of a trail by tracking an
incoming pair to its strictly earlier parent stage. This definition
never reads the physical or exterior environment. -/
noncomputable def stagePairBirth (order : StageParentOrder edge) (a : StagePort s) : StagePort s :=
  if h : ∃ c, PairPredecessor edge m a c then stagePairBirth order h.choose else stagePair m a
termination_by a.1.val
decreasing_by exact PairPredecessor.earlier edge m order h.choose_spec

theorem stagePairBirth_of_predecessor {a b : StagePort s} (he : PairPredecessor edge m a b) :
    stagePairBirth edge m hOrder a = stagePairBirth edge m hOrder b := by
  rw [stagePairBirth]
  have hp : ∃ c, PairPredecessor edge m a c := ⟨b,he⟩
  rw [dite_eq_left hp, PairPredecessor.unique edge m hOrder hp.choose_spec he]

theorem stagePairBirth_pair_eq {a b : StagePort s} (he : stagePair m a = stagePair m b) :
    stagePairBirth edge m hOrder a = stagePairBirth edge m hOrder b := by
  have heq : PairPredecessor edge m a = PairPredecessor edge m b := by
    funext c
    unfold PairPredecessor
    rw [he]
  conv_lhs => rw [stagePairBirth,heq,he]
  rw [stagePairBirth]

theorem stagePairBirth_turn (a : StagePort s) :
    stagePairBirth edge m hOrder (stageTurn m a) = stagePairBirth edge m hOrder a :=
  stagePairBirth_pair_eq edge m hOrder (stagePair_turn m a)

theorem stagePairBirth_edge {a b : StagePort s} (he : edge a b) :
    stagePairBirth edge m hOrder a = stagePairBirth edge m hOrder b :=
  (stagePairBirth_of_predecessor edge m hOrder ⟨b,he,rfl⟩).symm

theorem stagePairBirth_successor {a b : StagePort s} (h : stageSuccessor m edge a b) :
    stagePairBirth edge m hOrder a = stagePairBirth edge m hOrder b := by
  obtain ⟨c,h | h,rfl⟩ := h
  · exact (stagePairBirth_edge edge m hOrder h).trans (stagePairBirth_turn edge m hOrder c).symm
  · exact ((stagePairBirth_edge edge m hOrder h).symm).trans (stagePairBirth_turn edge m hOrder c).symm

theorem stagePairBirth_traversal {a b : StagePort s}
    (h : Relation.ReflTransGen (stageSuccessor m edge) a b) :
    stagePairBirth edge m hOrder a = stagePairBirth edge m hOrder b := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (stagePairBirth_successor edge m hOrder hs)

/-- These are exactly the port coordinates at which an independent local
coin is used: a pair representative which is not inherited. -/
def FreshStagePair (a : StagePort s) : Prop :=
  stagePair m a = a ∧ ¬ ∃ c, PairPredecessor edge m a c

theorem stagePairBirth_fixed (a : StagePort s) (ha : FreshStagePair edge m a) :
    stagePairBirth edge m hOrder a = a := by
  rw [stagePairBirth,dite_eq_right ha.2,ha.1]

theorem stagePairBirth_fresh (a : StagePort s) : FreshStagePair edge m (stagePairBirth edge m hOrder a) := by
  induction hlen : a.1.val using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : ∃ c, PairPredecessor edge m a c
    · rw [stagePairBirth,dite_eq_left ha]
      have hlt := PairPredecessor.earlier edge m hOrder ha.choose_spec
      exact ih _ (hlt.trans_eq hlen) _ rfl
    · rw [stagePairBirth,dite_eq_right ha]
      refine ⟨stagePair_stagePair m a, ?_⟩
      simp only [PairPredecessor,stagePair_stagePair]
      exact ha

end LorentzMirror.Affine.Raw
