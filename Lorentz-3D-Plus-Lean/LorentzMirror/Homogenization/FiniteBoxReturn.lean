import LorentzMirror.Homogenization.CommonPathSigns

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- The named first return with the box boundary killed gives the exact
length and oriented reverse label of the finite compressed route. -/
theorem namedReturn_finiteBoxCut (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (x : V.Jump ω core) :
    namedReturn ω (finiteBoxCut V) (core : Set (Site d)) (finiteDartName V x.val.val) =
      some ((V.alternating ω core).length x,
        finiteDartName V (V.reverseJump ω core x).val.val) := by
  let A := V.alternating ω core
  let name (a : V.ActiveDart ω) := finiteDartName V a.val
  have hname (a : V.ActiveDart ω) :
      name (A.turn a) = namedTurn ω (core : Set (Site d)) (name a) :=
    finiteDartName_turn V ω core (core : Set (Site d)) a.val Iff.rfl
  have hinj : Function.Injective name := fun _ _ he =>
    Subtype.ext (finiteDartName_injective V he)
  have hIter (n : ℕ) : name (A.step^[n] x.val) =
      (namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[n] (name x.val) :=
    finiteDartName_iterate_boxCut V ω core x.val n
  have hhit : namedTurn ω (core : Set (Site d))
      ((namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[A.length x] (name x.val)) =
      (namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[A.length x] (name x.val) := by
    rw [← hIter, ← hname]
    exact congrArg name (A.opposite x).property
  have hfirst (n : ℕ) (hn : 0 < n) (hlt : n < A.length x) :
      namedTurn ω (core : Set (Site d))
        ((namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[n] (name x.val)) ≠
        (namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[n] (name x.val) := by
    rw [← hIter, ← hname]
    exact fun he => A.not_stop_of_lt_length x hn hlt (hinj he)
  change namedReturn ω (finiteBoxCut V) (core : Set (Site d)) (name x.val) =
    some (A.length x,name (A.opposite x).val)
  rw [namedReturn_eq_of_witness _ _ _ _ _ (A.length_pos x) hhit hfirst,← hIter]
  rfl

/-- A shared physical sign is read from the endpoints of the named
terminal route through the oriented departure. The route may touch
the artificial boundary of the finite box. -/
theorem sharedPathForward_eq_of_namedBoxRoute (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (a : V.Jump ω core) (start : V.Jump ω ∅)
    (s t : State d) (k m : ℕ) (hkm : k < m)
    (hstart : finiteDartName V start.val.val = .inr s)
    (hreturn : namedReturn ω (finiteBoxCut V) ∅ (.inr s) = some (m,.inr t))
    (hvisit : (namedStep ω (finiteBoxCut V) ∅)^[k] (.inr s) = finiteDartName V a.val.val) :
    (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward a =
      sharedPathForward rank bits s t := by
  have hn := namedReturn_finiteBoxCut V ω ∅ start
  simp only [Finset.coe_empty,hstart,hreturn] at hn
  have hp := Option.some.inj hn
  have hm : m = (V.alternating ω ∅).length start := congrArg Prod.fst hp
  have ht : finiteDartName V (V.reverseJump ω ∅ start).val.val = .inr t :=
    (congrArg Prod.snd hp).symm
  have htrace := finiteDartName_iterate_boxCut V ω ∅ start.val k
  rw [Finset.coe_empty,hstart,hvisit] at htrace
  have hpentry := V.pathEntry_eq_of_route ω a.val start (hm ▸ hkm)
    (Subtype.ext (finiteDartName_injective V htrace))
  unfold CutVolume.orientationFromSigns sharedPhysicalPathSigns
  dsimp only
  rw [hpentry]
  unfold fullJumpTerminalName
  rw [hstart,ht]
  rfl

end LorentzMirror.Homogenization
