import LorentzMirror.Moments.PhysicalHierarchyEvents
import LorentzMirror.Moments.CellGroundingBond
import LorentzMirror.Escape.Retention.PhysicalTrailMarkVisits

namespace LorentzMirror.Moments.CutVolume
open LorentzMirror.Retention
open scoped Classical
variable {d B : ℕ} [NeZero B]

/-- The clipped concentric triple of a physical cell. -/
def InClippedTriple (sites : Finset (Site d)) (corner x : Site d) (B : ℕ) : Prop :=
  x ∈ sites ∧ ∀ i, corner i - (B : ℤ) ≤ x i ∧ x i < corner i + 2 * (B : ℤ)

/-- Count mark encounters on all bond-simple geometric trails straight
at blanks. This test uses no activity or cut information. -/
def TripleTrailMarkCap (sites : Finset (Site d)) (corner : Site d) (B M : ℕ)
    (mark : Site d → Bool) : Prop :=
  ∀ (n : ℕ), n ≤ B → ∀ (trail : LinkedBondTrail d n),
    (∀ j, InClippedTriple sites corner (trail.state j).1 B) →
    (∀ j : Fin n, mark (trail.state j.succ).1 = false →
      (trail.state j.succ).2 = (trail.state j.castSucc).2) →
    (Finset.univ.filter fun j : Fin n => mark (trail.state j.succ).1 = true).card ≤ M

/-- The local tests on the actual activity, using expansion in all
supersets so that inserting cuts preserves the third test. -/
structure MomentCellGoodOnLines (sites : Finset (Site d))
    (mark : Site d → Bool) (corner : Site d) (complete : Finset (CellLine d B))
    (L K M : ℕ) (h : ℝ) : Prop where
  lineCap : ∀ line : CellLine d B, (lineMarks (c := corner) line mark).card ≤ L
  trailCap : TripleTrailMarkCap sites corner B M mark
  slices : ∀ (line : CellLine d B) (axis : Fin d), axis ≠ line.axis →
    (Finset.univ.filter fun k : Fin B =>
      CellLine.atOffset axis (Function.update line.base line.axis k) ∉
        complete).card ≤ K
  expand : ∀ (lines S : Finset (CellLine d B)), complete ⊆ lines →
    S ⊆ lines → 2 * S.card ≤ lines.card →
    h * (S.card : ℝ) ≤ ((CellLine.completeContactBoundary lines S).filter
      fun e => mark (fun i => corner i + (e.2 i : ℤ)) = true).card

/-- Evaluate the goodness predicate with the actual complete lines. -/
abbrev MomentCellGood (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corner : Site d) (inside : cellSites corner B ⊆ V.sites)
    (L K M : ℕ) (h : ℝ) : Prop :=
  MomentCellGoodOnLines V.sites mark corner (V.actualCompleteLines corner inside ω) L K M h

/-- The complete-line set is enlarged on the very same finite box and
mark field after cuts. -/
theorem actualCompleteLines_mono_cutVolume (sites : Finset (Site d))
    (ω : Environment d) (old new : PhysicalBond d → Bool)
    (cuts : ∀ e, old e = true → new e = true)
    (corner : Site d) (inside : cellSites corner B ⊆ sites) :
    (CutVolume.mk sites old).actualCompleteLines corner inside ω ⊆
      (CutVolume.mk sites new).actualCompleteLines corner inside ω := by
  intro line hl
  have hold := (Finset.mem_filter.mp hl).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, completeLine_mono_cuts sites ω old new cuts
    inside line hold⟩

/-- The three source tests are monotone with post-cut activity.
The mark test is literally the same condition before and after cutting. -/
theorem momentCellGood_mono_cuts (sites : Finset (Site d))
    (ω : Environment d) (mark : Site d → Bool) (old new : PhysicalBond d → Bool)
    (cuts : ∀ e, old e = true → new e = true)
    (corner : Site d) (inside : cellSites corner B ⊆ sites)
    (L K M : ℕ) (h : ℝ)
    (good : MomentCellGood (CutVolume.mk sites old) ω mark corner inside L K M h) :
    MomentCellGood (CutVolume.mk sites new) ω mark corner inside L K M h := by
  have hm := actualCompleteLines_mono_cutVolume sites ω old new cuts corner inside
  refine ⟨good.lineCap, good.trailCap, ?_, ?_⟩
  · intro line axis hd
    refine (Finset.card_le_card ?_).trans (good.slices line axis hd)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hold => (Finset.mem_filter.mp hi).2 (hm hold)⟩
  · intro lines S hlo hs half
    exact good.expand lines S (hm.trans hlo) hs half

private theorem route_state_step {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}
    (e : V.Jump ω core) (i : ℕ) (hi : i+1 < (V.alternating ω core).length e)
    {a c : V.PortAt} (ha : V.route ω core e ⟨i, by omega⟩ = .inl a)
    (hc : V.route ω core e ⟨i+1, hi⟩ = .inl c) : c.state = step ω a.state := by
  have he : V.route ω core e ⟨i+1,hi⟩ =
      V.exposedTurn ω core (V.cross (V.route ω core e ⟨i,by omega⟩)) := by
    unfold route
    rw [Function.iterate_succ_apply']
    rfl
  rw [ha,hc] at he
  by_cases ht : V.IsTerminated a
  · rw [cross, dite_eq_left ht] at he
    cases he
  · rw [cross, dite_eq_right ht] at he
    let y : V.PortAt := (⟨a.neighbor, by by_contra hn; exact ht (Or.inl hn)⟩, a.2.opposite)
    change Sum.inl c = V.exposedTurn ω core (.inl y) at he
    have hy : c.1.val = y.1.val := by
      by_cases hy : y.1.val ∈ core
      · simp only [exposedTurn, ite_eq_left hy, Sum.inl.injEq] at he
        exact congrArg (fun x : V.PortAt => x.1.val) he
      · simp only [exposedTurn, ite_eq_right hy, scatter, Sum.inl.injEq] at he
        have hz := congrArg (fun x : V.PortAt => x.1.val) he
        exact hz
    have hn : y.1.val ∉ core := hy ▸ V.route_interior_not_core ω core e
      ⟨i+1,hi⟩ (Nat.succ_pos i) c hc
    simp only [exposedTurn, ite_eq_right hn, scatter, Sum.inl.injEq] at he
    exact congrArg (PortAt.state V) he

/-- The decoder's strict initial window lies in the clipped triple of
its starting cell and is a bond-simple trail straight at blanks. -/
theorem RouteSection.mark_window_le_of_triple
    {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)} {e : V.Jump ω core}
    (q : V.RouteSection ω core e) (anchor : Site d) (hB : 6 ≤ B)
    (mark : Site d → Bool) (M : ℕ)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hlen : 1 + B/3 ≤ q.length)
    (cap : TripleTrailMarkCap V.sites
      (tileLower anchor B (latticeCellIndex anchor B (q.site 0))) B M mark) :
    (Finset.univ.filter fun j : Fin (B/3) => mark (q.site (1+(j.val+1))) = true).card ≤ M := by
  let n := B/3
  let idx (j : Fin (n+1)) : Fin ((V.alternating ω core).length e) :=
    ⟨q.start+1+j.val, by have hj := j.isLt; have hw := q.within; omega⟩
  choose a ha using fun j : Fin (n+1) =>
    V.route_interior_port ω core e (idx j) (by dsimp [idx]; omega)
  have hsite (j : Fin (n+1)) : (a j).1.val = q.site (1+j.val) := by
    have he := congrArg V.dartSite (ha j)
    simpa [RouteSection.site,route,idx,Nat.add_assoc,dartSite] using he.symm
  have hstep (j : Fin n) : (a j.succ).state = step ω (a j.castSucc).state := by
    have hh : q.start+1+j.val+1 < (V.alternating ω core).length e := by
      simpa [idx,Nat.add_assoc] using (idx j.succ).isLt
    exact route_state_step e (q.start+1+j.val) hh (ha j.castSucc)
      (by simpa [idx,Nat.add_assoc] using ha j.succ)
  have horbit (j : Fin (n+1)) : stateAt ω (a 0).state j.val = (a j).state := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [Fin.val_succ,stateAt_succ]
      change step ω (stateAt ω (a 0).state j.castSucc.val) = (a j.succ).state
      rw [ih, ← hstep j]
  have hstate (j k : Fin (n+1)) (h : (a j).state = (a k).state) : j = k := by
    have he : a j = a k := by
      refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : State d => x.2) h)
    have eidx := V.route_injective ω core e ((ha j).trans (by rw [he, ← ha k]))
    exact Fin.ext (by have hval := congrArg Fin.val eidx; dsimp [idx] at hval; omega)
  have hsimple : Function.Injective (fun j : Fin (n+1) => physicalBond (a j).state) := by
    intro j k hk
    rcases physicalBond_eq_iff.mp hk with he | he
    · exact (hstate _ _ he).symm
    · exfalso
      apply stateAtInt_ne_reverse ω (stateAt ω (a 0).state j.val) ((k.val : ℤ) - j.val)
      change stateAtInt ω (stateAtInt ω (a 0).state (j.val : ℤ)) _ =
        reverseState (stateAt ω (a 0).state j.val)
      rw [stateAtInt_add, show (k.val : ℤ) - j.val + j.val = k.val by ring]
      change stateAt ω (a 0).state k.val = reverseState (stateAt ω (a 0).state j.val)
      rw [horbit k, horbit j]
      exact he
  have hmove (j : Fin n) : (a j.succ).1.val =
      (a j.castSucc).1.val + (a j.castSucc).2.displacement := congrArg Prod.fst (hstep j)
  have hstraight (j : Fin n) (hj : mark (a j.succ).1.val = false) :
      (a j.succ).2 = (a j.castSucc).2 := by
    have he := congrArg Prod.snd (hstep j)
    change (a j.succ).2 = ω ((a j.castSucc).1.val + (a j.castSucc).2.displacement)
      (a j.castSucc).2.opposite at he
    rw [← hmove j, blank _ hj] at he
    exact he.trans (Port.opposite_opposite _)
  have hd (i : Fin d) (j : ℕ) :
      q.site 0 i - (j : ℤ) ≤ q.site j i ∧ q.site j i ≤ q.site 0 i + (j : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := V.jumpSite_step_bounds ω core e i (q.start+j)
      change q.site j i - 1 ≤ q.site (j+1) i ∧ q.site (j+1) i ≤ q.site j i + 1 at h
      push_cast
      exact ⟨by linarith [ih.1,h.1],by linarith [ih.2,h.2]⟩
  have hclip (j : Fin (n+1)) :
      InClippedTriple V.sites (tileLower anchor B (latticeCellIndex anchor B (q.site 0)))
        (a j).1.val B := by
    refine ⟨(a j).1.property, fun i => ?_⟩
    rw [hsite]
    have hcell : tileLower anchor B (latticeCellIndex anchor B (q.site 0)) i ≤ q.site 0 i ∧
        q.site 0 i ≤ tileLower anchor B (latticeCellIndex anchor B (q.site 0)) i + B - 1 := by
      have hpos : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
      have hl := Int.ediv_mul_le (q.site 0 i - anchor i) hpos.ne'
      have hr := Int.lt_ediv_add_one_mul_self (q.site 0 i - anchor i) hpos
      unfold tileLower latticeCellIndex
      rw [add_mul, one_mul] at hr
      omega
    have hj : 1+j.val ≤ B := by have hh := j.isLt; dsimp [n] at hh; omega
    have hj' : ((1+j.val : ℕ) : ℤ) ≤ B := by exact_mod_cast hj
    have hbds := hd i (1+j.val)
    exact ⟨by linarith [hcell.1,hbds.1],by linarith [hcell.2,hbds.2]⟩
  simpa only [PortAt.state,hsite,Fin.val_succ] using
    cap n (by dsimp [n]; omega) ⟨fun j => (a j).state,hmove,hsimple⟩ hclip hstraight

end LorentzMirror.Moments.CutVolume
