import LorentzMirror.Escape.Retention.ClippedUnionSurvival

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}

/-- The box label is part of the incoming state. A live exterior
link may connect two different boxes, even if their faces touch. -/
structure ClippedUnionExterior (lower : I → Site d) (positive : I → Fin d → Bool) where
  link : ((Σ j, ClippedGrid (width j)) × Port d) →
    Option ((Σ j, ClippedGrid (width j)) × Port d)
  unique : ∀ {a b z}, link a = some z → link b = some z → a = b
  target_boundary : ∀ {a z}, link a = some z →
    ClippedBoundary (lower z.1.1) (positive z.1.1) (z.1.2,z.2)

namespace ClippedUnionExterior

variable {lower : I → Site d} {positive : I → Fin d → Bool}
    (report : ClippedUnionExterior (width := width) lower positive)

private def internal (a : (Σ j, ClippedGrid (width j)) × Port d) : Prop :=
  ∃ y : ClippedGrid (width a.1.1), clippedSite (lower a.1.1) (positive a.1.1) y =
    clippedSite (lower a.1.1) (positive a.1.1) a.1.2 +
      (clippedPort (positive a.1.1) a.2).displacement

private noncomputable def stepLink (a : (Σ j, ClippedGrid (width j)) × Port d) :
    Option ((Σ j, ClippedGrid (width j)) × Port d) :=
  if h : internal (lower := lower) (positive := positive) a
  then some (⟨a.1.1,h.choose⟩,a.2.opposite) else report.link a

omit [Fintype I] in
private theorem internal_target {a : (Σ j, ClippedGrid (width j)) × Port d}
    (h : internal (lower := lower) (positive := positive) a) :
    ¬ClippedBoundary (lower a.1.1) (positive a.1.1) (h.choose,a.2.opposite) := by
  intro hh
  apply hh
  refine ⟨a.1.2,?_⟩
  change clippedSite (lower a.1.1) (positive a.1.1) a.1.2 =
    clippedSite (lower a.1.1) (positive a.1.1) h.choose +
      (clippedPort (positive a.1.1) a.2.opposite).displacement
  rw [clippedPort_opposite,Port.displacement_opposite,h.choose_spec,add_neg_cancel_right]

/-- Fill in the physical nearest-neighbor links at interior ports
and use the exterior pairing only at ports pointing outside. -/
noncomputable def exteriorLinks : ExteriorLinks (Σ j, ClippedGrid (width j)) d where
  move := report.stepLink
  injective_on_live := by
    intro a b z ha hb
    unfold stepLink at ha hb
    split at ha
    · rename_i hai
      have he := Option.some.inj ha
      have hz : ¬ClippedBoundary (lower z.1.1) (positive z.1.1) (z.1.2,z.2) := by
        rw [← he]
        exact internal_target hai
      split at hb
      · rename_i hbi
        have hf := Option.some.inj hb
        have hj : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) (he.trans hf.symm)
        have hd : a.2 = b.2 := by
          have hp := congrArg (fun x => x.2.opposite) (he.trans hf.symm)
          simpa using hp
        rcases a with ⟨⟨j,x⟩,v⟩
        rcases b with ⟨⟨k,y⟩,w⟩
        dsimp only at hj hd
        subst k
        subst w
        have hs : hai.choose = hbi.choose :=
          eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst (he.trans hf.symm))).2
        have hsite := congrArg (clippedSite (lower j) (positive j)) hs
        rw [hai.choose_spec,hbi.choose_spec] at hsite
        have hxy := clippedSite_injective (lower j) (positive j) (add_right_cancel hsite)
        exact congrArg (fun t => ((⟨j,t⟩ : Σ j, ClippedGrid (width j)),v)) hxy
      · exact (hz (report.target_boundary hb)).elim
    · split at hb
      · rename_i hbi
        have he := Option.some.inj hb
        have hz : ¬ClippedBoundary (lower z.1.1) (positive z.1.1) (z.1.2,z.2) := by
          rw [← he]
          exact internal_target hbi
        exact (hz (report.target_boundary ha)).elim
      · exact report.unique ha hb

/-- An actual step either moves to the physical nearest neighbor in
the same box or reads an exterior link at an outward boundary port. -/
theorem exteriorLinks_physical_or_boundary
    {a y : (Σ j, ClippedGrid (width j)) × Port d}
    (h : report.exteriorLinks.move a = some y) :
    (y.1.1 = a.1.1 ∧
      clippedSite (lower y.1.1) (positive y.1.1) y.1.2 =
        clippedSite (lower a.1.1) (positive a.1.1) a.1.2 +
          (clippedPort (positive a.1.1) a.2).displacement ∧ y.2 = a.2.opposite) ∨
    (ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2) ∧ report.link a = some y) := by
  change report.stepLink a = some y at h
  unfold stepLink at h
  split at h
  · rename_i hi
    have he := Option.some.inj h
    subst y
    exact Or.inl ⟨rfl,hi.choose_spec,rfl⟩
  · rename_i hn
    exact Or.inr ⟨hn,h⟩

/-- At a boundary port, the filled link is exactly the exterior report. -/
theorem exteriorLinks_move_boundary
    (a : (Σ j, ClippedGrid (width j)) × Port d)
    (ha : ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)) :
    report.exteriorLinks.move a = report.link a := by
  change report.stepLink a = _
  exact dite_eq_right ha

/-- At a physical nearest neighbor in the same box, the filled link
is the corresponding incoming port of that neighbor. -/
theorem exteriorLinks_move_same_box (j : I) (x y : ClippedGrid (width j)) (v : Port d)
    (hy : clippedSite (lower j) (positive j) y =
      clippedSite (lower j) (positive j) x + (clippedPort (positive j) v).displacement) :
    report.exteriorLinks.move (⟨j,x⟩,v) = some (⟨j,y⟩,v.opposite) := by
  let a : (Σ j, ClippedGrid (width j)) × Port d := (⟨j,x⟩,v)
  have h : internal (lower := lower) (positive := positive) a := ⟨y,hy⟩
  change report.stepLink a = _
  rw [stepLink,dite_eq_left h]
  have he := clippedSite_injective (lower j) (positive j) (h.choose_spec.trans hy.symm)
  exact congrArg (fun z => some ((⟨j,z⟩ : Σ j, ClippedGrid (width j)),v.opposite)) he

theorem exteriorLinks_internal : report.exteriorLinks.UnionInteriorSteps := by
  intro j i x hi
  let y := Function.update x i ⟨(x i).val+1,hi⟩
  have hy := clippedSite_positive_step (lower j) (positive j) i x hi
  have h : internal (lower := lower) (positive := positive) (⟨j,x⟩,(i,true)) := ⟨y,hy⟩
  change report.stepLink (⟨j,x⟩,(i,true)) = some (⟨j,y⟩,(i,false))
  rw [stepLink,dite_eq_left h]
  have hz := clippedSite_injective (lower j) (positive j) (h.choose_spec.trans hy.symm)
  exact congrArg (fun t => some ((⟨j,t⟩ : Σ j, ClippedGrid (width j)),(i,false))) hz

omit [Fintype I] in
theorem clippedSite_negative_step (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (hx : 0 < (x i).val) :
    clippedSite (lower j) (positive j) (Function.update x i ⟨(x i).val-1,by have := (x i).isLt; omega⟩) =
      clippedSite (lower j) (positive j) x + (clippedPort (positive j) (i,false)).displacement := by
  let k : Fin (width j i) := ⟨(x i).val-1,by have := (x i).isLt; omega⟩
  let y := Function.update x i k
  have hnext : (y i).val+1 < width j i := by
    have hy : (y i).val = (x i).val-1 := by simp [y,k]
    have := (x i).isLt
    omega
  have he : Function.update y i ⟨(y i).val+1,hnext⟩ = x := by
    funext l
    by_cases hl : l = i
    · subst l
      apply Fin.ext
      simp [y,k]
      omega
    · simp [y,Function.update_of_ne hl]
  have hstep := clippedSite_positive_step (lower j) (positive j) i y hnext
  rw [he] at hstep
  have hop : (clippedPort (positive j) (i,false)).displacement =
      -(clippedPort (positive j) (i,true)).displacement := by
    change (clippedPort (positive j) (Port.opposite (i,true))).displacement = _
    rw [clippedPort_opposite,Port.displacement_opposite]
  change clippedSite (lower j) (positive j) y =
    clippedSite (lower j) (positive j) x + (clippedPort (positive j) (i,false)).displacement
  rw [hstep,hop,add_neg_cancel_right]

/-- A negative interior step is physical, just as a positive one. -/
theorem exteriorLinks_internal_negative (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (hx : 0 < (x i).val) :
    report.exteriorLinks.move (⟨j,x⟩,(i,false)) =
      some (⟨j,Function.update x i ⟨(x i).val-1,by have := (x i).isLt; omega⟩⟩,(i,true)) := by
  let y := Function.update x i ⟨(x i).val-1,by have := (x i).isLt; omega⟩
  have hy := clippedSite_negative_step (lower := lower) (positive := positive) j i x hx
  change report.stepLink (⟨j,x⟩,(i,false)) = some (⟨j,y⟩,(i,true))
  have h : internal (lower := lower) (positive := positive) (⟨j,x⟩,(i,false)) := ⟨y,hy⟩
  rw [stepLink,dite_eq_left h]
  have hz := clippedSite_injective (lower j) (positive j) (h.choose_spec.trans hy.symm)
  exact congrArg (fun t => some ((⟨j,t⟩ : Σ j, ClippedGrid (width j)),(i,true))) hz

/-- Advance through the prescribed exterior without changing the
velocity at the current site. The stored outward port at the
destination is reversed to recover its incoming velocity. -/
noncomputable def straightNext (a : (Σ j, ClippedGrid (width j)) × Port d) :
    Option ((Σ j, ClippedGrid (width j)) × Port d) :=
  (report.exteriorLinks.move a).map fun b => (b.1,b.2.opposite)

private def directedIndex {N : ℕ} (sign : Bool) (k : Fin N) : Fin N :=
  if sign then k else ⟨N-1-k.val,by have := k.isLt; omega⟩

/-- A signed row specified by its other coordinates and distance
from its entrance. -/
def flightState (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (k : Fin (width j i)) :
    (Σ j, ClippedGrid (width j)) × Port d :=
  (⟨j,Function.update x i (directedIndex sign k)⟩,(i,sign))

theorem straightNext_flightState (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool)
    (k : Fin (width j i)) (hk : k.val+1 < width j i) :
    report.straightNext (flightState j i x sign k) =
      some (flightState j i x sign ⟨k.val+1,hk⟩) := by
  cases sign
  · let y := Function.update x i (directedIndex false k)
    have hy : (y i).val = width j i-1-k.val := by simp [y,directedIndex]
    have hpos : 0 < (y i).val := by omega
    have h := report.exteriorLinks_internal_negative j i y hpos
    change (report.exteriorLinks.move (⟨j,y⟩,(i,false))).map (fun b => (b.1,b.2.opposite)) = _
    rw [h]
    have he : (⟨(y i).val-1,by have := (y i).isLt; omega⟩ : Fin (width j i)) =
        directedIndex false ⟨k.val+1,hk⟩ := by
      apply Fin.ext
      change (y i).val-1 = width j i-1-(k.val+1)
      omega
    rw [he]
    simp [y,flightState,Function.update_idem,Port.opposite]
  · let y := Function.update x i k
    have hy : (y i).val = k.val := by simp [y]
    have hpos : (y i).val+1 < width j i := by omega
    have h := report.exteriorLinks_internal j i y hpos
    change (report.exteriorLinks.move (⟨j,y⟩,(i,true))).map (fun b => (b.1,b.2.opposite)) = _
    rw [h]
    have he : (⟨(y i).val+1,hpos⟩ : Fin (width j i)) = ⟨k.val+1,hk⟩ := by
      apply Fin.ext
      change (y i).val+1 = k.val+1
      rw [hy]
    rw [he]
    simp [y,flightState,directedIndex,Function.update_idem,Port.opposite]

/-- One whole monotone intrabox fragment, with the true cross-box
transport in force. From its entrance every state before the
opposite endpoint lies on this one physical row. -/
theorem straightNext_iterate_flightState (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (h : 0 < width j i) (n : ℕ) (hn : n < width j i) :
    (fun a => a.bind report.straightNext)^[n] (some (flightState j i x sign ⟨0,h⟩)) =
      some (flightState j i x sign ⟨n,hn⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < width j i := by omega
    rw [Function.iterate_succ_apply',ih hn']
    exact report.straightNext_flightState j i x sign ⟨n,hn'⟩ hn

omit [Fintype I] in
theorem flightState_injective (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool) :
    Function.Injective (flightState j i x sign) := by
  intro a b h
  have hσ := congrArg Prod.fst h
  have hh : Function.update x i (directedIndex sign a) = Function.update x i (directedIndex sign b) :=
    eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
  have hi : directedIndex sign a = directedIndex sign b := by simpa using congrFun hh i
  apply Fin.ext
  have he := congrArg Fin.val hi
  cases sign <;> simp [directedIndex] at he <;> omega

/-- Straight continuation from an arbitrary intrarow index. -/
theorem straightNext_iterate_from_flightState (j : I) (i : Fin d)
    (x : ClippedGrid (width j)) (sign : Bool) (k : Fin (width j i))
    (n : ℕ) (hn : k.val+n < width j i) :
    (fun a => a.bind report.straightNext)^[n] (some (flightState j i x sign k)) =
      some (flightState j i x sign ⟨k.val+n,hn⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact report.straightNext_flightState j i x sign ⟨k.val+n,by omega⟩ hn

theorem velocity_eq_flightState (a : (Σ j, ClippedGrid (width j)) × Port d) :
    ∃ k : Fin (width a.1.1 a.2.1), flightState a.1.1 a.2.1 a.1.2 a.2.2 k = a := by
  obtain ⟨⟨j,x⟩,⟨i,s⟩⟩ := a
  let k := directedIndex s (x i)
  have hk : directedIndex s k = x i := by
    cases s
    · apply Fin.ext
      change width j i-1-(width j i-1-(x i).val) = (x i).val
      have := (x i).isLt
      omega
    · rfl
  exact ⟨k,by simp [flightState,hk]⟩

/-- The last index of a signed row is a physical outward port. -/
theorem flightState_boundary_of_end (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (k : Fin (width j i)) (hk : k.val+1 = width j i) :
    ClippedBoundary (lower j) (positive j) ((flightState j i x sign k).1.2,(i,sign)) := by
  cases sign with
  | false =>
      refine clippedBoundary_at_first (lower j) (positive j) i _ ?_
      change (((Function.update x i (directedIndex false k)) i).val) = 0
      simp [directedIndex]
      omega
  | true =>
      refine clippedBoundary_at_last (lower j) (positive j) i _ ?_
      change (((Function.update x i (directedIndex true k)) i).val)+1 = width j i
      simpa [directedIndex] using hk

/-- The straight departure at the end of a signed row reads the
actual exterior link, with its boundary port reversed on arrival. -/
theorem straightNext_at_flight_end (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (k : Fin (width j i)) (hk : k.val+1 = width j i) :
    report.straightNext (flightState j i x sign k) =
      (report.link (flightState j i x sign k)).map fun y => (y.1,y.2.opposite) := by
  unfold straightNext exteriorLinks stepLink
  congr 1
  exact dite_eq_right (flightState_boundary_of_end (lower := lower) (positive := positive) j i x sign k hk)

/-- A live exterior arrival starts at distance zero on its new row.
The inward velocity is the reverse of the recorded boundary port. -/
theorem exteriorArrival_starts_flight
    {a : (Σ j, ClippedGrid (width j)) × Port d}
    {j : I} {x : ClippedGrid (width j)} {i : Fin d} {sign : Bool}
    (h : report.link a = some (⟨j,x⟩,(i,sign))) :
    (⟨j,x⟩,(i,!sign)) =
      flightState j i x (!sign) ⟨0,(x i).isLt.pos⟩ := by
  have hb := report.target_boundary h
  cases sign
  · have hz : (x i).val = 0 := by
      by_contra! hpos
      exact hb ⟨_,clippedSite_negative_step (lower := lower) (positive := positive) j i x
        (Nat.pos_of_ne_zero hpos)⟩
    have he : (⟨0,(x i).isLt.pos⟩ : Fin (width j i)) = x i := Fin.ext hz.symm
    simp [flightState,directedIndex,he]
  · have hlast : (x i).val+1 = width j i := by
      by_contra! hlast
      have hi : (x i).val+1 < width j i := by have := (x i).isLt; omega
      exact hb ⟨_,clippedSite_positive_step (lower j) (positive j) i x hi⟩
    have he : directedIndex false (⟨0,(x i).isLt.pos⟩ : Fin (width j i)) = x i := by
      apply Fin.ext
      change width j i-1-0 = (x i).val
      omega
    simp [flightState,he]

/-- After a live exterior arrival, another exterior departure
requires traversing the destination row. In particular a cutoff
shorter than that row cannot contain another exterior departure. -/
theorem exteriorArrival_no_exit_before_row_end
    {a : (Σ j, ClippedGrid (width j)) × Port d}
    {j : I} {x : ClippedGrid (width j)} {i : Fin d} {sign : Bool}
    (h : report.link a = some (⟨j,x⟩,(i,sign))) (t : ℕ) (ht : t+1 < width j i) :
    let start : (Σ j, ClippedGrid (width j)) × Port d := (⟨j,x⟩,(i,!sign))
    (fun a => a.bind report.straightNext)^[t+1] (some start) =
      some (flightState j i x (!sign) ⟨t+1,ht⟩) := by
  intro start
  rw [show start = flightState j i x (!sign) ⟨0,(x i).isLt.pos⟩ from
    report.exteriorArrival_starts_flight h]
  exact report.straightNext_iterate_flightState j i x (!sign) (x i).isLt.pos (t+1) ht

omit [Fintype I] in
private theorem flightState_internal (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (sign : Bool) (t : Fin (width j i)) (ht : t.val+1 < width j i) :
    internal (lower := lower) (positive := positive) (flightState j i x sign t) := by
  cases sign
  · let y := Function.update x i (directedIndex false t)
    have hy : (y i).val = width j i-1-t.val := by simp [y,directedIndex]
    have hpos : 0 < (y i).val := by omega
    exact ⟨_,clippedSite_negative_step (lower := lower) (positive := positive) j i y hpos⟩
  · let y := Function.update x i t
    have hy : (y i).val = t.val := by simp [y]
    have hpos : (y i).val+1 < width j i := by omega
    exact ⟨_,clippedSite_positive_step (lower j) (positive j) i y hpos⟩

/-- A boundary departure on a directed row is its last index. -/
theorem flightState_boundary_index (j : I) (i : Fin d) (x : ClippedGrid (width j))
    (s : Bool) (k : Fin (width j i))
    (h : ClippedBoundary (lower j) (positive j) ((flightState j i x s k).1.2,(i,s))) :
    k.val+1 = width j i := by
  by_contra! hn
  have hk : k.val+1 < width j i := by omega
  exact h (flightState_internal (lower := lower) (positive := positive) j i x s k hk)

/-- The two parallel pieces of a short same-box continuation do
not repeat a site when the exterior pairs distinct ports. A
same-row reentry must be at its opposite endpoint. -/
theorem sameBox_parallel_flight_no_repeat (j : I) (i : Fin d) (x y : ClippedGrid (width j))
    (sign returnSign : Bool) (k first second last : Fin (width j i))
    (hlast : last.val+1 = width j i) (hfirst : k ≤ first) (hsecond : second < k)
    (h : report.link (flightState j i x sign last) = some (⟨j,y⟩,(i,returnSign)))
    (hne : report.link (flightState j i x sign last) ≠ some (flightState j i x sign last)) :
    clippedSite (lower j) (positive j) (flightState j i x sign first).1.2 ≠
      clippedSite (lower j) (positive j) (flightState j i y (!returnSign) second).1.2 := by
  intro he
  have hs := clippedSite_injective (lower j) (positive j) he
  have hortho (r : Fin d) (hr : r ≠ i) : x r = y r := by
    simpa only [flightState,Function.update_of_ne hr] using congrFun hs r
  have hop : returnSign ≠ sign := by
    intro ht
    subst returnSign
    let target : (Σ j, ClippedGrid (width j)) × Port d := (⟨j,y⟩,(i,sign))
    obtain ⟨v,hv⟩ := velocity_eq_flightState target
    change flightState j i y sign v = target at hv
    have hbd : ClippedBoundary (lower j) (positive j) (y,(i,sign)) := report.target_boundary h
    have hvbd : ClippedBoundary (lower j) (positive j)
        ((flightState j i y sign v).1.2,(i,sign)) := by
      have hy : (flightState j i y sign v).1.2 = y := by
        have hb := (Sigma.mk.inj_iff.mp (congrArg Prod.fst hv)).2
        exact eq_of_heq hb
      rw [hy]
      exact hbd
    have hvend := flightState_boundary_index (lower := lower) (positive := positive) j i y sign v hvbd
    have hvlast : v = last := Fin.ext (by omega)
    rw [hvlast] at hv
    have hsame : flightState j i x sign last = flightState j i y sign last := by
      have hupdate : Function.update x i (directedIndex sign last) =
          Function.update y i (directedIndex sign last) := by
        funext r
        by_cases hr : r = i
        · subst r
          simp
        · simpa only [Function.update_of_ne hr] using hortho r hr
      exact congrArg (fun z => ((⟨j,z⟩ : Σ j, ClippedGrid (width j)),(i,sign))) hupdate
    exact hne (h.trans (congrArg some (hsame.trans hv)).symm)
  have heq : (!returnSign) = sign := by cases returnSign <;> cases sign <;> simp_all
  rw [heq] at hs
  have hi : directedIndex sign first = directedIndex sign second := by
    simpa only [flightState,Function.update_self] using congrFun hs i
  have hval := congrArg Fin.val hi
  have hfs : first.val < width j i := first.isLt
  have hss : second.val < width j i := second.isLt
  have hfk : k.val ≤ first.val := hfirst
  have hsk : second.val < k.val := hsecond
  cases sign <;> simp [directedIndex] at hval <;> omega

/-- If a second live exterior departure follows a live arrival
without turning, it cannot occur before the last site of the
destination row. Here the second step is tested on the actual
straight continuation, including any prescribed exterior links. -/
theorem exteriorArrival_earliest_boundary
    {a : (Σ j, ClippedGrid (width j)) × Port d}
    {j : I} {x : ClippedGrid (width j)} {i : Fin d} {sign : Bool}
    (h : report.link a = some (⟨j,x⟩,(i,sign))) (t : ℕ)
    {b : (Σ j, ClippedGrid (width j)) × Port d}
    (hb : (fun a => a.bind report.straightNext)^[t] (some (⟨j,x⟩,(i,!sign))) = some b)
    (hout : ClippedBoundary (lower b.1.1) (positive b.1.1) (b.1.2,b.2)) :
    width j i ≤ t+1 := by
  by_contra! ht
  have ht' : t < width j i := by omega
  rw [report.exteriorArrival_starts_flight h,
    report.straightNext_iterate_flightState j i x (!sign) (x i).isLt.pos t ht'] at hb
  have he := Option.some.inj hb
  subst b
  exact hout (flightState_internal (lower := lower) (positive := positive) j i x (!sign) ⟨t,ht'⟩ ht)

omit [Fintype I] in
theorem exteriorLinks_kills {a : (Σ j, ClippedGrid (width j)) × Port d}
    (ha : ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2))
    (hl : report.link a = none) : report.exteriorLinks.move a = none := by
  change report.stepLink a = none
  have h : ¬internal (lower := lower) (positive := positive) a := ha
  rw [stepLink,dite_eq_right h,hl]

/-- A killed exterior link on any signed physical face certifies the
corresponding armed row without changing the physical site chart. -/
def signedArmedRows (axis : I → Fin d) (sign : I → Bool) (z : ∀ j, Fin (width j (axis j)))
    (rows : ∀ j, Finset (ClippedGrid (width j))) (hne : ∀ j, (rows j).Nonempty)
    (hrows : ∀ j, ∀ x ∈ rows j, x (axis j) = z j)
    (hkill : ∀ j, ∀ x ∈ rows j, ∀ k : Fin (width j (axis j)), k.val+1 = width j (axis j) →
      report.link (⟨j,Function.update x (axis j) (signedClippedRowIndex (sign j) _ k)⟩,
        (axis j,sign j)) = none) :
    report.exteriorLinks.UnionArmedRows where
  axis := axis
  sign := sign
  coordinate := z
  rows := rows
  nonempty := hne
  representative := hrows
  step j x _ k hk := by
    cases hs : sign j
    · simp only [hs,signedClippedRowIndex,if_false,Fin.revPerm_apply,Bool.not_false]
      have hj : 0 < ((Function.update x (axis j) k.rev) (axis j)).val := by
        simp [Fin.val_rev]
        omega
      have he := report.exteriorLinks_internal_negative j (axis j) (Function.update x (axis j) k.rev) hj
      have eqIndex : (⟨((Function.update x (axis j) k.rev) (axis j)).val-1,
          by have := ((Function.update x (axis j) k.rev) (axis j)).isLt; omega⟩ :
          Fin (width j (axis j))) = (⟨k.val+1,hk⟩ : Fin (width j (axis j))).rev := by
        apply Fin.ext
        simp [Fin.val_rev]
        omega
      rw [eqIndex,Function.update_idem] at he
      exact he
    · simp only [hs,signedClippedRowIndex,if_true,Equiv.refl_apply,Bool.not_true]
      have hj : ((Function.update x (axis j) k) (axis j)).val+1 < width j (axis j) := by simpa using hk
      simpa [Function.update_idem] using report.exteriorLinks_internal j (axis j) (Function.update x (axis j) k) hj
  kill j x hx k hk := by
    apply report.exteriorLinks_kills ?_ (hkill j x hx k hk)
    cases hs : sign j
    · simp only [hs,signedClippedRowIndex,if_false,Fin.revPerm_apply]
      apply clippedBoundary_at_first (lower j) (positive j)
      simp [Fin.val_rev,hk]
    · simp only [hs,signedClippedRowIndex,if_true,Equiv.refl_apply]
      apply clippedBoundary_at_last (lower j) (positive j)
      simpa using hk

/-- The positive-face constructor retains its existing interface. -/
def armedRows (axis : I → Fin d) (z : ∀ j, Fin (width j (axis j)))
    (rows : ∀ j, Finset (ClippedGrid (width j))) (hne : ∀ j, (rows j).Nonempty)
    (hrows : ∀ j, ∀ x ∈ rows j, x (axis j) = z j)
    (hkill : ∀ j, ∀ x ∈ rows j, ∀ k : Fin (width j (axis j)), k.val+1 = width j (axis j) →
      report.link (⟨j,Function.update x (axis j) k⟩,(axis j,true)) = none) :
    report.exteriorLinks.UnionArmedRows :=
  report.signedArmedRows axis (fun _ => true) z rows hne hrows (by simpa [signedClippedRowIndex] using hkill)

/-- Fixed-exterior clipped survival in the physical union, including
all cross-box paths in the prescribed exterior. -/
theorem survival_at_scale (B : ℕ) (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (hd : 2 ≤ d) (p κ : ℝ) (hp : p ∈ Set.Icc 0 1) (hκ : 0 < κ)
    (hBp : 1 ≤ (B : ℝ)*p) (axis : I → Fin d) (z : ∀ j, Fin (width j (axis j)))
    (rows : ∀ j, Finset (ClippedGrid (width j))) (hne : ∀ j, (rows j).Nonempty)
    (hrows : ∀ j, ∀ x ∈ rows j, x (axis j) = z j)
    (hkill : ∀ j, ∀ x ∈ rows j, ∀ k : Fin (width j (axis j)), k.val+1 = width j (axis j) →
      report.link (⟨j,Function.update x (axis j) k⟩,(axis j,true)) = none)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (rows j).card)
    (m k : ℕ) (mass : (Σ j, ClippedGrid (width j)) × Port d → ℝ) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, mass x * (report.exteriorLinks.forwardApply p)^[2*m*k] (fun _ => 1) x) ≤
      countNorm mass * ((1/2 : ℝ)^k * Real.sqrt
        (Fintype.card ((Σ j, ClippedGrid (width j)) × Port d) : ℝ)) :=
  report.exteriorLinks.clippedUnion_survival_at_scale B hwidth hclip hd p κ hp hκ hBp
    report.exteriorLinks_internal (report.armedRows axis z rows hne hrows hkill) harms m k mass

end ClippedUnionExterior

end LorentzMirror.Retention
