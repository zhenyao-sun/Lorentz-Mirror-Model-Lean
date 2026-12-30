import LorentzMirror.Escape.Retention.ActivityMask

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- The oriented bonds sampled along a physical coordinate line. -/
def lineBond {d : ℕ} (origin : Site d) (dir : Port d) (t : ℕ) : State d :=
  (origin + (t : ℤ) • dir.displacement,dir)

theorem lineBond_step {d : ℕ} (ω : Environment d) (origin : Site d) (dir : Port d) (t : ℕ)
    (hblank : ω (lineBond origin dir (t+1)).1 = Matching.straight d) :
    step ω (lineBond origin dir t) = lineBond origin dir (t+1) := by
  have hx : (lineBond origin dir t).1 + dir.displacement = (lineBond origin dir (t+1)).1 := by
    funext i
    simp [lineBond,add_mul,add_assoc]
  change ((lineBond origin dir t).1 + dir.displacement,
      ω ((lineBond origin dir t).1 + dir.displacement) dir.opposite) =
    ((lineBond origin dir (t+1)).1,dir)
  rw [hx,hblank]
  simp [Matching.straight]

/-- Along a blank stretch, activity is constant up to the end just
before the next mark. -/
theorem active_lineBond_iff {d : ℕ} (ω : Environment d) (kept : Set (PhysicalBond d))
    (hk : kept.Finite) (origin : Site d) (dir : Port d) (lo k : ℕ)
    (hblank : ∀ t, lo < t → t ≤ lo+k → ω (lineBond origin dir t).1 = Matching.straight d) :
    Active ω kept (lineBond origin dir (lo+k)) ↔ Active ω kept (lineBond origin dir lo) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := hblank (lo+k+1) (by omega) (by omega)
    change Active ω kept (lineBond origin dir (lo+k+1)) ↔ _
    rw [← lineBond_step ω origin dir (lo+k) hh,active_step_iff ω hk]
    exact ih (fun t ha hb => hblank t ha (by omega))

/-- An incomplete unflagged row has at least as many inactive
oriented bonds as the spacing between the nearest marks or endpoints. -/
theorem incompleteLine_card_ge {d : ℕ} (ω : Environment d) (kept : Set (PhysicalBond d))
    (hk : kept.Finite) (origin : Site d) (dir : Port d) {B r q : ℕ} (hq : q < B)
    (marks : Finset ℕ) (hzero : 0 ∈ marks) (hB : B ∈ marks)
    (hspacing : ∀ a ∈ marks, ∀ b ∈ marks, a < b → r ≤ b-a)
    (hblank : ∀ t, t < B → t ∉ marks → ω (lineBond origin dir t).1 = Matching.straight d)
    (hinactive : ¬Active ω kept (lineBond origin dir q)) :
    r ≤ ((Finset.range B).filter fun t => ¬Active ω kept (lineBond origin dir t)).card := by
  let left := marks.filter (fun t => t ≤ q)
  let right := marks.filter (fun t => q < t ∧ t ≤ B)
  have hleft : left.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨hzero,Nat.zero_le _⟩⟩
  have hright : right.Nonempty := ⟨B,Finset.mem_filter.mpr ⟨hB,hq,le_rfl⟩⟩
  let a := left.max' hleft
  let b := right.min' hright
  have ha := Finset.mem_filter.mp (Finset.max'_mem left hleft)
  have hb := Finset.mem_filter.mp (Finset.min'_mem right hright)
  have hclear (t : ℕ) (hat : a < t) (htb : t < b) : t ∉ marks := by
    intro hm
    by_cases ht : t ≤ q
    · exact (not_le_of_gt hat) (Finset.le_max' left _ (Finset.mem_filter.mpr ⟨hm,ht⟩))
    · exact (not_le_of_gt htb) (Finset.min'_le right _ (Finset.mem_filter.mpr ⟨hm,by omega,by omega⟩))
  have he (t : ℕ) (hat : a ≤ t) (htb : t < b) :
      Active ω kept (lineBond origin dir t) ↔ Active ω kept (lineBond origin dir a) := by
    have ht : a+(t-a)=t := Nat.add_sub_of_le hat
    have h := active_lineBond_iff ω kept hk origin dir a (t-a)
      (fun j haj hj => hblank j (by omega) (hclear j haj (by omega)))
    simpa only [ht] using h
  have hna : ¬Active ω kept (lineBond origin dir a) :=
    fun h => hinactive ((he q ha.2 hb.2.1).mpr h)
  have hsub : Finset.Ico a b ⊆ (Finset.range B).filter
      (fun t => ¬Active ω kept (lineBond origin dir t)) := by
    intro t ht
    obtain ⟨hat,htb⟩ := Finset.mem_Ico.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (htb.trans_le hb.2.2),
      fun h => hna ((he t hat htb).mp h)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  exact (hspacing a ha.1 b hb.1 (ha.2.trans_lt hb.2.1)).trans hcard

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Distinct transverse row labels and distinct positions on a row
give distinct incoming states in one specified positive direction. -/
theorem lineBond_family_injective {d : ℕ} (axis : Fin d) (start : ℤ) :
    Function.Injective (fun q : {x : Site d // x axis = start} × ℕ =>
      lineBond q.1.val (axis,true) q.2) := by
  intro x y h
  have hs := congrArg Prod.fst h
  have ht : x.2 = y.2 := by
    have he := congrFun hs axis
    simp [lineBond,Port.displacement,x.1.property,y.1.property] at he
    exact he
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) ht
  have hi := congrFun hs i
  simpa [lineBond,ht] using hi

/-- Sum the deterministic incomplete-row bound over a family of
parallel rows. The cardinality on the right counts physical states,
not just coordinate witnesses. -/
theorem incompleteLines_card_ge {d : ℕ} (ω : Environment d) (kept : Set (PhysicalBond d))
    (axis : Fin d) (start : ℤ) (rows : Finset {x : Site d // x axis = start}) (B r : ℕ)
    (hrow : ∀ x ∈ rows, r ≤ ((Finset.range B).filter
      fun t => ¬Active ω kept (lineBond x.val (axis,true) t)).card) :
    rows.card * r ≤ (rows.biUnion fun x => ((Finset.range B).filter
      (fun t => ¬Active ω kept (lineBond x.val (axis,true) t))).image
      (fun t => lineBond x.val (axis,true) t)).card := by
  let activeFailure (x : {x : Site d // x axis = start}) :=
    (Finset.range B).filter (fun t => ¬Active ω kept (lineBond x.val (axis,true) t))
  let states (x : {x : Site d // x axis = start}) :=
    (activeFailure x).image (fun t => lineBond x.val (axis,true) t)
  have hinj := lineBond_family_injective axis start
  have hd : (rows : Set {x : Site d // x axis = start}).PairwiseDisjoint states := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro q hx hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    exact hxy (congrArg Prod.fst (hinj (a₁ := (x,a)) (a₂ := (y,b)) (ha.trans hb.symm)))
  change rows.card * r ≤ (rows.biUnion states).card
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _ ∈ rows, r := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      change r ≤ ((activeFailure x).image _).card
      have hi : Function.Injective (fun t => lineBond x.val (axis,true) t) := fun a b he =>
        congrArg Prod.snd (hinj (a₁ := (x,a)) (a₂ := (x,b)) he)
      rw [Finset.card_image_of_injective _ hi]
      exact hrow x hx

end LorentzMirror.Retention
