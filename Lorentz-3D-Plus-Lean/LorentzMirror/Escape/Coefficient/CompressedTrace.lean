import LorentzMirror.Escape.Coefficient.CoordinateDeficit
import LorentzMirror.Escape.Coefficient.OpportunityCount
import LorentzMirror.Escape.Coefficient.TrailEars
import Mathlib.Data.Finset.Sort

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

/-- Use all marked vertices and every visit to the root site as separators.
The final time is included even for an unfinished window. -/
def separators (s : State d) (η : MarkedEnvironment d) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter
    (fun j => (walk s η j).1 = s.1 ∨ (answers s η j).1 = true ∨ j = N)

theorem zero_mem_separators (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    0 ∈ separators s η N := by
  simp only [separators, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, Or.inl ?_⟩
  rfl

theorem end_mem_separators (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    N ∈ separators s η N :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr (Or.inr rfl)⟩

/-- Every physical time strictly between consecutive separators is unmarked.
It therefore has the same direction as the initial separator. -/
theorem separator_velocity {s : State d} {η : MarkedEnvironment d} {N a b c : ℕ}
    (hη : ValidMarks η) (hb : b ∈ separators s η N)
    (hsep : ∀ k, a < k → k < b → k ∉ separators s η N) (hac : a ≤ c) (hcb : c < b) :
    (walk s η c).2 = (walk s η a).2 := by
  have hbN := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  induction c, hac using Nat.le_induction with
  | base => rfl
  | succ c hc ih =>
    have hblank : (answers s η (c+1)).1 = false := by
      cases he : (answers s η (c+1)).1
      · rfl
      · exact False.elim (hsep (c+1) (by omega) hcb
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr (Or.inl he)⟩))
    have he : walk s η (c+1) = step (matchingField η) (walk s η c) := stateAt_succ _ _ _
    have hs : (η (walk s η (c+1)).1).2 = Matching.straight d := hη _ hblank
    rw [he] at hs ⊢
    simp only [step, matchingField] at hs ⊢
    rw [hs]
    change (walk s η c).2.opposite.opposite = _
    rw [Port.opposite_opposite]
    exact ih (by omega)

/-- The displacement from a separator up to and including the next one
is one positive-length axis segment. -/
theorem separator_displacement {s : State d} {η : MarkedEnvironment d} {N a b : ℕ}
    (hη : ValidMarks η) (hb : b ∈ separators s η N) (hab : a < b)
    (hsep : ∀ k, a < k → k < b → k ∉ separators s η N) :
    (walk s η b).1 = (walk s η a).1 + (b-a) • (walk s η a).2.displacement := by
  obtain ⟨L,hL⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hab)
  have hB : b = a+L+1 := by omega
  have hv (k : ℕ) (hk : k ≤ L) :
      (walk s η (a+k)).2 = (walk s η a).2 :=
    separator_velocity hη hb hsep (by omega) (by omega)
  have hp := constant_axis_position (matchingField η) s a L
    (fun k hk => congrArg Prod.fst (hv k hk))
  change (walk s η (a+L)).1 = _ at hp
  rw [hB, show a+L+1-a = L+1 by omega, succ_nsmul]
  have hs : walk s η (a+L+1) = step (matchingField η) (walk s η (a+L)) := stateAt_succ _ _ _
  rw [hs]
  change (walk s η (a+L)).1 + (walk s η (a+L)).2.displacement = _
  rw [hp, hv L le_rfl, add_assoc]
  rfl

/-- A separator interval cannot skip any other separator site on its line,
including a marked site that is first reached at a later time. -/
theorem no_separator_interior {s : State d} {η : MarkedEnvironment d} {N a b c T : ℕ}
    (hb : b ∈ separators s η N) (hT : T ∈ separators s η N)
    (ha : a < c) (hc : c < b)
    (hsep : ∀ k, a < k → k < b → k ∉ separators s η N)
    (hret : (walk s η N).1 = s.1) :
    (walk s η c).1 ≠ (walk s η T).1 := by
  intro h
  have hcN : c ≤ N := hc.le.trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))
  apply hsep c ha hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  rcases (Finset.mem_filter.mp hT).2 with hroot | hmark | rfl
  · exact Or.inl (h.trans hroot)
  · exact Or.inr (Or.inl (by change (η (walk s η c).1).1 = true; rw [h]; exact hmark))
  · exact Or.inl (h.trans hret)

/-- Physical bond labels are injective before a first directed return, also
when comparing the two possible orientations of a bond. -/
theorem physicalBond_inj_before_return (ω : Environment d) (s : State d) (N : ℕ)
    (h : ∀ j, 0 < j → j < N → stateAt ω s j ≠ s) :
    Set.InjOn (fun j => physicalBond (stateAt ω s j)) (Finset.range N : Set ℕ) := by
  intro i hi j hj he
  change physicalBond (stateAt ω s i) = physicalBond (stateAt ω s j) at he
  rcases lt_trichotomy i j with hij | heq | hji
  · have hshift := LorentzMirror.Retention.stateAt_add ω s i (j-i)
    rw [show i+(j-i)=j by omega] at hshift
    rw [hshift, eq_comm] at he
    have hr := (LorentzMirror.Retention.physicalBond_stateAt_eq_iff _ _ _).mp he
    rw [← hshift] at hr
    exact False.elim (hij.ne ((stateAt_inj_before_return ω s N h) hi hj hr.symm))
  · exact heq
  · have hshift := LorentzMirror.Retention.stateAt_add ω s j (i-j)
    rw [show j+(i-j)=i by omega] at hshift
    rw [hshift] at he
    have hr := (LorentzMirror.Retention.physicalBond_stateAt_eq_iff _ _ _).mp he
    rw [← hshift] at hr
    exact False.elim (hji.ne ((stateAt_inj_before_return ω s N h) hj hi hr.symm))

/-- Number of segments in the trace cut at its separators. -/
def compressedLength (s : State d) (η : MarkedEnvironment d) (N : ℕ) : ℕ :=
  (separators s η N).card - 1

theorem separators_card (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    (separators s η N).card = compressedLength s η N + 1 := by
  unfold compressedLength
  have h := Finset.card_pos.mpr ⟨0,zero_mem_separators s η N⟩
  omega

noncomputable def compressedTimeEmb (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    Fin (compressedLength s η N + 1) ↪o ℕ :=
  (separators s η N).orderEmbOfFin (separators_card s η N)

noncomputable def compressedTime (s : State d) (η : MarkedEnvironment d) (N j : ℕ) : ℕ :=
  compressedTimeEmb s η N
    ⟨min j (compressedLength s η N), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem compressedTime_mem (s : State d) (η : MarkedEnvironment d) (N j : ℕ) :
    compressedTime s η N j ∈ separators s η N := Finset.orderEmbOfFin_mem _ _ _

theorem compressedTime_eq_index (s : State d) (η : MarkedEnvironment d) (N : ℕ) {j : ℕ}
    (hj : j ≤ compressedLength s η N) :
    compressedTime s η N j = compressedTimeEmb s η N ⟨j,Nat.lt_succ_of_le hj⟩ := by
  simp [compressedTime, Nat.min_eq_left hj]

theorem compressedTime_lt (s : State d) (η : MarkedEnvironment d) (N : ℕ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ compressedLength s η N) :
    compressedTime s η N i < compressedTime s η N j := by
  rw [compressedTime_eq_index s η N (hij.le.trans hj), compressedTime_eq_index s η N hj]
  exact (compressedTimeEmb s η N).strictMono hij

theorem compressedTime_zero (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    compressedTime s η N 0 = 0 := by
  rw [compressedTime_eq_index s η N (Nat.zero_le _), compressedTimeEmb,
    Finset.orderEmbOfFin_zero]
  exact Nat.le_antisymm (Finset.min'_le _ _ (zero_mem_separators s η N)) (Nat.zero_le _)

theorem compressedTime_last (s : State d) (η : MarkedEnvironment d) (N : ℕ) :
    compressedTime s η N (compressedLength s η N) = N := by
  rw [compressedTime_eq_index s η N le_rfl]
  have h := Finset.orderEmbOfFin_last (separators_card s η N) (Nat.succ_pos _)
  have he : compressedTimeEmb s η N ⟨compressedLength s η N, Nat.lt_succ_self _⟩ =
      (separators s η N).max' (Finset.card_pos.mp
        ((separators_card s η N).symm ▸ Nat.succ_pos _)) := h
  rw [he]
  exact le_antisymm (Nat.le_of_lt_succ (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)) (Finset.le_max' _ _ (end_mem_separators s η N))

theorem compressedTime_gap (s : State d) (η : MarkedEnvironment d) (N : ℕ) {j : ℕ}
    (hj : j < compressedLength s η N) :
    ∀ k, compressedTime s η N j < k → k < compressedTime s η N (j+1) →
      k ∉ separators s η N := by
  intro k ha hb hk
  have hr := Finset.range_orderEmbOfFin (separators s η N) (separators_card s η N)
  obtain ⟨l,hl⟩ := Set.mem_range.mp (show k ∈ Set.range (compressedTimeEmb s η N) by
    unfold compressedTimeEmb; rw [hr]; exact hk)
  rw [← hl, compressedTime_eq_index s η N hj.le,
    (compressedTimeEmb s η N).lt_iff_lt] at ha
  rw [← hl, compressedTime_eq_index s η N (Nat.succ_le_of_lt hj),
    (compressedTimeEmb s η N).lt_iff_lt] at hb
  change j < l.val at ha
  change l.val < j+1 at hb
  omega

noncomputable def compressedPoint (s : State d) (η : MarkedEnvironment d) (N j : ℕ) : Site d :=
  (walk s η (compressedTime s η N j)).1

noncomputable def compressedAxis (s : State d) (η : MarkedEnvironment d) (N j : ℕ) : Fin d :=
  (walk s η (compressedTime s η N j)).2.1

theorem compressedPoint_step {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N) :
    let a := compressedTime s η N j
    let b := compressedTime s η N (j+1)
    compressedPoint s η N (j+1) =
      compressedPoint s η N j + (b-a) • (walk s η a).2.displacement :=
  separator_displacement hη (compressedTime_mem s η N (j+1))
    (compressedTime_lt s η N (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj))
    (compressedTime_gap s η N hj)

theorem compressedPoint_axial {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N) {i : Fin d}
    (hi : i ≠ compressedAxis s η N j) :
    compressedPoint s η N (j+1) i = compressedPoint s η N j i := by
  rw [compressedPoint_step hη hj, Pi.add_apply, Pi.smul_apply, Port.displacement]
  simp [show i ≠ (walk s η (compressedTime s η N j)).2.1 from hi]

theorem compressedPoint_ne {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N) :
    compressedPoint s η N (j+1) ≠ compressedPoint s η N j := by
  intro he
  rw [compressedPoint_step hη hj] at he
  have hn := Nat.sub_ne_zero_of_lt (compressedTime_lt s η N
    (Nat.lt_succ_self _) (Nat.succ_le_of_lt hj))
  have hx := congrFun he (compressedAxis s η N j)
  simp only [Pi.add_apply, Pi.smul_apply, add_eq_left] at hx
  simp [compressedAxis, Port.displacement] at hx
  have hc : ((compressedTime s η N (j+1) - compressedTime s η N j : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hn
  split at hx
  · exact hc hx
  · exact hc (neg_eq_zero.mp hx)

theorem compressed_coincidence_is_success {s : State d} {η : MarkedEnvironment d} {N B j : ℕ}
    (hη : ValidMarks η) (hret : walk s η N = s)
    (hfirst : ∀ k, 0 < k → k < N → walk s η k ≠ s)
    (hbudget : (knownMarks s η N).card ≤ B)
    (hj : j ∈ coincidences (compressedPoint s η N) (compressedAxis s η N)
      (compressedLength s η N)) :
    let q := compressedTime s η N (j+1)-1
    q < N ∧ η ∈ cappedOpportunity s B q ∧ η ∈ markAtNext s q := by
  obtain ⟨hr,hnew,hold⟩ := Finset.mem_filter.mp hj
  have hjL := Finset.mem_range.mp hr
  let a := compressedTime s η N j
  let b := compressedTime s η N (j+1)
  let q := b-1
  have ha : a < b := compressedTime_lt s η N (Nat.lt_succ_self _) (Nat.succ_le_of_lt hjL)
  have hb := compressedTime_mem s η N (j+1)
  have hbN := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  have hq : q+1 = b := by dsimp [q]; omega
  have hsite : nextSite s η q = (walk s η b).1 := by
    rw [← hq]
    exact rfl
  have horigin : (walk s η b).1 ≠ s.1 := by
    intro he
    apply hnew
    exact mem_visited.mpr ⟨0,Nat.zero_le _,by
      change (walk s η (compressedTime s η N 0)).1 = (walk s η b).1
      rw [compressedTime_zero, show (walk s η 0).1 = s.1 from rfl, he]⟩
  have hmark : (η (walk s η b).1).1 = true := by
    rcases (Finset.mem_filter.mp hb).2 with h | h | h
    · exact False.elim (horigin h)
    · exact h
    · exact False.elim (horigin (by change (walk s η (compressedTime s η N (j+1))).1 = _; rw [h,hret]))
  have hfresh : IsFresh s η q := by
    intro k hk he
    rw [hsite] at he
    change (walk s η k).1 = (walk s η b).1 at he
    have hkm : k ∈ separators s η N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inl (by
        change (η (walk s η k).1).1 = true
        rw [he]
        exact hmark))⟩
    have hrange := Finset.range_orderEmbOfFin (separators s η N) (separators_card s η N)
    obtain ⟨l,hl⟩ := Set.mem_range.mp (show k ∈ Set.range (compressedTimeEmb s η N) by
      unfold compressedTimeEmb; rw [hrange]; exact hkm)
    have hl' : (l : ℕ) ≤ j := by
      by_contra! hh
      have hle : b ≤ k := by
        change compressedTime s η N (j+1) ≤ k
        rw [compressedTime_eq_index s η N (Nat.succ_le_of_lt hjL), ← hl,
          (compressedTimeEmb s η N).le_iff_le]
        exact hh
      omega
    apply hnew
    refine mem_visited.mpr ⟨l,hl',?_⟩
    unfold compressedPoint
    rw [compressedTime_eq_index s η N (Nat.le_of_lt_succ l.isLt), show
      (⟨(l : ℕ),Nat.lt_succ_of_le (Nat.le_of_lt_succ l.isLt)⟩ :
          Fin (compressedLength s η N+1)) = l from Fin.ext rfl, hl]
    exact he
  have hv : (walk s η q).2 = (walk s η a).2 :=
    separator_velocity hη hb (compressedTime_gap s η N hjL) (by dsimp [q]; omega) (by omega)
  have hh : ∃ v ∈ insert s.1 (knownMarks s η q),
      v (walk s η q).2.1 = nextSite s η q (walk s η q).2.1 := by
    obtain ⟨v,hv0,hcoord⟩ := mem_coordinates.mp hold
    obtain ⟨l,hl,rfl⟩ := mem_visited.mp hv0
    let c := compressedTime s η N l
    have hc := compressedTime_mem s η N l
    have hcq : c ≤ q := by
      have hlt := compressedTime_lt s η N (show l < j+1 by omega) (by omega)
      dsimp [q,b,c] at *
      omega
    refine ⟨compressedPoint s η N l, ?_, ?_⟩
    · rcases (Finset.mem_filter.mp hc).2 with h | h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩,rfl⟩)
      · omega
    · rw [hv,hsite]
      exact hcoord
  refine ⟨by omega, ⟨hfresh, ((Finset.card_le_card
    (knownMarks_mono s η (show q ≤ N by omega))).trans hbudget),
    fun k hk hle => hfirst k hk (by omega), hh⟩, ?_⟩
  change (η (nextSite s η q)).1 = true
  rw [hsite]
  exact hmark

end LorentzMirror.Escape.Coefficient
