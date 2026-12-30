import LorentzMirror.Affine.StageRegistration

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- The directed forest edges go forward in stage order and a vertex has
at most one incoming labelled edge. This is a property of the ideal
port plan before any matching or sign is sampled. -/
structure StageParentOrder {s : SearchState d} (edge : StagePort s → StagePort s → Prop) : Prop where
  earlier : ∀ {a b}, edge a b → a.1.val < b.1.val
  incoming_unique : ∀ {a b c e}, edge a b → edge c e → b.1 = e.1 → a = c ∧ b = e

private theorem forestChildren_parent (r : ForestRay d) (i : ℕ) {q : ForestRay d}
    (hq : q ∈ r.children i) : q.parent = some i := by
  cases hd : r.depth with
  | zero => simp [ForestRay.children, hd] at hq
  | succ n =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children, hd] using hq)
    rfl

theorem forestPlan_parent_earlier (start : ℕ) (rays : List (ForestRay d))
    (h : ∀ r ∈ rays, ∀ p, r.parent = some p → p < start)
    (i : ℕ) (hi : i < (forestPlan start rays).length) {p : ℕ}
    (hp : (forestPlan start rays)[i].parent = some p) : p < start + i := by
  fun_induction forestPlan start rays generalizing i p with
  | case1 stage => exact False.elim (Nat.not_lt_zero i hi)
  | case2 stage r tail ih =>
    cases i with
    | zero => exact (h r (by simp) p hp).trans_le (Nat.le_add_right _ _)
    | succ i =>
      have hnext (q : ForestRay d) (hq : q ∈ tail ++ r.children stage) :
          ∀ p, q.parent = some p → p < stage+1 := by
        intro p hp
        rcases List.mem_append.mp hq with hq | hq
        · exact Nat.lt_succ_of_lt (h q (List.mem_cons_of_mem _ hq) p hp)
        · exact (Option.some.inj ((forestChildren_parent r stage hq).symm.trans hp)) ▸ Nat.lt_succ_self _
      have hc := ih hnext i (by simpa using hi) hp
      omega

theorem stageRay_parent_earlier (s : SearchState d) (i : StageScans s) {p : ℕ}
    (hp : (stageRay s i).parent = some p) : p < (discoveryLabel s i).val := by
  apply forestPlan_parent_earlier _ _ _ i.val i.isLt hp
  intro r hr p hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  cases hp

theorem discoveryLabel_injective (s : SearchState d) : Function.Injective (discoveryLabel s) := by
  intro i j hh
  have he := congrArg Fin.val hh
  change s.discoveries.length + i.val = s.discoveries.length + j.val at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem stageChildEdge_parentOrder (s : SearchState d) : StageParentOrder (stageChildEdge s) := by
  constructor
  · rintro _ _ ⟨i,p,hp,rfl,rfl⟩
    exact stageRay_parent_earlier s i hp
  · rintro _ _ _ _ ⟨i,p,hp,rfl,rfl⟩ ⟨j,q,hq,rfl,rfl⟩ h
    have he := discoveryLabel_injective s h
    subst j
    have hh : p = q := Fin.ext (Option.some.inj (hp.symm.trans hq))
    subst q
    exact ⟨rfl,rfl⟩

theorem markedStageEdge_parentOrder (root : Site d) (K : ℕ) : StageParentOrder (markedStageEdge root K) := by
  let s := initialMarked root K
  have hu := stageChildEdge_parentOrder s
  constructor
  · intro a b h
    rcases h with h | ⟨i,_,rfl,rfl⟩
    · exact hu.earlier h
    · change 0 < 1 + i.val
      omega
  · intro a b c e h k he
    rcases h with h | h <;> rcases k with k | k
    · exact hu.incoming_unique h k he
    · obtain ⟨i,p,hp,rfl,rfl⟩ := h
      obtain ⟨j,hj,rfl,rfl⟩ := k
      have h := discoveryLabel_injective s he
      subst j
      rw [hp] at hj
      cases hj
    · obtain ⟨i,hi,rfl,rfl⟩ := h
      obtain ⟨j,p,hp,rfl,rfl⟩ := k
      have h := discoveryLabel_injective s he
      subst j
      rw [hp] at hi
      cases hi
    · obtain ⟨i,_,rfl,rfl⟩ := h
      obtain ⟨j,_,rfl,rfl⟩ := k
      have h := discoveryLabel_injective s he
      subst j
      exact ⟨rfl,rfl⟩

private theorem midpointStage_none (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) :
    (stageRay (initial lo₁ lo₂ normal K) (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)).parent = none := by
  let i := midpointStage cutoff lo₁ lo₂ normal K flags h second upper
  apply (initial_plan_none_iff _ i.val i.isLt).mpr
  change midpointSlot second upper < _
  cases second <;> cases upper <;> simp [midpointSlot,initial]

theorem midpointForestEdge_parentOrder (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags) :
    StageParentOrder (midpointForestEdge cutoff lo₁ lo₂ normal K flags h) := by
  let s := initial lo₁ lo₂ normal K
  have hu := stageChildEdge_parentOrder s
  constructor
  · intro a b he
    rcases he with he | ⟨second,rfl,rfl⟩
    · exact hu.earlier he
    · change _ + midpointSlot second false < _ + midpointSlot second true
      cases second <;> simp [midpointSlot]
  · intro a b c e he hf hb
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hu.incoming_unique he hf hb
    · obtain ⟨i,p,hp,rfl,rfl⟩ := he
      obtain ⟨second,rfl,rfl⟩ := hf
      have hh := discoveryLabel_injective s hb
      rw [hh, midpointStage_none cutoff lo₁ lo₂ normal K flags h second true] at hp
      cases hp
    · obtain ⟨second,rfl,rfl⟩ := he
      obtain ⟨i,p,hp,rfl,rfl⟩ := hf
      have hh := discoveryLabel_injective s hb
      rw [← hh, midpointStage_none cutoff lo₁ lo₂ normal K flags h second true] at hp
      cases hp
    · obtain ⟨u,rfl,rfl⟩ := he
      obtain ⟨v,rfl,rfl⟩ := hf
      have he := congrArg Fin.val (discoveryLabel_injective s hb)
      change midpointSlot u true = midpointSlot v true at he
      have hbool : u = v := by cases u <;> cases v <;> simp_all [midpointSlot]
      subst v
      exact ⟨rfl,rfl⟩

end LorentzMirror.Affine.Raw
