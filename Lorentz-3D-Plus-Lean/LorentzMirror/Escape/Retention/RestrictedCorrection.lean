import LorentzMirror.Escape.Retention.GridDetourCurrent

namespace LorentzMirror.Retention.SimpleGraphCurrent

open SimpleGraph
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def uniformOn (S : Finset V) (v : V) : ℝ :=
  (if v ∈ S then 1 else 0) / S.card

noncomputable def pushedUniform (S : Finset V) (y v : V) : ℝ :=
  ((if v ∈ S then 1 else 0) + if v = y then 1 else 0) / ((S.card : ℝ)+1)

/-- Correct the excess from one deleted child's mass redirected to a
survivor in a specified parent subset. Routes may run in the surrounding
joined grid, while all sources and targets stay in that parent. -/
theorem exists_restricted_deleted_child_correction {N : ℕ}
    (h : HasWalkBound G N) (S : Finset V) {y : V} (hy : y ∈ S) :
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        pushedUniform S y v - uniformOn S v) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) / ((S.card : ℝ)+1)^2 := by
  let m : ℝ := S.card
  have hm : 0 < m := by
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨y,hy⟩
  let w (v : ↥S) : ℝ := if v.val = y then 0 else 1/(m*(m+1))
  obtain ⟨J,hJ,hE⟩ := exists_transport_of_walkBound G h (fun _ : ↥S => y)
    (fun v => v.val) w (fun v => by unfold w; split <;> positivity)
  let y' : ↥S := ⟨y,hy⟩
  have hw (v : ↥S) : w v = if v = y' then 0 else 1/(m*(m+1)) := by
    have he (v : ↥S) : v.val = y ↔ v = y' := ⟨fun h => Subtype.ext h,fun h => congrArg (fun i : ↥S => i.val) h⟩
    unfold w
    by_cases h : v = y'
    · rw [ite_eq_left ((he v).mpr h),ite_eq_left h]
    · rw [ite_eq_right ((not_congr (he v)).mpr h),ite_eq_right h]
  have hsum : (∑ v : ↥S, w v) = (m-1)/(m*(m+1)) := by
    rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (↥S))) (f := w)
      (Finset.mem_univ y'), hw y']
    rw [if_pos rfl,add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)/(m*(m+1))) (fun v hv => by
      rw [hw,if_neg (Finset.ne_of_mem_erase hv)])]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ y'),
      Finset.card_univ,Fintype.card_coe,Nat.cast_sub (Finset.card_pos.mpr ⟨y,hy⟩),Nat.cast_one,mul_one_div]
  refine ⟨J,?_ ,?_⟩
  · intro v
    rw [hJ]
    change (∑ _ : ↥S, if y = v then _ else 0) -
      (∑ i : ↥S, if i.val = v then w i else 0) = _
    rw [← Finset.ite_sum_zero,hsum]
    by_cases hv : v ∈ S
    · let a : ↥S := ⟨v,hv⟩
      have hterm : (∑ i : ↥S, if i.val = v then w i else 0) = w a := by
        calc
          _ = ∑ i : ↥S, if i = a then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have he : i.val = v ↔ i = a := ⟨fun h => Subtype.ext h,fun h => congrArg (fun i : ↥S => i.val) h⟩
            by_cases h : i = a
            · rw [ite_eq_left (he.mpr h),ite_eq_left h]
            · rw [ite_eq_right ((not_congr he).mpr h),ite_eq_right h]
          _ = _ := by simp
      rw [hterm]
      by_cases h : v = y
      · have hwy : w a = 0 := by unfold w; exact ite_eq_left h
        rw [pushedUniform,uniformOn,ite_eq_left hv,ite_eq_left h,ite_eq_left h.symm,hwy]
        change (m-1)/(m*(m+1)) - 0 = (1+1)/(m+1)-1/m
        field_simp [hm.ne',show m+1 ≠ 0 by positivity]
        ring
      · have hwy : w a = 1/(m*(m+1)) := by unfold w; exact ite_eq_right h
        rw [pushedUniform,uniformOn,ite_eq_left hv,ite_eq_right h,ite_eq_right (Ne.symm h),hwy]
        change 0 - 1/(m*(m+1)) = (1+0)/(m+1)-1/m
        field_simp [hm.ne',show m+1 ≠ 0 by positivity]
        ring
    · have hne : y ≠ v := fun h => hv (h ▸ hy)
      have he (i : ↥S) : i.val ≠ v := fun h => hv (h ▸ i.property)
      simp [hne,Ne.symm hne,hv,he,pushedUniform,uniformOn]
  · rw [hsum] at hE
    refine hE.trans ?_
    have hb : (m-1)/(m*(m+1)) ≤ 1/(m+1) := by
      rw [← div_div, div_le_div_iff_of_pos_right (by positivity)]
      exact (div_le_one hm).mpr (by linarith)
    have hsum0 : 0 ≤ (m-1)/(m*(m+1)) := by
      rw [← hsum]
      exact Finset.sum_nonneg fun i _ => by unfold w; split <;> positivity
    have hs := pow_le_pow_left₀ hsum0 hb 2
    simpa only [div_pow,one_pow,mul_one_div,m] using
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)


/-- Push-forward of uniform mass on the original finite child set. -/
noncomputable def uniformPush {A : Type*} [Fintype A] (f : A → V) (v : V) : ℝ :=
  (∑ x, if f x = v then (1 : ℝ) else 0) / Fintype.card A

theorem uniformPush_eq_of_survives {A : Type*} [Fintype A]
    (S : Finset V) (e : A ≃ ↥S) (f : A → V)
    (hf : ∀ a, f a = (e a).val) :
    uniformPush f = uniformOn S := by
  funext v
  have hh : (∑ a, if f a = v then (1 : ℝ) else 0) = if v ∈ S then 1 else 0 := by
    rw [← e.symm.sum_comp]
    by_cases hv : v ∈ S
    · let a : ↥S := ⟨v,hv⟩
      have hh (x : ↥S) : f (e.symm x) = v ↔ x = a := by
        rw [hf,Equiv.apply_symm_apply]
        exact ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
      simp [hh,hv]
    · have hh (x : ↥S) : f (e.symm x) ≠ v := by
        rw [hf,Equiv.apply_symm_apply]
        exact fun h => hv (h ▸ x.property)
      simp [hh,hv]
  unfold uniformPush uniformOn
  rw [hh,Fintype.card_congr e,Fintype.card_coe]

/-- If one original child is deleted and sent to y, the pushed uniform
measure is exactly the original uniform mass on surviving children
plus the extra redirected atom at y. -/
theorem uniformPush_eq_of_one_deleted {A : Type*} [Fintype A]
    (S : Finset V) (e : A ≃ Unit ⊕ ↥S) (f : A → V) (y : V)
    (hd : f (e.symm (.inl ())) = y) (hf : ∀ a : ↥S, f (e.symm (.inr a)) = a.val) :
    uniformPush f = pushedUniform S y := by
  funext v
  have hh : (∑ a : ↥S, if a.val = v then (1 : ℝ) else 0) = if v ∈ S then 1 else 0 := by
    by_cases hv : v ∈ S
    · let a : ↥S := ⟨v,hv⟩
      have ha (x : ↥S) : x.val = v ↔ x = a := ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
      simp [ha,hv]
    · have ha (x : ↥S) : x.val ≠ v := fun h => hv (h ▸ x.property)
      simp [ha,hv]
  unfold uniformPush pushedUniform
  rw [← e.symm.sum_comp,Fintype.sum_sum_type,Fintype.sum_unique]
  simp_rw [hd,hf]
  rw [hh,Fintype.card_congr e,Fintype.card_sum,Fintype.card_coe]
  change ((if y = v then 1 else 0) + (if v ∈ S then 1 else 0)) / ((1 + S.card : ℕ) : ℝ) = _
  rw [Nat.cast_add,Nat.cast_one,add_comm (1 : ℝ)]
  rw [add_comm,eq_comm (a := y) (b := v)]

/-- Correct a pushed uniform distribution for either zero or one deleted
child, with energy at most the common detour bound divided by the square
of the original child count. -/
theorem exists_uniformPush_correction {A : Type*} [Fintype A] {N : ℕ} (h : HasWalkBound G N)
    (S : Finset V) (f : A → V)
    (hcases : (∃ e : A ≃ ↥S, ∀ a, f a = (e a).val) ∨
      ∃ (e : A ≃ Unit ⊕ ↥S) (y : V), y ∈ S ∧ f (e.symm (.inl ())) = y ∧
        ∀ a : ↥S, f (e.symm (.inr a)) = a.val) :
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        uniformPush f v - uniformOn S v) ∧
      ∑ e, (J e)^2 ≤ (N : ℝ) / (Fintype.card A : ℝ)^2 := by
  rcases hcases with ⟨e,hf⟩ | ⟨e,y,hy,hd,hf⟩
  · rw [uniformPush_eq_of_survives S e f hf]
    refine ⟨fun _ => 0,fun _ => by simp [currentDivergence],?_⟩
    simp <;> positivity
  · rw [uniformPush_eq_of_one_deleted S e f y hd hf]
    obtain ⟨J,hJ,hE⟩ := exists_restricted_deleted_child_correction G h S hy
    refine ⟨J,hJ,?_⟩
    rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_coe]
    simpa [Nat.cast_add,add_comm] using hE

end LorentzMirror.Retention.SimpleGraphCurrent
