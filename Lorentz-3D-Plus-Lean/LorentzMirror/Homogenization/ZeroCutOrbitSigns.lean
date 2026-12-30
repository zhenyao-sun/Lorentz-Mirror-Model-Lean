import LorentzMirror.Homogenization.CommonSignLaw
import LorentzMirror.Foundation.Orbit

open Filter MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The key of an uncut physical trajectory is the least ranked
outward state on any of its bonds, considering both directions. -/
noncomputable def zeroPathKey (rank : State d → ℕ) (ω : Environment d) (a : State d) : State d :=
  let h : ∃ n, ∃ t, rank t = n ∧ physicalBond t ∈ trajectoryBonds ω a :=
    ⟨rank a,a,rfl,⟨0,rfl⟩⟩
  (Nat.find_spec h).choose

theorem zeroPathKey_mem (rank : State d → ℕ) (ω : Environment d) (a : State d) :
    physicalBond (zeroPathKey rank ω a) ∈ trajectoryBonds ω a :=
  (Nat.find_spec (show ∃ n, ∃ t, rank t = n ∧ physicalBond t ∈ trajectoryBonds ω a
    from ⟨rank a,a,rfl,⟨0,rfl⟩⟩)).choose_spec.2

theorem zeroPathKey_min (rank : State d → ℕ) (ω : Environment d) (a t : State d)
    (ht : physicalBond t ∈ trajectoryBonds ω a) :
    rank (zeroPathKey rank ω a) ≤ rank t := by
  let h : ∃ n, ∃ t, rank t = n ∧ physicalBond t ∈ trajectoryBonds ω a :=
    ⟨rank a,a,rfl,⟨0,rfl⟩⟩
  have hk : rank (zeroPathKey rank ω a) = Nat.find h := (Nat.find_spec h).choose_spec.1
  rw [hk]
  exact Nat.find_min' h ⟨t,rfl,ht⟩

theorem zeroPathKey_eq_iff (rank : State d → ℕ) (hr : Function.Injective rank)
    (ω : Environment d) (a b : State d) :
    zeroPathKey rank ω a = zeroPathKey rank ω b ↔ trajectoryBonds ω a = trajectoryBonds ω b := by
  constructor
  · intro h
    exact trajectoryBonds_of_common_bond ω a b (zeroPathKey_mem rank ω a)
      (h.symm ▸ zeroPathKey_mem rank ω b)
  · intro h
    apply hr
    exact le_antisymm
      (zeroPathKey_min rank ω a _ (h.symm ▸ zeroPathKey_mem rank ω b))
      (zeroPathKey_min rank ω b _ (h ▸ zeroPathKey_mem rank ω a))

/-- The two directed orbits above one uncut trajectory carry opposite
directions of the same bit. -/
noncomputable def zeroPathForward (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (a : State d) : Bool :=
  if ∃ n : ℤ, stateAtInt ω a n = zeroPathKey rank ω a then bits (zeroPathKey rank ω a)
  else !bits (zeroPathKey rank ω a)

theorem zeroPathForward_shift (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (a : State d) (k : ℤ) :
    zeroPathForward rank bits ω (stateAtInt ω a k) = zeroPathForward rank bits ω a := by
  have h := (zeroPathKey_eq_iff rank hr ω _ _).mpr (trajectoryBonds_shift ω a k)
  unfold zeroPathForward
  rw [h]
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j+k,by simpa only [stateAtInt_add] using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j-k,by simpa only [stateAtInt_add,sub_add_cancel] using hj⟩

theorem zeroPathForward_reverse (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (a : State d) :
    zeroPathForward rank bits ω (reverseState a) = !zeroPathForward rank bits ω a := by
  let key := zeroPathKey rank ω a
  have h := (zeroPathKey_eq_iff rank hr ω _ _).mpr (trajectoryBonds_reverse ω a)
  have hor : (∃ n : ℤ, stateAtInt ω a n = key) ∨
      (∃ n : ℤ, stateAtInt ω (reverseState a) n = key) := by
    obtain ⟨n,hn⟩ := zeroPathKey_mem rank ω a
    rcases physicalBond_eq_iff.mp hn with hsame | hrev
    · exact Or.inl ⟨n,hsame.symm⟩
    · exact Or.inr ⟨-n,by rw [← reverseState_stateAtInt]; exact hrev.symm⟩
  have hsep (h₁ : ∃ n : ℤ, stateAtInt ω a n = key)
      (h₂ : ∃ n : ℤ, stateAtInt ω (reverseState a) n = key) : False := by
    obtain ⟨n,hn⟩ := h₁
    obtain ⟨m,hm⟩ := h₂
    have he : stateAtInt ω (stateAtInt ω a (-m)) (n+m) =
        reverseState (stateAtInt ω a (-m)) := by
      rw [stateAtInt_add, add_assoc, add_neg_cancel, add_zero, hn,
        reverseState_stateAtInt, neg_neg, hm]
    exact stateAtInt_ne_reverse ω _ _ he
  unfold zeroPathForward
  rw [h]
  rcases hor with h₁ | h₂
  · simp [key] at h₁
    rw [ite_eq_left h₁, ite_eq_right (hsep h₁)]
  · simp [key] at h₂
    rw [ite_eq_left h₂, ite_eq_right (fun h₁ => hsep h₁ h₂), Bool.not_not]

/-- The key is measurable in the original matching field. -/
theorem measurable_zeroPathKey (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d) :
    Measurable (fun ω => zeroPathKey rank ω a) := by
  refine measurable_to_countable' (fun t => ?_)
  have he : {ω | zeroPathKey rank ω a = t} =
      {ω | trajectoryBonds ω a = trajectoryBonds ω t} ∩
        ⋂ s : State d, if rank s < rank t then
          {ω | trajectoryBonds ω a = trajectoryBonds ω s}ᶜ else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro hk
      refine ⟨(trajectoryBonds_eq_iff_mem ω a t).mpr (hk ▸ zeroPathKey_mem rank ω a),fun s => ?_⟩
      split
      · rename_i hlt
        intro hh
        have hle := zeroPathKey_min rank ω a s ((trajectoryBonds_eq_iff_mem ω a s).mp hh)
        rw [hk] at hle
        exact (not_lt_of_ge hle) hlt
      · trivial
    · rintro ⟨ht,hs⟩
      apply hr
      refine le_antisymm (zeroPathKey_min rank ω a t ((trajectoryBonds_eq_iff_mem ω a t).mp ht))
        (le_of_not_gt fun hlt => ?_)
      have hh := hs (zeroPathKey rank ω a)
      rw [ite_eq_left hlt] at hh
      exact hh ((trajectoryBonds_eq_iff_mem ω a _).mpr (zeroPathKey_mem rank ω a))
  change MeasurableSet {ω | zeroPathKey rank ω a = t}
  rw [he]
  exact (measurableSet_trajectoryBonds_eq _ _).inter <| MeasurableSet.iInter fun s => by
    split
    · exact (measurableSet_trajectoryBonds_eq _ _).compl
    · exact MeasurableSet.univ

theorem measurable_zeroPathForward (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) :
    Measurable (fun z : Environment d × (State d → Bool) => zeroPathForward rank z.2 z.1 a) := by
  have hk := (measurable_zeroPathKey rank hr a).comp (measurable_fst :
    Measurable (Prod.fst : Environment d × (State d → Bool) → Environment d))
  have hb : Measurable (fun z : Environment d × (State d → Bool) => z.2 (zeroPathKey rank z.1 a)) :=
    (measurable_from_prod_countable_right (f := fun z : State d × (State d → Bool) => z.2 z.1) (fun k => measurable_pi_apply k)).comp (hk.prodMk measurable_snd)
  have hs : MeasurableSet {z : Environment d × (State d → Bool) |
      ∃ n : ℤ, stateAtInt z.1 a n = zeroPathKey rank z.1 a} := by
    rw [show {z : Environment d × (State d → Bool) | ∃ n : ℤ,
        stateAtInt z.1 a n = zeroPathKey rank z.1 a} =
      ⋃ n : ℤ, {z | stateAtInt z.1 a n = zeroPathKey rank z.1 a} from by ext z; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_eq_fun ((measurable_stateAtInt a n).comp measurable_fst) hk
  exact hb.ite hs ((measurable_of_countable Bool.not).comp hb)

/-- Conditional on a fixed matching field, distinct actual physical
trajectories have the exact fair joint pattern on any chosen
representative directions. -/
theorem zeroPathForward_pattern {R : Type*} [Fintype R] (rank : State d → ℕ)
    (hr : Function.Injective rank) (ω : Environment d) (a : R → State d)
    (ha : Function.Injective fun r => trajectoryBonds ω (a r)) (v : R → Bool) :
    commonSignLaw d {bits | ∀ r, zeroPathForward rank bits ω (a r) = v r} =
      ((2 : ℝ≥0∞)⁻¹)^Fintype.card R := by
  let k : R ↪ State d := ⟨fun r => zeroPathKey rank ω (a r),fun i j h =>
    ha ((zeroPathKey_eq_iff rank hr ω _ _).mp h)⟩
  let w (r : R) := if ∃ n : ℤ, stateAtInt ω (a r) n = k r then v r else !v r
  have h : {bits | ∀ r, zeroPathForward rank bits ω (a r) = v r} =
      {bits | ∀ r, bits (k r) = w r} := by
    ext bits
    change (∀ r, zeroPathForward rank bits ω (a r) = v r) ↔ ∀ r, bits (k r) = w r
    apply forall_congr'
    intro r
    change ((if ∃ n : ℤ, stateAtInt ω (a r) n = k r then bits (k r) else !bits (k r)) = v r) ↔
      bits (k r) = if ∃ n : ℤ, stateAtInt ω (a r) n = k r then v r else !v r
    by_cases he : ∃ n : ℤ, stateAtInt ω (a r) n = k r
    · simp [he]
    · simp only [ite_eq_right he]
      cases bits (k r) <;> cases v r <;> decide
  rw [h,commonSignLaw_injective_pattern]

/-- The reference directions on distinct uncut physical paths have
the exact finite product law on the original independent bits. -/
theorem zeroPathForward_map {R : Type*} [Fintype R] (rank : State d → ℕ)
    (hr : Function.Injective rank) (ω : Environment d) (a : R → State d)
    (ha : Function.Injective fun r => trajectoryBonds ω (a r)) :
    (commonSignLaw d).map (fun bits r => zeroPathForward rank bits ω (a r)) =
      Measure.pi (fun _ : R => ProbabilityTheory.uniformOn (Set.univ : Set Bool)) := by
  have hm : Measurable (fun (bits : State d → Bool) r => zeroPathForward rank bits ω (a r)) :=
    measurable_pi_iff.mpr fun r =>
      (measurable_zeroPathForward rank hr (a r)).comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hm (measurableSet_singleton _), Measure.pi_singleton]
  change commonSignLaw d _ = _
  have hpre : (fun bits r => zeroPathForward rank bits ω (a r)) ⁻¹' {v} =
      {bits | ∀ r, zeroPathForward rank bits ω (a r) = v r} := by
    ext bits
    simp [funext_iff]
  rw [hpre,zeroPathForward_pattern rank hr ω a ha]
  have hsingle (b : Bool) :
      ProbabilityTheory.uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_bool, one_div]
    rfl
  simp only [hsingle, Finset.prod_const, Finset.card_univ]

end LorentzMirror.Homogenization
