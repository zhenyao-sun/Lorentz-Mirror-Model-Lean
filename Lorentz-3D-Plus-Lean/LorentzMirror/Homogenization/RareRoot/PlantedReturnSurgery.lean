import LorentzMirror.Homogenization.RareRoot.PlantedPhysicalPairs

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

private theorem planted_stateAtInt_site_reverse (ω : Environment d) (a : State d) (j : ℤ) :
    (stateAtInt ω a j).1 = (stateAtInt ω (reverseState a) (1-j)).1 := by
  have h := congrArg Prod.fst (stateAtInt_matchPort ω (stateAtInt ω a j))
  rw [stateAtInt_add,reverseState_stateAtInt] at h
  simpa only [show -(-1+j) = 1-j by omega] using h

/-- The two source returns have exactly the end ports of the one
original uncut return crossing the distinguished bond. -/
theorem plantedNamedReturns_glue (ω : Environment d) (K : Set (Site d))
    (root : State d) (hroot : Nonreturning ω root)
    (m₀ m₁ : ℕ)
    (havoid₀ : ∀ k, 0 < k → k ≤ m₀ → (stateAt ω (reverseState root) k).1 ∉ K)
    (havoid₁ : ∀ k, 0 < k → k ≤ m₁ → (stateAt ω root k).1 ∉ K)
    (hhit₀ : (stateAt ω (reverseState root) (m₀+1)).1 ∈ K)
    (hhit₁ : (stateAt ω root (m₁+1)).1 ∈ K) :
    let a := reverseState (stateAt ω (reverseState root) m₀)
    let b := reverseState (stateAt ω root m₁)
    namedReturn ω (plantedSingleCut root) K (.inr root) = some (m₀+1,.inl a) ∧
    namedReturn ω (plantedSingleCut root) K (.inr (reverseState root)) = some (m₁+1,.inl b) ∧
    namedReturn ω (fun _ => false) K (.inl a) = some (m₀+m₁+1,.inl b) ∧
    namedReturn ω (fun _ => false) K (.inl b) = some (m₀+m₁+1,.inl a) := by
  intro a b
  have ha : a = stateAtInt ω root (-(m₀:ℤ)) := by
    change reverseState (stateAtInt ω (reverseState root) (m₀:ℤ)) = _
    rw [reverseState_stateAtInt,reverseState_reverseState]
  have haK : a.1 ∈ K := by
    change (reverseState (stateAt ω (reverseState root) m₀)).1 ∈ K
    rwa [← planted_stateAt_site_succ]
  have hshift (k : ℕ) : stateAt ω a k = stateAtInt ω root ((k:ℤ)-(m₀:ℤ)) := by
    change stateAtInt ω a (k:ℤ) = _
    rw [ha,stateAtInt_add,sub_eq_add_neg]
  have hbefore (k : ℕ) (hk : 0 < k) (hk' : k ≤ m₀+m₁) : (stateAt ω a k).1 ∉ K := by
    rw [hshift]
    by_cases hpos : m₀ < k
    · have he : (k:ℤ)-(m₀:ℤ) = ((k-m₀:ℕ):ℤ) := by omega
      rw [he]
      exact havoid₁ _ (by omega) (by omega)
    · rw [planted_stateAtInt_site_reverse]
      have he : 1-((k:ℤ)-(m₀:ℤ)) = ((m₀+1-k:ℕ):ℤ) := by omega
      rw [he]
      exact havoid₀ _ (by omega) (by omega)
  have hlast : stateAt ω a (m₀+m₁+1) = stateAt ω root (m₁+1) := by
    rw [hshift,show ((m₀+m₁+1:ℕ):ℤ)-(m₀:ℤ) = ((m₁+1:ℕ):ℤ) by omega]
    rfl
  have hend : reverseState (stateAt ω a (m₀+m₁)) = b := by
    rw [hshift,show ((m₀+m₁:ℕ):ℤ)-(m₀:ℤ) = (m₁:ℤ) by omega]
    rfl
  have hjoin := namedReturn_of_frozen_firstHit ω (fun _ => false) K a (m₀+m₁)
    (fun _ _ => rfl) hbefore (hlast ▸ hhit₁)
  rw [hend] at hjoin
  refine ⟨namedReturn_from_planted_terminal ω K root root rfl hroot m₀ havoid₀ hhit₀,
    by
      simpa only [b,reverseState_reverseState] using
        namedReturn_from_planted_terminal ω K root (reverseState root) (physicalBond_reverseState root) hroot m₁
          (by simpa only [reverseState_reverseState] using havoid₁)
          (by simpa only [reverseState_reverseState] using hhit₁),
    hjoin,?_⟩
  exact namedReturn_reverse ω _ K _ _ _ (by simp) (by simp [namedTurn,haK]) hjoin

/-- Any uncut return is either preserved exactly or is the deleted
one, in one of its two named orientations. Parallel retained jumps
therefore cannot be confused with the deleted return. -/
theorem plantedNamedReturn_unchanged_or_deleted (ω : Environment d) (K : Set (Site d))
    (root a₀ a₁ : State d) (m₀ m₁ : ℕ)
    (hterm₀ : namedReturn ω (plantedSingleCut root) K (.inr root) = some (m₀,.inl a₀))
    (hterm₁ : namedReturn ω (plantedSingleCut root) K (.inr (reverseState root)) = some (m₁,.inl a₁))
    (hjoin₀ : namedReturn ω (fun _ => false) K (.inl a₀) = some (m₀+m₁-1,.inl a₁))
    (hjoin₁ : namedReturn ω (fun _ => false) K (.inl a₁) = some (m₀+m₁-1,.inl a₀))
    (a : State d) (haK : a.1 ∈ K) (m : ℕ)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ K)
    (hhit : (stateAt ω a (m+1)).1 ∈ K) :
    let b := reverseState (stateAt ω a m)
    namedReturn ω (plantedSingleCut root) K (.inl a) = some (m+1,.inl b) ∨
      (a = a₀ ∧ b = a₁) ∨ (a = a₁ ∧ b = a₀) := by
  intro b
  by_cases hcut : ∃ k ≤ m, physicalBond (stateAt ω a k) = physicalBond root
  · let n := Nat.find hcut
    have hn := Nat.find_spec hcut
    have hkeep (k : ℕ) (hk : k < n) : plantedSingleCut root (physicalBond (stateAt ω a k)) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      exact Nat.find_min hcut hk ⟨hk.le.trans hn.1,(plantedSingleCut_eq_true _ _).mp he⟩
    have hterm := namedReturn_of_frozen_firstCut ω (plantedSingleCut root) K a n
      hkeep (fun k hk hkn => havoid k hk (hkn.trans hn.1))
      ((plantedSingleCut_eq_true _ _).mpr hn.2)
    have hrev := namedReturn_reverse ω _ K _ _ _ (by simp) (by simp [namedTurn,haK]) hterm
    have huncut := namedReturn_of_frozen_firstHit ω (fun _ => false) K a m (fun _ _ => rfl) havoid hhit
    rcases (plantedSingleCut_half root _).mp ((plantedSingleCut_eq_true _ _).mpr hn.2) with he | he
    · rw [he] at hrev
      have hea : a = a₀ := Sum.inl.inj (congrArg Prod.snd (Option.some.inj (hrev.symm.trans hterm₀)))
      rw [hea,hjoin₀] at huncut
      have hb : reverseState (stateAt ω a₀ m) = a₁ :=
        Sum.inl.inj (congrArg Prod.snd (Option.some.inj huncut.symm))
      exact Or.inr (Or.inl ⟨hea,by simpa only [b,hea] using hb⟩)
    · rw [he] at hrev
      have hea : a = a₁ := Sum.inl.inj (congrArg Prod.snd (Option.some.inj (hrev.symm.trans hterm₁)))
      rw [hea,hjoin₁] at huncut
      have hb : reverseState (stateAt ω a₁ m) = a₀ :=
        Sum.inl.inj (congrArg Prod.snd (Option.some.inj huncut.symm))
      exact Or.inr (Or.inr ⟨hea,by simpa only [b,hea] using hb⟩)
  · exact Or.inl (namedReturn_of_frozen_firstHit ω (plantedSingleCut root) K a m
      (fun k hk => Bool.eq_false_iff.mpr (fun h => hcut ⟨k,hk,(plantedSingleCut_eq_true _ _).mp h⟩))
      havoid hhit)

end LorentzMirror.Homogenization
