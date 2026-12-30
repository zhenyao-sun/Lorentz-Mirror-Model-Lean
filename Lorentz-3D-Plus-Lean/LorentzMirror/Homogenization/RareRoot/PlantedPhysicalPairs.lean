import LorentzMirror.Homogenization.RareRoot.PlantedNamedWindow
import LorentzMirror.Homogenization.RareRoot.PlantedOrbitOrientation
import LorentzMirror.Homogenization.ZeroCutReturn

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Core ports keep the nonreturning activity of the finite-chart
limit. The only terminal darts are the two names of the planted bond. -/
def PlantedDartValid (ω : Environment d) (K : Set (Site d)) (root : State d) :
    PhysicalDart d → Prop
  | .inl a => a.1 ∈ K ∧ Nonreturning ω a
  | .inr a => physicalBond a = physicalBond root

noncomputable def plantedDartForward (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root : State d) : PhysicalDart d → Bool
  | .inl a => plantedOrbitForward rank bits ω root a
  | .inr _ => true

theorem plantedDartValid_fixed {ω : Environment d} {K : Set (Site d)} {root : State d}
    (a : PhysicalDart d) (ha : PlantedDartValid ω K root a) : namedTurn ω K a = a := by
  cases a with
  | inl a => simp [namedTurn,ha.1]
  | inr a => rfl

theorem planted_stateAt_site_succ (ω : Environment d) (s : State d) (n : ℕ) :
    (stateAt ω s (n+1)).1 = (reverseState (stateAt ω s n)).1 := by
  rw [stateAt_succ]
  rfl

/-- An actual source terminal starts the frozen ray on its own side.
Its first retained hit is a core dart, even if it lies at the root site. -/
theorem namedReturn_from_planted_terminal (ω : Environment d) (K : Set (Site d))
    (root t : State d) (ht : physicalBond t = physicalBond root) (hroot : Nonreturning ω root)
    (m : ℕ)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω (reverseState t) k).1 ∉ K)
    (hhit : (stateAt ω (reverseState t) (m+1)).1 ∈ K) :
    namedReturn ω (plantedSingleCut root) K (.inr t) =
      some (m+1,.inl (reverseState (stateAt ω (reverseState t) m))) := by
  let s := reverseState t
  let c := plantedSingleCut root
  let F := namedStep ω c K
  have hnt : Nonreturning ω t := by
    rcases physicalBond_eq_iff.mp ht with e | e
    · exact e ▸ hroot
    · exact (nonreturning_reverse_iff ω t).mp (e ▸ hroot)
  have hns : Nonreturning ω s := (nonreturning_reverse_iff ω t).mpr hnt
  have hkeep (k : ℕ) (hk : 0 < k) : c (physicalBond (stateAt ω s k)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have he' := (plantedSingleCut_eq_true _ _).mp he
    have heq : physicalBond (stateAt ω s k) = physicalBond (stateAt ω s 0) := by
      simpa [s,stateAt_zero,physicalBond_reverseState,ht] using he'
    exact hk.ne' (nonreturning_bond_injective ω hns heq)
  have htrace (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) :
      F^[k] (.inr t) = .inl (stateAt ω s k) := by
    induction k with
    | zero => omega
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        by_cases h₀ : k = 0
        · subst k
          have hm := havoid 1 (by omega) hk
          simp only [Function.iterate_zero_apply,F,namedStep,Function.comp_apply,namedCross,
            stateAt_succ,stateAt_zero]
          change namedTurn ω K (.inl t) = .inl (step ω s)
          have hm' : t.1 ∉ K := by
            rw [show 1 = 0+1 by rfl, planted_stateAt_site_succ, stateAt_zero,reverseState_reverseState] at hm
            exact hm
          rw [namedTurn,if_neg hm']
          change _ = (Sum.inl ((reverseState s).1,ω (reverseState s).1 (reverseState s).2) : PhysicalDart d)
          rw [show reverseState s = t from reverseState_reverseState t]
        · rw [ih (by omega) (by omega)]
          have hm : (reverseState (stateAt ω s k)).1 ∉ K := by
            rw [← planted_stateAt_site_succ]
            exact havoid (k+1) (by omega) hk
          simp only [F,namedStep,Function.comp_apply,namedCross,hkeep k (by omega),Bool.false_eq_true,
            ite_false,namedTurn,hm,stateAt_succ]
          rfl
  have hm : (reverseState (stateAt ω s m)).1 ∈ K := by
    rw [← planted_stateAt_site_succ]
    exact hhit
  have hlast : F^[m+1] (.inr t) = .inl (reverseState (stateAt ω s m)) := by
    rw [Function.iterate_succ_apply']
    by_cases h₀ : m = 0
    · subst m
      have hm' : t.1 ∈ K := by simpa only [stateAt_zero,s,reverseState_reverseState] using hm
      simp [F,namedStep,namedCross,namedTurn,s,hm',reverseState_reverseState]
    · rw [htrace m le_rfl (by omega)]
      simp [F,namedStep,namedCross,hkeep m (by omega),namedTurn,hm]
  have hstop : namedTurn ω K (F^[m+1] (.inr t)) = F^[m+1] (.inr t) := by
    rw [hlast]
    simp [namedTurn,hm]
  have hprev (k : ℕ) (hk : 0 < k) (hkm : k < m+1) :
      namedTurn ω K (F^[k] (.inr t)) ≠ F^[k] (.inr t) := by
    rw [htrace k (by omega) hk]
    intro he
    have hm' : (stateAt ω s k).1 ∉ K := havoid k hk (by omega)
    rw [namedTurn,if_neg hm'] at he
    have hx := Sum.inl.inj he
    exact Matching.apply_ne _ _ (congrArg Prod.snd hx)
  exact (namedReturn_eq_of_witness ω c K (.inr t) _ (by omega) hstop hprev).trans
    (congrArg (fun q => some (m+1,q)) hlast)

/-- The actual rooted split mate exists whenever original escaping
rays hit the retained core. This is the source-scale first-hit input,
not an assumption about a prebuilt split graph. -/
theorem plantedNamedReturn_valid_opposite (ω : Environment d) (K : Set (Site d))
    (root : State d) (hroot : Nonreturning ω root)
    (hhit : ∀ a, Nonreturning ω a → ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ K)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : PhysicalDart d) (ha : PlantedDartValid ω K root a) :
    ∃ m t, namedReturn ω (plantedSingleCut root) K a = some (m,t) ∧
      PlantedDartValid ω K root t ∧
      plantedDartForward rank bits ω root t = !plantedDartForward rank bits ω root a := by
  have hrev := (nonreturning_reverse_iff ω root).mpr hroot
  cases a with
  | inr a =>
      change physicalBond a = physicalBond root at ha
      have han : Nonreturning ω a := by
        rcases (plantedSingleCut_half root a).mp ((plantedSingleCut_eq_true _ _).mpr ha) with rfl | rfl
        · exact hroot
        · exact hrev
      let s := reverseState a
      have hs : Nonreturning ω s := (nonreturning_reverse_iff ω a).mpr han
      let hex : ∃ m, (stateAt ω s (m+1)).1 ∈ K := by
        obtain ⟨n,hn,hh⟩ := hhit s hs
        exact ⟨n-1,by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hh⟩
      let m := Nat.find hex
      let b := reverseState (stateAt ω s m)
      have hine : b.1 ∈ K := by
        change (reverseState (stateAt ω s m)).1 ∈ K
        rw [← planted_stateAt_site_succ]
        exact Nat.find_spec hex
      have ht := namedReturn_from_planted_terminal ω K root a ha hroot m
        (fun k hk hkm hx => Nat.find_min hex (show k-1 < m by omega)
          (by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hx)) (Nat.find_spec hex)
      refine ⟨_,.inl b,ht,⟨hine,(nonreturning_reverse_iff ω _).mpr
        ((nonreturning_stateAt_iff ω s m).mpr hs)⟩,?_⟩
      change plantedOrbitForward rank bits ω root b = false
      by_cases hm : m = 0
      · apply plantedOrbitForward_root_ports_false rank bits ω root b hroot hrev
        simpa [b,hm,s,physicalBond_reverseState,stateAt_zero] using ha
      · have hkeep : physicalBond (stateAt ω s m) ≠ physicalBond root := by
          intro he
          have hdiff : physicalBond (stateAt ω s m) = physicalBond (stateAt ω s 0) := by
            simpa [s,stateAt_zero,physicalBond_reverseState,ha] using he
          exact hm (nonreturning_bond_injective ω hs hdiff)
        have hs' : s = root ∨ s = reverseState root := by
          apply (plantedSingleCut_half root s).mp
          exact (plantedSingleCut_eq_true _ _).mpr (by simpa [s,physicalBond_reverseState] using ha)
        change plantedOrbitForward rank bits ω root (reverseState (stateAt ω s m)) = false
        rw [plantedOrbitForward_reverse_uncut rank hr bits ω root _ hroot hrev hkeep,
          plantedOrbitForward_root_prefix rank bits ω root s hroot hrev hs' m (by omega)]
        rfl
  | inl a =>
      let c := plantedSingleCut root
      let hex : ∃ m, (stateAt ω a (m+1)).1 ∈ K ∨ c (physicalBond (stateAt ω a m)) = true := by
        obtain ⟨n,hn,hh⟩ := hhit a ha.2
        exact ⟨n-1,Or.inl (by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hh)⟩
      let m := Nat.find hex
      have hbefore (k : ℕ) (hk : k < m) :
          (stateAt ω a (k+1)).1 ∉ K ∧ c (physicalBond (stateAt ω a k)) = false := by
        have hne := Nat.find_min hex hk
        exact ⟨fun h => hne (Or.inl h),Bool.eq_false_iff.mpr (fun h => hne (Or.inr h))⟩
      have havoid (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) : (stateAt ω a k).1 ∉ K := by
        simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using (hbefore (k-1) (by omega)).1
      have hkeep (k : ℤ) (hk : 0 ≤ k) (hkm : k < (m:ℤ)) :
          physicalBond (stateAtInt ω a k) ≠ physicalBond root := by
        have hn : k.toNat < m := by omega
        have he := (hbefore k.toNat hn).2
        have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
        have hh : physicalBond (stateAt ω a k.toNat) ≠ physicalBond root :=
          fun h => Bool.false_ne_true (he.symm.trans ((plantedSingleCut_eq_true _ _).mpr h))
        rw [← hcast]
        exact hh
      have hs := plantedOrbitForward_uncut_shift rank hr bits ω root a hroot hrev m (by positivity) hkeep
      change plantedOrbitForward rank bits ω root (stateAt ω a m) =
        plantedOrbitForward rank bits ω root a at hs
      by_cases hcut : c (physicalBond (stateAt ω a m)) = true
      · refine ⟨_,.inr (stateAt ω a m),namedReturn_of_frozen_firstCut ω c K a m
          (fun k hk => (hbefore k hk).2) havoid hcut,(plantedSingleCut_eq_true _ _).mp hcut,?_⟩
        change true = !plantedOrbitForward rank bits ω root a
        rw [← hs,plantedOrbitForward_root_ports_false rank bits ω root _ hroot hrev
          ((plantedSingleCut_eq_true _ _).mp hcut)]
        rfl
      · have hl := (Nat.find_spec hex).resolve_right hcut
        let b := reverseState (stateAt ω a m)
        have hstay (k : ℕ) (hk : k ≤ m) : c (physicalBond (stateAt ω a k)) = false := by
          rcases lt_or_eq_of_le hk with hlt | rfl
          · exact (hbefore k hlt).2
          · exact Bool.eq_false_iff.mpr hcut
        refine ⟨_,.inl b,namedReturn_of_frozen_firstHit ω c K a m hstay havoid hl,⟨?_,?_⟩,?_⟩
        · change (reverseState (stateAt ω a m)).1 ∈ K
          rwa [← planted_stateAt_site_succ]
        · exact (nonreturning_reverse_iff ω _).mpr ((nonreturning_stateAt_iff ω a m).mpr ha.2)
        · change plantedOrbitForward rank bits ω root (reverseState (stateAt ω a m)) =
            !plantedOrbitForward rank bits ω root a
          rw [plantedOrbitForward_reverse_uncut rank hr bits ω root _ hroot hrev
            (fun he => hcut ((plantedSingleCut_eq_true _ _).mpr he)),hs]

end LorentzMirror.Homogenization
