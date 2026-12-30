import LorentzMirror.Homogenization.RareRoot.SplitCore
import LorentzMirror.Homogenization.NamedReturnReversal

open Filter Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B]

/-- On a frozen physical ray, the first cut before any retained
return becomes the terminal with the actual physical half label. -/
theorem namedReturn_of_frozen_firstCut (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : State d) (m : ℕ)
    (hkeep : ∀ k < m, cut (physicalBond (stateAt ω a k)) = false)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ K)
    (hcut : cut (physicalBond (stateAt ω a m)) = true) :
    namedReturn ω cut K (.inl a) = some (m + 1,.inr (stateAt ω a m)) := by
  let stepNamed := namedStep ω cut K
  have htrace (k : ℕ) (hk : k ≤ m) :
      stepNamed^[k] (.inl a) = .inl (stateAt ω a k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hmiss : (reverseState (stateAt ω a k)).1 ∉ K := by
        change (step ω (stateAt ω a k)).1 ∉ K
        rw [← stateAt_succ]
        exact havoid _ (by omega) hk
      simp only [stepNamed,namedStep,Function.comp_apply,namedCross,hkeep k (by omega),
        Bool.false_eq_true,ite_false,namedTurn,hmiss,stateAt_succ]
      rfl
  have hlast : stepNamed^[m + 1] (.inl a) = .inr (stateAt ω a m) := by
    rw [Function.iterate_succ_apply',htrace m le_rfl]
    simp [stepNamed,namedStep,namedCross,namedTurn,hcut]
  have hprev (k : ℕ) (hk : 0 < k) (hkm : k < m + 1) :
      namedTurn ω K (stepNamed^[k] (.inl a)) ≠ stepNamed^[k] (.inl a) := by
    rw [htrace k (by omega)]
    intro h
    have hs : (stateAt ω a k).1 ∉ K := havoid k hk (by omega)
    have ht := Sum.inl.inj (by simpa only [namedTurn,ite_eq_right hs] using h)
    exact Matching.apply_ne _ _ (congrArg Prod.snd ht)
  have hstop : namedTurn ω K (stepNamed^[m + 1] (.inl a)) = stepNamed^[m + 1] (.inl a) := by
    rw [hlast]
    rfl
  exact (namedReturn_eq_of_witness ω cut K (.inl a) _ (by omega) hstop hprev).trans
    (congrArg (fun t => some (m + 1,t)) hlast)

/-- On the old jump reaching the planted root before the next core
site, the finite named route terminates exactly at the new root half.
Its reverse is the new outgoing terminal-to-core route. -/
theorem plantedRoot_namedReturns_eventually
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (hroot : Nonreturning ω root)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (a : State d) (m : ℕ)
    (hstart : a.1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits)
    (hfirst : ∀ k < m, physicalBond (stateAt ω a k) ≠ physicalBond root)
    (hrootHit : physicalBond (stateAt ω a m) = physicalBond root) :
    ∀ᶠ n in atTop,
      let c := forceRootCut (physicalBond root) (cuts n)
      let V := CutVolume.mk (digitRootBox B digits n) c
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits c n
      namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inl a) =
        some (m + 1,.inr (stateAt ω a m)) ∧
      namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr (stateAt ω a m)) =
        some (m + 1,.inl a) := by
  let c n := forceRootCut (physicalBond root) (cuts n)
  let V n := CutVolume.mk (digitRootBox B digits n) (c n)
  let K n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits (c n) n
  let K₀ := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
  have hcore (x : Site d) : ∀ᶠ n in atTop, x ∈ K n ↔ x ∈ K₀ :=
    finiteMarkedGridCore_forceEscapingRoot_eventually hb lineCap trailCap incompleteCap expansion
      mark ω digits root hroot cuts hex hcuts x
  have hkeep (k : Fin m) :
      ∀ᶠ n in atTop, finiteBoxCut (V n) (physicalBond (stateAt ω a k)) = false := by
    let s := stateAt ω a k
    filter_upwards [hcuts (physicalBond s),hex s.1,hex (reverseState s).1] with n hc hx hy
    have hsites : ∀ x ∈ physicalBond s, x ∈ (V n).sites := by
      intro x h
      rcases Sym2.mem_iff.mp h with h | h
      · exact h.symm ▸ hx
      · exact h.symm ▸ hy
    change finiteBoxCut (V n) (physicalBond s) = false
    rw [finiteBoxCut,if_pos hsites]
    change forceRootCut (physicalBond root) (cuts n) (physicalBond s) = false
    rw [forceRootCut,if_neg (hfirst k k.isLt)]
    exact hc
  have hmiss (k : Fin (m + 1)) :
      ∀ᶠ n in atTop, 0 < k.val → (stateAt ω a k).1 ∉ K n :=
    (hcore (stateAt ω a k).1).mono fun _ hn hk hx =>
      havoid k hk (by have := k.isLt; omega) (hn.mp hx)
  filter_upwards [eventually_all.mpr hkeep,eventually_all.mpr hmiss,hcore a.1] with n hn hm hs
  change _ ∧ _
  have hhit : finiteBoxCut (V n) (physicalBond (stateAt ω a m)) = true := by
    rw [hrootHit]
    simp [finiteBoxCut,V,c,forceRootCut]
  have hf := namedReturn_of_frozen_firstCut ω (finiteBoxCut (V n)) (K n : Set (Site d)) a m
    (fun k hk => hn ⟨k,hk⟩) (fun k hk hkm => hm ⟨k,by omega⟩ hk) hhit
  have hs' : a.1 ∈ (K n : Set (Site d)) := hs.mpr hstart
  have hturn : namedTurn ω (K n : Set (Site d)) (.inl a) = .inl a := by
    simp only [namedTurn]
    exact ite_eq_left hs'
  exact ⟨hf,namedReturn_reverse ω _ _ _ _ _ (by simp) hturn hf⟩

end LorentzMirror.Homogenization
