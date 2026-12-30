import LorentzMirror.Homogenization.RootedCoreCellTranslation
import LorentzMirror.Homogenization.ZeroOrbitCellTranslation

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Both kept and terminal physical labels are transported with their
site and port names. -/
def shiftDart (x : Site d) : PhysicalDart d → PhysicalDart d :=
  Sum.map (shiftState x) (shiftState x)

theorem shiftDart_injective (x : Site d) : Function.Injective (shiftDart x) :=
  Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩

theorem namedReturn_cellTranslate (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (x : Site d) (a : PhysicalDart d) :
    namedReturn ω cut K (shiftDart x a) =
      (namedReturn (translate x ω) (cut ∘ shiftBond x) ((x + ·) ⁻¹' K) a).map
        (Prod.map id (shiftDart x)) := by
  let K' := (x + ·) ⁻¹' K
  let cut' := cut ∘ shiftBond x
  have hcross : Function.Semiconj (shiftDart x) (namedCross cut') (namedCross cut) := by
    intro t
    cases t with
    | inr a => rfl
    | inl a =>
      unfold cut'
      have he : cut (shiftBond x (physicalBond a)) = cut (physicalBond (shiftState x a)) := by
        rw [physicalBond_shiftState]
      by_cases h : cut (shiftBond x (physicalBond a)) = true <;>
        simp [namedCross,Function.comp_apply,shiftDart,h,← he]
  have hturn : Function.Semiconj (shiftDart x) (namedTurn (translate x ω) K') (namedTurn ω K) := by
    intro t
    cases t with
    | inr a => rfl
    | inl a =>
      by_cases ha : x + a.1 ∈ K
      · simp [namedTurn,shiftDart,shiftState,K',ha]
      · simp [namedTurn,shiftDart,shiftState,translate,K',ha]
  have hstep : Function.Semiconj (shiftDart x)
      (namedStep (translate x ω) cut' K') (namedStep ω cut K) := hturn.comp_right hcross
  let A := namedStep (translate x ω) cut' K'
  let Z := namedStep ω cut K
  have hi (n : ℕ) : shiftDart x ((A^[n]) a) = (Z^[n]) (shiftDart x a) :=
    hstep.iterate_right n a
  have hf (n : ℕ) :
      namedTurn (translate x ω) K' ((A^[n]) a) = (A^[n]) a ↔
        namedTurn ω K ((Z^[n]) (shiftDart x a)) = (Z^[n]) (shiftDart x a) := by
    rw [← hi n,← hturn,(shiftDart_injective x).eq_iff]
  classical
  by_cases h : ∃ n, 0 < n ∧ namedTurn (translate x ω) K' ((A^[n]) a) = (A^[n]) a
  · let m := Nat.find h
    have hm := Nat.find_spec h
    have hprev k (hk : 0 < k) (hkm : k < m) :
        namedTurn (translate x ω) K' ((A^[k]) a) ≠ (A^[k]) a :=
      fun he => (Nat.not_lt_of_ge (Nat.find_min' h ⟨hk,he⟩)) hkm
    rw [namedReturn_eq_of_witness ω cut K _ m hm.1 ((hf m).mp hm.2)
      (fun k hk hkm => (not_congr (hf k)).mp (hprev k hk hkm))]
    rw [namedReturn_eq_of_witness (translate x ω) cut' K' a m hm.1 hm.2 hprev]
    simp only [Option.map_some,Prod.map_apply,id_eq]
    exact congrArg (fun t => some (m,t)) (hi m).symm
  · have hz : ¬ ∃ n, 0 < n ∧ namedTurn ω K ((Z^[n]) (shiftDart x a)) = (Z^[n]) (shiftDart x a) :=
      fun ⟨n,hn,hstop⟩ => h ⟨n,hn,(hf n).mpr hstop⟩
    unfold namedReturn
    rw [dite_eq_right h,dite_eq_right hz]
    rfl

theorem zeroCurrentEndpoint_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x : Site d) (a : State d) :
    zeroCurrentEndpoint ω K (shiftState x a) =
      (zeroCurrentEndpoint (translate x ω) ((x + ·) ⁻¹' K) a).map (shiftDart x) := by
  have he := namedReturn_cellTranslate ω (fun _ => false) K x (.inl a)
  change namedReturn ω (fun _ => false) K (.inl (shiftState x a)) = _ at he
  unfold zeroCurrentEndpoint
  rw [he]
  simp only [Option.map_map]
  rfl

theorem zeroCurrentPorts_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x y : Site d) :
    zeroCurrentPorts (translate x ω) ((x + ·) ⁻¹' K) y = zeroCurrentPorts ω K (x+y) := by
  ext p
  simp only [zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_preimage]
  exact and_congr_right fun _ => nonreturning_translate_iff ω x (y,p)

end LorentzMirror.Homogenization
