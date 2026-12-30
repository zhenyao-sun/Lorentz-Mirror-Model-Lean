import LorentzMirror.Homogenization.SignedErgodicity.WindowCollisionMultiplicity
import LorentzMirror.Homogenization.RootedActivity
import LorentzMirror.Escape.Retention.ClippedTripleGeometry

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Named infinite-path incidences reached within a fixed number of
physical steps from a translated observation window. -/
def ChronologicalReach (ω : Environment d) (B depth : ℕ) (win : Finset (State d))
    (q : Site d) (a : State d) : Prop :=
  ∃ s ∈ win, ∃ k < depth,
    stateAtInt ω (shiftState (fun i => (B : ℤ)*q i) s) (k : ℤ) = a

/-- A unique reverse physical orbit identifies the root cell from the
time and the window offset. This bounds the load of a retained
incidence even when many windows observe its trajectory. -/
theorem chronologicalReach_card_le (ω : Environment d) {B : ℕ} (hB : 0 < B)
    (depth : ℕ) (win : Finset (State d)) (I : Finset (Site d)) (a : State d) :
    (I.filter (fun q => ChronologicalReach ω B depth win q a)).card ≤ win.card*depth := by
  let hits := I.filter (fun q => ChronologicalReach ω B depth win q a)
  have hh (q : Site d) (hq : q ∈ hits) :
      ∃ s ∈ win, ∃ k ∈ Finset.range depth,
        stateAtInt ω (shiftState (fun i => (B : ℤ)*q i) s) (k : ℤ) = a := by
    obtain ⟨s,hs,k,hk,he⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨s,hs,k,Finset.mem_range.mpr hk,he⟩
  choose s hs k hk he using hh
  by_cases h : hits.Nonempty
  swap
  · change hits.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨q₀,h₀⟩ := h
  let f (q : Site d) : State d × ℕ := if hq : q ∈ hits then (s q hq,k q hq) else (s q₀ h₀,k q₀ h₀)
  have hcard : hits.card ≤ (win ×ˢ Finset.range depth).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      change q ∈ hits at hq
      rw [show f q = (s q hq,k q hq) from dif_pos hq]
      exact Finset.mem_product.mpr ⟨hs q hq,hk q hq⟩
    · intro q hq r hr hqr
      change q ∈ hits at hq
      change r ∈ hits at hr
      have hf : (s q hq,k q hq) = (s r hr,k r hr) :=
        (dif_pos hq).symm.trans (hqr.trans (dif_pos hr))
      have hstate := (he q hq).trans (he r hr).symm
      have hsameS : s q hq = s r hr := congrArg Prod.fst hf
      have hsameK : k q hq = k r hr := congrArg Prod.snd hf
      rw [hsameS,hsameK] at hstate
      have hback := congrArg (fun t => stateAtInt ω t (-(k r hr : ℤ))) hstate
      simp only [stateAtInt_add,neg_add_cancel,stateAtInt_zero] at hback
      funext i
      have hi := congrFun (congrArg Prod.fst hback) i
      change (B : ℤ)*q i+(s r hr).1 i = (B : ℤ)*r i+(s r hr).1 i at hi
      have hpos : (0 : ℤ) < B := by exact_mod_cast hB
      exact mul_left_cancel₀ hpos.ne' (add_right_cancel hi)
  simpa only [Finset.card_product,Finset.card_range] using hcard

/-- A chronological witness moves at most one lattice unit per step
in every coordinate. -/
theorem physicalStep_coordinate_displacement_le (ω : Environment d) (a : State d)
    (k : ℕ) (i : Fin d) :
    |(stateAt ω a k).1 i-a.1 i| ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t := stateAt ω a k
    have hd : |Port.displacement t.2 i| ≤ 1 := by
      unfold Port.displacement
      split <;> (try split) <;> norm_num
    rw [stateAt_succ]
    change |t.1 i+Port.displacement t.2 i-a.1 i| ≤ _
    rw [show t.1 i+Port.displacement t.2 i-a.1 i =
      (t.1 i-a.1 i)+Port.displacement t.2 i by ring]
    change |t.1 i-a.1 i| ≤ (k : ℤ) at ih
    exact (abs_add_le _ _).trans (by omega)

/-- A physical witness with depth at most \(BJ\) stays inside the
enlargement by \(J\) elementary cells on both sides. -/
theorem chronologicalReach_site_mem_general_enlargement (ω : Environment d) {B R depth J W : ℕ}
    (hdepth : depth ≤ B*J) (win : Finset (State d))
    (hwin : ∀ s ∈ win, s.1 ∈ Moments.CutVolume.cellSites (fun _ => -(B : ℤ)*(W : ℤ)) (B*(2*W+1)))
    (q : Site d) (hq : q ∈ Moments.CutVolume.cellSites 0 R)
    (a : State d) (ha : ChronologicalReach ω B depth win q a) :
    a.1 ∈ Moments.CutVolume.cellSites (fun _ => -(B : ℤ)*((J+W : ℕ) : ℤ)) (B*(R+2*(J+W))) := by
  obtain ⟨s,hs,k,hk,h⟩ := ha
  let t := shiftState (fun i => (B : ℤ)*q i) s
  have haEq : stateAt ω t k = a := h
  apply Retention.mem_cellSites_iff_coordinates.mpr
  intro i
  have hw := Retention.mem_cellSites_iff_coordinates.mp (hwin s hs) i
  have hq' := Retention.mem_cellSites_iff_coordinates.mp hq i
  simp only [Pi.zero_apply,zero_add] at hw hq'
  have hh := physicalStep_coordinate_displacement_le ω t k i
  rw [haEq,abs_le] at hh
  change -(k : ℤ) ≤ a.1 i-((B : ℤ)*q i+s.1 i) ∧
    a.1 i-((B : ℤ)*q i+s.1 i) ≤ k at hh
  have hB : (0 : ℤ) ≤ B := by positivity
  have hlo := mul_nonneg hB hq'.1
  have hhi := mul_le_mul_of_nonneg_left (show q i+1 ≤ (R : ℤ) by omega) hB
  have hk' : (k : ℤ) ≤ (B : ℤ)*(J : ℤ) := by exact_mod_cast hk.le.trans hdepth
  push_cast at hw ⊢
  constructor <;> nlinarith only [hw.1,hw.2,hh.1,hh.2,hlo,hhi,hk']

/-- A cell-local witness uses the special case with no initial margin. -/
theorem chronologicalReach_site_mem_enlargement (ω : Environment d) {B R depth J : ℕ}
    (hdepth : depth ≤ B*J) (win : Finset (State d))
    (hwin : ∀ s ∈ win, s.1 ∈ Moments.CutVolume.cellSites 0 B)
    (q : Site d) (hq : q ∈ Moments.CutVolume.cellSites 0 R)
    (a : State d) (ha : ChronologicalReach ω B depth win q a) :
    a.1 ∈ Moments.CutVolume.cellSites (fun _ => -(B : ℤ)*(J : ℤ)) (B*(R+2*J)) := by
  simpa using chronologicalReach_site_mem_general_enlargement ω (W := 0) hdepth win
    (by
      intro s hs
      simpa only [Nat.cast_zero,mul_zero,Nat.mul_zero,zero_add,Nat.mul_one,
        show (fun _ : Fin d => (0 : ℤ)) = 0 from rfl] using hwin s hs) q hq a ha

end LorentzMirror.Homogenization
