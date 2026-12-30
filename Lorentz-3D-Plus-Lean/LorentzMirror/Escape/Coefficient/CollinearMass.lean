import LorentzMirror.Escape.Coefficient.BadSubsum

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

open scoped Classical

private theorem badCoordinate_mass_le {Ω : Type*} {l : ℕ} (f : Ω → ℝ)
    (v : Ω → Fin l → ℤ) (hf : Summable f) (hf₀ : 0 ≤ f) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ a b : Fin l, a < b →
      (∑' z, if runCoordinate (v z) a = runCoordinate (v z) b then f z else 0) ≤ C) :
    (∑' z, if Set.InjOn (runCoordinate (v z)) (Set.Iio l) then 0 else f z) ≤
      (l : ℝ)^2 * C := by
  classical
  let g := fun z => if Set.InjOn (runCoordinate (v z)) (Set.Iio l) then 0 else f z
  let H := fun (p : Fin l × Fin l) z =>
    if p.1 < p.2 ∧ runCoordinate (v z) p.1 = runCoordinate (v z) p.2 then f z else 0
  have hh₀ (p : Fin l × Fin l) : 0 ≤ H p := fun z => by unfold H; split; exact hf₀ z; exact le_rfl
  have hh (p : Fin l × Fin l) : Summable (H p) :=
    Summable.of_nonneg_of_le (hh₀ p) (fun z => by unfold H; split; exact le_rfl; exact hf₀ z) hf
  have hg₀ : 0 ≤ g := fun z => by unfold g; split; exact le_rfl; exact hf₀ z
  have hg : Summable g := Summable.of_nonneg_of_le hg₀
    (fun z => by unfold g; split; exact hf₀ z; exact le_rfl) hf
  have hdom (z : Ω) : g z ≤ ∑ p, H p z := by
    unfold g
    split
    · exact sum_nonneg fun p _ => hh₀ p z
    · rename_i h
      obtain ⟨a,b,ha,hb,he,hab⟩ : ∃ a b : ℕ, a < l ∧ b < l ∧
          runCoordinate (v z) a = runCoordinate (v z) b ∧ a ≠ b := by
        simpa [Set.InjOn] using h
      let p : Fin l × Fin l := if a < b then (⟨a,ha⟩,⟨b,hb⟩) else (⟨b,hb⟩,⟨a,ha⟩)
      have hp : p.1 < p.2 ∧ runCoordinate (v z) p.1 = runCoordinate (v z) p.2 := by
        by_cases ht : a < b
        · exact ⟨by simpa [p,ht] using ht,by simpa [p,ht] using he⟩
        · have ht' : b < a := by omega
          exact ⟨by simpa [p,ht] using ht',by simpa [p,ht] using he.symm⟩
      have h := single_le_sum (s := (univ : Finset (Fin l × Fin l)))
        (f := fun p => H p z) (fun p _ => hh₀ p z) (mem_univ p)
      simpa only [H,if_pos hp] using h
  have hsum := hasSum_sum (s := (univ : Finset (Fin l × Fin l))) (fun p _ => (hh p).hasSum)
  have hbound := hg.tsum_le_tsum hdom hsum.summable
  rw [hsum.tsum_eq] at hbound
  refine hbound.trans ?_
  calc
    (∑ p : Fin l × Fin l, ∑' z, H p z) ≤ ∑ _ : Fin l × Fin l, C := by
      apply sum_le_sum
      intro p _
      by_cases hp : p.1 < p.2
      · simpa only [H,hp,true_and] using hpair p.1 p.2 hp
      · simp [H,hp,hC]
    _ = _ := by simp [nsmul_eq_mul,pow_two,Nat.cast_mul]

theorem closedWord_collinearMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (l : ℕ) :
    (∑' u : ClosedRunWord l,
      if Set.InjOn (runCoordinate u.val) (Set.Iio l) then 0 else wordMass t u.val) ≤
      (l : ℝ)^2 * (t/2)^2 := by
  classical
  apply badCoordinate_mass_le (f := fun u : ClosedRunWord l => wordMass t u.val)
    (v := Subtype.val) ((wordMass_hasSum ht ht1 l).summable.subtype _)
    (fun _ => wordMass_nonneg ht.le ht1 _) (by positivity)
  intro a b hab
  let P := runInterval l a.val b.val
  let F := fun u : ClosedRunWord l => if runCoordinate u.val a = runCoordinate u.val b then
    wordMass t u.val else 0
  let G := fun u : ClosedRunWord l => if wordTotal (leftWord (maskIndexEquiv P) u.val) = 0 then
    wordMass t u.val else 0
  have h₁ : 0 < P.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,hab⟩⟩
  have h₂ : 0 < Pᶜ.card := card_pos.mpr ⟨b,mem_compl.mpr (by simp [P,runInterval])⟩
  have hG₀ (z : ClosedRunWord l) : 0 ≤ G z := by
    unfold G
    split
    · exact wordMass_nonneg ht.le ht1 _
    · exact le_rfl
  have hG : Summable G := Summable.of_nonneg_of_le hG₀
    (fun z => by unfold G; split; exact le_rfl; exact wordMass_nonneg ht.le ht1 _)
    ((wordMass_hasSum ht ht1 l).summable.subtype _)
  have hdom (z : ClosedRunWord l) : F z ≤ G z := by
    unfold F
    split
    · rename_i he
      have h := collinearRuns_two_closing_blocks z.val hab b.isLt z.property he
      exact le_of_eq (if_pos h.2.2.1).symm
    · exact hG₀ z
  have hF : Summable F := Summable.of_nonneg_of_le
    (fun z => by unfold F; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl) hdom hG
  exact (hF.tsum_le_tsum hdom hG).trans (closedWord_badMask_le ht ht1 P h₁ h₂)

theorem offsetWord_collinearMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    (∑' u : OffsetRunWord (n+1),
      if Set.InjOn (runCoordinate u.1.val) (Set.Iio (n+2)) then 0 else wordMass t u.1.val) ≤
      ((n+2 : ℕ) : ℝ)^2 * (t/8) := by
  classical
  apply badCoordinate_mass_le (f := fun u : OffsetRunWord (n+1) => wordMass t u.1.val)
    (v := fun u => u.1.val) (offsetRunWord_mass_hasSum ht ht1 n).summable
    (fun _ => wordMass_nonneg ht.le ht1 _) (by positivity)
  intro a b hab
  let P := runInterval (n+2) a.val b.val
  let F := fun u : OffsetRunWord (n+1) => if runCoordinate u.1.val a = runCoordinate u.1.val b then
    wordMass t u.1.val else 0
  let G := fun u : OffsetRunWord (n+1) => if wordTotal (leftWord (maskIndexEquiv P) u.1.val) = 0 then
    wordMass t u.1.val else 0
  have h₁ : 0 < P.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,hab⟩⟩
  have h₂ : 0 < Pᶜ.card := card_pos.mpr ⟨b,mem_compl.mpr (by simp [P,runInterval])⟩
  have hG₀ (z : OffsetRunWord (n+1)) : 0 ≤ G z := by
    unfold G
    split
    · exact wordMass_nonneg ht.le ht1 _
    · exact le_rfl
  have hG : Summable G := Summable.of_nonneg_of_le hG₀
    (fun z => by unfold G; split; exact le_rfl; exact wordMass_nonneg ht.le ht1 _)
    (offsetRunWord_mass_hasSum ht ht1 n).summable
  have hdom (z : OffsetRunWord (n+1)) : F z ≤ G z := by
    unfold F
    split
    · rename_i he
      have h := collinearRuns_two_closing_blocks z.1.val hab b.isLt z.1.property he
      exact le_of_eq (if_pos h.2.2.1).symm
    · exact hG₀ z
  have hF : Summable F := Summable.of_nonneg_of_le
    (fun z => by unfold F; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl) hdom hG
  exact (hF.tsum_le_tsum hdom hG).trans (offsetRunWord_badMask_le_any ht ht1 P h₁ h₂)

end

end LorentzMirror.Escape.Coefficient
