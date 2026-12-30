import LorentzMirror.Escape.Coefficient.AdmissibleBridgeLaw
import LorentzMirror.Escape.Coefficient.CollinearMass
import LorentzMirror.Escape.Coefficient.RegularEnvelope

open Filter Set Finset
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

open scoped Classical

def RawBridgeWord.badLeft {d n : ℕ} {hd : 0 < d} (b : RawBridgeWord hd n) : Prop :=
  ¬Set.InjOn (runCoordinate b.2.1.1.val) (Set.Iio (n+2))

def RawBridgeWord.badRight {d n : ℕ} {hd : 0 < d} (b : RawBridgeWord hd n) : Prop :=
  ¬Set.InjOn (runCoordinate b.2.2.val) (Set.Iio (n+2))

private theorem raw_pair_group {d n : ℕ} {hd : 0 < d}
    (f : OffsetRunWord (n+1) → ℝ) (g : ClosedRunWord (n+2) → ℝ)
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Summable f) (hg : Summable g) :
    (∑' b : RawBridgeWord hd n, f b.2.1 * g b.2.2) =
      ((d : ℝ)-1) * ((∑' u, f u) * ∑' v, g v) := by
  have h₁ := productMass_hasSum hf₀ hg₀ hf.hasSum hg.hasSum
  have hk : HasSum (fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ)) ((d : ℝ)-1) := by
    have hd' : 1 ≤ d := hd
    convert hasSum_fintype (fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ)) using 1
    simp [Fintype.card_subtype_compl,Nat.cast_sub hd']
  have h₂ := productMass_hasSum
    (f := fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ))
    (g := fun p : OffsetRunWord (n+1) × ClosedRunWord (n+2) => f p.1 * g p.2)
    (fun _ => zero_le_one)
    (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2)) hk h₁
  simpa only [one_mul] using h₂.tsum_eq

private theorem rawBadLeft_le {d n : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑' b : RawBridgeWord hd n, if b.badLeft then b.mass t else 0) ≤
      ((d : ℝ)-1) * (((n+2 : ℕ) : ℝ)^2 * t^2 / 16) := by
  classical
  let f (u : OffsetRunWord (n+1)) :=
    if Set.InjOn (runCoordinate u.1.val) (Set.Iio (n+2)) then 0 else wordMass t u.1.val
  let g (v : ClosedRunWord (n+2)) := wordMass t v.val
  have hf₀ (u : OffsetRunWord (n+1)) : 0 ≤ f u := by
    unfold f
    split
    · exact le_rfl
    · exact wordMass_nonneg ht.le ht1 _
  have hf : Summable f := Summable.of_nonneg_of_le hf₀
    (fun z => by unfold f; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl)
    (offsetRunWord_mass_hasSum ht ht1 n).summable
  have hg := closedRunWord_mass_hasSum ht ht1 n
  have he (b : RawBridgeWord hd n) : (if b.badLeft then b.mass t else 0) = f b.2.1 * g b.2.2 := by
    by_cases h : Set.InjOn (runCoordinate b.2.1.1.val) (Set.Iio (n+2)) <;>
      simp [RawBridgeWord.badLeft,RawBridgeWord.mass,f,g,h]
  simp_rw [he]
  rw [raw_pair_group f g hf₀ (fun _ => wordMass_nonneg ht.le ht1 _) hf hg.summable,hg.tsum_eq]
  have ha : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ (d:ℝ)-1)
  have hb₀ : 0 ≤ bridgeMass t n := signedSum_nonneg ht.le ht1 _ _
  have h := mul_le_mul (offsetWord_collinearMass_le ht ht1 n) (signedSum_le ht ht1 (n+1) 0)
    hb₀ (by positivity : 0 ≤ ((n+2 : ℕ) : ℝ)^2 * (t/8))
  change (∑' a, f a) * bridgeMass t n ≤ _ at h
  exact h.trans (by ring_nf; rfl)

private theorem rawBadRight_le {d n : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑' b : RawBridgeWord hd n, if b.badRight then b.mass t else 0) ≤
      ((d : ℝ)-1) * (((n+2 : ℕ) : ℝ)^2 * t^2 / 16) := by
  classical
  let f (u : OffsetRunWord (n+1)) := wordMass t u.1.val
  let g (v : ClosedRunWord (n+2)) :=
    if Set.InjOn (runCoordinate v.val) (Set.Iio (n+2)) then 0 else wordMass t v.val
  have hg₀ (v : ClosedRunWord (n+2)) : 0 ≤ g v := by
    unfold g
    split
    · exact le_rfl
    · exact wordMass_nonneg ht.le ht1 _
  have hg : Summable g := Summable.of_nonneg_of_le hg₀
    (fun z => by unfold g; split; exact wordMass_nonneg ht.le ht1 _; exact le_rfl)
    (closedRunWord_mass_hasSum ht ht1 n).summable
  have hf := offsetRunWord_mass_hasSum ht ht1 n
  have he (b : RawBridgeWord hd n) : (if b.badRight then b.mass t else 0) = f b.2.1 * g b.2.2 := by
    by_cases h : Set.InjOn (runCoordinate b.2.2.val) (Set.Iio (n+2)) <;>
      simp [RawBridgeWord.badRight,RawBridgeWord.mass,f,g,h]
  simp_rw [he]
  rw [raw_pair_group f g (fun _ => wordMass_nonneg ht.le ht1 _) hg₀ hf.summable hg,hf.tsum_eq]
  have ha : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ (d:ℝ)-1)
  have hg' : 0 ≤ ∑' v, g v := tsum_nonneg hg₀
  have h := mul_le_mul (show bridgeMoment t n/2 ≤ 1/4 by linarith [bridgeMoment_le ht ht1 n])
    (closedWord_collinearMass_le ht ht1 (n+2)) hg' (by norm_num : 0 ≤ (1/4:ℝ))
  change bridgeMoment t n / 2 * (∑' v, g v) ≤ _ at h
  exact h.trans (by ring_nf; rfl)

theorem bridge_discarded_mass_le {d : ℕ} (hd : 0 < d) {n R : ℕ} {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑' b : RawBridgeWord hd n, b.mass t) - admissibleBridgeMass hd n R t ≤
      ((d : ℝ)-1) * (((n+2 : ℕ) : ℝ)^2 * t^2 / 8) + longBridgeMass hd n R t := by
  classical
  let M := RawBridgeWord.mass (hd := hd) (n := n) t
  let f := {b : RawBridgeWord hd n | b.Admissible ∧ b.totalLength ≤ R}.indicator M
  let L := fun b : RawBridgeWord hd n => if b.badLeft then M b else 0
  let K := fun b : RawBridgeWord hd n => if b.badRight then M b else 0
  let T := fun b : RawBridgeWord hd n => if R < b.totalLength then M b else 0
  have hs := (rawBridgeWord_mass_hasSum hd ht ht1 n).summable
  have hM (b : RawBridgeWord hd n) : 0 ≤ M b := mul_nonneg (wordMass_nonneg ht.le ht1 _) (wordMass_nonneg ht.le ht1 _)
  have hsub (P : RawBridgeWord hd n → Prop) [DecidablePred P] :
      Summable (fun b => if P b then M b else 0) :=
    Summable.of_nonneg_of_le (fun b => by split; exact hM b; exact le_rfl)
      (fun b => by split; exact le_rfl; exact hM b) hs
  have hf : Summable f := hs.indicator _
  have hL : Summable L := hsub _
  have hK : Summable K := hsub _
  have hT : Summable T := hsub _
  have hle (b : RawBridgeWord hd n) : M b - f b ≤ L b + K b + T b := by
    have hf₀ : 0 ≤ f b := by unfold f Set.indicator; split; exact hM b; exact le_rfl
    have hL₀ : 0 ≤ L b := by unfold L; split; exact hM b; exact le_rfl
    have hK₀ : 0 ≤ K b := by unfold K; split; exact hM b; exact le_rfl
    have hT₀ : 0 ≤ T b := by unfold T; split; exact hM b; exact le_rfl
    by_cases hcut : R < b.totalLength
    · have he : T b = M b := if_pos hcut
      linarith
    by_cases hl : b.badLeft
    · have he : L b = M b := if_pos hl
      linarith
    by_cases hk : b.badRight
    · have he : K b = M b := if_pos hk
      linarith
    by_cases had : b.Admissible
    · have hh : b ∈ {x : RawBridgeWord hd n | x.Admissible ∧ x.totalLength ≤ R} :=
        ⟨had,le_of_not_gt hcut⟩
      have he : f b = M b := Set.indicator_of_mem hh _
      linarith
    have hn : (∃ j, b.2.1.1.val j = 0) ∨ (∃ j, b.2.2.val j = 0) := by
      by_contra! h
      exact had ⟨h.1,h.2,not_not.mp hl,not_not.mp hk⟩
    have he : M b = 0 := by
      rcases hn with ⟨j,h⟩ | ⟨j,h⟩
      · have hz : wordMass t b.2.1.1.val = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [signedMass,h])
        simp [M,RawBridgeWord.mass,hz]
      · have hz : wordMass t b.2.2.val = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [signedMass,h])
        simp [M,RawBridgeWord.mass,hz]
    linarith
  have hh := (hs.sub hf).tsum_le_tsum hle ((hL.add hK).add hT)
  rw [hs.tsum_sub hf,(hL.add hK).tsum_add hT,hL.tsum_add hK] at hh
  change (∑' b, M b) - (∑' b, f b) ≤ _
  exact hh.trans (by
    have h₁ := rawBadLeft_le (n := n) hd ht ht1
    have h₂ := rawBadRight_le (n := n) hd ht ht1
    change (∑' b, L b) ≤ _ at h₁
    change (∑' b, K b) ≤ _ at h₂
    change _ ≤ _ + ∑' b, T b
    linarith)

end

end LorentzMirror.Escape.Coefficient
