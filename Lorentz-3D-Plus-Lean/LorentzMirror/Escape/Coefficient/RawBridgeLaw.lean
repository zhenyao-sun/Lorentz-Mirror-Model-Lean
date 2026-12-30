import LorentzMirror.Escape.Coefficient.RegularWordLaw

open Finset

namespace LorentzMirror.Escape.Coefficient

noncomputable section

abbrev ClosedRunWord (l : ℕ) := {u : Fin l → ℤ // wordTotal u = 0}

abbrev OffsetCount (u : ClosedRunWord (l+1)) :=
  if 0 < u.val 0 then (u.val 0).natAbs else 0

abbrev OffsetRunWord (l : ℕ) := Σ u : ClosedRunWord (l+1), Fin (OffsetCount u)

/-- All pairs of closing words with a root offset and transverse axis,
before requiring nonzero entries, distinct lines, or a time cutoff. -/
abbrev RawBridgeWord {d : ℕ} (hd : 0 < d) (n : ℕ) :=
  {k : Fin d // k ≠ (Port.first hd).1} × (OffsetRunWord (n+1) × ClosedRunWord (n+2))

def RawBridgeWord.mass {d n : ℕ} {hd : 0 < d} (t : ℝ) (b : RawBridgeWord hd n) : ℝ :=
  wordMass t b.2.1.1.val * wordMass t b.2.2.val

def PhysicalWord.toRaw {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n) : RawBridgeWord hd n :=
  (⟨b.transverse,b.transverse_ne⟩,
    (⟨⟨b.first,b.first_closed⟩,⟨b.offset,by simpa [OffsetCount,b.positive_first] using b.offset_lt⟩⟩,
      ⟨b.second,b.second_closed⟩))

theorem PhysicalWord.toRaw_injective {d n : ℕ} {hd : 0 < d} :
    Function.Injective (PhysicalWord.toRaw (hd := hd) (n := n)) := by
  intro b c h
  apply PhysicalWord.data_injective
  exact congrArg (fun a : RawBridgeWord hd n =>
    (a.1.val,a.2.1.1.val,a.2.2.val,a.2.1.2.val)) h

theorem offsetRunWord_mass_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    HasSum (fun u : OffsetRunWord (n+1) => wordMass t u.1.val) (bridgeMoment t n / 2) := by
  let f := fun u : OffsetRunWord (n+1) => wordMass t u.1.val
  have hs₁ (u : ClosedRunWord (n+2)) : Summable fun j : Fin (OffsetCount u) => f ⟨u,j⟩ :=
    (hasSum_fintype _).summable
  have hs₂ : Summable (fun u : ClosedRunWord (n+2) => ∑' j : Fin (OffsetCount u), f ⟨u,j⟩) := by
    have h := (wordMass_weightedFirst_summable ht ht1 (n+1)).subtype (wordTotal · = 0)
    refine Summable.of_nonneg_of_le ?_ ?_ h
    · intro u
      exact tsum_nonneg fun j => wordMass_nonneg ht.le ht1 _
    · intro u
      simp only [f,tsum_fintype,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (wordMass_nonneg ht.le ht1 _)
      unfold OffsetCount
      split <;> simp
  have hs : Summable f := (summable_sigma_of_nonneg (fun _ => wordMass_nonneg ht.le ht1 _)).mpr
    ⟨hs₁,hs₂⟩
  convert hs.hasSum using 1
  rw [hs.tsum_sigma' hs₁]
  simpa only [f,tsum_fintype] using (closedWord_rootOffsets_eq_half_bridgeMoment ht ht1 n).symm

theorem closedRunWord_mass_hasSum {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    HasSum (fun v : ClosedRunWord (n+2) => wordMass t v.val) (bridgeMass t n) := by
  have h := (wordMass_hasSum ht ht1 (n+2)).summable.subtype (wordTotal · = 0)
  have he := wordTotalMass_eq_signedSum ht ht1 (n+1) 0
  change HasSum _ (signedSum t (n+1) 0)
  rw [← he]
  exact h.hasSum

set_option maxHeartbeats 600000 in
theorem rawBridgeWord_mass_hasSum {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    HasSum (RawBridgeWord.mass (hd := hd) (n := n) t)
      (((d : ℝ)-1) * (bridgeMoment t n / 2 * bridgeMass t n)) := by
  have hs₁ := productMass_hasSum
    (f := fun u : OffsetRunWord (n+1) => wordMass t u.1.val)
    (g := fun v : ClosedRunWord (n+2) => wordMass t v.val)
    (fun _ => wordMass_nonneg ht.le ht1 _) (fun _ => wordMass_nonneg ht.le ht1 _)
    (offsetRunWord_mass_hasSum ht ht1 n) (closedRunWord_mass_hasSum ht ht1 n)
  have hk : HasSum (fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ)) ((d : ℝ)-1) := by
    have hd' : 1 ≤ d := hd
    convert hasSum_fintype (fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ)) using 1
    simp [Fintype.card_subtype_compl, Nat.cast_sub hd']
  change HasSum (fun b : RawBridgeWord hd n => wordMass t b.2.1.1.val * wordMass t b.2.2.val) _
  simpa only [RawBridgeWord.mass,one_mul] using
    productMass_hasSum (f := fun _ : {k : Fin d // k ≠ (Port.first hd).1} => (1:ℝ))
      (g := fun p : OffsetRunWord (n+1) × ClosedRunWord (n+2) => wordMass t p.1.1.val * wordMass t p.2.val)
      (fun _ => zero_le_one) (fun p => mul_nonneg (wordMass_nonneg ht.le ht1 p.1.1.val) (wordMass_nonneg ht.le ht1 p.2.val)) hk hs₁

/-- Dropping geometric restrictions only increases the uncorrected mass. -/
theorem physicalWord_baseMass_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) :
    (∑' b : PhysicalWord hd n, wordMass t b.first * wordMass t b.second) ≤
      ((d : ℝ)-1) * (bridgeMoment t n / 2 * bridgeMass t n) := by
  let f := RawBridgeWord.mass (hd := hd) (n := n) t
  have h := rawBridgeWord_mass_hasSum hd ht ht1 n
  have hf := h.summable.comp_injective PhysicalWord.toRaw_injective
  rw [← h.tsum_eq]
  exact hf.tsum_le_tsum_of_inj PhysicalWord.toRaw PhysicalWord.toRaw_injective
    (fun a _ => mul_nonneg (wordMass_nonneg ht.le ht1 _) (wordMass_nonneg ht.le ht1 _))
    (fun _ => le_rfl) h.summable

end

end LorentzMirror.Escape.Coefficient
