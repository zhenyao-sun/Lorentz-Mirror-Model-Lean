import LorentzMirror.Escape.Coefficient.RawBridgeLength

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def RawBridgeWord.Admissible {d n : ℕ} {hd : 0 < d} (b : RawBridgeWord hd n) : Prop :=
  (∀ j, b.2.1.1.val j ≠ 0) ∧ (∀ j, b.2.2.val j ≠ 0) ∧
    Set.InjOn (runCoordinate b.2.1.1.val) (Set.Iio (n+2)) ∧
    Set.InjOn (runCoordinate b.2.2.val) (Set.Iio (n+2))

theorem RawBridgeWord.positive_first {d n : ℕ} {hd : 0 < d} (b : RawBridgeWord hd n) :
    0 < b.2.1.1.val 0 := by
  have h := b.2.1.2.isLt
  by_contra hn
  simp [OffsetCount,hn] at h

theorem PhysicalWord.toRaw_admissible {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n) :
    b.toRaw.Admissible := ⟨b.first_nonzero,b.second_nonzero,b.first_distinct,b.second_distinct⟩

theorem PhysicalWord.range_toRaw {d n : ℕ} {hd : 0 < d} :
    Set.range (PhysicalWord.toRaw (hd := hd) (n := n)) =
      {b : RawBridgeWord hd n | b.Admissible} := by
  ext b
  constructor
  · rintro ⟨w,rfl⟩
    exact w.toRaw_admissible
  · intro h
    obtain ⟨hf,hs,hfi,hsi⟩ := h
    let w : PhysicalWord hd n :=
      ⟨b.1.val,b.1.property,b.2.1.1.val,b.2.2.val,hf,hs,b.2.1.1.property,b.2.2.property,
        b.positive_first,hfi,hsi,b.2.1.2.val,
        by have h := b.2.1.2.isLt; simpa [OffsetCount,b.positive_first] using h⟩
    refine ⟨w,?_⟩
    rcases b with ⟨⟨k,hk⟩,⟨⟨u,hu⟩,o⟩,⟨v,hv⟩⟩
    rfl

theorem PhysicalWord.tsum_eq_admissible {d n : ℕ} {hd : 0 < d}
    (f : RawBridgeWord hd n → ℝ) :
    (∑' b : PhysicalWord hd n, f b.toRaw) =
      ∑' b : RawBridgeWord hd n, {b | b.Admissible}.indicator f b := by
  have h : (∑' b : PhysicalWord hd n, f b.toRaw) =
      ∑' b : Set.range (PhysicalWord.toRaw (hd := hd) (n := n)), f b.val :=
    (Equiv.ofInjective PhysicalWord.toRaw PhysicalWord.toRaw_injective).tsum_eq (fun b => f b.val)
  calc
    _ = _ := h.trans (tsum_subtype _ f)
    _ = _ := by rw [PhysicalWord.range_toRaw]

def admissibleBridgeMass {d : ℕ} (hd : 0 < d) (n R : ℕ) (t : ℝ) : ℝ :=
  ∑' b : RawBridgeWord hd n, {b | b.Admissible ∧ b.totalLength ≤ R}.indicator (RawBridgeWord.mass t) b

theorem admissibleBridgeMass_eq_wordSum {d : ℕ} (hd : 0 < d) (n R : ℕ) (t : ℝ) :
    admissibleBridgeMass hd n R t =
      ∑' b : PhysicalWord hd n, if b.schedule.period ≤ R then
        wordMass t b.first * wordMass t b.second else 0 := by
  classical
  calc
    _ = ∑' b : RawBridgeWord hd n, {b | b.Admissible}.indicator
        (fun b => if b.totalLength ≤ R then b.mass t else 0) b := by
      apply tsum_congr
      intro b
      by_cases ha : b.Admissible <;> by_cases hl : b.totalLength ≤ R <;>
        simp [Set.indicator,ha,hl]
    _ = _ := by
      rw [← PhysicalWord.tsum_eq_admissible]
      apply tsum_congr
      intro b
      rw [PhysicalWord.toRaw_totalLength]
      rfl

end

end LorentzMirror.Escape.Coefficient
