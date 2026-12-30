import LorentzMirror.Escape.RootLate.SeedGeometry

namespace LorentzMirror.Escape.RootLate

/-- Each candidate coordinate has fixed sign but its positive length can vary. -/
def signedOffset (forward : Bool) (n : ℕ) : ℤ := if forward then n else -(n : ℤ)

theorem signedOffset_inj (forward : Bool) : Function.Injective (signedOffset forward) := by
  intro a b h
  cases forward <;> simp [signedOffset] at h <;> exact h

theorem signedOffset_ne (forward : Bool) {n : ℕ} (hn : 0 < n) : signedOffset forward n ≠ 0 := by
  have hh := (signedOffset_inj forward).ne (Nat.ne_of_gt hn)
  exact fun h => hh (by simpa [signedOffset] using h)

def seedOfLengths {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) : SeedTrial d :=
  ⟨axis,x,fun j => signedOffset (forward j) (len j),fun j => signedOffset_ne _ (h j)⟩

theorem seed_lengths_arrival_injective {d : ℕ} (axis : Fin d ≃ Fin d) (x v : Site d)
    (forward : Fin d → Bool) :
    Function.Injective (fun len : {l : Fin d → ℕ // ∀ j, 0 < l j} =>
      (seedOfLengths axis x forward len.1 len.2).corner d + v) := by
  intro a b h
  apply Subtype.ext
  funext j
  apply signedOffset_inj (forward j)
  exact congrFun (SeedTrial.endpoint_displacement_inj
    (seedOfLengths axis x forward a.1 a.2) (seedOfLengths axis x forward b.1 b.2)
    rfl rfl v h) j

/-- Remove one length for each forbidden coordinate, with no probabilistic
cost or independence claim needed for the previous record. -/
def permittedLengths (L : ℕ) (x : ℤ) (forward : Bool) (forbidden : Finset ℤ) : Finset ℕ :=
  (Finset.Icc L (2*L)).filter (fun n => x + signedOffset forward n ∉ forbidden)

theorem permittedLengths_card (L : ℕ) (x : ℤ) (forward : Bool) (forbidden : Finset ℤ) :
    L + 1 ≤ (permittedLengths L x forward forbidden).card + forbidden.card := by
  classical
  let I := Finset.Icc L (2*L)
  let f := fun n => x + signedOffset forward n
  let B := I.filter fun n => f n ∈ forbidden
  have hf : Function.Injective f := fun _ _ h => signedOffset_inj forward (add_left_cancel h)
  have hB : B.card ≤ forbidden.card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · exact hf.injOn
  have hsum : (permittedLengths L x forward forbidden).card + B.card = I.card := by
    simpa [permittedLengths,I,B,f,Nat.add_comm] using
      Finset.card_filter_add_card_filter_not (s := I) (fun n => f n ∈ forbidden)
  have hi : I.card = L+1 := by rw [Nat.card_Icc]; omega
  omega

theorem seedOfLengths_agree_onSegment {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) {a b : Fin d → ℕ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (i : Fin d) (hprev : ∀ j < i, a j = b j) (z : ℤ) :
    (seedOfLengths axis x forward a ha).onSegment i z =
      (seedOfLengths axis x forward b hb).onSegment i z := by
  ext j
  obtain ⟨j, rfl⟩ := axis.surjective j
  change (seedOfLengths axis x forward a ha).onSegment i z
      ((seedOfLengths axis x forward a ha).axis j) =
    (seedOfLengths axis x forward b hb).onSegment i z
      ((seedOfLengths axis x forward b hb).axis j)
  rw [SeedTrial.onSegment_axis, SeedTrial.onSegment_axis]
  dsimp [seedOfLengths]
  by_cases h : j < i
  · simp [h, hprev j h]
  · simp [h]

end LorentzMirror.Escape.RootLate
