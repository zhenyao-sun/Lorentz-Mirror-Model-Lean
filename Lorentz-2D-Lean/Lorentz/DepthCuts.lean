module

public import Lorentz.TerminalPacking

@[expose] public section

namespace Lorentz.Geometry

open Function

/-- First visit of an integer profile to a level or above. -/
noncomputable def firstAtLeast (f : ℕ → ℤ) (d : ℤ) (h : ∃ n, d ≤ f n) : ℕ :=
  Nat.find h

theorem firstAtLeast_le_of_hit (f : ℕ → ℤ) (d : ℤ) (h : ∃ n, d ≤ f n)
    {n : ℕ} (hn : d ≤ f n) : firstAtLeast f d h ≤ n :=
  Nat.find_min' h hn

theorem firstAtLeast_hits (f : ℕ → ℤ) (d : ℤ) (h : ∃ n, d ≤ f n) :
    d ≤ f (firstAtLeast f d h) :=
  Nat.find_spec h

theorem lt_before_firstAtLeast (f : ℕ → ℤ) (d : ℤ) (h : ∃ n, d ≤ f n)
    {n : ℕ} (hn : n < firstAtLeast f d h) : f n < d :=
  lt_of_not_ge (Nat.find_min h hn)

theorem firstAtLeast_exact (f : ℕ → ℤ) (d : ℤ) (h : ∃ n, d ≤ f n)
    (hstart : f 0 ≤ d) (hstep : ∀ n, f (n + 1) ≤ f n + 1) :
    f (firstAtLeast f d h) = d := by
  let n := firstAtLeast f d h
  have hhit : d ≤ f n := firstAtLeast_hits f d h
  cases hn : n with
  | zero =>
    rw [show firstAtLeast f d h = 0 from hn]
    exact le_antisymm hstart (hn ▸ hhit)
  | succ k =>
    have hk : k < firstAtLeast f d h := by rw [show firstAtLeast f d h = k + 1 from hn]; omega
    have hk' := lt_before_firstAtLeast f d h hk
    have he : f (k + 1) = d := by rw [hn] at hhit; have := hstep k; omega
    rw [show firstAtLeast f d h = k + 1 from hn]
    exact he

theorem firstAtLeast_strictMono_levels (f : ℕ → ℤ) {d e : ℤ}
    (hd : ∃ n, d ≤ f n) (he : ∃ n, e ≤ f n) (hlt : d < e)
    (hstart : f 0 ≤ d) (hstep : ∀ n, f (n + 1) ≤ f n + 1) :
    firstAtLeast f d hd < firstAtLeast f e he := by
  have hpos := firstAtLeast_hits f e he
  have hle := firstAtLeast_le_of_hit f d hd (hlt.le.trans hpos)
  by_contra! hn
  have heq := le_antisymm hle hn
  have hex := firstAtLeast_exact f d hd hstart hstep
  rw [heq] at hex
  omega

/-- Integer projection of the tail of the nth dart. -/
def depthProfile (axis : Axis) (ω : Config) (e : Dart) (n : ℕ) : ℤ :=
  match axis with
  | .horizontal => ((successor ω)^[n] e).tail.1
  | .vertical => ((successor ω)^[n] e).tail.2

theorem depthProfile_step_le (axis : Axis) (ω : Config) (e : Dart) (n : ℕ) :
    depthProfile axis ω e (n + 1) ≤ depthProfile axis ω e n + 1 := by
  let proj (d : Dart) : ℤ := match axis with
    | .horizontal => d.tail.1
    | .vertical => d.tail.2
  change proj ((successor ω)^[n + 1] e) ≤ proj ((successor ω)^[n] e) + 1
  rw [iterate_succ_apply']
  generalize (successor ω)^[n] e = a
  rcases a with ⟨⟨x, y⟩, d⟩
  cases axis <;> cases d <;> simp [proj, Dart.head, Direction.step]

theorem depthProfile_step_ge (axis : Axis) (ω : Config) (e : Dart) (n : ℕ) :
    depthProfile axis ω e n - 1 ≤ depthProfile axis ω e (n + 1) := by
  let proj (d : Dart) : ℤ := match axis with
    | .horizontal => d.tail.1
    | .vertical => d.tail.2
  change proj ((successor ω)^[n] e) - 1 ≤ proj ((successor ω)^[n + 1] e)
  rw [iterate_succ_apply']
  generalize (successor ω)^[n] e = a
  rcases a with ⟨⟨x, y⟩, d⟩
  cases axis <;> cases d <;> simp [proj, Dart.head, Direction.step] <;> omega

/-- In particular, consecutive prescribed depth levels produce disjoint
intervals of dart indices. The shared vertex at a hit is not a shared dart. -/
theorem depth_hit_intervals_disjoint (axis : Axis) (ω : Config) (e : Dart)
    {d₀ d₁ d₂ d₃ : ℤ}
    (h₀ : ∃ n, d₀ ≤ depthProfile axis ω e n) (h₁ : ∃ n, d₁ ≤ depthProfile axis ω e n)
    (h₂ : ∃ n, d₂ ≤ depthProfile axis ω e n) (h₃ : ∃ n, d₃ ≤ depthProfile axis ω e n)
    (h12 : d₁ ≤ d₂) :
    let f := depthProfile axis ω e
    Disjoint (Finset.Ico (firstAtLeast f d₀ h₀) (firstAtLeast f d₁ h₁))
      (Finset.Ico (firstAtLeast f d₂ h₂) (firstAtLeast f d₃ h₃)) := by
  intro f
  have hle := firstAtLeast_le_of_hit f d₁ h₁ (h12.trans (firstAtLeast_hits f d₂ h₂))
  simpa only [Finset.disjoint_left, Finset.mem_Ico] using
    (show ∀ n : ℕ, (firstAtLeast f d₀ h₀ ≤ n ∧ n < firstAtLeast f d₁ h₁) →
      ¬ (firstAtLeast f d₂ h₂ ≤ n ∧ n < firstAtLeast f d₃ h₃) by omega)

end Lorentz.Geometry
