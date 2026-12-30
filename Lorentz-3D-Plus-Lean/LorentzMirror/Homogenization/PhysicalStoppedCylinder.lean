import LorentzMirror.Homogenization.CommonPathSigns
import LorentzMirror.Homogenization.JointStoppedCylinder

open Filter MeasureTheory Function
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Every named dart on the real first path agrees on sufficiently large
finite boxes. The final position preserves the individual terminal,
and the total physical crossing length has also stabilized. -/
theorem FullNamedPathWitness.eventually_readout {ω : Environment d}
    {cut : PhysicalBond d → Bool} {a : State d} (w : FullNamedPathWitness ω cut a)
    (boxes : ℕ → Finset (Site d)) (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᶠ n in atTop, ∀ e : (CutVolume.mk (boxes n) cut).Jump ω ∅,
      finiteDartName (CutVolume.mk (boxes n) cut) e.val.val = .inr w.first →
      ((CutVolume.mk (boxes n) cut).alternating ω ∅).length e = w.length ∧
      ∀ k ≤ w.length,
        finiteDartName (CutVolume.mk (boxes n) cut)
          ((((CutVolume.mk (boxes n) cut).alternating ω ∅).step)^[k] e.val).val =
        (namedStep ω cut ∅)^[k] (.inr w.first) := by
  let V (n : ℕ) : CutVolume d := ⟨boxes n, cut⟩
  have hnear (k : Fin w.length) :
      ∀ᶠ n in atTop, ∀ x, (namedStep ω cut ∅)^[k.val] (.inr w.first) = .inl x →
        (reverseState x).1 ∈ boxes n := by
    cases hh : (namedStep ω cut ∅)^[k.val] (.inr w.first) with
    | inr t => exact Eventually.of_forall fun _ _ h => by contradiction
    | inl x =>
      filter_upwards [hbox (reverseState x).1] with n hn y hy
      exact (Sum.inl.inj hy) ▸ hn
  have hstop : namedTurn ω ∅ ((namedStep ω cut ∅)^[w.length] (.inr w.first)) =
      (namedStep ω cut ∅)^[w.length] (.inr w.first) := by rw [w.finish]; rfl
  filter_upwards [eventually_all.mpr hnear] with n hn e he
  have hNear : ∀ k < w.length, ∀ x,
      (namedStep ω cut ∅)^[k] (finiteDartName (V n) e.val.val) = .inl x →
        (reverseState x).1 ∈ (V n).sites := by
    intro k hk
    rw [he]
    exact hn ⟨k,hk⟩
  have hLen := finiteFirstReturn_name_eq_of_witness (V n) ω ∅ ∅ e w.length w.positive hNear
    (by simp) (by rw [he]; exact hstop) (by rw [he]; exact w.noEarlier)
  refine ⟨hLen.1, fun k hk => ?_⟩
  have h := finiteNamedIterate_eq (V n) ω ∅ ∅ e.val w.length hNear (by simp) k hk
  rwa [he] at h

/-- The fixed-depth joint cylinder of the first physical path and both
outgoing walks agrees under the same finite-volume coupling. The
assigned path is read in its actual named elementary darts and its
length is the physical crossing count. -/
theorem physical_stoppedCylinder_eventually_eq
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a)
    (boxes : ℕ → Finset (Site d)) (hbox : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (A : PortWalkChart d) (Aₙ : ℕ → PortWalkChart d)
    (hOut : ∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x)
    (hEnd : ∀ x p, p ∈ A.outgoing x →
      ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p))
    (start₁ start₂ : PhysicalDart d) (coins₁ coins₂ : ℕ → PortCoin d)
    {R : Type*} (N : ℕ)
    (test : (Fin (w.length + 1) → PhysicalDart d) →
      (Fin (N + 1) → PhysicalDart d) → (Fin (N + 1) → PhysicalDart d) → R) :
    ∀ᶠ n in atTop, ∀ e : (CutVolume.mk (boxes n) cut).Jump ω ∅,
      finiteDartName (CutVolume.mk (boxes n) cut) e.val.val = .inr w.first →
      test (fun j => finiteDartName (CutVolume.mk (boxes n) cut)
        ((((CutVolume.mk (boxes n) cut).alternating ω ∅).step)^[j.val] e.val).val)
        (fun j => (Aₙ n).headAt start₁ coins₁ j.val)
        (fun j => (Aₙ n).headAt start₂ coins₂ j.val) =
      test (fun j => (namedStep ω cut ∅)^[j.val] (.inr w.first))
        (fun j => A.headAt start₁ coins₁ j.val)
        (fun j => A.headAt start₂ coins₂ j.val) := by
  filter_upwards [w.eventually_readout boxes hbox,
    A.headAt_eventually_eq Aₙ start₁ (fun _ => start₁) coins₁
      (Eventually.of_forall fun _ => rfl) hOut hEnd N,
    A.headAt_eventually_eq Aₙ start₂ (fun _ => start₂) coins₂
      (Eventually.of_forall fun _ => rfl) hOut hEnd N] with n hr h₁ h₂ e he
  have hp := (hr e he).2
  rw [show (fun j : Fin (w.length + 1) => finiteDartName (CutVolume.mk (boxes n) cut)
        ((((CutVolume.mk (boxes n) cut).alternating ω ∅).step)^[j.val] e.val).val) =
          fun j => (namedStep ω cut ∅)^[j.val] (.inr w.first) from
        funext fun j => hp _ (Nat.lt_succ_iff.mp j.isLt),
    show (fun j : Fin (N + 1) => (Aₙ n).headAt start₁ coins₁ j.val) =
      fun j => A.headAt start₁ coins₁ j.val from funext fun j => h₁ _ (Nat.lt_succ_iff.mp j.isLt),
    show (fun j : Fin (N + 1) => (Aₙ n).headAt start₂ coins₂ j.val) =
      fun j => A.headAt start₂ coins₂ j.val from funext fun j => h₂ _ (Nat.lt_succ_iff.mp j.isLt)]

end LorentzMirror.Homogenization
