import LorentzMirror.Homogenization.ZeroCutOrbitSigns
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The actual set of seed coordinates read by a physical direction
window. Several physical states can share a seed. -/
noncomputable def zeroWindowKeys (rank : State d → ℕ) (ω : Environment d)
    (S : Finset (State d)) : Finset (State d) :=
  S.image (zeroPathKey rank ω)

theorem zeroWindowKeys_disjoint (rank : State d → ℕ) (hr : Function.Injective rank)
    (ω : Environment d) (S T : Finset (State d))
    (h : ∀ a ∈ S, ∀ b ∈ T, trajectoryBonds ω a ≠ trajectoryBonds ω b) :
    Disjoint (zeroWindowKeys rank ω S) (zeroWindowKeys rank ω T) := by
  refine Finset.disjoint_left.mpr (fun k hk hk' => ?_)
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨b,hb,hk⟩ := Finset.mem_image.mp hk'
  exact h a ha b hb ((zeroPathKey_eq_iff rank hr ω a b).mp hk.symm)

/-- For the actual conditional fair signs, two local direction windows
are independent whenever they query distinct physical trajectories. -/
theorem indepFun_zeroDirectionWindows (rank : State d → ℕ) (hr : Function.Injective rank)
    (ω : Environment d) (S T : Finset (State d))
    (h : ∀ a ∈ S, ∀ b ∈ T, trajectoryBonds ω a ≠ trajectoryBonds ω b) :
    IndepFun (fun bits => S.restrict (zeroPathForward rank bits ω))
      (fun bits => T.restrict (zeroPathForward rank bits ω)) (commonSignLaw d) := by
  let F := zeroWindowKeys rank ω S
  let G := zeroWindowKeys rank ω T
  let read (A : Finset (State d)) (v : zeroWindowKeys rank ω A → Bool) (a : A) :=
    let k := zeroPathKey rank ω a.val
    let t := v ⟨k,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
    if ∃ n : ℤ, stateAtInt ω a.val n = k then t else !t
  have hm (A : Finset (State d)) : Measurable (read A) := measurable_of_countable _
  have hi : iIndepFun (fun a (bits : State d → Bool) => bits a) (commonSignLaw d) :=
    iIndepFun_infinitePi (X := fun _ ω => ω) (fun _ => measurable_id)
  have hfg : Disjoint F G := zeroWindowKeys_disjoint rank hr ω S T h
  exact (hi.indepFun_finset F G hfg (fun a => measurable_pi_apply a)).comp (hm S) (hm T)

/-- Conditional on the original matching field and hierarchy, tests of
two finite physical direction windows factor exactly off the true
shared-trajectory event. -/
theorem integral_zeroDirectionWindows_mul (rank : State d → ℕ) (hr : Function.Injective rank)
    (ω : Environment d) (S T : Finset (State d))
    (h : ∀ a ∈ S, ∀ b ∈ T, trajectoryBonds ω a ≠ trajectoryBonds ω b)
    (f : (S → Bool) → ℝ) (g : (T → Bool) → ℝ) :
    (∫ bits, f (S.restrict (zeroPathForward rank bits ω)) *
      g (T.restrict (zeroPathForward rank bits ω)) ∂commonSignLaw d) =
      (∫ bits, f (S.restrict (zeroPathForward rank bits ω)) ∂commonSignLaw d) *
      ∫ bits, g (T.restrict (zeroPathForward rank bits ω)) ∂commonSignLaw d := by
  have hm : Measurable (fun bits => zeroPathForward rank bits ω) :=
    measurable_pi_iff.mpr fun a => (measurable_zeroPathForward rank hr a).comp (measurable_const.prodMk measurable_id)
  have hf := (measurable_of_countable f).comp (S.measurable_restrict.comp hm)
  have hg := (measurable_of_countable g).comp (T.measurable_restrict.comp hm)
  exact ((indepFun_zeroDirectionWindows rank hr ω S T h).comp (measurable_of_countable f)
    (measurable_of_countable g)).integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

end LorentzMirror.Homogenization
