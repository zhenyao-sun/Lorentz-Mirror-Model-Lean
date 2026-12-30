import LorentzMirror.Homogenization.RareRoot.TerminalSignCentering
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- At a physical cut these are the only terminal bits used by the
true-exit replacement. They can coincide on a one-piece circuit. -/
noncomputable def trueExitSignKeys (rank : State d → ℕ) (a c e : State d) :
    Finset (State d) :=
  {outgoingBitKey rank (reverseState a) c,outgoingBitKey rank a e}

theorem trueExitDoubleSourceResidual_congr (rank : State d → ℕ) (a c e : State d)
    (payoff : PhysicalBond d → ℂ) (z₁ z₂ : State d → Bool)
    (h : ∀ k ∈ trueExitSignKeys rank a c e, z₁ k = z₂ k) :
    trueExitDoubleSourceResidual rank a c e payoff z₁ =
      trueExitDoubleSourceResidual rank a c e payoff z₂ := by
  have hL : sharedPathForward rank z₁ (reverseState a) c = true ↔
      sharedPathForward rank z₂ (reverseState a) c = true := by
    rw [← outgoingBit_eq_iff,← outgoingBit_eq_iff,
      h _ (by simp [trueExitSignKeys])]
  have hR : sharedPathForward rank z₁ a e = true ↔
      sharedPathForward rank z₂ a e = true := by
    rw [← outgoingBit_eq_iff,← outgoingBit_eq_iff,
      h _ (by simp [trueExitSignKeys])]
  simp only [trueExitDoubleSourceResidual,indicator_apply,mem_ofPred_eq,mem_inter_iff,hL,hR]

/-- Two exact terminal replacement terms that share no physical sign
key are independent in the original common sign field. -/
theorem trueExitDoubleSourceResidual_indepFun
    (rank : State d → ℕ) (a c e b x y : State d) (f g : PhysicalBond d → ℂ)
    (h : Disjoint (trueExitSignKeys rank a c e) (trueExitSignKeys rank b x y)) :
    IndepFun (trueExitDoubleSourceResidual rank a c e f)
      (trueExitDoubleSourceResidual rank b x y g) (commonSignLaw d) := by
  let A := trueExitSignKeys rank a c e
  let B := trueExitSignKeys rank b x y
  let read (S : Finset (State d)) (bits : State d → Bool) (k : S) := bits k.val
  let extend (S : Finset (State d)) (bits : S → Bool) (k : State d) :=
    if hk : k ∈ S then bits ⟨k,hk⟩ else false
  let F (bits : A → Bool) := trueExitDoubleSourceResidual rank a c e f (extend A bits)
  let G (bits : B → Bool) := trueExitDoubleSourceResidual rank b x y g (extend B bits)
  have hInd : iIndepFun (fun a (bits : State d → Bool) => bits a) (commonSignLaw d) :=
    iIndepFun_infinitePi (X := fun _ (v : Bool) => v) (fun _ => measurable_id)
  have hind : IndepFun (read A) (read B) (commonSignLaw d) :=
    hInd.indepFun_finset A B h (fun k => measurable_pi_apply k)
  have hF : F ∘ read A = trueExitDoubleSourceResidual rank a c e f := by
    funext bits
    apply trueExitDoubleSourceResidual_congr
    intro k hk
    change extend A (read A bits) k = _
    simp [extend,read,show k ∈ A from hk]
  have hG : G ∘ read B = trueExitDoubleSourceResidual rank b x y g := by
    funext bits
    apply trueExitDoubleSourceResidual_congr
    intro k hk
    change extend B (read B bits) k = _
    simp [extend,read,show k ∈ B from hk]
  rw [← hF,← hG]
  exact hind.comp (measurable_of_countable F) (measurable_of_countable G)

end LorentzMirror.Homogenization
