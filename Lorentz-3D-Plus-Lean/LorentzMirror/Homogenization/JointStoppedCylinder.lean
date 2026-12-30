import LorentzMirror.Homogenization.PhysicalWalkChart
import LorentzMirror.Homogenization.RouteReveals
import LorentzMirror.Homogenization.CellRootNormalization

open Filter MeasureTheory
open scoped Classical Topology

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Read the next assigned departure by scattering at an interior
return dart. A return to the labelled terminal ends the trace. -/
def namedAssignedNext (ω : Environment d) (opposite : PhysicalDart d → PhysicalDart d)
    (a : PhysicalDart d) : Option (PhysicalDart d) :=
  match opposite a with
  | .inr _ => none
  | .inl x => some (.inl (x.1, ω x.1 x.2))

theorem namedAssignedNext_eventually_eq {ι : Type*} {l : Filter ι}
    (ω : Environment d) (opposite : PhysicalDart d → PhysicalDart d)
    (oppositeN : ι → PhysicalDart d → PhysicalDart d)
    (h : ∀ a, ∀ᶠ n in l, oppositeN n a = opposite a) (a : PhysicalDart d) :
    ∀ᶠ n in l, namedAssignedNext ω (oppositeN n) a = namedAssignedNext ω opposite a :=
  (h a).mono fun n he => by simp only [namedAssignedNext, he]

/-- A finite assigned trace only reads the departure labels it actually
visits. It therefore stabilizes together with the two coin-driven
walks on fixed labelled windows. -/
theorem assignedTrace_eventually_eq {ι : Type*} {l : Filter ι}
    (next : PhysicalDart d → Option (PhysicalDart d))
    (nextN : ι → PhysicalDart d → Option (PhysicalDart d))
    (h : ∀ a, ∀ᶠ n in l, nextN n a = next a) (a : PhysicalDart d)
    (aN : ι → PhysicalDart d) (ha : ∀ᶠ n in l, aN n = a) (N : ℕ) :
    ∀ᶠ n in l, tracePrefix (nextN n) (aN n) N = tracePrefix next a N := by
  have hp (j : ℕ) : ∀ᶠ n in l, traceLabel (nextN n) (aN n) j = traceLabel next a j := by
    induction j with
    | zero => exact ha.mono fun n hn => congrArg some hn
    | succ j ih =>
      cases he : traceLabel next a j with
      | none => exact ih.mono fun n hn => by rw [traceLabel, traceLabel, hn, he]; rfl
      | some b =>
        filter_upwards [ih, h b] with n hn hb
        rw [traceLabel, traceLabel, hn, he]
        exact hb
  induction N with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [ih, hp (k + 1)] with n hn ht
    simp only [tracePrefix, hn, ht]

/-- Exact equality for any bounded-depth cylinder of the first assigned
route and of two outgoing coin walks on a common sample. The two coin
sequences are kept separate throughout the coupling. -/
theorem joint_stoppedCylinder_eventually_eq {ι R : Type*} {l : Filter ι}
    (A : PortWalkChart d) (Aₙ : ι → PortWalkChart d)
    (start₁ start₂ a : PhysicalDart d) (coins₁ coins₂ : ℕ → PortCoin d)
    (next : PhysicalDart d → Option (PhysicalDart d))
    (nextN : ι → PhysicalDart d → Option (PhysicalDart d))
    (hout : ∀ x, ∀ᶠ n in l, (Aₙ n).outgoing x = A.outgoing x)
    (hend : ∀ x p, p ∈ A.outgoing x →
      ∀ᶠ n in l, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p))
    (hnext : ∀ x, ∀ᶠ n in l, nextN n x = next x)
    (N : ℕ)
    (test : List (Option (PhysicalDart d)) →
      (Fin (N + 1) → PhysicalDart d) → (Fin (N + 1) → PhysicalDart d) → R) :
    ∀ᶠ n in l,
      test (tracePrefix (nextN n) a N)
        (fun j => (Aₙ n).headAt start₁ coins₁ j.val)
        (fun j => (Aₙ n).headAt start₂ coins₂ j.val) =
      test (tracePrefix next a N) (fun j => A.headAt start₁ coins₁ j.val)
        (fun j => A.headAt start₂ coins₂ j.val) := by
  filter_upwards [assignedTrace_eventually_eq next nextN hnext a (fun _ => a)
      (Eventually.of_forall fun _ => rfl) N,
    A.headAt_eventually_eq Aₙ start₁ (fun _ => start₁) coins₁
      (Eventually.of_forall fun _ => rfl) hout hend N,
    A.headAt_eventually_eq Aₙ start₂ (fun _ => start₂) coins₂
      (Eventually.of_forall fun _ => rfl) hout hend N] with n ht hx hy
  rw [ht, show (fun j : Fin (N + 1) => (Aₙ n).headAt start₁ coins₁ j.val) =
      fun j => A.headAt start₁ coins₁ j.val from funext fun j => hx _ (Nat.lt_succ_iff.mp j.isLt),
    show (fun j : Fin (N + 1) => (Aₙ n).headAt start₂ coins₂ j.val) =
      fun j => A.headAt start₂ coins₂ j.val from funext fun j => hy _ (Nat.lt_succ_iff.mp j.isLt)]

/-- A bounded fixed-depth test with eventually identical readout on a
common finite measure has convergence of its annealed value. -/
theorem integral_tendsto_of_bounded_ae_eventually_eq
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated] (F : ι → Ω → ℝ) (f : Ω → ℝ) (C : ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖F i ω‖ ≤ C)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ i in l, F i ω = f ω) :
    Tendsto (fun i => ∫ ω, F i ω ∂μ) l (𝓝 (∫ ω, f ω ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hmeas) hb (integrable_const C)
  exact h.mono fun _ hw => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hw)

end LorentzMirror.Homogenization
