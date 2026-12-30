import LorentzMirror.Moments.TerminalPaths
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {d : ℕ}

/-- The centered integer cube of side length `side`, with exactly
`side ^ d` sites, also when the side length is even. -/
def cube (d side : ℕ) : Finset (Site d) :=
  Finset.univ.map
    ⟨fun x : Fin d → Fin side => fun i => (x i).val - ((side / 2 : ℕ) : ℤ),
      fun x y h => funext fun i => Fin.ext (by
        have he := congrFun h i
        change ((x i).val : ℤ) - ((side / 2 : ℕ) : ℤ) =
          ((y i).val : ℤ) - ((side / 2 : ℕ) : ℤ) at he
        omega)⟩

@[simp] theorem card_cube (d side : ℕ) : (cube d side).card = side ^ d := by
  simp [cube]

/-- The actual unordered nearest-neighbor bonds wholly within the finite set. -/
def internalBonds (sites : Finset (Site d)) : Finset (PhysicalBond d) := by
  classical
  exact ((Finset.univ : Finset (({x : Site d // x ∈ sites}) × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∈ sites)).image
    (fun a => physicalBond (a.1.val, a.2))

abbrev FrozenSample (sites : Finset (Site d)) := (x : sites) → Matching d
abbrev CutSample (sites : Finset (Site d)) := (e : internalBonds sites) → Bool
abbrev FiniteSample (sites : Finset (Site d)) := FrozenSample sites × CutSample sites

/-- Cuts are sampled once per physical bond, with no extra sample at either
of its two endpoint ports. -/
def cutLaw (sites : Finset (Site d)) (rate : I) : Measure (CutSample sites) :=
  Measure.pi fun _ => bernoulliMeasure true false rate

instance (sites : Finset (Site d)) (rate : I) : IsProbabilityMeasure (cutLaw sites rate) := by
  unfold cutLaw
  infer_instance

theorem independent_cut_flags (sites : Finset (Site d)) (rate : I) :
    iIndepFun (fun e (c : CutSample sites) => c e) (cutLaw sites rate) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

def finiteLaw (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    Measure (FiniteSample sites) := (Measure.pi fun _ : sites => siteLaw d p).prod (cutLaw sites rate)

instance (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    IsProbabilityMeasure (finiteLaw sites p rate) := by
  unfold finiteLaw
  infer_instance

theorem independent_frozen_and_cuts (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    IndepFun (fun z : FiniteSample sites => z.1) (fun z : FiniteSample sites => z.2)
      (finiteLaw sites p rate) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem finiteLaw_eq_restricted_environment_prod (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    finiteLaw sites p rate =
      ((environmentLaw d p).map (fun ω => sites.restrict ω)).prod (cutLaw sites rate) := by
  rw [environmentLaw_map_restrict]
  rfl

/-- Interpret a finite frozen sample as an environment. The straight value
outside the sites is immaterial to the cut graph. -/
def extendSample (sites : Finset (Site d)) (z : FrozenSample sites) : Environment d := by
  classical
  exact fun x => if h : x ∈ sites then z ⟨x, h⟩ else Matching.straight d

def sampleVolume (sites : Finset (Site d)) (c : CutSample sites) : CutVolume d := by
  classical
  exact ⟨sites, fun e => if h : e ∈ internalBonds sites then c ⟨e, h⟩ else false⟩

/-- The terminal-path moment observable on the finite product sample. -/
def sampledTerminalMoment (sites : Finset (Site d)) (r : ℝ) (z : FiniteSample sites) : ℝ :=
  (sampleVolume sites z.2).terminalMoment (extendSample sites z.1) r

theorem integrable_sampledTerminalMoment (sites : Finset (Site d)) (r p : ℝ) (rate : I) :
    Integrable (sampledTerminalMoment sites r) (finiteLaw sites p rate) :=
  (SimpleFunc.ofFinite (sampledTerminalMoment sites r)).integrable_of_isFiniteMeasure

def expectedTerminalMoment (sites : Finset (Site d)) (r p : ℝ) (rate : I) : ℝ :=
  ∫ z, sampledTerminalMoment sites r z ∂finiteLaw sites p rate

theorem expectedTerminalMoment_nonneg (sites : Finset (Site d)) (r p : ℝ) (rate : I) :
    0 ≤ expectedTerminalMoment sites r p rate :=
  integral_nonneg fun z => (sampleVolume sites z.2).terminalMoment_nonneg (extendSample sites z.1) r

/-- Statement of the uniform fixed-density endpoint estimate (M), evaluated
on the exact terminal paths in the independently cut frozen field. -/
def UniformCutMomentEstimate (d : ℕ) (B b : ℕ) (p : ℝ) : Prop :=
  let r := (41 / 20 : ℝ)
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (rate : I), 0 < (rate : ℝ) → (rate : ℝ) ≤ p →
    expectedTerminalMoment (cube d (B * b ^ n)) r p rate ≤
      C * ((B * b ^ n : ℕ) : ℝ) ^ d * (rate : ℝ) ^ (1 - r / 2)

end

end LorentzMirror.Moments
