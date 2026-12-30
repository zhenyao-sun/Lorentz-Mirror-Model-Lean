module

public import Lorentz.GridReturnSupply
public import Lorentz.LocalCounts.WindowCounts

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery MeasureTheory

/-- Finite terminal trace test for the fixed lower U-route. -/
def lowerReturnTest (near : Vertex) (s : ℕ) (trace : List Dart) : Prop :=
  ∃ first last : Dart, trace.head? = some first ∧ trace.getLast? = some last ∧
    first.tail.2 = lowerSupportRow near.2 s ∧ last.head.2 = lowerSupportRow near.2 s ∧
    |(first.tail.1 : ℝ) - tangentCenter near.1 s + 11 * (s : ℝ)/2| ≤ (s : ℝ)/2 ∧
    |(last.head.1 : ℝ) - tangentCenter near.1 s - 11 * (s : ℝ)/2| ≤ (s : ℝ)/2 ∧
    ∀ d ∈ trace, supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)

noncomputable def lowerReturnStarts (inside : Finset Vertex) (near : Vertex) (s : ℕ) (ω : Config) :
    Finset (CutStub inside) := by
  classical
  exact Finset.univ.filter fun a ↦ lowerReturnTest near s (a.trace ω)

/-- The actual count supplies every eligible return in the supporting switch
construction, with exactly the same cardinality as the trace test. -/
noncomputable def lowerReturnSupply (inside : Finset Vertex) (near : Vertex) (s : ℕ) (ω : Config) :
    LowerGridReturns inside ω near s := by
  classical
  have h (a : lowerReturnStarts inside near s ω) :
      ∃ last : Dart, (a.val.trace ω).getLast? = some last ∧
        a.val.dart.tail.2 = lowerSupportRow near.2 s ∧ last.head.2 = lowerSupportRow near.2 s ∧
        |(a.val.dart.tail.1 : ℝ) - tangentCenter near.1 s + 11 * (s : ℝ)/2| ≤ (s : ℝ)/2 ∧
        |(last.head.1 : ℝ) - tangentCenter near.1 s - 11 * (s : ℝ)/2| ≤ (s : ℝ)/2 ∧
        ∀ d ∈ a.val.trace ω, supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s) := by
    obtain ⟨first,last,hhead,htail,hstart,hend,hl,hr,htube⟩ := (Finset.mem_filter.mp a.property).2
    have he : first = a.val.dart := Option.some.inj (hhead.symm.trans (terminal_head?_eq a.val ω))
    subst first
    exact ⟨last,htail,hstart,hend,hl,hr,htube⟩
  choose last hlast hstart hfinish hl hr hTube using h
  exact ⟨lowerReturnStarts inside near s ω,last,hlast,hstart,hfinish,hl,hr,hTube⟩

@[simp] theorem lowerReturnSupply_returns (inside : Finset Vertex) (near : Vertex) (s : ℕ) (ω : Config) :
    (lowerReturnSupply inside near s ω).returns = lowerReturnStarts inside near s ω := rfl

theorem lowerReturnStarts_integrable (inside : Finset Vertex) (near : Vertex) (s : ℕ)
    (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ ((lowerReturnStarts inside near s ω).card : ℝ)) μ :=
  LocalCounts.integrable_windowCount_comp (sites := inside)
    (fun _ : CutStub inside ↦ ()) (fun _ ↦ inside) id
    (fun _ ↦ lowerReturnTest near s) (fun _ ↦ Finset.Subset.refl _) μ Nat.cast

/-- A mean lower bound for one fixed rounded return template yields its
exponential failure estimate, using the actual iid trace count. -/
theorem lowerReturnStarts_lower_tail_half_mean (inside : Finset Vertex) (near : Vertex) (s : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ)
    (hmean : K ≤ ∫ ω, ((lowerReturnStarts inside near s ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | ((lowerReturnStarts inside near s ω).card : ℝ) ≤ K/2} ≤
      Real.exp (-K/1536) :=
  LocalCounts.windowCount_lower_tail_half_scale (sites := inside)
    (fun _ : CutStub inside ↦ ()) (fun _ ↦ inside) id (fun _ ↦ lowerReturnTest near s)
    (fun _ ↦ Finset.Subset.refl _) (fun u v hne ↦ (hne (Subsingleton.elim u v)).elim)
    (fun _ _ h ↦ LocalCounts.stub_eq_of_dart_eq h) q hq K hmean

end Lorentz.Geometry
