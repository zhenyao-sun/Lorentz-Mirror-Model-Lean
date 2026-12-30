import LorentzMirror.Escape.Retention.ClippedUnionExterior
import LorentzMirror.Escape.Retention.PlaneFreshWords

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Physical embedding of the labeled cells of a clipped union. -/
def unionPhysicalSite (x : Σ j, ClippedGrid (width j)) : Site d :=
  clippedSite (lower x.1) (positive x.1) x.2

/-- The distance envelope reached in a given number of decisions
from the central cube. The bounds are in physical coordinates. -/
def earlyEnvelope (origin : I → Site d) (B : ℕ) (j : I) (m : ℕ) :
    Set (Σ j, ClippedGrid (width j)) :=
  {x | x.1 = j ∧ ∀ i, origin j i+B-(m : ℤ) ≤ unionPhysicalSite (lower := lower)
    (positive := positive) x i ∧ unionPhysicalSite (lower := lower) (positive := positive) x i ≤
      origin j i+2*(B : ℤ)-1+(m : ℤ)}

private theorem displacement_bounds (v : Port d) (i : Fin d) :
    (-1 : ℤ) ≤ v.displacement i ∧ v.displacement i ≤ 1 := by
  obtain ⟨a,s⟩ := v
  cases s <;> by_cases h : i = a <;> simp [Port.displacement,h]

/-- Before the original triple-box boundary is reachable, any
departure from the clipped region kills. Every live decision stays
in the starting box and advances by one physical lattice step. -/
theorem earlyEnvelope_live_step (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : (Σ j, ClippedGrid (width j)) × Port d}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {j : I} {m : ℕ} (hm : m < B)
    {x y : (Σ j, ClippedGrid (width j)) × Port d} {b : Port d}
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m)
    (hy : report.exteriorLinks.move (x.1,b) = some y) :
    y.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j (m+1) ∧
      unionPhysicalSite (lower := lower) (positive := positive) y.1 =
        unionPhysicalSite (lower := lower) (positive := positive) x.1 +
          (clippedPort (positive j) b).displacement ∧ y.2.opposite = b := by
  rcases hx with ⟨hj,hx⟩
  rcases report.exteriorLinks_physical_or_boundary hy with ⟨hlabel,hs,hv⟩ | ⟨_,hlink⟩
  · change y.1.1 = x.1.1 at hlabel
    change unionPhysicalSite (lower := lower) (positive := positive) y.1 =
      unionPhysicalSite (lower := lower) (positive := positive) x.1 +
        (clippedPort (positive x.1.1) b).displacement at hs
    rw [hj] at hs
    refine ⟨⟨hlabel.trans hj,?_⟩,hs,by simp [hv]⟩
    intro i
    have hp := congrFun hs i
    change unionPhysicalSite (lower := lower) (positive := positive) y.1 i =
      unionPhysicalSite (lower := lower) (positive := positive) x.1 i +
        (clippedPort (positive j) b).displacement i at hp
    have hδ := displacement_bounds (clippedPort (positive j) b) i
    obtain ⟨h₁,h₂⟩ := hx i
    push_cast
    omega
  · obtain ⟨i,hi | hi⟩ := hface hlink
    · have he : unionPhysicalSite (lower := lower) (positive := positive) x.1 i =
          origin j i := hi.trans (congrArg (fun k => origin k i) hj)
      have := (hx i).1
      omega
    · have he : unionPhysicalSite (lower := lower) (positive := positive) x.1 i =
          origin j i+3*(B : ℤ)-1 := hi.trans (congrArg (fun k => origin k i+3*(B : ℤ)-1) hj)
      have := (hx i).2
      omega

/-- At every horizon within the central margin, a surviving word
has its unrestricted physical endpoint, and its payoff is bounded
by the unrestricted fresh word weight. -/
theorem wordPayoff_early_le_free (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : (Σ j, ClippedGrid (width j)) × Port d}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : I) (z : Site d)
    (w : List (Port d)) (x : (Σ j, ClippedGrid (width j)) × Port d)
    (m : ℕ) (hm : m+w.length ≤ B)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m) :
    report.exteriorLinks.wordPayoff p
        (fun y => if unionPhysicalSite (lower := lower) (positive := positive) y.1 = z then 1 else 0)
        w x ≤
      if unionPhysicalSite (lower := lower) (positive := positive) x.1 +
          (w.map fun b => (clippedPort (positive j) b).displacement).sum = z
      then freeWordWeight p w x.2 else 0 := by
  classical
  induction w generalizing x m with
  | nil => simp [wordPayoff,freeWordWeight]
  | cons b w ih =>
    have hm' : m+w.length+1 ≤ B := by rw [List.length_cons] at hm; omega
    cases hlink : report.exteriorLinks.move (x.1,b) with
    | none =>
      have hw : ∀ (v : List (Port d)) (a : Port d), 0 ≤ freeWordWeight p v a := by
        intro v
        induction v with
        | nil => intro a; norm_num [freeWordWeight]
        | cons c v ih' =>
          intro a
          exact mul_nonneg (freshScatter_nonneg hp _ _) (ih' _)
      simp only [wordPayoff,hlink,Option.elim_none,mul_zero]
      split
      · exact hw _ _
      · exact le_rfl
    | some y =>
      obtain ⟨hy,hs,hv⟩ := report.earlyEnvelope_live_step origin B hface (by omega) hx hlink
      have h := ih (y.1,y.2.opposite) (m+1) (by omega) hy
      simp only [wordPayoff,hlink,Option.elim_some,List.map_cons,List.sum_cons,freeWordWeight]
      rw [← add_assoc,← hs]
      simpa only [hv,mul_ite,mul_zero] using mul_le_mul_of_nonneg_left h (freshScatter_nonneg hp x.2.opposite b)

end LorentzMirror.Retention.ClippedUnionExterior
