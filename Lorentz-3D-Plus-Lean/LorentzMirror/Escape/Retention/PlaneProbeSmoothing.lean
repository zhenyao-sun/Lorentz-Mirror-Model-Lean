import LorentzMirror.Escape.Retention.ProbeMass
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Extra lengths of the selected positive flights, together with
the two coordinates of the initial point on the specified plane. -/
abbrev PlaneProbeSeed (k B M : ℕ) :=
  (Fin B × Fin B) × ((Fin k → Fin M) × Fin M)

namespace PlaneProbeSeed

variable {k B M : ℕ}

def extraLength (s : PlaneProbeSeed k B M) : ℕ :=
  (∑ i, (s.2.1 i).val) + s.2.2.val

/-- The displacement contributed by all unselected flights is fixed
at a given total selected length. There is one selected flight on
each normal axis and one on the first of the two tangent axes. -/
def endpoint (normalSign : Fin k → Bool) (tangentSign : Bool)
    (other : ℕ → ℤ × ℤ × (Fin k → ℤ)) (s : PlaneProbeSeed k B M) :
    ℤ × ℤ × (Fin k → ℤ) :=
  let u := other s.extraLength
  (u.1 + s.1.1.val + (if tangentSign then 1 else -1) * ((s.2.2.val : ℤ)+1),
    u.2.1 + s.1.2.val,
    fun i => u.2.2 i + (if normalSign i then 1 else -1) * (((s.2.1 i).val : ℤ)+1))

/-- A target and the total selected length determine the whole
initial point and selected length vector. -/
theorem endpoint_extraLength_injective (normalSign : Fin k → Bool) (tangentSign : Bool)
    (other : ℕ → ℤ × ℤ × (Fin k → ℤ)) :
    Function.Injective (fun s : PlaneProbeSeed k B M =>
      (s.extraLength,endpoint normalSign tangentSign other s)) := by
  intro a b h
  have hsum : a.extraLength = b.extraLength := congrArg Prod.fst h
  have hloc := congrArg Prod.snd h
  change endpoint normalSign tangentSign other a = endpoint normalSign tangentSign other b at hloc
  have hn : a.2.1 = b.2.1 := by
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg (fun z : ℤ × ℤ × (Fin k → ℤ) => z.2.2) hloc) i
    change (other a.extraLength).2.2 i + (if normalSign i then 1 else -1) *
      (((a.2.1 i).val : ℤ)+1) =
      (other b.extraLength).2.2 i + (if normalSign i then 1 else -1) *
      (((b.2.1 i).val : ℤ)+1) at hi
    rw [hsum] at hi
    cases hsg : normalSign i <;> simp [hsg] at hi <;> omega
  have ht : a.2.2 = b.2.2 := by
    apply Fin.ext
    change (∑ i,(a.2.1 i).val)+a.2.2.val = (∑ i,(b.2.1 i).val)+b.2.2.val at hsum
    rw [hn] at hsum
    omega
  have hsum : a.extraLength = b.extraLength := congrArg Prod.fst h
  have hx := congrArg Prod.fst hloc
  have hy := congrArg (fun z : ℤ × ℤ × (Fin k → ℤ) => z.2.1) hloc
  change (other a.extraLength).1 + a.1.1.val + (if tangentSign then 1 else -1) * ((a.2.2.val : ℤ)+1) =
    (other b.extraLength).1 + b.1.1.val + (if tangentSign then 1 else -1) * ((b.2.2.val : ℤ)+1) at hx
  change (other a.extraLength).2.1 + a.1.2.val = (other b.extraLength).2.1 + b.1.2.val at hy
  rw [hsum,ht] at hx
  rw [hsum] at hy
  exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Prod.ext hn ht)

/-- For uniform initial points of an elementary two-plane and
independent geometrically weighted selected flight lengths, the
maximal atom after the displacement is at most `B⁻²*t^k`.
Any deterministic eligibility test can discard tuples without
renormalizing their weight. -/
theorem endpoint_mass_le (normalSign : Fin k → Bool) (tangentSign : Bool)
    (other : ℕ → ℤ × ℤ × (Fin k → ℤ)) (target : ℤ × ℤ × (Fin k → ℤ))
    (eligible : Finset (PlaneProbeSeed k B M)) (t : ℝ) (ht : t ∈ Set.Ioc 0 1) :
    (∑ s ∈ eligible.filter (fun s => endpoint normalSign tangentSign other s = target),
      (1/(B : ℝ)^2)*t^(k+1)*(1-t)^s.extraLength) ≤ (1/(B : ℝ)^2)*t^k := by
  let S := eligible.filter (fun s => endpoint normalSign tangentSign other s = target)
  have hi : Set.InjOn (extraLength (k := k) (B := B) (M := M)) (↑S) := by
    intro a ha b hb h
    apply endpoint_extraLength_injective normalSign tangentSign other
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  let T := S.image extraLength
  let N := T.sup id + 1
  have hsub : T ⊆ Finset.range N := by
    intro l hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))
  have hgeom : (∑ j ∈ T, (1-t)^j) ≤ 1/t := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg (sub_nonneg.mpr ht.2) _)).trans ?_
    apply (le_div_iff₀ ht.1).mpr
    have hh := geom_sum_mul_of_le_one (show 1-t ≤ (1 : ℝ) by linarith [ht.1]) N
    rw [show 1-(1-t)=t by ring] at hh
    exact hh.le.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr ht.2) _))
  change (∑ s ∈ S, ((1/(B : ℝ)^2)*t^(k+1))*(1-t)^s.extraLength) ≤ _
  rw [← Finset.mul_sum,← Finset.sum_image (f := fun j => (1-t)^j) hi]
  refine (mul_le_mul_of_nonneg_left hgeom (by have h := ht.1; positivity)).trans_eq ?_
  rw [pow_succ]
  have ht0 := ht.1.ne'
  field_simp
  ring

end PlaneProbeSeed

end LorentzMirror.Retention
