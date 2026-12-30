import LorentzMirror.Moments.MeanTransferAssembly
import LorentzMirror.Moments.ProjectionWeightMoment

namespace LorentzMirror.Moments

open LorentzMirror.Retention
open scoped Classical BigOperators

/-- The old-projection destination multiplicities cost at most a
constant times the sum of the source depth weights. This proof uses
only ancestor-block counting, so no independence of the projections
is needed for the subsequent expectation. -/
theorem retainedProjection_mass_sq_le_of_embedding {d b h : ℕ} {S : Type*} [Fintype S] (hb : 2 ≤ b)
    {base : Site d → Prop} {roots : Finset (Site d)}
    (start : S ↪ FullBottom b h roots)
    (q : ∀ x : FullBottom b h roots, RetainedProjection b h base roots x)
    (flow : S → ℝ) :
    let dest := fun x : S => (q (start x)).target
    (∑ y, (pushCellMass dest flow y)^2) ≤
      2 * ∑ x : S, (b : ℝ)^((2*d+1)*(q (start x)).level) * (flow x)^2 := by
  classical
  intro dest
  let R := ↥(physicalTileFrontier b h base roots h)
  let starts : S ↪ Site d :=
    ⟨fun x => (start x).val, fun _ _ he => start.injective (Subtype.ext he)⟩
  let coeff (y : R) (x : S) : ℝ := if dest x = y then 1 else 0
  have hsup (y : R) (x : S) (hx : coeff y x ≠ 0) : dest x = y := by
    by_contra hn
    exact hx (ite_eq_right hn)
  have hnorm (x : S) : (∑ y : R, (coeff y x)^2) = 1 := by
    rw [Finset.sum_eq_single (dest x)]
    · simp [coeff]
    · intro y _ hy
      simp [coeff, Ne.symm hy]
    · simp
  have hsum (x : S) : (∑ y : R, (coeff y x)^2) ≤ (b : ℝ)^(d*(q (start x)).level) := by
    rw [hnorm]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have he := ancestorRouting_energy b h hb starts (fun x => (q (start x)).level)
    (fun x => (q (start x)).bounded) (fun y : R => y.val) coeff
    (fun y x hx => by simp [coeff, hsup y x hx])
    (fun y x hx => by
      have he := (q (start x)).targetAncestor.symm
      change (tileParent b)^[(q (start x)).level] (starts x) = (tileParent b)^[(q (start x)).level] (dest x).val at he
      rw [hsup y x hx] at he
      exact he)
    hsum flow
  have hmatch (y : R) : pushCellMass dest flow y = ∑ x, coeff y x * flow x := by
    unfold pushCellMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : dest x = y <;> simp [coeff,h]
  simp_rw [hmatch]
  exact he

/-- The old-projection destination multiplicities cost at most a
constant times the sum of the source depth weights. This proof uses
only ancestor-block counting, so no independence of the projections
is needed for the subsequent expectation. -/
theorem retainedProjection_mass_sq_le {d b h : ℕ} (hb : 2 ≤ b)
    {base : Site d → Prop} {roots : Finset (Site d)}
    (source : Finset (FullBottom b h roots))
    (q : ∀ x : FullBottom b h roots, RetainedProjection b h base roots x)
    (flow : source → ℝ) :
    let dest := fun x : source => (q x.val).target
    (∑ y, (pushCellMass dest flow y)^2) ≤
      2 * ∑ x : source, (b : ℝ)^((2*d+1)*(q x.val).level) * (flow x)^2 :=
  retainedProjection_mass_sq_le_of_embedding hb (Function.Embedding.subtype _) q flow

end LorentzMirror.Moments
