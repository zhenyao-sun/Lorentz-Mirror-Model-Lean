import LorentzMirror.Affine.PosteriorSignedGreen
import LorentzMirror.Escape.Retention.PathDualBound

open Matrix
open scoped Classical BigOperators

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

local notation "Z" => G.subdivided

private def oldExit (x : V) : G.ExitArrow x ≃ (Z).ExitArrow (.inl x) where
  toFun e := ⟨.inl e.val, by
    change (G.tail e.val).map Sum.inl = some (.inl x)
    rw [e.property]
    rfl⟩
  invFun e := match e.val, e.property with
    | .inl q,h => ⟨q, by
        change (G.tail q).map Sum.inl = some (.inl x) at h
        cases ht : G.tail q with
        | none => simp [ht] at h
        | some p => simpa [ht] using h⟩
    | .inr q,h => by cases h
  left_inv e := rfl
  right_inv e := by
    rcases e with ⟨e,h⟩
    cases e with
    | inl e => rfl
    | inr e => cases h

private def midpointExit (e : E) : Unique ((Z).ExitArrow (.inr e)) :=
  ⟨⟨⟨.inr e,rfl⟩⟩,fun a => by
    apply Subtype.ext
    cases h : a.val with
    | inl f =>
      have ha := a.property
      rw [h] at ha
      change (G.tail f).map Sum.inl = some (.inr e) at ha
      cases ht : G.tail f <;> simp [ht] at ha
    | inr f =>
      have ha := a.property
      rw [h] at ha
      exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj ha))⟩

/-- Eliminate the midpoint equations of the outgoing Laplacian exactly.
The old-vertex equation sees the outgoing edge loads. The midpoint
value is its own load plus the old potential at the head. -/
theorem subdivided_green_equations (w : E → ℝ) (u : V ⊕ E → ℝ)
    (hu : (Z).realLaplacian *ᵥ u = Sum.elim (fun _ => 0) w) :
    (∀ e, u (.inr e) = w e + grounded (u ∘ Sum.inl) (G.head e)) ∧
      (∀ x, (G.realLaplacian *ᵥ (u ∘ Sum.inl)) x = ∑ e : G.ExitArrow x, w e.val) := by
  have hmid (e : E) : u (.inr e) = w e + grounded (u ∘ Sum.inl) (G.head e) := by
    have h := congrFun hu (.inr e)
    rw [(Z).realLaplacian_mulVec] at h
    letI := midpointExit G e
    rw [Fintype.sum_unique] at h
    change u (.inr e) - grounded u ((G.head e).map Sum.inl) = w e at h
    cases hh : G.head e <;> simp only [hh,Option.map_none,Option.map_some,grounded,Function.comp_apply] at h ⊢ <;>
      linarith
  refine ⟨hmid,fun x => ?_⟩
  have hx := congrFun hu (.inl x)
  rw [(Z).realLaplacian_mulVec] at hx
  have hsum : (∑ e : (Z).ExitArrow (.inl x), (u (.inl x) - grounded u ((Z).head e.val))) =
      ∑ e : G.ExitArrow x, (u (.inl x) - grounded u ((Z).head ((oldExit G x) e).val)) :=
    (Equiv.sum_comp (oldExit G x) _).symm
  rw [hsum] at hx
  change (∑ e : G.ExitArrow x, (u (.inl x) - u (.inr e.val))) = 0 at hx
  simp_rw [hmid,sub_add_eq_sub_sub] at hx
  rw [G.realLaplacian_mulVec]
  simp only [Finset.sum_sub_distrib,Function.comp_apply] at hx ⊢
  linarith only [hx]

/-- The signed midpoint quadratic form has exactly a diagonal part and
a head-to-tail transport part. The terminal potential is zero. -/
theorem subdivided_green_quadratic_eq (w : E → ℝ) (hL : (Z).realLaplacian.det ≠ 0) :
    let u := (Z).realLaplacian⁻¹ *ᵥ (Sum.elim (fun _ => 0) w)
    (∑ i, ∑ j, w i * w j * (Z).realLaplacian⁻¹ (.inr i) (.inr j)) =
      (∑ i, (w i)^2) + ∑ i, w i * grounded (u ∘ Sum.inl) (G.head i) := by
  let u := (Z).realLaplacian⁻¹ *ᵥ (Sum.elim (fun _ => 0) w)
  have hu : (Z).realLaplacian *ᵥ u = Sum.elim (fun _ => 0) w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),Matrix.one_mulVec]
  have hmid := (subdivided_green_equations G w u hu).1
  have hsum : (∑ i, ∑ j, w i * w j * (Z).realLaplacian⁻¹ (.inr i) (.inr j)) =
      ∑ i, w i * u (.inr i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [u,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,
      Finset.sum_const_zero,zero_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change _ = _ + ∑ i, w i * grounded (u ∘ Sum.inl) (G.head i)
  rw [hsum]
  simp only [hmid,mul_add,Finset.sum_add_distrib,pow_two]

/-- Testing the original outgoing equation yields its balanced energy
with signed outgoing loads. -/
private theorem old_energy_of_midpoint_green (w : E → ℝ) (u : V ⊕ E → ℝ)
    (hu : (Z).realLaplacian *ᵥ u = Sum.elim (fun _ => 0) w)
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card) :
    G.edgeEnergy (u ∘ Sum.inl) = 2 * ∑ e, w e * grounded (u ∘ Sum.inl) (G.tail e) := by
  rw [G.edgeEnergy_eq_two_quadratic _ (G.balance_boundary hb), ← G.dot_realLaplacian_mulVec]
  simp_rw [(subdivided_green_equations G w u hu).2]
  congr 1
  rw [← Fintype.sum_fiberwise G.tail,Fintype.sum_option]
  have hz (e : {e // G.tail e = none}) :
      w e.val * grounded (u ∘ Sum.inl) (G.tail e.val) = 0 := by rw [e.property]; simp [grounded]
  simp only [hz,Finset.sum_const_zero,zero_add,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro e _
  rw [show G.tail e.val = some x from e.property]
  rfl

/-- The signed subdivided Green comparison charges only the original
two-end incidence test and the diagonal square norm. This is the
completion-of-squares step after eliminating the midpoint block. -/
theorem signed_midpoint_green_le_of_dual (w : E → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : (Z).realLaplacian.det ≠ 0)
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hdual : ∀ u, |∑ e, w e * (grounded u (G.tail e) + grounded u (G.head e))| ≤
      √K * √(G.edgeEnergy u)) :
    2 * (∑ i, ∑ j, w i * w j * (Z).realLaplacian⁻¹ (.inr i) (.inr j)) - ∑ i, (w i)^2 ≤
      (∑ e, (w e)^2) + K := by
  let u := (Z).realLaplacian⁻¹ *ᵥ (Sum.elim (fun _ => 0) w)
  let y := u ∘ Sum.inl
  have hu : (Z).realLaplacian *ᵥ u = Sum.elim (fun _ => 0) w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),Matrix.one_mulVec]
  have hE : 0 ≤ G.edgeEnergy y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair := (le_abs_self _).trans (hdual y)
  have hsq := sq_nonneg (√K - √(G.edgeEnergy y))
  have he := old_energy_of_midpoint_green G w u hu hb
  have hg := subdivided_green_quadratic_eq G w hL
  change _ = _ + ∑ e, w e * grounded y (G.head e) at hg
  rw [hg]
  simp only [mul_add,Finset.sum_add_distrib] at hpair
  nlinarith only [Real.sq_sqrt hK,Real.sq_sqrt hE,he,hpair,hsq]

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

local notation "C" => (B.physicalCompression flags known hW)
local notation "G" => ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph (B.physicalCompression flags known hW))

/-- Conditional signed variance on the actual supported exposure.
The deterministic part is the original energy-dual norm of the
two-endpoint incidence charge, with no subdivision-energy loss. -/
theorem fairSupport_signed_pathMass_sq_le_of_incidence_dual (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (w : (C).Label → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ u,
      |∑ e, w e * (ArrowGraph.grounded u ((G).tail e) + ArrowGraph.grounded u ((G).head e))| ≤
        √K * √((G).edgeEnergy u)) :
    (∑ Q : (G).AcyclicAssignments, (B.fairSupportAtom flags known hW p Q).toReal *
      ∑ z, ((G).terminalPathMass Q.val Q.property id w z)^2) ≤
      (∑ e, (w e)^2) + K := by
  let Z := (G).subdivided
  let Q := B.supportedCompletionsEquiv flags known hW (B.representativeAssignment flags known hW)
  let P := (G).subdividedAcyclicEquiv Q
  have hn (v : (C).graph.OccupiedSite ⊕ (C).Label) : Nonempty (Z.ExitArrow v) := by
    cases v with
    | inr e => exact ⟨⟨.inr e,rfl⟩⟩
    | inl x =>
      obtain ⟨⟨e,he⟩⟩ := (C).graph.support_has_exit x
      exact ⟨⟨.inl e, by change ((G).tail e).map Sum.inl = _; rw [he]; rfl⟩⟩
  have hL := Z.realLaplacian_det_ne_zero_of_feasible hn (Z.balanced_of_assignment P.val) ⟨P⟩
  exact (B.fairSupport_signed_pathMass_sq_le_green flags known hW p hpos w).trans
    ((G).signed_midpoint_green_le_of_dual w K hK hL ((G).balanced_of_assignment Q.val) hdual)

end LorentzMirror.Retention.BoxOrientation
