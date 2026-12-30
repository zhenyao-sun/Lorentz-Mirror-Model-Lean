import LorentzMirror.Escape.Retention.CurrentEmbedding
import LorentzMirror.Escape.Retention.CorrectedChildGrid

namespace LorentzMirror.Retention.CurrentLevel

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

namespace EdgeEmbedding

variable {L M P : CurrentLevel} (emb : EdgeEmbedding L M) (parent : M.Vertex → P.Vertex)

/-- A local distribution supported on exactly one embedded parent
fiber becomes that parent's uniform child distribution. -/
theorem uniformOn_eq_refineWeights (side : Finset L.Vertex) (q : P.Vertex)
    (hside : ∀ x, parent x = q ↔ ∃ y ∈ side, emb.vertex y = x) (x : L.Vertex) :
    uniformOn side x = refineWeights parent (fun y => if q = y then 1 else 0) (emb.vertex x) := by
  classical
  have hmem (y : L.Vertex) : y ∈ side ↔ parent (emb.vertex y) = q := by
    constructor
    · intro hy
      exact (hside _).mpr ⟨y,hy,rfl⟩
    · intro hy
      obtain ⟨z,hz,he⟩ := (hside _).mp hy
      exact emb.vertex.injective he ▸ hz
  let toFiber (y : ↥side) : {z : M.Vertex // parent z = q} :=
    ⟨emb.vertex y.val,(hmem _).mp y.property⟩
  have hbij : Function.Bijective toFiber := by
    constructor
    · intro a b hab
      exact Subtype.ext (emb.vertex.injective (congrArg Subtype.val hab))
    · intro a
      obtain ⟨z,hz,he⟩ := (hside a.val).mp a.property
      exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hc : side.card = Fintype.card {z : M.Vertex // parent z = q} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.ofBijective toFiber hbij)
  by_cases hx : parent (emb.vertex x) = q
  · simp [uniformOn,refineWeights,(hmem _).mpr hx,hx,hc]
  · have hq : q ≠ parent (emb.vertex x) := Ne.symm hx
    have hnot : x ∉ side := fun h => hx ((hmem _).mp h)
    simp [uniformOn,refineWeights,hnot,hq]

end EdgeEmbedding

/-- The data for one parent edge in a concrete retained hierarchy.
The two surviving sides cover exactly the two parent fibers. -/
structure RectangularPatch (L M : CurrentLevel) (parent : M.Vertex → L.Vertex)
    (b n : ℕ) (e : L.Edge) where
  missing : Finset (Child b n)
  missing_le : missing.card ≤ 2
  onePerParent : ∀ x ∈ missing, ∀ y ∈ missing, sameParent b n x y → x = y
  embedding : EdgeEmbedding
    (ofGraph (survivorGraph (pathGraph (2*b)) (gridCoordinatesGraph b (n+2)) missing)) M
  leftFiber : ∀ x, parent x = L.tail e ↔
    ∃ y ∈ survivingSide b n missing true, embedding.vertex y = x
  rightFiber : ∀ x, parent x = L.head e ↔
    ∃ y ∈ survivingSide b n missing false, embedding.vertex y = x
  localVertex : ∀ y, parent (embedding.vertex y) = L.tail e ∨
    parent (embedding.vertex y) = L.head e

/-- Gluing actual corrected transfers on the two-parent patches
constructs a simultaneous refinement. It uses only the patch
embeddings, exact parent fibers, and the parent incidence degree. -/
noncomputable def rectangularRefinement (L M : CurrentLevel) (parent : M.Vertex → L.Vertex)
    (b n degree : ℕ) (hb : 3 ≤ b)
    (patch : ∀ e, RectangularPatch L M parent b n e)
    (hD : ∀ v, (Finset.univ.filter fun e => v = L.tail e ∨ v = L.head e).card ≤ degree) :
    Refinement L M parent degree ((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) := by
  classical
  let data (e : L.Edge) := correctedChildGrid_current_power b n (patch e).missing hb
    (patch e).missing_le (patch e).onePerParent
  let flow (e : L.Edge) := (data e).choose
  let transfer (e : L.Edge) := (patch e).embedding.extend (flow e)
  refine Refinement.of_local L M parent degree _ transfer ?_ ?_ ?_ hD
  · intro e x
    let Q := patch e
    change M.divergence (Q.embedding.extend (flow e)) x = _
    by_cases hx : x ∈ Set.range Q.embedding.vertex
    · obtain ⟨y,rfl⟩ := hx
      rw [Q.embedding.divergence_extend_at (flow e) y]
      have h := (data e).choose_spec.1 y
      change (ofGraph _).divergence (flow e) y = _ at h
      rw [h]
      change uniformOn (survivingSide b n Q.missing true) y -
        uniformOn (survivingSide b n Q.missing false) y = _
      exact (congrArg₂ (· - ·)
        (Q.embedding.uniformOn_eq_refineWeights parent _ _ Q.leftFiber y)
        (Q.embedding.uniformOn_eq_refineWeights parent _ _ Q.rightFiber y)).trans (by
          simp only [refineWeights,sub_div])
    · have hl : L.tail e ≠ parent x := by
        intro he
        obtain ⟨y,_,he'⟩ := (Q.leftFiber x).mp he.symm
        exact hx ⟨y,he'⟩
      have hr : L.head e ≠ parent x := by
        intro he
        obtain ⟨y,_,he'⟩ := (Q.rightFiber x).mp he.symm
        exact hx ⟨y,he'⟩
      rw [Q.embedding.divergence_extend_outside (flow e) x hx]
      simp [refineWeights,hl,hr]
  · intro e
    change M.energy ((patch e).embedding.extend (flow e)) ≤ _
    rw [(patch e).embedding.energy_extend (flow e)]
    exact (data e).choose_spec.2
  · intro e f h
    let Q := patch e
    have hr : f ∈ Set.range Q.embedding.edge := by
      by_contra hf
      exact h (Q.embedding.extend_eq_zero_outside _ _ hf)
    obtain ⟨k,rfl⟩ := hr
    rw [Q.embedding.tail_eq]
    exact Q.localVertex _

/-- The overlap times the local squared-norm cost is below one half
when the branching side length is chosen large enough. -/
theorem rectangularRefinement_subcritical (n degree : ℕ) :
    ∃ b : ℕ, 3 ≤ b ∧
      (degree : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1/2 := by
  let C : ℕ := 12+30*(n+6)
  let b := 3+2*degree*C
  have hb : 3 ≤ b := by unfold b; omega
  refine ⟨b,hb,?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hpower : (b : ℝ) ≤ (b : ℝ)^(n+1) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hb1 (show 1 ≤ n+1 by omega))
  have hC : (C : ℝ) = 12+30*((n : ℝ)+6) := by simp [C]
  have hB : (b : ℝ) = 3+2*(degree : ℝ)*C := by simp [b]
  rw [← hC,← mul_div_assoc]
  apply (div_lt_iff₀ (show (0 : ℝ) < (b : ℝ)^(n+1) by positivity)).mpr
  linarith only [hpower,hB]

end LorentzMirror.Retention.CurrentLevel
