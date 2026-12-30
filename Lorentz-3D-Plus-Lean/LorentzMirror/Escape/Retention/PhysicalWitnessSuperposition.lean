import LorentzMirror.Escape.Retention.PhysicalWitnessRefinement

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- Inclusion of one finite physical tile graph in another, preserving
the embedded edge and vertex sets when the signed orientations change. -/
noncomputable def positiveTileEmbedding {d : ℕ} {s t : Finset (Site d)} (hst : s ⊆ t) :
    EdgeEmbedding (positiveTileLevel s) (positiveTileLevel t) := by
  let f : finiteTileGrid s →g finiteTileGrid t :=
    ⟨fun x => ⟨x.val,hst x.property⟩, fun h => h⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : ↥t => x.val) h)
  let e : EdgeEmbedding (tileCurrentLevel s) (tileCurrentLevel t) := EdgeEmbedding.ofGraphHom f hf
  let aligned (a : (tileCurrentLevel s).Edge) :=
    (physicalTileFlip s a == physicalTileFlip t (e.edge a)) == e.aligned a
  refine ⟨e.vertex,e.edge,aligned,?_,?_⟩
  · intro a
    change (tileCurrentLevel s).Edge at a
    change (if physicalTileFlip t (e.edge a) then (tileCurrentLevel t).head (e.edge a)
      else (tileCurrentLevel t).tail (e.edge a)) = _
    rw [e.head_eq,e.tail_eq]
    cases h₁ : physicalTileFlip s a <;> cases h₂ : physicalTileFlip t (e.edge a) <;>
      cases h₃ : e.aligned a <;> simp [aligned,h₁,h₂,h₃,positiveTileLevel,reorientedTileLevel] <;> rfl
  · intro a
    change (tileCurrentLevel s).Edge at a
    change (if physicalTileFlip t (e.edge a) then (tileCurrentLevel t).tail (e.edge a)
      else (tileCurrentLevel t).head (e.edge a)) = _
    rw [e.head_eq,e.tail_eq]
    cases h₁ : physicalTileFlip s a <;> cases h₂ : physicalTileFlip t (e.edge a) <;>
      cases h₃ : e.aligned a <;> simp [aligned,h₁,h₂,h₃,positiveTileLevel,reorientedTileLevel] <;> rfl

theorem positiveTileEmbedding_vertex_val {d : ℕ} {s t : Finset (Site d)} (hst : s ⊆ t)
    (x : (positiveTileLevel s).Vertex) :
    ((positiveTileEmbedding hst).vertex x : ↥t).val = (x : ↥s).val := rfl

theorem positiveTileEmbedding_tail_mem {d : ℕ} {s t : Finset (Site d)} (hst : s ⊆ t)
    (e : (positiveTileLevel s).Edge) :
    ((positiveTileLevel t).tail ((positiveTileEmbedding hst).edge e)).val ∈ s := by
  rw [(positiveTileEmbedding hst).tail_eq]
  exact (show ↥s from if (positiveTileEmbedding hst).aligned e then
    (positiveTileLevel s).tail e else (positiveTileLevel s).head e).property

private theorem sum_sq_of_one_support {A : Type*} [Fintype A] (w : A → ℝ)
    (h : ∀ i j, i ≠ j → w i = 0 ∨ w j = 0) : (∑ i, w i)^2 = ∑ i, (w i)^2 := by
  classical
  by_cases hn : ∃ i, w i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    have hz (j : A) (hj : j ≠ i) : w j = 0 := (h j i hj).resolve_right hi
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · exact fun j _ hj => by rw [hz j hj]; simp
    · simp
    · exact fun j _ hj => hz j hj
    · simp
  · push_neg at hn
    simp [hn]

/-- Currents on disjoint physical tile supports can be placed on the
same fine graph and added. Their energies add exactly. This applies
to the distinct witness rectangles at a fixed generation. -/
theorem physicalWitness_generation_superposition {d : ℕ} {I : Type*} [Fintype I]
    (global : Finset (Site d)) (localSites : I → Finset (Site d))
    (hsub : ∀ i, localSites i ⊆ global)
    (hdisj : ∀ i j, i ≠ j → Disjoint (localSites i) (localSites j))
    (J : ∀ i, (positiveTileLevel (localSites i)).Edge → ℝ) :
    let C := fun e => ∑ i, (positiveTileEmbedding (hsub i)).extend (J i) e
    ((positiveTileLevel global).divergence C =
      fun x => ∑ i, (positiveTileLevel global).divergence
        ((positiveTileEmbedding (hsub i)).extend (J i)) x) ∧
    (positiveTileLevel global).energy C = ∑ i, (positiveTileLevel (localSites i)).energy (J i) := by
  classical
  intro C
  constructor
  · funext x
    exact currentDivergence_sum _ _ (fun i => (positiveTileEmbedding (hsub i)).extend (J i)) x
  · have hsingle (e : (positiveTileLevel global).Edge) (i j : I) (hij : i ≠ j) :
        (positiveTileEmbedding (hsub i)).extend (J i) e = 0 ∨
          (positiveTileEmbedding (hsub j)).extend (J j) e = 0 := by
      by_cases hi : e ∈ Set.range (positiveTileEmbedding (hsub i)).edge
      · right
        apply EdgeEmbedding.extend_eq_zero_outside
        rintro ⟨ej,hej⟩
        obtain ⟨ei,hei⟩ := hi
        exact Finset.disjoint_left.mp (hdisj i j hij)
          (hei ▸ positiveTileEmbedding_tail_mem (hsub i) ei)
          (hej ▸ positiveTileEmbedding_tail_mem (hsub j) ej)
      · exact Or.inl (EdgeEmbedding.extend_eq_zero_outside _ _ _ hi)
    unfold energy C
    simp_rw [sum_sq_of_one_support _ (hsingle _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (positiveTileEmbedding (hsub i)).energy_extend (J i)

/-- Good descendants of disjoint sets of tile roots stay disjoint
at each generation, because each physical child has one parent. -/
theorem physicalTileFrontier_disjoint {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) {s t : Finset (Site d)} (hst : Disjoint s t) (k : ℕ) :
    Disjoint (physicalTileFrontier b h base s k) (physicalTileFrontier b h base t k) := by
  induction k with
  | zero => exact hst
  | succ k ih =>
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp ih
      ((mem_retainedTileChildren hb _ _ x).mp hx).1
      ((mem_retainedTileChildren hb _ _ x).mp hy).1

end LorentzMirror.Retention
