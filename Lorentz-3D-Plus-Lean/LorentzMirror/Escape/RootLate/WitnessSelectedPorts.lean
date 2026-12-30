import LorentzMirror.Escape.RootLate.WitnessPhysicalDual

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E I L : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [Fintype L]

/-- Pull a selection of bad neighbours back to the leaf family that
produced the code, preserving the cardinality of the selection. -/
theorem codedWitness_selection {T : Type*} [DecidableEq T]
    (leafs : Finset T) (near : T → T) (hinj : Set.InjOn near leafs)
    (coded selected : Finset T) (hcode : leafs.image near = coded) (hsel : selected ⊆ coded) :
    let chosen := Finset.univ.filter (fun x : leafs => near x.val ∈ selected)
    chosen.card = selected.card ∧ ∀ x ∈ chosen, near x.val ∈ selected := by
  classical
  intro chosen
  let tag : ↥leafs ↪ T :=
    ⟨fun x => near x.val,fun x y he => Subtype.ext (hinj x.property y.property he)⟩
  have hm : chosen.map tag = selected := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      have hx' : x ∈ leafs.image near := hcode.symm ▸ hsel hx
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx'
      exact Finset.mem_map.mpr ⟨⟨a,ha⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,he.symm ▸ hx⟩,he⟩
  exact ⟨(Finset.card_map tag).symm.trans (congrArg Finset.card hm),
    fun _ hx => (Finset.mem_filter.mp hx).2⟩

/-- If each face carries unit mass, the total on its leaf fibre is
one precisely for an owner present in this face family. -/
theorem witnessPort_fibre_mass {F M : Type*} [Fintype F]
    {P : F → Type*} [∀ x, Fintype (P x)] (owner : F ↪ M)
    (w : (Σ x, P x) → ℝ) (hunit : ∀ x, (∑ a, w ⟨x,a⟩) = 1) (z : M) :
    (∑ a ∈ Finset.univ.filter (fun a => owner a.1 = z), w a) =
      if z ∈ Set.range owner then 1 else 0 := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma]
  have h (i : F) : (∑ a, if owner i = z then w ⟨i,a⟩ else 0) =
      if owner i = z then 1 else 0 := by
    by_cases he : owner i = z <;> simp [he,hunit]
  simp_rw [h]
  by_cases hz : z ∈ Set.range owner
  · obtain ⟨i,rfl⟩ := hz
    simp [owner.injective.eq_iff]
  · simp [hz, show ∀ i, owner i ≠ z from fun i h => hz ⟨i,h⟩]

/-- Retain exactly the ports owned by selected witness leaves.
The mass is the number of selected leaves, with the full family's dual budget. -/
theorem selectedWitnessPorts_dual (G : ArrowGraph V E)
    (point : I → V) (leaf : I → L) (weight : I → ℝ) (sel : Finset L) (K : ℝ)
    (hK : 0 ≤ K) (hw : ∀ a, 0 ≤ weight a)
    (hunit : ∀ i, (∑ a ∈ Finset.univ.filter (fun a => leaf a = i), weight a) = 1)
    (hdual : ∀ u, (∑ a, weight a * u (point a))^2 ≤ K * G.edgeEnergy u) :
    let S := {a : I // leaf a ∈ sel}
    (∑ a : S, weight a.val) = (sel.card : ℝ) ∧
    ∀ u, (∑ a : S, weight a.val * u (point a.val))^2 ≤ K * G.edgeEnergy u := by
  classical
  intro S
  let retained (a : I) := if leaf a ∈ sel then weight a else 0
  have hsum (v : I → ℝ) :
      (∑ a : S, weight a.val * v a.val) = ∑ a, retained a * v a := by
    rw [← Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) (fun a => weight a * v a),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h : leaf a ∈ sel <;> simp [retained,h]
  constructor
  · have hsum' := hsum (fun _ => 1)
    simp only [mul_one] at hsum'
    rw [hsum', ← Finset.sum_fiberwise Finset.univ leaf retained]
    have hleaf (i : L) :
        (∑ a ∈ Finset.univ.filter (fun a => leaf a = i), retained a) = if i ∈ sel then 1 else 0 := by
      have he : (∑ a ∈ Finset.univ.filter (fun a => leaf a = i), retained a) =
          ∑ a ∈ Finset.univ.filter (fun a => leaf a = i), if i ∈ sel then weight a else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        change (if leaf a ∈ sel then weight a else 0) = _
        rw [show leaf a = i from (Finset.mem_filter.mp ha).2]
      rw [he]
      by_cases hi : i ∈ sel <;> simp [hi,hunit]
    simp_rw [hleaf]
    rw [← Finset.sum_filter]
    simp
  · intro u
    rw [hsum (fun a => u (point a))]
    exact G.dual_mono_nonnegativeLoads point weight retained K hK
      (fun a => by unfold retained; split <;> first | exact hw a | exact le_rfl)
      (fun a => by unfold retained; split <;> first | exact le_rfl | exact hw a)
      hdual u

end LorentzMirror.Retention.ArrowGraph
