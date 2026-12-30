import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Filter
open scoped Classical Topology InnerProductSpace

namespace LorentzMirror.Homogenization

/-- Contractive averages that preserve fixed vectors and kill each
translation difference converge to a common fixed vector. The closed
span of the differences gives the limit without a chosen order of
one-dimensional averages. -/
theorem tendsto_contractingAverages_to_fixed
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ι → H →ₗᵢ[ℝ] H) (A : ℕ → H →L[ℝ] H)
    (hA : ∀ k v, ‖A k v‖ ≤ ‖v‖)
    (hfix : ∀ v, (∀ i, T i v = v) → ∀ k, A k v = v)
    (hdiff : ∀ i v, Tendsto (fun k => A k (T i v-v)) atTop (𝓝 0))
    (v : H) :
    ∃ w : H, (∀ i, T i w = w) ∧ Tendsto (fun k => A k v) atTop (𝓝 w) := by
  let Δ : Set H := {v | ∃ i x, T i x-x = v}
  let U := Submodule.span ℝ Δ
  let V := U.topologicalClosure
  have hV : IsClosed (V : Set H) := U.isClosed_topologicalClosure
  let : CompleteSpace V := hV.isComplete.completeSpace_coe
  let : V.HasOrthogonalProjection := inferInstance
  have hU (x : H) (hx : x ∈ U) : Tendsto (fun k => A k x) atTop (𝓝 0) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,y,rfl⟩ := hx
      exact hdiff i y
    | zero => simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
    | add x y _ _ hx hy => simpa only [map_add,zero_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul,smul_zero] using tendsto_const_nhds.smul hx (f := fun _ : ℕ => c)
  have hVzero (x : H) (hx : x ∈ V) : Tendsto (fun k => A k x) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/2) (by positivity)
    obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp (hU y hy) (ε/2) (by positivity)
    refine ⟨k,fun j hj => ?_⟩
    have hdA : dist (A j x) (A j y) ≤ dist x y := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact hA j _
    exact (dist_triangle _ (A j y) _).trans_lt (by linarith only [hdA,hd,hk j hj])
  let u := V.starProjection v
  let w := v-u
  have hu : u ∈ V := V.starProjection_apply_mem v
  have hw : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal v
  have hTw (i : ι) : T i w = w := by
    have hd : T i w-w ∈ V := U.le_topologicalClosure (Submodule.subset_span ⟨i,w,rfl⟩)
    have hi := (V.mem_orthogonal w).mp hw _ hd
    have he : ⟪T i w,w⟫_ℝ = ‖w‖^2 := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq] at hi
      linarith
    have hn : ‖T i w-w‖^2 = 0 := by rw [norm_sub_sq_real,(T i).norm_map,he]; ring
    rw [pow_two] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id))
  refine ⟨w,hTw,?_⟩
  have ht := (hVzero u hu).add (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w))
  rw [zero_add] at ht
  have he (k : ℕ) : A k v = A k u+w := by
    rw [← hfix w hTw k,← map_add]
    congr 1
    dsimp [w]
    abel
  simp_rw [he]
  exact ht

end LorentzMirror.Homogenization
