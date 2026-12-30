import LorentzMirror.Homogenization.CommonDepartureWeakField
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

/-- The image of a linear isometry from a complete Hilbert space is
closed for scalar weak convergence. -/
theorem linearIsometry_mem_range_of_weak {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (pull : H →ₗᵢ[ℂ] K)
    (u : ℕ → K) (w : K) (hu : ∀ n, u n ∈ pull.toLinearMap.range)
    (hlim : ∀ g, Tendsto (fun n => inner ℂ (u n) g) atTop (𝓝 (inner ℂ w g))) :
    w ∈ pull.toLinearMap.range := by
  let L := pull.toLinearMap.range
  have hclosed : IsClosed (L : Set K) := pull.isometry.isClosedEmbedding.isClosed_range
  have hh : w ∈ Lᗮᗮ := (Lᗮ.mem_orthogonal' w).mpr fun g hg => by
    have hn (n : ℕ) : inner ℂ (u n) g = 0 := (L.mem_orthogonal g).mp hg _ (hu n)
    exact tendsto_nhds_unique (hlim g) (tendsto_const_nhds.congr fun n => (hn n).symm)
  rwa [L.orthogonal_orthogonal_eq_closure,hclosed.submodule_topologicalClosure_eq] at hh

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : ℕ → Type*} [∀ j, Fintype (P j)] [∀ j, Fintype (A j)]
variable [∀ j, MeasurableSpace (A j)] [∀ j, MeasurableSingletonClass (A j)]

/-- The actual common field is measurable in the physical departure
view. Hidden tape bits at vacant ports are eliminated by the exact
pullback, which is retained under weak convergence. -/
theorem commonDepartureField_factors
    (D : ∀ j, DeparturePartition b d (P j) (A j)) (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let view := zeroDepartureView (B := B) (b := b) L M K h
    let μV := zeroDepartureViewLaw (B := B) (b := b) L M K h p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ w : Lp ℂ 2 (τ.prod μ₀),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∃ u : Lp ℂ 2 (τ.prod μV), ∀ᵐ v ∂τ.prod μ₀, w v = u (v.1,view v.2) := by
  intro μ₀ view μV W w hw
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw markedEnvironmentLaw commonSignLaw
    infer_instance
  let F : Space d × RootedZeroSignedSample b d → Space d × RootedZeroSignedSample b d :=
    Prod.map id view
  have hF : MeasurePreserving F (τ.prod μ₀) (τ.prod μV) :=
    (MeasurePreserving.id τ).prod (zeroDepartureView_preserves (B := B) L M K h p rank)
  let pull := Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (E := ℂ) (p := (2 : ℝ≥0∞)) F hF
  have hW (n : ℕ) : MemLp (W n) 2 (τ.prod μ₀) :=
    memLp_normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank hr hb p (rates (r n)) (ε (r n))
      (hε (r n)) (hrate (r n)) τ k a (Z (r n)) (hZ (r n)) (hZb (r n))
  let U (n : ℕ) := (hW n).toLp (W n)
  have hU (n : ℕ) : U n ∈ pull.toLinearMap.range := by
    let R (z : RootedZeroSignedSample b d) := (D (m n)).read z.1 (fun j => z.2 ((D (m n)).probe j))
    let G (v : Space d × RootedZeroSignedSample b d) :=
      spatialDepartureAtomExpectation (B := B) (D (m n)) L M K h rank p (rates (r n)) (ε (r n)) k a
        (Z (r n)) (v.1,R v.2) / (μ₀.real {z | (D (m n)).zero (B := B) L M K h z = R v.2} : ℂ)
    have hR : Measurable R := (D (m n)).measurable_read.comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun j => (measurable_pi_apply _).comp measurable_snd))
    have hG : Measurable G :=
      ((measurable_spatialDepartureAtomExpectation (B := B) (D (m n)) L M K h rank p (rates (r n))
        (ε (r n)) k a (Z (r n))).comp (measurable_fst.prodMk (hR.comp measurable_snd))).div
        ((measurable_of_countable (fun s : A (m n) =>
          (μ₀.real {z | (D (m n)).zero (B := B) L M K h z = s} : ℂ))).comp (hR.comp measurable_snd))
    have he : G ∘ F = W n := rfl
    have hG₂ : MemLp G 2 (τ.prod μV) := by
      rw [← hF.map_eq]
      exact (memLp_map_measure_iff hG.aestronglyMeasurable hF.measurable.aemeasurable).mpr (he.symm ▸ hW n)
    refine ⟨hG₂.toLp G,?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hG₂.toLp G) hF, (hW n).coeFn_toLp,
      hF.quasiMeasurePreserving.ae_eq_comp (hG₂.coeFn_toLp)] with v hv hu hg
    change (Lp.compMeasurePreserving F hF (hG₂.toLp G)) v = U n v
    rw [hv,hu,hg]
    exact congrFun he v
  have htest (g : Lp ℂ 2 (τ.prod μ₀)) :
      Tendsto (fun n => inner ℂ (U n) g) atTop (𝓝 (inner ℂ w g)) := by
    refine (hw g).congr fun n => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hW n).coeFn_toLp] with v hv
    change star (W n v) * g v = g v * star (U n v)
    rw [hv,mul_comm]
  obtain ⟨u,hu⟩ := linearIsometry_mem_range_of_weak pull U w hU htest
  refine ⟨u,?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving u hF] with v hv
  rw [← hu]
  exact hv

end LorentzMirror.Homogenization
