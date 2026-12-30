import LorentzMirror.Homogenization.PhysicalFluxTaylor
import LorentzMirror.Homogenization.WeakCurrentLimit

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

/-- Grouping both derivative contributions at once makes the mixed
second-order harmonic-increment term cancel. The two surviving
terms are the trapezoid error and the true head grounding error. -/
theorem physicalFlux_headTrapezoid_identity (δφ α β u₀x u₀y uy : ℂ) :
    2 * δφ * uy -
      (α * (u₀y - u₀x) + (α * u₀x + β * u₀y)) =
    2 * (δφ - (α+β)/2) * uy + (α+β) * (uy-u₀y) := by ring

/-- An edgewise bound that retains the exact head grounding factor.
On a genuine internal head its last term vanishes. -/
theorem physicalFlux_headTrapezoid_error
    (g dg : ℝ → ℝ) (M₂ M₃ : ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t)
    (hdg : ContDiffOn ℝ 2 dg (Icc (0 : ℝ) 1))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin dg (Icc (0 : ℝ) 1) t| ≤ M₂)
    (h₃ : ∀ t, |iteratedDerivWithin 2 dg (Icc (0 : ℝ) 1) t| ≤ M₃)
    (u₀x u₀y uy : ℂ) (hu : ‖uy‖ ≤ 1) :
    ‖2 * ((g 1 : ℂ) - (g 0 : ℂ)) * uy -
      ((dg 0 : ℂ) * (u₀y - u₀x) + ((dg 0 : ℂ) * u₀x + (dg 1 : ℂ) * u₀y))‖ ≤
      M₃ / 6 + (|dg 0| + |dg 1|) * ‖uy-u₀y‖ := by
  rw [physicalFlux_headTrapezoid_identity]
  have hT := (jumpSegment_test_bounds g dg M₂ M₃ hg hdg h₂ h₃).1
  have hC : ‖(g 1 : ℂ) - (g 0 : ℂ) - ((dg 0 : ℂ) + (dg 1 : ℂ))/2‖ ≤ M₃/12 := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_ofNat,← Complex.ofReal_div,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hT
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_of_le_one_right (by positivity) hu).trans (by linarith)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]

namespace LocallyFiniteArrows

variable {V E : Type*} (G : LocallyFiniteArrows V E)

/-- The compact test support sees precisely its two families of actual
labelled stars. Parallel jumps occur separately in the union. -/
noncomputable def testedArrows (S : Finset V) : Finset E := by
  classical
  exact S.biUnion (fun x => G.inArrows x ∪ G.outArrows x)

theorem mem_testedArrows (S : Finset V) (e : E) :
    e ∈ G.testedArrows S ↔ G.head e ∈ S ∨ G.tail e ∈ S := by
  classical
  unfold testedArrows
  simp only [Finset.mem_biUnion,Finset.mem_union,G.mem_inArrows,G.mem_outArrows]
  constructor
  · rintro ⟨x,hx,he | he⟩
    · exact Or.inl (he.symm ▸ hx)
    · exact Or.inr (he.symm ▸ hx)
  · rintro (he | he)
    · exact ⟨G.head e,he,Or.inl rfl⟩
    · exact ⟨G.tail e,he,Or.inr rfl⟩

/-- Test functions are evaluated at the supported endpoint. This
version allows a head-dependent complex coefficient on each arrow. -/
theorem testedArrows_endpoint_sum (S : Finset V) (f : E → ℂ) (φ : V → ℂ)
    (hφ : ∀ x, x ∉ S → φ x = 0) (star : V → Finset E) (endpt : E → V)
    (hmem : ∀ e x, e ∈ star x ↔ endpt e = x)
    (hsub : ∀ x, star x ⊆ G.inArrows x ∪ G.outArrows x) :
    (∑ e ∈ G.testedArrows S, φ (endpt e) * f e) =
      ∑ x ∈ S, φ x * ∑ e ∈ star x, f e := by
  classical
  have hdisj : (S : Set V).PairwiseDisjoint star := by
    intro x _ y _ hne
    change Disjoint (star x) (star y)
    rw [Finset.disjoint_left]
    exact fun e hx hy => hne (((hmem e x).mp hx).symm.trans ((hmem e y).mp hy))
  have hinc : S.biUnion star ⊆ G.testedArrows S := by
    intro e he
    obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨x,hx,hsub x hm⟩
  rw [← Finset.sum_subset hinc (by
    intro e _ hne
    rw [hφ _ (fun hx => hne (Finset.mem_biUnion.mpr ⟨_,hx,(hmem e _).mpr rfl⟩)),zero_mul]),
    Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => by rw [(hmem e x).mp he]

/-- Exact compactly supported tested flux on an infinite locally
finite graph. Local harmonicity is needed at sources and at every
core vertex, and is automatic at the sinks. -/
theorem testedArrows_harmonic_headFlux (S : Finset V) (u φ : V → ℂ)
    (hφ : ∀ x, x ∉ S → φ x = 0)
    (hu : ∀ x, ∑ e ∈ G.outArrows x, (u (G.head e) - u x) = 0) :
    (∑ e ∈ G.testedArrows S, (φ (G.head e) - φ (G.tail e)) * u (G.head e)) =
      ∑ x ∈ S, ((G.inArrows x).card - ((G.outArrows x).card : ℂ)) * (φ x * u x) := by
  classical
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,
    G.testedArrows_endpoint_sum S (fun e => u (G.head e)) φ hφ G.inArrows G.head G.mem_inArrows
      (fun _ => Finset.subset_union_left),
    G.testedArrows_endpoint_sum S (fun e => u (G.head e)) φ hφ G.outArrows G.tail G.mem_outArrows
      (fun _ => Finset.subset_union_right),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h0 := hu x
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h0
  have hIn : (∑ e ∈ G.inArrows x, u (G.head e)) = ((G.inArrows x).card : ℂ) * u x := by
    trans ∑ _e ∈ G.inArrows x, u x
    · exact Finset.sum_congr rfl fun e he => by rw [(G.mem_inArrows e x).mp he]
    · simp [nsmul_eq_mul]
  rw [hIn,sub_eq_zero.mp h0]
  ring

/-- The first-order endpoint sum pairs with the actual current by
complex integration by parts on the complete supported stars. -/
theorem testedArrows_current_pair (S : Finset V) (j : E → ℝ) (f : V → ℂ)
    (hf : ∀ x, x ∉ S → f x = 0) :
    (∑ e ∈ G.testedArrows S, (j e : ℂ) * (f (G.head e) - f (G.tail e))) =
      ∑ x ∈ S, (G.currentDivergence j x : ℂ) * f x := by
  classical
  simp_rw [mul_sub,mul_comm (j _ : ℂ)]
  rw [Finset.sum_sub_distrib,
    G.testedArrows_endpoint_sum S (fun e => (j e : ℂ)) f hf G.inArrows G.head G.mem_inArrows
      (fun _ => Finset.subset_union_left),
    G.testedArrows_endpoint_sum S (fun e => (j e : ℂ)) f hf G.outArrows G.tail G.mem_outArrows
      (fun _ => Finset.subset_union_right),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [currentDivergence,Complex.ofReal_sub,Complex.ofReal_sum]
  ring

/-- Signed displacement forcing at a vertex, written with the actual
incoming and outgoing labeled incidences. -/
noncomputable def displacementIncidence (δ : E → ℝ) (x : V) : ℝ :=
  (∑ e ∈ G.inArrows x, δ e) + ∑ e ∈ G.outArrows x, δ e

/-- Insert the current divergence into the supported derivative
pairing and expand the edgewise product difference. -/
theorem testedPhysicalFlux_current_expansion {d : ℕ}
    (S : Finset V) (u u₀ φ : V → ℂ) (ψ : Fin d → V → ℂ)
    (a J : Fin d → E → ℝ) (hψ : ∀ i x, x ∉ S → ψ i x = 0)
    (hdiv : ∀ i x, ψ i x * u₀ x ≠ 0 →
      G.currentDivergence (J i) x = G.displacementIncidence (a i) x) :
    let A := G.testedArrows S
    let R e := 2 * (φ (G.head e) - φ (G.tail e)) * u (G.head e) -
      ∑ i, (a i e : ℂ) * (ψ i (G.tail e) + ψ i (G.head e)) * u₀ (G.head e)
    2 * (∑ e ∈ A, (φ (G.head e) - φ (G.tail e)) * u (G.head e)) =
      (∑ e ∈ A, ∑ i, ((a i e : ℂ) + (J i e : ℂ)) * ψ i (G.tail e) *
        (u₀ (G.head e) - u₀ (G.tail e))) +
      (∑ e ∈ A, ∑ i, (J i e : ℂ) * u₀ (G.head e) * (ψ i (G.head e) - ψ i (G.tail e))) +
      ∑ e ∈ A, R e := by
  intro A R
  classical
  have he (i : Fin d) :
      (∑ e ∈ A, (a i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) +
        ψ i (G.tail e) * u₀ (G.tail e))) =
        ∑ e ∈ A, (J i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) - ψ i (G.tail e) * u₀ (G.tail e)) := by
    let f x := ψ i x * u₀ x
    have hf (x : V) (hx : x ∉ S) : f x = 0 := by simp [f,hψ i x hx]
    change (∑ e ∈ A, (a i e : ℂ) * (f (G.head e) + f (G.tail e))) =
      ∑ e ∈ A, (J i e : ℂ) * (f (G.head e) - f (G.tail e))
    rw [G.testedArrows_current_pair S (J i) f hf]
    simp_rw [mul_add,mul_comm (a i _ : ℂ)]
    rw [Finset.sum_add_distrib,
      G.testedArrows_endpoint_sum S (fun e => (a i e : ℂ)) f hf G.inArrows G.head G.mem_inArrows
        (fun _ => Finset.subset_union_left),
      G.testedArrows_endpoint_sum S (fun e => (a i e : ℂ)) f hf G.outArrows G.tail G.mem_outArrows
        (fun _ => Finset.subset_union_right),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hdiv i x hx,displacementIncidence,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
      ring
  have hsum : (∑ e ∈ A, ∑ i, (a i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) +
      ψ i (G.tail e) * u₀ (G.tail e))) =
      ∑ e ∈ A, ∑ i, (J i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) - ψ i (G.tail e) * u₀ (G.tail e)) := by
    rw [Finset.sum_comm]
    simp only [he]
    rw [Finset.sum_comm]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have hc :
      (∑ e ∈ A, 2 * ((φ (G.head e) - φ (G.tail e)) * u (G.head e))) =
        ∑ e ∈ A, ((∑ i, (a i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) +
          ψ i (G.tail e) * u₀ (G.tail e))) +
        (∑ i, (a i e : ℂ) * ψ i (G.tail e) * (u₀ (G.head e) - u₀ (G.tail e))) + R e) := by
    apply Finset.sum_congr rfl
    intro e _
    unfold R
    rw [← Finset.sum_add_distrib]
    have hcoeff :
        (∑ i, ((a i e : ℂ) * (ψ i (G.head e) * u₀ (G.head e) + ψ i (G.tail e) * u₀ (G.tail e)) +
          (a i e : ℂ) * ψ i (G.tail e) * (u₀ (G.head e) - u₀ (G.tail e)))) =
        ∑ i, (a i e : ℂ) * (ψ i (G.tail e) + ψ i (G.head e)) * u₀ (G.head e) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hcoeff]
    ring
  rw [hc]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end LocallyFiniteArrows
end LorentzMirror.Homogenization
