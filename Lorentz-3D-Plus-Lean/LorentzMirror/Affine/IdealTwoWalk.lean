import LorentzMirror.Affine.IdealPortExpectation
import LorentzMirror.Affine.IdealOverlap
import LorentzMirror.Affine.IdealWaitMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval ENNReal

namespace LorentzMirror.Affine

private theorem integral_eval {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (j : J) {f : X → ℝ} (hf : Measurable f) :
    (∫ z : J → X, f (z j) ∂(Measure.pi fun _ : J => μ)) = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : J => μ) j).map_eq]

section IndependentBranches

variable {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

private theorem integral_eval_product (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (j k : J) :
    (∫ z : J → X, f j (z j) * f k (z k) ∂(Measure.pi fun _ : J => μ)) =
      if j = k then ∫ x, (f j x)^2 ∂μ else (∫ x, f j x ∂μ) * (∫ x, f k x ∂μ) := by
  by_cases h : j = k
  · subst k
    simpa only [ite_true, pow_two, Pi.mul_apply] using
      (integral_eval μ j ((hf j).mul (hf j)))
  · rw [ite_eq_right h]
    have hind := (iIndepFun_pi (μ := fun _ : J => μ) (fun i => (hf i).aemeasurable)).indepFun h
    have he := hind.integral_mul_eq_mul_integral
      ((hf j).comp (measurable_pi_apply j)).aestronglyMeasurable
      ((hf k).comp (measurable_pi_apply k)).aestronglyMeasurable
    simp only [Pi.mul_apply] at he
    rw [he, integral_eval μ j (hf j), integral_eval μ k (hf k)]

private theorem integral_branchAverage (s : Finset J) (b : ℝ) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hL : ∀ j, MemLp (f j) 2 μ) :
    (∫ z : J → X, (∑ j ∈ s, f j (z j)) / b ∂(Measure.pi fun _ : J => μ)) =
      (∑ j ∈ s, ∫ x, f j x ∂μ) / b := by
  have h (j : J) : Integrable (fun z : J → X => f j (z j)) (Measure.pi fun _ : J => μ) :=
    ((hL j).comp_measurePreserving (measurePreserving_eval (fun _ : J => μ) j)).integrable (by norm_num)
  rw [integral_div, integral_finsetSum _ (fun j _ => h j)]
  simp_rw [integral_eval μ _ (hf _)]

/-- The two walkers use the same branch sample on agreement. Different
choices use independent samples, even when their score functions differ. -/
theorem integral_branchAverage_sq (s : Finset J) (b : ℝ) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hL : ∀ j, MemLp (f j) 2 μ) :
    (∫ z : J → X, ((∑ j ∈ s, f j (z j)) / b)^2 ∂(Measure.pi fun _ : J => μ)) =
      (∑ j ∈ s, ∑ k ∈ s, if j = k then ∫ x, (f j x)^2 ∂μ
        else (∫ x, f j x ∂μ) * (∫ x, f k x ∂μ)) / b^2 := by
  have h (j : J) := (hL j).comp_measurePreserving (measurePreserving_eval (fun _ : J => μ) j)
  have hmul (j k : J) : Integrable (fun z : J → X => f j (z j) * f k (z k))
      (Measure.pi fun _ : J => μ) := (h j).integrable_mul (h k)
  simp only [div_pow,integral_div,pow_two (∑ j ∈ s, _),Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    hmul j k))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hmul j k)]
  simp_rw [integral_eval_product μ f hf]

private theorem branchAverage_sq_le (s : Finset J) (hn : 0 < s.card) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hL : ∀ j, MemLp (f j) 2 μ)
    (M B : ℝ) (hM : ∀ j ∈ s, (∫ x, (f j x)^2 ∂μ) ≤ M)
    (hB : ∀ j ∈ s, |∫ x, f j x ∂μ| ≤ B) :
    (∫ z : J → X, ((∑ j ∈ s, f j (z j)) / (s.card : ℝ))^2 ∂(Measure.pi fun _ : J => μ))
      ≤ M / s.card + B^2 := by
  rw [integral_branchAverage_sq μ s _ f hf hL]
  have hb : 0 ≤ B := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hn
    exact (abs_nonneg _).trans (hB j hj)
  have hs : (0 : ℝ) < s.card := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ (sq_pos_of_pos hs)).2
  calc
    _ ≤ ∑ j ∈ s, ((s.card : ℝ) * B^2 + M) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← Finset.sum_erase_add s _ hj,ite_eq_left rfl]
      apply add_le_add _ (hM j hj)
      calc
        _ ≤ ∑ k ∈ s.erase j, B^2 := by
          apply Finset.sum_le_sum
          intro k hk
          rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hk))]
          exact (le_abs_self _).trans (by
            rw [abs_mul,pow_two]
            exact mul_le_mul (hB j hj) (hB k (Finset.mem_of_mem_erase hk)) (abs_nonneg _) hb)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _)))
            (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp
      ring

end IndependentBranches

abbrev PortSeed (d : ℕ) := Matching d × (Port d → Bool)

noncomputable def portSeedLaw (d : ℕ) : Measure (PortSeed d) :=
  (uniformMatching d).prod (localCoinLaw (Port d))

private instance (d : ℕ) : IsProbabilityMeasure (portSeedLaw d) := by
  unfold portSeedLaw
  infer_instance

/-- Depth zero samples the full set of independent geometric outgoing
edge lengths. Each successor level samples a local matching and coin
field, independently of the descendant scenes, one per port. A scene
behind an inward port is unused. -/
def IdealForwardScene (d : ℕ) : ℕ → Type
  | 0 => PortSeed d × (Port d → ℕ)
  | n+1 => PortSeed d × (Port d → IdealForwardScene d n)

instance idealForwardMeasurable (d : ℕ) : (n : ℕ) → MeasurableSpace (IdealForwardScene d n)
  | 0 => inferInstanceAs (MeasurableSpace (PortSeed d × (Port d → ℕ)))
  | n+1 => by
    letI := idealForwardMeasurable d n
    exact inferInstanceAs (MeasurableSpace (PortSeed d × (Port d → IdealForwardScene d n)))

instance (d n : ℕ) : Countable (IdealForwardScene d n) := by
  induction n with
  | zero => unfold IdealForwardScene; infer_instance
  | succ n ih => unfold IdealForwardScene; infer_instance

instance idealForwardSingleton (d : ℕ) : (n : ℕ) → MeasurableSingletonClass (IdealForwardScene d n)
  | 0 => inferInstanceAs (MeasurableSingletonClass (PortSeed d × (Port d → ℕ)))
  | n+1 => by
    let := idealForwardSingleton d n
    exact inferInstanceAs (MeasurableSingletonClass (PortSeed d × (Port d → IdealForwardScene d n)))

noncomputable def idealForwardLaw (d : ℕ) (p : I) : (n : ℕ) → Measure (IdealForwardScene d n)
  | 0 => (portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)
  | n+1 => (portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n)

instance idealForwardLaw_prob (d : ℕ) (p : I) (n : ℕ) :
    IsProbabilityMeasure (idealForwardLaw d p n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure ((portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p))
    infer_instance
  | succ n ih =>
    change IsProbabilityMeasure ((portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n))
    infer_instance

noncomputable def forwardPorts {d : ℕ} (s : PortSeed d) (entry : Port d) :
    Finset (Port d) :=
  Finset.univ.filter fun u => childOut s.1 s.2 entry.opposite u = true

private theorem card_forwardPorts {d : ℕ} (s : PortSeed d) (entry : Port d) :
    (forwardPorts s entry).card = d :=
  card_outgoing_ports_eq s.1 _ (childOut_mate s.1 s.2 entry.opposite)

/-- Given an entering velocity, this is the average last increment of
all forward walks of length n+1 in the sampled scene. -/
noncomputable def idealForwardScore {d : ℕ} (p : I) (i : Fin d) :
    (n : ℕ) → Port d → IdealForwardScene d n → ℝ
  | 0, v, z => (∑ j ∈ forwardPorts z.1 v, portCoordinate i j * kineticLength p (z.2 j)) / (d : ℝ)
  | n+1, v, z => (∑ j ∈ forwardPorts z.1 v, idealForwardScore p i n j (z.2 j)) / (d : ℝ)

private theorem measurable_idealForwardScore {d : ℕ} (p : I) (i : Fin d) (n : ℕ) (v : Port d) :
    Measurable (idealForwardScore p i n v) := measurable_of_countable _

private theorem leafScore_memLp {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d) (j : Port d) :
    MemLp (fun n => portCoordinate i j * kineticLength p n) 2 (geometricMeasure p) := by
  have h := (memLp_two_iff_integrable_sq
    (measurable_of_countable (kineticLength p)).aestronglyMeasurable).2 (kineticLength_sq_integrable hp)
  exact h.const_mul _

private theorem memLp_conditionalAverage {J S X : Type*} [Fintype J] [MeasurableSpace S]
    [MeasurableSpace X] [Countable S] [MeasurableSingletonClass S] (ν : Measure S)
    (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (choose : S → Finset J) (b : ℝ) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hL : ∀ j, MemLp (f j) 2 μ) :
    MemLp (fun z : S × (J → X) => (∑ j ∈ choose z.1, f j (z.2 j)) / b) 2
      (ν.prod (Measure.pi fun _ : J => μ)) := by
  have hm (j : J) : MemLp (fun z : S × (J → X) => f j (z.2 j)) 2
      (ν.prod (Measure.pi fun _ : J => μ)) :=
    (hL j).comp_measurePreserving ((measurePreserving_eval (fun _ : J => μ) j).comp
      measurePreserving_snd)
  have he : (fun z : S × (J → X) => (∑ j ∈ choose z.1, f j (z.2 j)) / b) =
      fun z => (∑ j : J, if j ∈ choose z.1 then f j (z.2 j) else 0) / b := by
    funext z
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [he]
  have hh (j : J) :
      MemLp (fun z : S × (J → X) => if j ∈ choose z.1 then f j (z.2 j) else 0) 2
        (ν.prod (Measure.pi fun _ : J => μ)) := by
    apply (hm j).norm.mono'
    · have hEval : Measurable (fun z : S × (J → X) => z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have hmemb : MeasurableSet {s : S | j ∈ choose s} := (Set.to_countable _).measurableSet
      exact (((hf j).comp hEval).ite (measurable_fst hmemb) measurable_const).aestronglyMeasurable
    · apply ae_of_all
      intro z
      split <;> simp
  simpa only [div_eq_mul_inv,Finset.sum_apply] using (memLp_finsetSum' Finset.univ (fun j _ => hh j)).mul_const b⁻¹

/-- The finite forward averages have finite second moments at every
depth for the actual geometric edge-length law. -/
theorem idealForwardScore_memLp {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n : ℕ) (v : Port d) : MemLp (idealForwardScore p i n v) 2 (idealForwardLaw d p n) := by
  induction n generalizing v with
  | zero =>
    exact memLp_conditionalAverage (portSeedLaw d) (geometricMeasure p)
      (fun s => forwardPorts s v) d (fun j n => portCoordinate i j * kineticLength p n)
      (fun _ => measurable_of_countable _) (leafScore_memLp hp i)
  | succ n ih =>
    exact memLp_conditionalAverage (portSeedLaw d) (idealForwardLaw d p n)
      (fun s => forwardPorts s v) d (fun j => idealForwardScore p i n j)
      (measurable_idealForwardScore p i n) ih

private theorem integral_portSeedLaw {d : ℕ} (v : Port d) (f : Port d → ℝ) :
    (∫ s, (∑ j ∈ forwardPorts s v, f j) / (d : ℝ) ∂portSeedLaw d) = idealPortStep f v := by
  let F (s : PortSeed d) := (∑ j ∈ forwardPorts s v, f j) / (d : ℝ)
  have hi : Integrable F (portSeedLaw d) := (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  rw [show (fun s => (∑ j ∈ forwardPorts s v, f j) / (d : ℝ)) = F from rfl]
  exact (integral_prod F hi).trans (by
    simpa only [F, forwardPorts, Finset.sum_filter] using expected_childForwardAverage v f)

/-- The outgoing length means and all descendant matching and sign
averages give the exact coordinate mean of the last increment. -/
theorem idealForwardScore_mean {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n : ℕ) (v : Port d) :
    (∫ z, idealForwardScore p i n v z ∂idealForwardLaw d p n) =
      (idealPortStep^[n+1] (portCoordinate i)) v := by
  induction n generalizing v with
  | zero =>
    let f (j : Port d) (n : ℕ) := portCoordinate i j * kineticLength p n
    have h (s : PortSeed d) :
        (∫ z : Port d → ℕ, (∑ j ∈ forwardPorts s v, f j (z j)) / (d : ℝ)
          ∂(Measure.pi fun _ : Port d => geometricMeasure p)) =
          (∑ j ∈ forwardPorts s v, portCoordinate i j) / (d : ℝ) := by
      rw [integral_branchAverage (geometricMeasure p) _ _ f (fun _ => measurable_of_countable _)
        (leafScore_memLp hp i)]
      simp only [f,integral_const_mul,kineticLength_mean hp,mul_one]
    have hi := (idealForwardScore_memLp hp i 0 v).integrable (by norm_num)
    change (∫ z : PortSeed d × (Port d → ℕ), (∑ j ∈ forwardPorts z.1 v, f j (z.2 j)) / (d : ℝ)
      ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) = _
    change Integrable (fun z : PortSeed d × (Port d → ℕ) =>
      (∑ j ∈ forwardPorts z.1 v, f j (z.2 j)) / (d : ℝ))
      ((portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) at hi
    rw [integral_prod _ hi]
    simp_rw [h]
    simpa only [Nat.zero_add, Function.iterate_one] using integral_portSeedLaw v (portCoordinate i)
  | succ n ih =>
    let f := idealForwardScore p i n
    have h (s : PortSeed d) :
        (∫ z : Port d → IdealForwardScene d n, (∑ j ∈ forwardPorts s v, f j (z j)) / (d : ℝ)
          ∂(Measure.pi fun _ : Port d => idealForwardLaw d p n)) =
          (∑ j ∈ forwardPorts s v, (idealPortStep^[n+1] (portCoordinate i)) j) / (d : ℝ) := by
      rw [integral_branchAverage (idealForwardLaw d p n) _ _ f
        (measurable_idealForwardScore p i n) (idealForwardScore_memLp hp i n)]
      simp only [f,ih]
    have hi := (idealForwardScore_memLp hp i (n+1) v).integrable (by norm_num)
    change (∫ z : PortSeed d × (Port d → IdealForwardScene d n),
      (∑ j ∈ forwardPorts z.1 v, f j (z.2 j)) / (d : ℝ)
      ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n)) = _
    change Integrable (fun z : PortSeed d × (Port d → IdealForwardScene d n) =>
      (∑ j ∈ forwardPorts z.1 v, f j (z.2 j)) / (d : ℝ))
      ((portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n)) at hi
    rw [integral_prod _ hi]
    simp_rw [h]
    conv_rhs => rw [Function.iterate_succ_apply']
    exact integral_portSeedLaw v _

private theorem abs_portCoordinate_le_one {d : ℕ} (i : Fin d) (j : Port d) :
    |portCoordinate i j| ≤ 1 := by
  rcases j with ⟨axis,dir⟩
  by_cases h : i = axis
  · subst i
    cases dir <;> simp [portCoordinate,Port.displacement]
  · cases dir <;> simp [portCoordinate,Port.displacement,h]

private theorem idealRootSelection_sq_base {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (choose : PortSeed d → Finset (Port d))
    (hcard : ∀ s, (choose s).card = d) :
    (∫ z : PortSeed d × (Port d → ℕ),
      ((∑ j ∈ choose z.1, portCoordinate i j * kineticLength p (z.2 j)) / (d : ℝ))^2
      ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) ≤ 2 := by
  let f (j : Port d) (n : ℕ) := portCoordinate i j * kineticLength p n
  have hm (j : Port d) : (∫ n, (f j n)^2 ∂geometricMeasure p) ≤ 2 := by
    simp only [f,mul_pow,integral_const_mul,kineticLength_second hp]
    have hs : (portCoordinate i j)^2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith only [abs_portCoordinate_le_one i j,abs_nonneg (portCoordinate i j),
        mul_nonneg (abs_nonneg (portCoordinate i j)) (sub_nonneg.mpr (abs_portCoordinate_le_one i j))]
    have hP := p.property.2
    nlinarith only [hs, hp.le,hP,mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2 - (p : ℝ) by linarith)]
  have hb (j : Port d) : |∫ n, f j n ∂geometricMeasure p| ≤ 1 := by
    simpa only [f,integral_const_mul,kineticLength_mean hp,mul_one] using abs_portCoordinate_le_one i j
  have h (s : PortSeed d) :
      (∫ z : Port d → ℕ, ((∑ j ∈ choose s, f j (z j)) / (d : ℝ))^2
        ∂(Measure.pi fun _ : Port d => geometricMeasure p)) ≤ 2 := by
    have h₁ := branchAverage_sq_le (geometricMeasure p) (choose s)
      (by rw [hcard]; omega) f (fun _ => measurable_of_countable _) (leafScore_memLp hp i)
      2 1 (fun j _ => hm j) (fun j _ => hb j)
    rw [hcard] at h₁
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact h₁.trans (by
      have hd0 : (0 : ℝ) < d := by linarith
      have h₂ : (2 : ℝ) / d ≤ 1 := (div_le_iff₀ hd0).2 (by simpa using hd')
      norm_num
      linarith)
  have hi := (memLp_conditionalAverage (portSeedLaw d) (geometricMeasure p)
    choose (d : ℝ) f (fun _ => measurable_of_countable _) (leafScore_memLp hp i)).integrable_sq
  change (∫ z : PortSeed d × (Port d → ℕ), ((∑ j ∈ choose z.1, f j (z.2 j)) / (d : ℝ))^2
    ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) ≤ 2
  rw [integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const _) h).trans_eq (by
    simp [measureReal_def])

/-- A first-step agreement contributes one of d choices, then sees the
same subtree twice. A first-step split uses independent subtrees. The
conditional means after the split decay with the port eigenvalue. -/
private theorem idealRootSelection_sq_step {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) (M : ℝ)
    (hM : ∀ v, (∫ z, (idealForwardScore p i n v z)^2 ∂idealForwardLaw d p n) ≤ M)
    (choose : PortSeed d → Finset (Port d)) (hcard : ∀ s, (choose s).card = d) :
    (∫ z : PortSeed d × (Port d → IdealForwardScene d n),
      ((∑ j ∈ choose z.1, idealForwardScore p i n j (z.2 j)) / (d : ℝ))^2
      ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n)) ≤
      M / d + (1 / (2 * (d : ℝ) - 1))^(2 * (n+1)) := by
  let f := idealForwardScore p i n
  let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
  have hρ : 0 ≤ ρ := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact one_div_nonneg.mpr (by linarith)
  have hb (j : Port d) : |∫ z, f j z ∂idealForwardLaw d p n| ≤ ρ^(n+1) := by
    rw [show f = idealForwardScore p i n from rfl, idealForwardScore_mean hp,
      idealPortStep_coordinate_iterate,abs_mul,abs_of_nonneg (pow_nonneg hρ _)]
    exact mul_le_of_le_one_right (pow_nonneg hρ _) (abs_portCoordinate_le_one i j)
  have h (s : PortSeed d) :
      (∫ z : Port d → IdealForwardScene d n, ((∑ j ∈ choose s, f j (z j)) / (d : ℝ))^2
        ∂(Measure.pi fun _ : Port d => idealForwardLaw d p n)) ≤
        M / d + ρ^(2 * (n+1)) := by
    have h₁ := branchAverage_sq_le (idealForwardLaw d p n) (choose s)
      (by rw [hcard]; exact hd) f (measurable_idealForwardScore p i n)
      (idealForwardScore_memLp hp i n) M (ρ^(n+1)) (fun j _ => hM j) (fun j _ => hb j)
    rw [hcard] at h₁
    rwa [← pow_mul, Nat.mul_comm (n+1) 2] at h₁
  have hi := (memLp_conditionalAverage (portSeedLaw d) (idealForwardLaw d p n)
    choose (d : ℝ) f (measurable_idealForwardScore p i n) (idealForwardScore_memLp hp i n)).integrable_sq
  change (∫ z : PortSeed d × (Port d → IdealForwardScene d n),
    ((∑ j ∈ choose z.1, f j (z.2 j)) / (d : ℝ))^2
    ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p n)) ≤ _
  rw [integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const _) h).trans_eq (by
    simp [measureReal_def, ρ])

private theorem idealForwardScore_sq_base {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (v : Port d) :
    (∫ z, (idealForwardScore p i 0 v z)^2 ∂idealForwardLaw d p 0) ≤ 2 :=
  idealRootSelection_sq_base hd hp i (fun s => forwardPorts s v) (fun s => card_forwardPorts s v)

theorem idealForwardScore_sq_step {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) (M : ℝ)
    (hM : ∀ v, (∫ z, (idealForwardScore p i n v z)^2 ∂idealForwardLaw d p n) ≤ M)
    (v : Port d) :
    (∫ z, (idealForwardScore p i (n+1) v z)^2 ∂idealForwardLaw d p (n+1)) ≤
      M / d + (1 / (2 * (d : ℝ) - 1))^(2 * (n+1)) :=
  idealRootSelection_sq_step hd hp i n M hM (fun s => forwardPorts s v) (fun s => card_forwardPorts s v)

private noncomputable def overlapBudget (d : ℕ) : ℕ → ℝ :=
  Nat.rec 2 (fun n b => b / d + (1 / (2 * (d : ℝ) - 1))^(2 * (n+1)))

private theorem overlapBudget_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    overlapBudget d n ≤ (2 + 1 / (1 - (d : ℝ) * ρ^2)) / (d : ℝ)^n := by
  let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hsmall : (d : ℝ) * ρ^2 < 1 := by
    dsimp [ρ]
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (sq_pos_of_pos hden), one_mul]
    nlinarith only [hd2, sq_nonneg ((d : ℝ) - 2)]
  exact overlap_decay_of_split_recurrence hd0 hsmall (overlapBudget d) le_rfl (fun _ => le_rfl) n

private theorem idealForwardScore_sq_budget {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) (v : Port d) :
    (∫ z, (idealForwardScore p i n v z)^2 ∂idealForwardLaw d p n) ≤ overlapBudget d n := by
  induction n generalizing v with
  | zero => exact idealForwardScore_sq_base hd hp i v
  | succ n ih => exact idealForwardScore_sq_step (by omega) hp i n (overlapBudget d n) ih v

/-- The last-increment second moment has geometric overlap decay under
the actual shared-tree product, uniformly in the entering port and p. -/
theorem idealForwardScore_sq_decay {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) (v : Port d) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    (∫ z, (idealForwardScore p i n v z)^2 ∂idealForwardLaw d p n) ≤
      (2 + 1 / (1 - (d : ℝ) * ρ^2)) / (d : ℝ)^n :=
  (idealForwardScore_sq_budget hd hp i n v).trans (overlapBudget_le hd n)

noncomputable def rootPorts {d : ℕ} (s : PortSeed d) : Finset (Port d) :=
  Finset.univ.filter fun u => rootOut s.1 s.2 u = true

theorem card_rootPorts {d : ℕ} (s : PortSeed d) : (rootPorts s).card = d :=
  card_outgoing_ports_eq s.1 _ (rootOut_mate s.1 s.2)

/-- At the marked root there is no incoming constraint. The root reads
its fair pair signs and each reached child uses the entering-port law. -/
noncomputable def idealRootScore {d : ℕ} (p : I) (i : Fin d) :
    (n : ℕ) → IdealForwardScene d n → ℝ
  | 0, z => (∑ j ∈ rootPorts z.1, portCoordinate i j * kineticLength p (z.2 j)) / (d : ℝ)
  | n+1, z => (∑ j ∈ rootPorts z.1, idealForwardScore p i n j (z.2 j)) / (d : ℝ)

/-- The marked-root last increments in (37) obey the same uniform
overlap decay as the forward law. -/
theorem idealRootScore_sq_decay {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    (∫ z, (idealRootScore p i n z)^2 ∂idealForwardLaw d p n) ≤
      (2 + 1 / (1 - (d : ℝ) * ρ^2)) / (d : ℝ)^n := by
  refine le_trans ?_ (overlapBudget_le hd n)
  cases n with
  | zero => exact idealRootSelection_sq_base hd hp i rootPorts card_rootPorts
  | succ n =>
    exact idealRootSelection_sq_step (by omega) hp i n (overlapBudget d n)
      (idealForwardScore_sq_budget hd hp i n) rootPorts card_rootPorts

theorem idealRootScore_memLp {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n : ℕ) : MemLp (idealRootScore p i n) 2 (idealForwardLaw d p n) := by
  cases n with
  | zero =>
    exact memLp_conditionalAverage (portSeedLaw d) (geometricMeasure p) rootPorts d
      (fun j n => portCoordinate i j * kineticLength p n)
      (fun _ => measurable_of_countable _) (leafScore_memLp hp i)
  | succ n =>
    exact memLp_conditionalAverage (portSeedLaw d) (idealForwardLaw d p n) rootPorts d
      (idealForwardScore p i n) (measurable_idealForwardScore p i n) (idealForwardScore_memLp hp i n)

private theorem conditionalAverage_even_power_bound {J S X : Type*} [Fintype J]
    [MeasurableSpace S] [MeasurableSpace X] [Countable S] [MeasurableSingletonClass S]
    (ν : Measure S) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (choose : S → Finset J) (b : ℕ) (hb : 0 < b) (hcard : ∀ s, (choose s).card = b)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (m : ℕ) (hm : Even m) (C : ℝ)
    (hI : ∀ j, Integrable (fun x => (f j x)^m) μ)
    (hC : ∀ j, (∫ x, (f j x)^m ∂μ) ≤ C) :
    let F := fun z : S × (J → X) => ((∑ j ∈ choose z.1, f j (z.2 j)) / (b : ℝ))^m
    let ξ := ν.prod (Measure.pi fun _ : J => μ)
    Integrable F ξ ∧ (∫ z, F z ∂ξ) ≤ C := by
  intro F ξ
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hw (s : S) : (∑ _j ∈ choose s, (b : ℝ)⁻¹) = 1 := by
    simp [hcard, hb'.ne']
  let G (z : S × (J → X)) := (b : ℝ)⁻¹ * ∑ j ∈ choose z.1, (f j (z.2 j))^m
  have hFG (z) : F z ≤ G z := by
    have h := (hm.convexOn_pow (𝕜 := ℝ)).map_sum_le
      (t := choose z.1) (w := fun _ => (b : ℝ)⁻¹) (p := fun j => f j (z.2 j))
      (fun _ _ => inv_nonneg.mpr hb'.le) (hw z.1) (fun _ _ => trivial)
    simpa only [F,G,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul] using h
  have hIf (j : J) : Integrable (fun z : S × (J → X) => (f j (z.2 j))^m) ξ :=
    (((measurePreserving_eval (fun _ : J => μ) j).comp
      (measurePreserving_snd (μ := ν) (ν := Measure.pi fun _ : J => μ))).integrable_comp
      ((hf j).pow_const m).aestronglyMeasurable).2 (hI j)
  let active (j : J) := {z : S × (J → X) | j ∈ choose z.1}
  have ha (j : J) : MeasurableSet (active j) :=
    measurable_fst ((Set.to_countable {s : S | j ∈ choose s}).measurableSet)
  have hsum (z : S × (J → X)) (g : J → (S × (J → X)) → ℝ) :
      (∑ j ∈ choose z.1, g j z) = ∑ j : J, (active j).indicator (g j) z := by
    simp only [Set.indicator_apply,active,Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hIG : Integrable G ξ := by
    have he : G = fun z => (b : ℝ)⁻¹ *
        ∑ j : J, (active j).indicator (fun y => (f j (y.2 j))^m) z := by
      funext z
      rw [← hsum]
    rw [he]
    exact (integrable_finsetSum _ (fun j (_ : j ∈ Finset.univ) => (hIf j).indicator (ha j))).const_mul _
  have hAns : Integrable F ξ := by
    refine hIG.mono' ?_ (ae_of_all _ (fun z => ?_))
    · have he : F = fun z =>
          ((∑ j : J, (active j).indicator (fun y => f j (y.2 j)) z) / (b : ℝ))^m := by
        funext z
        rw [← hsum]
      rw [he]
      have hf' (j : J) : Measurable ((active j).indicator (fun y => f j (y.2 j))) :=
        ((hf j).comp ((measurable_pi_apply j).comp measurable_snd)).indicator (ha j)
      exact (((Finset.measurable_sum _ (fun j _ => hf' j)).div_const (b : ℝ)).pow_const m).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hm.pow_nonneg _)]
      exact hFG z
  refine ⟨hAns,(integral_mono hAns hIG hFG).trans ?_⟩
  rw [integral_prod _ hIG]
  have hconst : Integrable (fun _ : S => C) ν := integrable_const _
  rw [← show (∫ _s : S, C ∂ν) = C by simp [measureReal_def]]
  apply integral_mono hIG.integral_prod_left hconst
  intro s
  have hIj (j : J) : Integrable (fun z : J → X => (f j (z j))^m) (Measure.pi fun _ : J => μ) :=
    ((measurePreserving_eval (fun _ : J => μ) j).integrable_comp
      ((hf j).pow_const m).aestronglyMeasurable).2 (hI j)
  simp only [G,integral_const_mul,integral_finsetSum _ (fun j _ => hIj j)]
  calc
    _ ≤ (b : ℝ)⁻¹ * ∑ _j ∈ choose s, C := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb'.le)
      exact Finset.sum_le_sum (fun j _ => (integral_eval μ j ((hf j).pow_const _)).trans_le (hC j))
    _ = C := by simp [hcard, hb'.ne']

private theorem idealSelection_even_power_le {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (choose : PortSeed d → Finset (Port d)) (hcard : ∀ s, (choose s).card = d)
    (m : ℕ) (hm : Even m) :
    let F := fun z : IdealForwardScene d 0 =>
      ((∑ j ∈ choose z.1, portCoordinate i j * kineticLength p (z.2 j)) / (d : ℝ))^m
    Integrable F (idealForwardLaw d p 0) ∧
      (∫ z, F z ∂idealForwardLaw d p 0) ≤ ((m : ℝ)+1)^(m+1) := by
  have hw := kineticLength_power_bound hp m
  exact conditionalAverage_even_power_bound (portSeedLaw d) (geometricMeasure p)
    choose d hd hcard (fun j n => portCoordinate i j * kineticLength p n)
    (fun _ => measurable_of_countable _) m hm _
    (fun j => by simpa only [mul_pow] using hw.1.const_mul (portCoordinate i j ^ m)) (fun j => by
      simp only [mul_pow,integral_const_mul]
      have hj : portCoordinate i j ^ m ≤ 1 := by
        obtain ⟨k,rfl⟩ := hm
        have he : portCoordinate i j ^ (k+k) = |portCoordinate i j| ^ (k+k) := by
          rw [← two_mul,pow_mul,pow_mul,sq_abs]
        rw [he]
        exact pow_le_one₀ (abs_nonneg _) (abs_portCoordinate_le_one i j)
      exact (mul_le_of_le_one_left (integral_nonneg (fun n => hm.pow_nonneg _)) hj).trans hw.2)

/-- Every even moment of the last forward increment is bounded uniformly in
depth and density. Conditional Jensen on the selected forward ports does not
use independence between scores at different levels. -/
theorem idealForwardScore_even_power_bound {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n : ℕ) (v : Port d) (m : ℕ) (hm : Even m) :
    Integrable (fun z => (idealForwardScore p i n v z)^m) (idealForwardLaw d p n) ∧
    (∫ z, (idealForwardScore p i n v z)^m ∂idealForwardLaw d p n) ≤ ((m : ℝ)+1)^(m+1) := by
  induction n generalizing v with
  | zero =>
    exact idealSelection_even_power_le hd hp i (fun s => forwardPorts s v) (fun s => card_forwardPorts s v) m hm
  | succ n ih =>
    exact conditionalAverage_even_power_bound (portSeedLaw d) (idealForwardLaw d p n)
      (fun s => forwardPorts s v) d hd (fun s => card_forwardPorts s v)
      (fun j => idealForwardScore p i n j) (measurable_idealForwardScore p i n)
      m hm _ (fun j => (ih j).1) (fun j => (ih j).2)

/-- The original tagged ideal root has the same density-uniform even-moment
bound for its last increment at every depth. -/
theorem idealRootScore_even_power_bound {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n m : ℕ) (hm : Even m) :
    Integrable (fun z => (idealRootScore p i n z)^m) (idealForwardLaw d p n) ∧
    (∫ z, (idealRootScore p i n z)^m ∂idealForwardLaw d p n) ≤ ((m : ℝ)+1)^(m+1) := by
  cases n with
  | zero => exact idealSelection_even_power_le hd hp i rootPorts card_rootPorts m hm
  | succ n =>
    exact conditionalAverage_even_power_bound (portSeedLaw d) (idealForwardLaw d p n)
      rootPorts d hd card_rootPorts (fun j => idealForwardScore p i n j)
      (measurable_idealForwardScore p i n) m hm _
      (fun j => (idealForwardScore_even_power_bound hd hp i n j m hm).1)
      (fun j => (idealForwardScore_even_power_bound hd hp i n j m hm).2)

def IdealForwardScene.seed {d : ℕ} : (n : ℕ) → IdealForwardScene d n → PortSeed d
  | 0, z => z.1
  | _+1, z => z.1

theorem idealRootScore_eq_forwardScore {d : ℕ} (p : I) (i : Fin d) (n : ℕ) (v : Port d)
    (t : IdealForwardScene d n)
    (h : rootOut (IdealForwardScene.seed n t).1 (IdealForwardScene.seed n t).2 = childOut (IdealForwardScene.seed n t).1 (IdealForwardScene.seed n t).2 v.opposite) :
    idealRootScore p i n t = idealForwardScore p i n v t := by
  cases n with
  | zero =>
    have he : rootPorts t.1 = forwardPorts t.1 v := by
      change rootOut t.1.1 t.1.2 = childOut t.1.1 t.1.2 v.opposite at h
      simp only [rootPorts,forwardPorts,h]
    simp only [idealRootScore,idealForwardScore,he]
  | succ n =>
    have he : rootPorts t.1 = forwardPorts t.1 v := by
      change rootOut t.1.1 t.1.2 = childOut t.1.1 t.1.2 v.opposite at h
      simp only [rootPorts,forwardPorts,h]
    simp only [idealRootScore,idealForwardScore,he]

end LorentzMirror.Affine
