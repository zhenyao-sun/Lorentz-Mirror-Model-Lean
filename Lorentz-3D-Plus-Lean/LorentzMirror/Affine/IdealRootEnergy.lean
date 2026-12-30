import LorentzMirror.Affine.IdealDecoratedTree

open ProbabilityTheory MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

/-- Remove only the lowest layer of the decorated tree. -/
def IdealDecoratedTree.trim {d : ℕ} :
    (n : ℕ) → IdealDecoratedTree d (n+1) → IdealDecoratedTree d n
  | 0, t => t.1
  | n+1, t => (t.1,fun v => trim n (t.2 v))

theorem IdealDecoratedTree.trim_measurePreserving {d : ℕ} (p : I) (n : ℕ) :
    MeasurePreserving (IdealDecoratedTree.trim (d := d) n)
      (idealDecoratedLaw d p (n+1)) (idealDecoratedLaw d p n) := by
  induction n with
  | zero => exact measurePreserving_fst
  | succ n ih =>
    let f := IdealDecoratedTree.trim (d := d) n
    let g (t : Port d → IdealDecoratedTree d (n+1)) := fun v => f (t v)
    have hg : Measurable g :=
      measurable_pi_iff.2 (fun v => ih.measurable.comp (measurable_pi_apply v))
    have hp : (Measure.pi fun _ : Port d => idealDecoratedLaw d p (n+1)).map g =
        Measure.pi fun _ : Port d => idealDecoratedLaw d p n := by
      rw [Measure.pi_map_pi (f := fun _ : Port d => f) (fun _ => ih.measurable.aemeasurable)]
      have hf : (idealDecoratedLaw d p (n+1)).map f = idealDecoratedLaw d p n := ih.map_eq
      change (Measure.pi fun _ : Port d => (idealDecoratedLaw d p (n+1)).map f) = _
      simp only [hf]
    have hmp : MeasurePreserving g (Measure.pi fun _ : Port d => idealDecoratedLaw d p (n+1))
        (Measure.pi fun _ : Port d => idealDecoratedLaw d p n) := ⟨hg,hp⟩
    exact (MeasurePreserving.id _).prod hmp

theorem IdealDecoratedTree.level_trim {d : ℕ} (n k : ℕ) (hk : k ≤ n) (t : IdealDecoratedTree d (n+1)) :
    IdealDecoratedTree.level n k hk (IdealDecoratedTree.trim n t) =
      IdealDecoratedTree.level (n+1) k (by omega) t := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((t.1.1), fun v => IdealDecoratedTree.level n k (by omega)
        (IdealDecoratedTree.trim n (t.2 v))) =
        ((t.1.1), fun v => IdealDecoratedTree.level (n+1) k (by omega) (t.2 v))
      congr 1
      funext v
      exact ih k (by omega) (t.2 v)

theorem idealDecoratedCorrector_trim {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (entry : Option (Port d)) (t : IdealDecoratedTree d (n+1)) :
    idealDecoratedCorrector p i n K hK entry (IdealDecoratedTree.trim n t) =
      idealDecoratedCorrector p i (n+1) K (by omega) entry t := by
  unfold idealDecoratedCorrector
  exact Finset.sum_congr rfl fun k _ => by simp only [IdealDecoratedTree.level_trim]

private theorem integral_seedOut {d : ℕ} (v : Port d) :
    (∫ s : PortSeed d, if rootOut s.1 s.2 v then 1 else (0 : ℝ) ∂portSeedLaw d) = 1/2 := by
  let f (s : PortSeed d) := if rootOut s.1 s.2 v then 1 else (0 : ℝ)
  have hi : Integrable f (portSeedLaw d) := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  change (∫ s, f s ∂(uniformMatching d).prod (localCoinLaw (Port d))) = _
  rw [integral_prod f hi]
  simp only [f,integral_rootOut,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- A specified outward port contributes one half, independently of
its kinetic length and the forward field at its head. -/
theorem idealDecorated_outward_product {d : ℕ} (p : I) (n : ℕ) (v : Port d)
    (a : ℕ → ℝ) (u : IdealDecoratedTree d n → ℝ) :
    (∫ t : IdealDecoratedTree d (n+1), (if rootOut t.1.1.1 t.1.1.2 v then
      a (t.1.2 v) * u (t.2 v) else 0) ∂idealDecoratedLaw d p (n+1)) =
      (1/2 : ℝ) * (∫ l, a l ∂geometricMeasure p) * ∫ t, u t ∂idealDecoratedLaw d p n := by
  let q (s : PortSeed d) := if rootOut s.1 s.2 v then (1 : ℝ) else 0
  let A (r : Port d → ℕ) := a (r v)
  let U (r : Port d → IdealDecoratedTree d n) := u (r v)
  let root (s : IdealForwardScene d 0) := q s.1 * A s.2
  let ν := Measure.pi fun _ : Port d => idealDecoratedLaw d p n
  let μ := idealForwardLaw d p 0
  have hfun : (fun t : IdealDecoratedTree d (n+1) => if rootOut t.1.1.1 t.1.1.2 v then
      a (t.1.2 v) * u (t.2 v) else 0) = fun t => root t.1 * U t.2 := by
    funext t
    simp only [root,U,q,A]
    split <;> simp
  have hA : (∫ r, A r ∂(Measure.pi fun _ : Port d => geometricMeasure p)) = ∫ l, a l ∂geometricMeasure p := by
    have hm := measurePreserving_eval (fun _ : Port d => geometricMeasure p) v
    change (∫ r, a (r v) ∂(Measure.pi fun _ : Port d => geometricMeasure p)) = _
    rw [← integral_map hm.measurable.aemeasurable (measurable_of_countable a).aestronglyMeasurable,hm.map_eq]
  have hU : (∫ r, U r ∂ν) = ∫ t, u t ∂idealDecoratedLaw d p n := by
    have hm := measurePreserving_eval (fun _ : Port d => idealDecoratedLaw d p n) v
    change (∫ r, u (r v) ∂ν) = _
    rw [← integral_map hm.measurable.aemeasurable (measurable_of_countable u).aestronglyMeasurable,hm.map_eq]
  rw [hfun]
  change (∫ t : IdealForwardScene d 0 × (Port d → IdealDecoratedTree d n), root t.1 * U t.2 ∂μ.prod ν) = _
  rw [integral_prod_mul, hU]
  change (∫ s : PortSeed d × (Port d → ℕ), q s.1 * A s.2
    ∂(portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) * _ = _
  rw [integral_prod_mul,hA,integral_seedOut]

/-- Product masks at the root preserve integrability of separated
length and child factors. -/
private theorem idealDecorated_outward_integrable {d : ℕ} (p : I) (n : ℕ) (v : Port d)
    (a : ℕ → ℝ) (u : IdealDecoratedTree d n → ℝ)
    (ha : Integrable a (geometricMeasure p)) (hu : Integrable u (idealDecoratedLaw d p n)) :
    Integrable (fun t : IdealDecoratedTree d (n+1) => if rootOut t.1.1.1 t.1.1.2 v then
      a (t.1.2 v) * u (t.2 v) else 0) (idealDecoratedLaw d p (n+1)) := by
  let A (r : Port d → ℕ) := a (r v)
  let U (r : Port d → IdealDecoratedTree d n) := u (r v)
  let μ := idealForwardLaw d p 0
  let ν := Measure.pi fun _ : Port d => idealDecoratedLaw d p n
  have hA : Integrable A (Measure.pi fun _ : Port d => geometricMeasure p) :=
    ((measurePreserving_eval (fun _ : Port d => geometricMeasure p) v).integrable_comp
      ha.aestronglyMeasurable).2 ha
  have hU : Integrable U ν :=
    ((measurePreserving_eval (fun _ : Port d => idealDecoratedLaw d p n) v).integrable_comp
      hu.aestronglyMeasurable).2 hu
  have hprod : Integrable (fun t : IdealForwardScene d 0 × (Port d → IdealDecoratedTree d n) =>
      A t.1.2 * U t.2) (μ.prod ν) := (hA.comp_snd (portSeedLaw d)).mul_prod hU
  apply hprod.norm.mono' (measurable_of_countable _).aestronglyMeasurable
  apply ae_of_all
  intro t
  split <;> simp [A,U,mul_nonneg]

/-- The sum of head corrector squares over the outgoing ports, under
the actual tree law, equals d times the root corrector square. -/
theorem idealDecorated_headSquare {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) :
    (∫ t : IdealDecoratedTree d (n+1), ∑ v : Port d, if rootOut t.1.1.1 t.1.1.2 v then
      (idealDecoratedCorrector p i n K hK (some v) (t.2 v))^2 else 0
      ∂idealDecoratedLaw d p (n+1)) =
      (d : ℝ) * ∫ t, (idealDecoratedCorrector p i (n+1) K (by omega) none t)^2
        ∂idealDecoratedLaw d p (n+1) := by
  let c (v : Port d) (t : IdealDecoratedTree d n) := (idealDecoratedCorrector p i n K hK (some v) t)^2
  have iC (v : Port d) := (idealDecoratedCorrector_memLp hp i n K hK (some v)).integrable_sq
  have hi (v : Port d) : Integrable (fun t : IdealDecoratedTree d (n+1) =>
      if rootOut t.1.1.1 t.1.1.2 v then c v (t.2 v) else 0) (idealDecoratedLaw d p (n+1)) := by
    simpa only [one_mul] using idealDecorated_outward_integrable p n v
      (fun _ => 1) (c v) (integrable_const _) (iC v)
  have h (v : Port d) :
      (∫ t : IdealDecoratedTree d (n+1), if rootOut t.1.1.1 t.1.1.2 v then c v (t.2 v) else 0
        ∂idealDecoratedLaw d p (n+1)) = (1/2 : ℝ) * ∫ t, c v t ∂idealDecoratedLaw d p n := by
    simpa only [one_mul,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_one]
      using idealDecorated_outward_product p n v (fun _ => 1) (c v)
  change (∫ t : IdealDecoratedTree d (n+1), ∑ v : Port d, if rootOut t.1.1.1 t.1.1.2 v then c v (t.2 v)
    else 0 ∂idealDecoratedLaw d p (n+1)) = _
  rw [integral_finsetSum _ (fun v _ => hi v)]
  simp_rw [h]
  rw [show (∑ v : Port d, (1/2 : ℝ) * ∫ t, c v t ∂idealDecoratedLaw d p n) =
    (d : ℝ) * ∫ t, (idealDecoratedCorrector p i n K hK none t)^2 ∂idealDecoratedLaw d p n
      from idealDecorated_palm_corrector_sq hp i n K hK]
  congr 1
  have mp := IdealDecoratedTree.trim_measurePreserving (d := d) p n
  nth_rw 1 [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [idealDecoratedCorrector_trim]

/-- The observed increment along a port at the marked root. -/
def idealDecoratedIncrement {d : ℕ} (p : I) (i : Fin d) (n : ℕ)
    (t : IdealDecoratedTree d (n+1)) (v : Port d) : ℝ :=
  portCoordinate i v * kineticLength p (t.1.2 v)

theorem idealDecorated_rawSquare {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d) (n : ℕ) :
    (∫ t : IdealDecoratedTree d (n+1), ∑ v ∈ rootPorts t.1.1,
      (idealDecoratedIncrement p i n t v)^2 ∂idealDecoratedLaw d p (n+1)) = 2 - (p : ℝ) := by
  let a (v : Port d) (l : ℕ) := (portCoordinate i v * kineticLength p l)^2
  let F (v : Port d) (t : IdealDecoratedTree d (n+1)) :=
    if rootOut t.1.1.1 t.1.1.2 v then a v (t.1.2 v) else 0
  have hi (v : Port d) : Integrable (F v) (idealDecoratedLaw d p (n+1)) := by
    have ha : Integrable (a v) (geometricMeasure p) := by
      simp only [a,mul_pow]
      exact (kineticLength_sq_integrable hp).const_mul _
    simpa only [F,mul_one] using idealDecorated_outward_integrable p n v (a v)
      (fun _ => 1) ha (integrable_const _)
  have h (v : Port d) : (∫ t, F v t ∂idealDecoratedLaw d p (n+1)) =
      (portCoordinate i v)^2 * ((2 - (p : ℝ))/2) := by
    have he := idealDecorated_outward_product p n v (a v) (fun _ => 1)
    simp only [a,mul_pow,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      integral_const_mul,kineticLength_second hp,mul_one] at he
    simp only [F,a,mul_pow]
    rw [he]
    ring
  simp only [rootPorts, Finset.sum_filter]
  change (∫ t, ∑ v : Port d, F v t ∂idealDecoratedLaw d p (n+1)) = _
  rw [integral_finsetSum _ (fun v _ => hi v)]
  simp_rw [h]
  rw [← Finset.sum_mul, sum_portCoordinate_sq]
  ring

theorem idealDecorated_headMix {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) :
    (∫ t : IdealDecoratedTree d (n+1), ∑ v ∈ rootPorts t.1.1,
      idealDecoratedIncrement p i n t v * idealDecoratedCorrector p i n K hK (some v) (t.2 v)
      ∂idealDecoratedLaw d p (n+1)) =
      ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1) := by
  let a (v : Port d) (l : ℕ) := portCoordinate i v * kineticLength p l
  let C (v : Port d) := idealDecoratedCorrector p i n K hK (some v)
  let F (v : Port d) (t : IdealDecoratedTree d (n+1)) :=
    if rootOut t.1.1.1 t.1.1.2 v then a v (t.1.2 v) * C v (t.2 v) else 0
  let s : ℝ := ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1)
  have hi (v : Port d) : Integrable (F v) (idealDecoratedLaw d p (n+1)) :=
    idealDecorated_outward_integrable p n v (a v) (C v) ((kineticLength_integrable hp).const_mul _)
      ((idealDecoratedCorrector_memLp hp i n K hK _).integrable (by norm_num))
  have h (v : Port d) : (∫ t, F v t ∂idealDecoratedLaw d p (n+1)) = (portCoordinate i v)^2 * (s/2) := by
    rw [show (∫ t, F v t ∂idealDecoratedLaw d p (n+1)) =
      (1/2 : ℝ) * (∫ l, a v l ∂geometricMeasure p) * ∫ t, C v t ∂idealDecoratedLaw d p n
      from idealDecorated_outward_product p n v (a v) (C v)]
    simp only [a,integral_const_mul,kineticLength_mean hp,mul_one,C,
      idealDecoratedCorrector_mean hp,idealMeanTrial_eq,s]
    ring
  simp only [rootPorts, Finset.sum_filter]
  change (∫ t, ∑ v : Port d, F v t ∂idealDecoratedLaw d p (n+1)) = s
  rw [integral_finsetSum _ (fun v _ => hi v)]
  simp_rw [h]
  rw [← Finset.sum_mul, sum_portCoordinate_sq]
  ring

/-- The outgoing average of the increment plus the child corrector is
one further iterate of the marked-root corrector. -/
theorem idealDecorated_corrector_succ {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (t : IdealDecoratedTree d (n+1)) :
    (∑ v ∈ rootPorts t.1.1, (idealDecoratedIncrement p i n t v +
      idealDecoratedCorrector p i n K hK (some v) (t.2 v))) / (d : ℝ) =
      idealDecoratedCorrector p i (n+1) (K+1) (by omega) none t := by
  unfold idealDecoratedCorrector
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,IdealDecoratedTree.level,idealRootScore,idealDecoratedIncrement]
  rw [Finset.sum_add_distrib,add_div,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]

theorem idealDecorated_corrector_add_last {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (t : IdealDecoratedTree d (n+1)) :
    idealDecoratedCorrector p i (n+1) (K+1) (by omega) none t =
      idealDecoratedCorrector p i (n+1) K (by omega) none t +
      idealRootScore p i K (IdealDecoratedTree.level (n+1) K hK t) := by
  unfold idealDecoratedCorrector
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Energy out of the marked root with the actual finite-depth
corrector, all on the same decorated tree. -/
noncomputable def idealDecoratedEnergy {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (t : IdealDecoratedTree d (n+1)) : ℝ :=
  ∑ v ∈ rootPorts t.1.1,
    (idealDecoratedIncrement p i n t v + idealDecoratedCorrector p i n K hK (some v) (t.2 v) -
      idealDecoratedCorrector p i (n+1) K (by omega) none t)^2

private theorem idealDecorated_outward_sum_integrable {d : ℕ} (p : I) (n : ℕ)
    (a : Port d → ℕ → ℝ) (u : Port d → IdealDecoratedTree d n → ℝ)
    (ha : ∀ v, Integrable (a v) (geometricMeasure p))
    (hu : ∀ v, Integrable (u v) (idealDecoratedLaw d p n)) :
    Integrable (fun t : IdealDecoratedTree d (n+1) =>
      ∑ v ∈ rootPorts t.1.1, a v (t.1.2 v) * u v (t.2 v)) (idealDecoratedLaw d p (n+1)) := by
  simp only [rootPorts,Finset.sum_filter]
  exact integrable_finsetSum _ (fun v _ => idealDecorated_outward_integrable p n v
    (a v) (u v) (ha v) (hu v))

/-- Exact marked-root energy identity in (37). The final term is
the actual cross moment of the corrector with its last residual. -/
theorem idealDecorated_energy_identity {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) :
    (∫ t, idealDecoratedEnergy p i n K hK t ∂idealDecoratedLaw d p (n+1)) =
      2 - (p : ℝ) + 2 * (∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1)) -
      2 * (d : ℝ) * ∫ t, idealDecoratedCorrector p i (n+1) K (by omega) none t *
        idealRootScore p i K (IdealDecoratedTree.level (n+1) K hK t) ∂idealDecoratedLaw d p (n+1) := by
  let μ := idealDecoratedLaw d p (n+1)
  let a (t : IdealDecoratedTree d (n+1)) := idealDecoratedIncrement p i n t
  let c (v : Port d) := idealDecoratedCorrector p i n K hK (some v)
  let U := idealDecoratedCorrector p i (n+1) K (by omega) none
  let R (t : IdealDecoratedTree d (n+1)) := idealRootScore p i K (IdealDecoratedTree.level (n+1) K hK t)
  let raw (t : IdealDecoratedTree d (n+1)) := ∑ v ∈ rootPorts t.1.1, (a t v)^2
  let head (t : IdealDecoratedTree d (n+1)) := ∑ v ∈ rootPorts t.1.1, (c v (t.2 v))^2
  let cross (t : IdealDecoratedTree d (n+1)) := ∑ v ∈ rootPorts t.1.1, a t v * c v (t.2 v)
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt) : (0 : ℝ) < d).ne'
  have hE (t : IdealDecoratedTree d (n+1)) :
      idealDecoratedEnergy p i n K hK t =
        raw t + head t + 2 * cross t - (d : ℝ) * (U t)^2 - 2 * (d : ℝ) * (U t * R t) := by
    have hs := idealDecorated_corrector_succ p i n K hK t
    rw [idealDecorated_corrector_add_last p i n K hK t, div_eq_iff hd] at hs
    let s := rootPorts t.1.1
    let u := U t
    let r := R t
    let f (v : Port d) := c v (t.2 v)
    have hx : (∑ v ∈ s, (a t v + f v)) = (u+r) * (d : ℝ) := hs
    change (∑ v ∈ s, (a t v + f v - u)^2) = _
    calc
      _ = ∑ v ∈ s, ((a t v)^2 + (f v)^2 + 2 * (a t v * f v) + u^2 - 2*u*(a t v + f v)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = raw t + head t + 2 * cross t + (d : ℝ)*u^2 - 2*u*((u+r) * (d : ℝ)) := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
          show s.card = d from card_rootPorts t.1.1,← Finset.mul_sum,hx]
      _ = _ := by change _ = raw t + head t + 2 * cross t - (d : ℝ)*u^2 - 2*(d : ℝ)*(u*r); ring
  have C2 (v : Port d) := idealDecoratedCorrector_memLp hp i n K hK (some v)
  have iRaw : Integrable raw μ := by
    simpa only [raw,a,idealDecoratedIncrement,mul_pow,mul_one] using
      idealDecorated_outward_sum_integrable p n
        (fun v l => (portCoordinate i v)^2 * (kineticLength p l)^2) (fun _ _ => 1)
        (fun v => (kineticLength_sq_integrable hp).const_mul _) (fun _ => integrable_const _)
  have iHead : Integrable head μ := by
    simpa only [head,c,one_mul] using
      idealDecorated_outward_sum_integrable p n (fun _ _ => 1) (fun v t => (c v t)^2)
        (fun _ => integrable_const _) (fun v => (C2 v).integrable_sq)
  have iCross : Integrable cross μ :=
    idealDecorated_outward_sum_integrable p n (fun v l => portCoordinate i v * kineticLength p l) c
      (fun v => (kineticLength_integrable hp).const_mul _) (fun v => (C2 v).integrable (by norm_num))
  have U2 : MemLp U 2 μ := idealDecoratedCorrector_memLp hp i (n+1) K (by omega) none
  have R2 : MemLp R 2 μ := (idealRootScore_memLp hp i K).comp_measurePreserving
    (IdealDecoratedTree.level_measurePreserving p (n+1) K hK)
  have iUR : Integrable (fun t => U t * R t) μ := U2.integrable_mul R2
  have iu := U2.integrable_sq
  have hhead : (∫ t, head t ∂μ) = (d : ℝ) * ∫ t, (U t)^2 ∂μ := by
    simp only [head,rootPorts,Finset.sum_filter]
    exact idealDecorated_headSquare hp i n K hK
  have hraw : (∫ t, raw t ∂μ) = 2 - (p : ℝ) := idealDecorated_rawSquare hp i n
  have hcross : (∫ t, cross t ∂μ) = ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1) :=
    idealDecorated_headMix hp i n K hK
  have i0 : Integrable (fun t => raw t + head t) μ := iRaw.add iHead
  have i1 : Integrable (fun t => raw t + head t + 2 * cross t) μ := i0.add (iCross.const_mul 2)
  have iU : Integrable (fun t => (d : ℝ) * (U t)^2) μ := iu.const_mul d
  have i2 : Integrable (fun t => raw t + head t + 2 * cross t - (d : ℝ) * (U t)^2) μ := i1.sub iU
  have iR : Integrable (fun t => 2 * (d : ℝ) * (U t * R t)) μ := iUR.const_mul _
  simp_rw [hE]
  rw [integral_sub i2 iR,integral_sub i1 iU,integral_add i0 (iCross.const_mul (2 : ℝ)),
    integral_add iRaw iHead]
  simp only [integral_const_mul,hraw,hhead,hcross]
  change _ = _ - 2 * (d : ℝ) * ∫ t, U t * R t ∂μ
  ring

private theorem integral_product_abs_le_rms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, (f x)^2 ∂μ) * √(∫ x, (g x)^2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two,Real.norm_eq_abs,sq_abs] at h
  have hb := norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  simp only [norm_mul,Real.norm_eq_abs] at hb
  exact hb.trans h

/-- The cutoff error of the exact ideal energy is controlled by the
root's shared-tree overlap bound at every depth. -/
theorem idealDecorated_corrector_cross_le {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n K : ℕ) (hK : K ≤ n) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    let q : ℝ := (√(d : ℝ))⁻¹
    let C : ℝ := 2 + 1 / (1 - (d : ℝ) * ρ^2)
    |∫ t, idealDecoratedCorrector p i n K (by omega) none t *
      idealRootScore p i K (IdealDecoratedTree.level n K hK t) ∂idealDecoratedLaw d p n| ≤
      (C / (1 - q)) * q^K := by
  let μ := idealDecoratedLaw d p n
  let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
  let q : ℝ := (√(d : ℝ))⁻¹
  let C : ℝ := 2 + 1 / (1 - (d : ℝ) * ρ^2)
  let R (k : ℕ) (hk : k ≤ n) (t : IdealDecoratedTree d n) :=
    idealRootScore p i k (IdealDecoratedTree.level n k hk t)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hc : 0 ≤ C := by
    have hsmall : (d : ℝ) * ρ^2 < 1 := by
      dsimp [ρ]
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (sq_pos_of_pos hden), one_mul]
      nlinarith only [hd2, sq_nonneg ((d : ℝ) - 2)]
    exact add_nonneg (by norm_num) (one_div_nonneg.mpr (by linarith))
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hq1 : q < 1 := by
    have h : 1 < √(d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact inv_lt_one_of_one_lt₀ h
  have hL (k : ℕ) (hk : k ≤ n) : MemLp (R k hk) 2 μ :=
    (idealRootScore_memLp hp i k).comp_measurePreserving (IdealDecoratedTree.level_measurePreserving p n k hk)
  have hpow (k : ℕ) : √((d : ℝ)^k) = (√(d : ℝ))^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hd0.le _),ih,← pow_succ]
  have hSq (k : ℕ) (hk : k ≤ n) : √(∫ t, (R k hk t)^2 ∂μ) ≤ √C * q^k := by
    have h := Real.sqrt_le_sqrt (idealDecorated_root_sq_decay hd hp i n k hk)
    change √(∫ t, (R k hk t)^2 ∂μ) ≤ _
    have h' : √(C / (d : ℝ)^k) = √C * q^k := by
      rw [Real.sqrt_div hc,hpow,div_eq_mul_inv,inv_pow]
    exact h.trans_eq h'
  have hPair (k : Fin K) :
      |∫ t, R k.val (by omega) t * R K hK t ∂μ| ≤ C * q^K * q^k.val := by
    have h := integral_product_abs_le_rms (hL k.val (by omega)) (hL K hK)
    refine h.trans ((mul_le_mul (hSq k.val (by omega)) (hSq K hK)
      (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 _))).trans_eq ?_)
    rw [show √C * q^k.val * (√C * q^K) = (√C)^2 * q^K * q^k.val by ring,Real.sq_sqrt hc]
  have hgeom : (∑ k : Fin K, q^k.val) ≤ 1 / (1-q) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => q^j)]
    apply (le_div_iff₀ (sub_pos.mpr hq1)).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hq0 K]
  change |∫ t, (∑ k : Fin K, R k.val (by omega) t) * R K hK t ∂μ| ≤ (C / (1-q)) * q^K
  rw [show (fun t => (∑ k : Fin K, R k.val (by omega) t) * R K hK t) =
      (fun t => ∑ k : Fin K, R k.val (by omega) t * R K hK t) by
      funext t
      rw [Finset.sum_mul],
    integral_finsetSum _ (fun k _ => show Integrable (fun t => R k.val (by omega) t * R K hK t) μ
      from (hL k.val (by omega)).integrable_mul (hL K hK))]
  calc
    _ ≤ ∑ k : Fin K, |∫ t, R k.val (by omega) t * R K hK t ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin K, C * q^K * q^k.val := Finset.sum_le_sum (fun k _ => hPair k)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc (pow_nonneg hq0 _))).trans_eq (by ring)

/-- The ideal coefficient and its uniform finite-depth error. The
reference coefficient is d times the project dilute variance, with
the exact geometric-length correction −p. -/
theorem idealDecorated_energy_coefficient {d : ℕ} (hd : 3 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n K : ℕ) (hK : K ≤ n+1) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    let q : ℝ := (√(d : ℝ))⁻¹
    let C : ℝ := 2 + 1 / (1 - (d : ℝ) * ρ^2)
    |(∫ t, idealDecoratedEnergy p i n K hK t ∂idealDecoratedLaw d p (n+1)) -
      ((d : ℝ) * diluteVariance d - (p : ℝ))| ≤
      (1 / ((d : ℝ) - 1) + 2 * (d : ℝ) * (C / (1 - q))) * q^K := by
  let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
  let q : ℝ := (√(d : ℝ))⁻¹
  let C : ℝ := 2 + 1 / (1 - (d : ℝ) * ρ^2)
  let J := ∫ t, idealDecoratedCorrector p i (n+1) K (by omega) none t *
    idealRootScore p i K (IdealDecoratedTree.level (n+1) K hK t) ∂idealDecoratedLaw d p (n+1)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hρ : 0 ≤ ρ := one_div_nonneg.mpr hden.le
  have hρq : ρ ≤ q := by
    have hs : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left hd0.le]
      nlinarith only [hd3,sq_nonneg ((d : ℝ) - 3)]
    have h := one_div_le_one_div_of_le (Real.sqrt_pos.2 hd0) (hs.trans (by linarith : (d : ℝ) ≤ 2*d-1))
    simpa only [ρ,q,one_div] using h
  have hJ : |J| ≤ (C / (1-q)) * q^K := idealDecorated_corrector_cross_le (by omega) hp i (n+1) K hK
  have hmodel : (∫ t, idealDecoratedEnergy p i n K hK t ∂idealDecoratedLaw d p (n+1)) =
      (d : ℝ) * diluteVariance d - (p : ℝ) - ρ^K / ((d : ℝ)-1) - 2 * (d : ℝ) * J := by
    rw [idealDecorated_energy_identity hp,ideal_affine_sum d hd K (p : ℝ)]
  rw [hmodel]
  have ht : 0 ≤ ρ^K / ((d : ℝ)-1) := div_nonneg (pow_nonneg hρ _) hd1.le
  have h₀ : (d : ℝ) * diluteVariance d - (p : ℝ) - ρ^K / ((d : ℝ)-1) - 2 * (d : ℝ) * J -
      ((d : ℝ) * diluteVariance d - (p : ℝ)) =
      -(ρ^K / ((d : ℝ)-1)) - 2 * (d : ℝ) * J := by ring
  rw [h₀]
  calc
    _ ≤ ρ^K / ((d : ℝ)-1) + 2 * (d : ℝ) * |J| := by
      simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg ht,abs_mul,abs_of_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd0.le)] using
        (abs_sub_le (-(ρ^K / ((d : ℝ)-1))) 0 (2 * (d : ℝ) * J))
    _ ≤ q^K / ((d : ℝ)-1) + 2 * (d : ℝ) * ((C / (1-q)) * q^K) :=
      add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hρq _) hd1.le)
        (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = _ := by ring

end LorentzMirror.Affine
