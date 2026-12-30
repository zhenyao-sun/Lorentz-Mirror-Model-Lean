import LorentzMirror.Affine.IdealTwoWalk
import LorentzMirror.Affine.IdealPalm

open ProbabilityTheory MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

/-- A single decorated tree retains the geometric lengths at every
level. The arity is the full port set; forward scores discard inward
branches using the actual matching and coin at their parent. -/
def IdealDecoratedTree (d : ℕ) : ℕ → Type
  | 0 => IdealForwardScene d 0
  | n+1 => IdealForwardScene d 0 × (Port d → IdealDecoratedTree d n)

instance idealDecoratedMeasurable (d : ℕ) : (n : ℕ) → MeasurableSpace (IdealDecoratedTree d n)
  | 0 => inferInstanceAs (MeasurableSpace (IdealForwardScene d 0))
  | n+1 => by
    letI := idealDecoratedMeasurable d n
    exact inferInstanceAs (MeasurableSpace (IdealForwardScene d 0 × (Port d → IdealDecoratedTree d n)))

instance (d n : ℕ) : Countable (IdealDecoratedTree d n) := by
  induction n with
  | zero => unfold IdealDecoratedTree; infer_instance
  | succ n ih => unfold IdealDecoratedTree; infer_instance

instance idealDecoratedSingleton (d : ℕ) : (n : ℕ) → MeasurableSingletonClass (IdealDecoratedTree d n)
  | 0 => inferInstanceAs (MeasurableSingletonClass (IdealForwardScene d 0))
  | n+1 => by
    let := idealDecoratedSingleton d n
    exact inferInstanceAs (MeasurableSingletonClass
      (IdealForwardScene d 0 × (Port d → IdealDecoratedTree d n)))

noncomputable def idealDecoratedLaw (d : ℕ) (p : I) : (n : ℕ) → Measure (IdealDecoratedTree d n)
  | 0 => idealForwardLaw d p 0
  | n+1 => (idealForwardLaw d p 0).prod (Measure.pi fun _ : Port d => idealDecoratedLaw d p n)

instance idealDecoratedLaw_prob (d : ℕ) (p : I) (n : ℕ) :
    IsProbabilityMeasure (idealDecoratedLaw d p n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (idealForwardLaw d p 0)
    infer_instance
  | succ n ih =>
    change IsProbabilityMeasure ((idealForwardLaw d p 0).prod
      (Measure.pi fun _ : Port d => idealDecoratedLaw d p n))
    infer_instance

/-- Read the decorations needed for the last increment at level k,
preserving the port seed at each ancestor and all lengths at level k. -/
def IdealDecoratedTree.level {d : ℕ} :
    (n k : ℕ) → k ≤ n → IdealDecoratedTree d n → IdealForwardScene d k
  | 0, 0, _, z => z
  | _+1, 0, _, z => z.1
  | n+1, k+1, hk, z => (z.1.1, fun v => level n k (Nat.le_of_succ_le_succ hk) (z.2 v))

theorem IdealDecoratedTree.level_measurePreserving {d : ℕ} (p : I) (n k : ℕ) (hk : k ≤ n) :
    MeasurePreserving (IdealDecoratedTree.level (d := d) n k hk)
      (idealDecoratedLaw d p n) (idealForwardLaw d p k) := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    exact MeasurePreserving.id _
  | succ n ih =>
    cases k with
    | zero =>
      exact measurePreserving_fst
    | succ k =>
      have h := ih k (Nat.le_of_succ_le_succ hk)
      let f := IdealDecoratedTree.level (d := d) n k (Nat.le_of_succ_le_succ hk)
      let g (t : Port d → IdealDecoratedTree d n) := fun v => f (t v)
      let μ := idealForwardLaw d p 0
      let ν := Measure.pi fun _ : Port d => idealDecoratedLaw d p n
      have hg : Measurable g :=
        measurable_pi_iff.2 (fun v => h.measurable.comp (measurable_pi_apply v))
      have hp : ν.map g = Measure.pi fun _ : Port d => idealForwardLaw d p k := by
        change (Measure.pi fun _ : Port d => idealDecoratedLaw d p n).map g = _
        rw [Measure.pi_map_pi (f := fun _ : Port d => f) (fun _ => h.measurable.aemeasurable)]
        change (Measure.pi fun _ : Port d => (idealDecoratedLaw d p n).map f) = _
        have hf : (idealDecoratedLaw d p n).map f = idealForwardLaw d p k := h.map_eq
        simp only [hf]
      let seed (t : IdealForwardScene d 0) := t.1
      have hs : MeasurePreserving seed μ (portSeedLaw d) := measurePreserving_fst
      constructor
      · exact hs.measurable.prodMap hg
      · change (μ.prod ν).map (Prod.map seed g) =
          (portSeedLaw d).prod (Measure.pi fun _ : Port d => idealForwardLaw d p k)
        rw [← Measure.map_prod_map μ ν hs.measurable hg,hp,hs.map_eq]

/-- All depths can be evaluated on one decorated tree with the
previously proved exact marginals. In particular the overlap estimate
is available without hypothesizing independent scores at different
depths. -/
theorem idealDecorated_root_sq_decay {d : ℕ} (hd : 2 ≤ d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n k : ℕ) (hk : k ≤ n) :
    let ρ : ℝ := 1 / (2 * (d : ℝ) - 1)
    (∫ z, (idealRootScore p i k (IdealDecoratedTree.level n k hk z))^2
      ∂idealDecoratedLaw d p n) ≤ (2 + 1 / (1 - (d : ℝ) * ρ^2)) / (d : ℝ)^k := by
  have h := IdealDecoratedTree.level_measurePreserving (d := d) p n k hk
  have hM : Measurable (fun z => (idealRootScore p i k z)^2) := measurable_of_countable _
  rw [← integral_map h.measurable.aemeasurable hM.aestronglyMeasurable,h.map_eq]
  exact idealRootScore_sq_decay hd hp i k

noncomputable def PortSeed.flip {d : ℕ} (v : Port d) (s : PortSeed d) : PortSeed d :=
  (s.1,reversePairCoin s.1 v s.2)

private theorem PortSeed.flip_measurePreserving {d : ℕ} (v : Port d) :
    MeasurePreserving (PortSeed.flip v) (portSeedLaw d) (portSeedLaw d) := by
  change MeasurePreserving (fun s : PortSeed d => (s.1, reversePairCoin s.1 v s.2)) _ _
  exact (MeasurePreserving.id (uniformMatching d)).skew_product (measurable_of_countable _)
    (ae_of_all _ fun m => flip_ideal_coins_law (fun j : Port d => decide (j = pairLeader m v)))

private noncomputable def IdealForwardScene.flip {d : ℕ} (v : Port d) :
    (n : ℕ) → IdealForwardScene d n → IdealForwardScene d n
  | 0, t => (t.1.flip v,t.2)
  | _+1, t => (t.1.flip v,t.2)

noncomputable def IdealDecoratedTree.flip {d : ℕ} (v : Port d) :
    (n : ℕ) → IdealDecoratedTree d n → IdealDecoratedTree d n
  | 0, t => IdealForwardScene.flip v 0 t
  | _+1, t => (IdealForwardScene.flip v 0 t.1,t.2)

theorem IdealDecoratedTree.flip_measurePreserving {d : ℕ} (p : I) (v : Port d) (n : ℕ) :
    MeasurePreserving (IdealDecoratedTree.flip v n) (idealDecoratedLaw d p n) (idealDecoratedLaw d p n) := by
  have h0 : MeasurePreserving (IdealForwardScene.flip v 0) (idealForwardLaw d p 0)
      (idealForwardLaw d p 0) :=
    (PortSeed.flip_measurePreserving v).prod (MeasurePreserving.id _)
  cases n with
  | zero => exact h0
  | succ n => exact h0.prod (MeasurePreserving.id _)

def IdealDecoratedTree.seed {d : ℕ} : (n : ℕ) → IdealDecoratedTree d n → PortSeed d
  | 0, t => t.1
  | _+1, t => t.1.1

theorem IdealDecoratedTree.seed_level {d : ℕ} (n k : ℕ) (hk : k ≤ n)
    (t : IdealDecoratedTree d n) :
    IdealForwardScene.seed k (IdealDecoratedTree.level n k hk t) = IdealDecoratedTree.seed n t := by
  cases n <;> cases k <;> first | rfl | omega

theorem IdealDecoratedTree.seed_flip {d : ℕ} (n : ℕ) (u : Port d) (t : IdealDecoratedTree d n) :
    IdealDecoratedTree.seed n (IdealDecoratedTree.flip u n t) = (IdealDecoratedTree.seed n t).flip u := by
  cases n <;> rfl

private theorem IdealDecoratedTree.level_flip {d : ℕ} (n k : ℕ) (hk : k ≤ n) (v : Port d)
    (t : IdealDecoratedTree d n) :
    IdealDecoratedTree.level n k hk (IdealDecoratedTree.flip v n t) =
      IdealForwardScene.flip v k (IdealDecoratedTree.level n k hk t) := by
  cases n <;> cases k <;> first | rfl | omega

private theorem IdealForwardScene.forwardScore_flip {d : ℕ} (p : I) (i : Fin d) (n : ℕ)
    (v : Port d) (t : IdealForwardScene d n) :
    idealForwardScore p i n v (IdealForwardScene.flip v.opposite n t) = idealForwardScore p i n v t := by
  cases n with
  | zero =>
    change idealForwardScore p i 0 v ((t.1.1,reversePairCoin t.1.1 v.opposite t.1.2),t.2) = _
    simp only [idealForwardScore,forwardPorts,childOut_reversePairCoin]
  | succ n =>
    change idealForwardScore p i (n+1) v ((t.1.1,reversePairCoin t.1.1 v.opposite t.1.2),t.2) = _
    simp only [idealForwardScore,forwardPorts,childOut_reversePairCoin]

/-- All terms in the finite-depth corrector use the same realization. -/
noncomputable def idealDecoratedCorrector {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (entry : Option (Port d)) (t : IdealDecoratedTree d n) : ℝ :=
  ∑ k : Fin K, let sample := IdealDecoratedTree.level n k.val (by omega) t
    match entry with
    | none => idealRootScore p i k.val sample
    | some v => idealForwardScore p i k.val v sample

theorem idealDecoratedCorrector_memLp {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (entry : Option (Port d)) :
    MemLp (idealDecoratedCorrector p i n K hK entry) 2 (idealDecoratedLaw d p n) := by
  unfold idealDecoratedCorrector
  apply memLp_finsetSum
  intro k _
  have h := IdealDecoratedTree.level_measurePreserving (d := d) p n k.val (show k.val ≤ n by omega)
  cases entry with
  | none => exact (idealRootScore_memLp hp i k.val).comp_measurePreserving h
  | some v => exact (idealForwardScore_memLp hp i k.val v).comp_measurePreserving h

theorem idealDecoratedCorrector_mean {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (v : Port d) :
    (∫ t, idealDecoratedCorrector p i n K hK (some v) t ∂idealDecoratedLaw d p n) =
      idealMeanTrial i v K := by
  have hi (k : Fin K) : Integrable (fun t =>
      idealForwardScore p i k.val v (IdealDecoratedTree.level n k.val (by omega) t))
      (idealDecoratedLaw d p n) :=
    ((idealForwardScore_memLp hp i k.val v).comp_measurePreserving
      (IdealDecoratedTree.level_measurePreserving p n k.val (by omega))).integrable (by norm_num)
  change (∫ t, ∑ k : Fin K, idealForwardScore p i k.val v
    (IdealDecoratedTree.level n k.val (by omega) t) ∂idealDecoratedLaw d p n) = _
  rw [integral_finsetSum _ (fun k _ => hi k)]
  have he (k : Fin K) :
      (∫ t, idealForwardScore p i k.val v (IdealDecoratedTree.level n k.val (by omega) t)
        ∂idealDecoratedLaw d p n) = (idealPortStep^[k.val+1] (portCoordinate i)) v := by
    have mp := IdealDecoratedTree.level_measurePreserving (d := d) p n k.val (show k.val ≤ n by omega)
    rw [← integral_map mp.measurable.aemeasurable (measurable_of_countable
      (idealForwardScore p i k.val v)).aestronglyMeasurable,mp.map_eq]
    exact idealForwardScore_mean hp i k.val v
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (idealPortStep^[j+1] (portCoordinate i)) v) K

private theorem idealDecoratedCorrector_of_inward {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (v : Port d) (t : IdealDecoratedTree d n)
    (hv : rootOut (IdealDecoratedTree.seed n t).1 (IdealDecoratedTree.seed n t).2 v.opposite = false) :
    idealDecoratedCorrector p i n K hK none t = idealDecoratedCorrector p i n K hK (some v) t := by
  unfold idealDecoratedCorrector
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  apply idealRootScore_eq_forwardScore
  rw [IdealDecoratedTree.seed_level]
  exact rootOut_eq_childOut_of_inward _ _ _ hv

theorem idealDecoratedCorrector_flip {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (v : Port d) (t : IdealDecoratedTree d n) :
    idealDecoratedCorrector p i n K hK (some v) (IdealDecoratedTree.flip v.opposite n t) =
      idealDecoratedCorrector p i n K hK (some v) t := by
  unfold idealDecoratedCorrector
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [IdealDecoratedTree.level_flip,IdealForwardScene.forwardScore_flip]

/-- Conditional arrival rerooting for the actual finite-depth corrector,
with all geometric lengths and descendant sign fields kept in the
same realization. -/
theorem idealDecorated_inwardCorrector_sq {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (w : Port d) :
    (∫ t, if rootOut (IdealDecoratedTree.seed n t).1 (IdealDecoratedTree.seed n t).2 w = false
      then (idealDecoratedCorrector p i n K hK none t)^2 else 0 ∂idealDecoratedLaw d p n) =
      1/2 * ∫ t, (idealDecoratedCorrector p i n K hK (some w.opposite) t)^2 ∂idealDecoratedLaw d p n := by
  let μ := idealDecoratedLaw d p n
  let b (t : IdealDecoratedTree d n) := rootOut (IdealDecoratedTree.seed n t).1
    (IdealDecoratedTree.seed n t).2 w
  let g (t : IdealDecoratedTree d n) := (idealDecoratedCorrector p i n K hK (some w.opposite) t)^2
  let gIn (t : IdealDecoratedTree d n) := if b t = false then g t else 0
  let gOut (t : IdealDecoratedTree d n) := if b t = true then g t else 0
  let flip := IdealDecoratedTree.flip w n
  have hflip : MeasurePreserving flip μ μ := IdealDecoratedTree.flip_measurePreserving p w n
  have hb (t : IdealDecoratedTree d n) : b (flip t) = !(b t) := by
    simp only [b,flip,IdealDecoratedTree.seed_flip,PortSeed.flip,rootOut_reversePairCoin_at]
  have hg (t : IdealDecoratedTree d n) : g (flip t) = g t := by
    have he := idealDecoratedCorrector_flip p i n K hK w.opposite t
    simpa only [flip, g,Port.opposite_opposite] using congrArg (fun x : ℝ => x^2) he
  have hi : Integrable g μ := (idealDecoratedCorrector_memLp hp i n K hK _).integrable_sq
  have hiIn : Integrable gIn μ := by
    apply hi.mono' (measurable_of_countable gIn).aestronglyMeasurable
    apply ae_of_all
    intro t
    have hn : 0 ≤ g t := sq_nonneg _
    cases h : b t <;> simp [gIn,h,Real.norm_eq_abs,abs_of_nonneg hn,hn]
  have hiOut : Integrable gOut μ := by
    apply hi.mono' (measurable_of_countable gOut).aestronglyMeasurable
    apply ae_of_all
    intro t
    have hn : 0 ≤ g t := sq_nonneg _
    cases h : b t <;> simp [gOut,h,Real.norm_eq_abs,abs_of_nonneg hn,hn]
  have hsum : (fun t => gIn t + gOut t) = g := by
    funext t
    cases h : b t <;> simp [gIn,gOut,h]
  have he : (∫ t, gOut t ∂μ) = ∫ t, gIn t ∂μ := by
    have hf (t : IdealDecoratedTree d n) : gOut t = gIn (flip t) := by
      simp only [gIn,hb,hg,gOut]
      cases h : b t <;> rfl
    simp_rw [hf]
    rw [← integral_map hflip.measurable.aemeasurable (measurable_of_countable gIn).aestronglyMeasurable,
      hflip.map_eq]
  have hadd : (∫ t, g t ∂μ) = (∫ t, gIn t ∂μ) + ∫ t, gOut t ∂μ := by
    rw [← hsum,integral_add hiIn hiOut]
  have hf : (fun t => if b t = false then (idealDecoratedCorrector p i n K hK none t)^2 else 0) =
      gIn := by
    funext t
    by_cases h : b t = false
    · have hc := idealDecoratedCorrector_of_inward p i n K hK w.opposite t (by
        simpa only [Port.opposite_opposite] using h)
      simp only [gIn,g,ite_eq_left h,hc]
    · simp only [gIn,ite_eq_right h]
  change (∫ t, if b t = false then (idealDecoratedCorrector p i n K hK none t)^2 else 0 ∂μ) =
    1 / 2 * ∫ t, g t ∂μ
  rw [hf]
  linarith only [he,hadd]

/-- The actual arrival-square mixture equals d times the marked-root
corrector-square expectation on a common decorated tree law. -/
theorem idealDecorated_palm_corrector_sq {d : ℕ} {p : I} (hp : 0 < (p : ℝ)) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) :
    (∑ v : Port d, (1/2 : ℝ) * ∫ t, (idealDecoratedCorrector p i n K hK (some v) t)^2
      ∂idealDecoratedLaw d p n) =
      (d : ℝ) * ∫ t, (idealDecoratedCorrector p i n K hK none t)^2 ∂idealDecoratedLaw d p n := by
  let μ := idealDecoratedLaw d p n
  let g (t : IdealDecoratedTree d n) := (idealDecoratedCorrector p i n K hK none t)^2
  let sel (w : Port d) (t : IdealDecoratedTree d n) :=
    if rootOut (IdealDecoratedTree.seed n t).1 (IdealDecoratedTree.seed n t).2 w = false then g t else 0
  let e : Port d ≃ Port d := ⟨Port.opposite,Port.opposite,Port.opposite_opposite,Port.opposite_opposite⟩
  have he : (∑ v : Port d, (1/2 : ℝ) * ∫ t, (idealDecoratedCorrector p i n K hK (some v) t)^2 ∂μ) =
      ∑ w : Port d, ∫ t, sel w t ∂μ := by
    apply Finset.sum_equiv e
    · simp
    · intro v _
      simpa only [sel,e,Equiv.coe_fn_mk,Port.opposite_opposite] using
        (idealDecorated_inwardCorrector_sq hp i n K hK v.opposite).symm
  have hi : Integrable g μ := (idealDecoratedCorrector_memLp hp i n K hK _).integrable_sq
  have hs (w : Port d) : Integrable (sel w) μ := by
    apply hi.mono' (measurable_of_countable _).aestronglyMeasurable
    apply ae_of_all
    intro t
    have hn : 0 ≤ g t := sq_nonneg _
    unfold sel
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg hn, hn]
  rw [he,← integral_finsetSum Finset.univ (fun w _ => hs w),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold sel
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card_inward_ports]

end LorentzMirror.Affine
