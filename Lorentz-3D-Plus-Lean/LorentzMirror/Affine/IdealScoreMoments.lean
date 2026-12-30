import LorentzMirror.Affine.IdealRootEnergy

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine

theorem finset_even_power_bound {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset J) (f : J → Ω → ℝ) (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) (C : ℝ)
    (h : ∀ j ∈ s, Integrable (fun x => (f j x)^m) μ ∧ (∫ x, (f j x)^m ∂μ) ≤ C)
    (hf : ∀ j ∈ s, Measurable (f j)) :
    Integrable (fun x => (∑ j ∈ s, f j x)^m) μ ∧
      (∫ x, (∑ j ∈ s, f j x)^m ∂μ) ≤ (s.card : ℝ)^m * C := by
  by_cases hs : s.Nonempty
  · have hb : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    let b : ℝ := s.card
    have hb' : 0 < b := hb
    let G x := (b^m*b⁻¹) * ∑ j ∈ s, (f j x)^m
    have hG : Integrable G μ := (integrable_finsetSum s (fun j hj => (h j hj).1)).const_mul _
    have hh (x : Ω) : (∑ j ∈ s, f j x)^m ≤ G x := by
      have hw : (∑ _j ∈ s, b⁻¹) = 1 := by simp [b,hb.ne']
      have hj := (hm.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := s) (w := fun _ => b⁻¹)
        (p := fun j => f j x) (fun _ _ => inv_nonneg.mpr hb'.le) hw (fun _ _ => trivial)
      simp only [smul_eq_mul,← Finset.mul_sum,mul_pow] at hj
      have ht := mul_le_mul_of_nonneg_left hj (pow_nonneg hb'.le m)
      simpa [← mul_assoc,← mul_pow,hb'.ne',G] using ht
    have hSum : Integrable (fun x => (∑ j ∈ s, f j x)^m) μ := by
      apply hG.mono' ((Finset.measurable_sum s hf).pow_const m).aestronglyMeasurable
      exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hm.pow_nonneg _)]; exact hh x
    refine ⟨hSum,(integral_mono hSum hG hh).trans ?_⟩
    simp only [G,integral_const_mul,integral_finsetSum s (fun j hj => (h j hj).1)]
    calc
      _ ≤ (b^m*b⁻¹) * ∑ _j ∈ s, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => (h j hj).2) (by positivity)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,b]; simp [hb.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs,hm0]

theorem idealDecoratedCorrector_even_power {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n K : ℕ) (hK : K ≤ n+1) (entry : Option (Port d)) (m : ℕ)
    (hm : Even m) (hm0 : m ≠ 0) :
    Integrable (fun t => (idealDecoratedCorrector p i n K hK entry t)^m) (idealDecoratedLaw d p n) ∧
    (∫ t, (idealDecoratedCorrector p i n K hK entry t)^m ∂idealDecoratedLaw d p n) ≤
      (K : ℝ)^m * ((m : ℝ)+1)^(m+1) := by
  let score (k : Fin K) (z : IdealForwardScene d k.val) :=
    match entry with
    | none => idealRootScore p i k.val z
    | some v => idealForwardScore p i k.val v z
  let f (k : Fin K) (t : IdealDecoratedTree d n) :=
    score k (IdealDecoratedTree.level n k.val (by omega) t)
  have hh (k : Fin K) :
      Integrable (fun z => (score k z)^m) (idealForwardLaw d p k.val) ∧
      (∫ z, (score k z)^m ∂idealForwardLaw d p k.val) ≤ ((m : ℝ)+1)^(m+1) := by
    cases entry
    · exact idealRootScore_even_power_bound hd hp i k.val m hm
    · exact idealForwardScore_even_power_bound hd hp i k.val _ m hm
  have hx (k : Fin K) :
      Integrable (fun z => (f k z)^m) (idealDecoratedLaw d p n) ∧
      (∫ z, (f k z)^m ∂idealDecoratedLaw d p n) ≤ ((m : ℝ)+1)^(m+1) := by
    have he := IdealDecoratedTree.level_measurePreserving (d := d) p n k.val (show k.val ≤ n by omega)
    refine ⟨(he.integrable_comp (hh k).1.aestronglyMeasurable).2 (hh k).1,?_⟩
    change (∫ t, (score k (IdealDecoratedTree.level n k.val (by omega) t))^m ∂idealDecoratedLaw d p n) ≤ _
    rw [← integral_map he.measurable.aemeasurable
      (measurable_of_countable (fun z => (score k z)^m)).aestronglyMeasurable, he.map_eq]
    exact (hh k).2
  change Integrable (fun x => (∑ k : Fin K, f k x)^m) (idealDecoratedLaw d p n) ∧
    (∫ x, (∑ k : Fin K, f k x)^m ∂idealDecoratedLaw d p n) ≤ _
  simpa only [Finset.card_univ, Fintype.card_fin] using
    finset_even_power_bound (Finset.univ : Finset (Fin K)) f m hm hm0 _ (fun k _ => hx k)
      (fun _ _ => measurable_of_countable _)

/-- A full decorated energy has a density-uniform second moment. The
bound is polynomial in correction depth and keeps the actual joint
dependence of the parent and child correctors. -/
theorem idealDecoratedEnergy_second_bound {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (i : Fin d) (n K : ℕ) (hK : K ≤ n+1) :
    Integrable (fun t => (idealDecoratedEnergy p i n K hK t)^2) (idealDecoratedLaw d p (n+1)) ∧
    (∫ t, (idealDecoratedEnergy p i n K hK t)^2 ∂idealDecoratedLaw d p (n+1)) ≤
      (Fintype.card (Port d) : ℝ)^2 * (3 : ℝ)^4 * ((K : ℝ)^4+1) * 5^5 := by
  let Ω := IdealDecoratedTree d (n+1)
  let μ := idealDecoratedLaw d p (n+1)
  let C := ((K : ℝ)^4+1)*5^5
  let f (v : Port d) (j : Fin 3) (t : Ω) : ℝ :=
    ![idealDecoratedIncrement p i n t v,
      idealDecoratedCorrector p i n K hK (some v) (t.2 v),
      -idealDecoratedCorrector p i (n+1) K (by omega) none t] j
  have hC₁ : (5 : ℝ)^5 ≤ C := by dsimp [C]; linarith [show 0 ≤ (K : ℝ)^4 by positivity]
  have hC₂ : (K : ℝ)^4 * 5^5 ≤ C := by dsimp [C]; linarith
  have hfour : Even (4 : ℕ) := ⟨2,rfl⟩
  have hterm (v : Port d) (j : Fin 3) :
      Integrable (fun t => (f v j t)^4) μ ∧ (∫ t, (f v j t)^4 ∂μ) ≤ C := by
    fin_cases j
    · let l (t : Ω) := t.1.2 v
      have hl : MeasurePreserving l μ (geometricMeasure p) :=
        (measurePreserving_eval (fun _ : Port d => geometricMeasure p) v).comp
          (measurePreserving_snd.comp measurePreserving_fst)
      have hw := kineticLength_power_bound hp 4
      let a (k : ℕ) := (portCoordinate i v * kineticLength p k)^4
      have ha : Integrable a (geometricMeasure p) := by
        simpa only [a,mul_pow] using hw.1.const_mul (portCoordinate i v ^ 4)
      have hc : portCoordinate i v ^ 4 ≤ 1 := by
        have he : portCoordinate i v = 0 ∨ portCoordinate i v = 1 ∨ portCoordinate i v = -1 := by
          rcases v with ⟨ax,sgn⟩
          by_cases h : i = ax
          · cases sgn <;> simp [portCoordinate,Port.displacement,h]
          · simp [portCoordinate,Port.displacement,h]
        rcases he with h | h | h <;> norm_num [h]
      have hem : (∫ k, a k ∂geometricMeasure p) ≤ C := by
        simp only [a,mul_pow,integral_const_mul]
        exact ((mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) hc).trans
          (by norm_num at hw ⊢; exact hw.2)).trans hC₁
      change Integrable (a ∘ l) μ ∧ (∫ t, a (l t) ∂μ) ≤ C
      refine ⟨(hl.integrable_comp ha.aestronglyMeasurable).2 ha,?_⟩
      rw [← integral_map hl.measurable.aemeasurable (measurable_of_countable a).aestronglyMeasurable,hl.map_eq]
      exact hem
    · let l (t : Ω) := t.2 v
      have hl : MeasurePreserving l μ (idealDecoratedLaw d p n) :=
        (measurePreserving_eval (fun _ : Port d => idealDecoratedLaw d p n) v).comp measurePreserving_snd
      let a (t : IdealDecoratedTree d n) := (idealDecoratedCorrector p i n K hK (some v) t)^4
      have ha := idealDecoratedCorrector_even_power hd hp i n K hK (some v) 4 hfour (by decide)
      change Integrable (a ∘ l) μ ∧ (∫ t, a (l t) ∂μ) ≤ C
      refine ⟨(hl.integrable_comp ha.1.aestronglyMeasurable).2 ha.1,?_⟩
      rw [← integral_map hl.measurable.aemeasurable (measurable_of_countable a).aestronglyMeasurable,hl.map_eq]
      exact (by have hb := ha.2; norm_num at hb hC₂; exact hb.trans hC₂)
    · have ha := idealDecoratedCorrector_even_power hd hp i (n+1) K (by omega) none 4 hfour (by decide)
      change Integrable (fun t : Ω => (-idealDecoratedCorrector p i (n+1) K (by omega) none t)^4) μ ∧
        (∫ t : Ω, (-idealDecoratedCorrector p i (n+1) K (by omega) none t)^4 ∂μ) ≤ C
      have hb := ha.2
      norm_num at hb hC₂
      simpa only [hfour.neg_pow] using And.intro ha.1 (hb.trans hC₂)
  let g (v : Port d) (t : Ω) := if v ∈ rootPorts t.1.1 then (∑ j : Fin 3, f v j t)^2 else 0
  have hg (v : Port d) :
      Integrable (fun t => (g v t)^2) μ ∧ (∫ t, (g v t)^2 ∂μ) ≤ (3 : ℝ)^4*C := by
    have hm := finset_even_power_bound (Finset.univ : Finset (Fin 3)) (f v) 4 hfour
      (by decide) C (fun j _ => hterm v j) (fun _ _ => measurable_of_countable _)
    have hbound (t : Ω) : (g v t)^2 ≤ (∑ j : Fin 3, f v j t)^4 := by
      unfold g
      split
      · rw [← pow_mul]
      · simpa using (show 0 ≤ (∑ j : Fin 3, f v j t)^4 by positivity)
    have hi : Integrable (fun t => (g v t)^2) μ :=
      hm.1.mono' (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound t)
    exact ⟨hi,(integral_mono hi hm.1 hbound).trans (by simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hm.2)⟩
  have he (t : IdealDecoratedTree d (n+1)) : idealDecoratedEnergy p i n K hK t = ∑ v : Port d, g v t := by
    unfold idealDecoratedEnergy
    simp only [rootPorts,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp [g,f,rootPorts,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]
  simp_rw [he]
  simpa only [Finset.card_univ,C,mul_assoc] using
    finset_even_power_bound (Finset.univ : Finset (Port d)) g 2 (by decide) (by decide)
      ((3 : ℝ)^4*C) (fun v _ => hg v) (fun _ _ => measurable_of_countable _)

end LorentzMirror.Affine
