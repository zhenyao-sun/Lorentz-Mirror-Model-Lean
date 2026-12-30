import LorentzMirror.Escape.Retention.ClippedProbeSpacingScale
import LorentzMirror.Escape.Retention.DisjointWitnessEventProduct

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal BigOperators ProbabilityTheory

/-- The full-row spacing test depends only on its specified physical
row flags, including the extra checked endpoint. -/
theorem physicalLineSpacingFailure_congr_flags {d N r : ℕ} (hr : r ≤ N)
    (origin : Site d) (axis : Fin d) {η ξ : Site d → Bool × Matching d}
    (he : ∀ t < N, (η (lineBond origin (axis,true) t).1).1 =
      (ξ (lineBond origin (axis,true) t).1).1) :
    η ∈ physicalLineSpacingFailure origin axis N r ↔
      ξ ∈ physicalLineSpacingFailure origin axis N r := by
  unfold physicalLineSpacingFailure
  simp only [Set.mem_ofPred_eq]
  apply or_congr
  · exact exists_congr fun t => and_congr_right fun ht => by rw [he t (ht.trans_le hr)]
  · apply or_congr
    · exact exists_congr fun t => and_congr_right fun ht => by rw [he _ (by omega)]
    · apply exists_congr
      intro t
      apply and_congr_right
      intro ht
      apply exists_congr
      intro s
      apply and_congr_right
      intro hs
      exact and_congr_right fun hh => by rw [he _ ht,he _ hh]

/-- Filling previously unobserved flags with false can only remove a
spacing certificate. In particular the flags just outside a clipped
observation box may be fixed to false for a report-local test. -/
theorem fullPlaneSpacingFailure_mono_flags {d : ℕ} (p : ℝ) (axis : Fin d) (position : ℤ)
    (rows : Finset {x : Site d // x axis = position})
    {η ξ : Site d → Bool × Matching d} (h : ∀ x, (η x).1 = true → (ξ x).1 = true) :
    η ∈ fullPlaneSpacingFailure p axis position rows → ξ ∈ fullPlaneSpacingFailure p axis position rows := by
  intro hf
  change spacingQuota p ≤ _ at hf ⊢
  apply hf.trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hr,hx'⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hr,?_⟩
  rcases hx' with ⟨i,hi,hm⟩ | ⟨i,hi,hm⟩ | ⟨i,hi,j,hj,hij,hm,hn⟩
  · exact Or.inl ⟨i,hi,h _ hm⟩
  · exact Or.inr (Or.inl ⟨i,hi,h _ hm⟩)
  · exact Or.inr (Or.inr ⟨i,hi,j,hj,hij,h _ hm,h _ hn⟩)

/-- Local spacing certificates multiply on disjoint physical
regions. Each region here contains the entire tested row windows;
in a clipped triple the ambient-outside endpoints can be included
in the disjoint original triple to apply this estimate. -/
theorem measure_simultaneousFullPlaneSpacingFailures_eventually :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ d : ℕ, ∀ {I : Type} [Fintype I],
      ∀ (axis : I → Fin d) (position : I → ℤ)
        (rows : ∀ j, Finset {x : Site d // x (axis j) = position j})
        (block : I → Finset (Site d)),
        (∀ j, (rows j).card ≤ box p) →
        (Pairwise fun i j => Disjoint (block i) (block j)) →
        (∀ j x, x ∈ rows j → ∀ t < box p+1,
          (lineBond x.val (axis j,true) t).1 ∈ block j) →
        markedEnvironmentLaw d p (⋂ j, fullPlaneSpacingFailure p (axis j) (position j) (rows j)) ≤
          ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*p*(box p:ℝ)/16)) := by
  filter_upwards [fullLine_spacing_cutoffs_eventually,measure_fullPlaneSpacingFailure_eventually]
    with p hs hp d I inst axis position rows block hrows hdis hcontain
  have hr : spacingRadius p ≤ box p+1 := hs.1.trans (Nat.le_succ _)
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by
    unfold μ markedEnvironmentLaw
    infer_instance
  let flag (x : Site d) (η : Site d → Bool × Matching d) := (η x).1
  let extend (j : I) (f : block j → Bool) (x : Site d) : Bool × Matching d :=
    (if h : x ∈ block j then f ⟨x,h⟩ else false,Matching.straight d)
  let E (j : I) := fullPlaneSpacingFailure p (axis j) (position j) (rows j)
  let event (j : I) := (extend j) ⁻¹' E j
  have hi : iIndepFun flag μ :=
    iIndepFun_infinitePi (P := fun _ : Site d => markedSiteLaw d p) (X := fun _ => Prod.fst)
      (fun _ => measurable_fst)
  have he (j : I) : (fun η => (block j).restrict (fun x => flag x η)) ⁻¹' event j = E j := by
    ext η
    let η' := extend j ((block j).restrict (fun x => flag x η))
    change η' ∈ E j ↔ η ∈ E j
    have hh : (rows j).filter (fun x =>
        η' ∈ physicalLineSpacingFailure x.val (axis j) (box p+1) (spacingRadius p)) =
      (rows j).filter (fun x =>
        η ∈ physicalLineSpacingFailure x.val (axis j) (box p+1) (spacingRadius p)) := by
      apply Finset.filter_congr
      intro x hx
      apply physicalLineSpacingFailure_congr_flags hr
      intro t ht
      have h := hcontain j x hx t ht
      simp [η',extend,h,flag,Finset.restrict_def]
    change spacingQuota p ≤ _ ↔ spacingQuota p ≤ _
    rw [hh]
  have hprod := measure_disjoint_block_restrictions μ flag hi
    (fun x => measurable_fst.comp (measurable_pi_apply x))
    block hdis event (Finset.univ : Finset I)
  simp_rw [he] at hprod
  simp only [Finset.mem_univ,Set.iInter_true] at hprod
  rw [hprod]
  calc
    _ ≤ ∏ _ : I, ENNReal.ofReal (Real.exp (-p*(box p:ℝ)/16)) :=
      Finset.prod_le_prod' fun j _ => hp d (axis j) (position j) (rows j) (hrows j)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
      congr 2
      ring

end LorentzMirror.Retention.ClippedProbeScale
