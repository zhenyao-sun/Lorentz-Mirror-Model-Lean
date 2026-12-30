import LorentzMirror.Affine.ChronologicalMarkedReport

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval BigOperators

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

private theorem restrict_markedSiteLaw (d : ℕ) (p : I) :
    (markedSiteLaw d p).restrict (Prod.fst ⁻¹' {true}) =
      ENNReal.ofReal (p : ℝ) • (uniformMatching d).map (fun m => (true,m)) := by
  ext S hS
  rw [Measure.restrict_apply hS,markedSiteLaw,density_of_mem p.property,
    Measure.add_apply,Measure.smul_apply,Measure.smul_apply,Measure.smul_apply]
  · have he : (false, Matching.straight d) ∉ S ∩ Prod.fst ⁻¹' ({true} : Set Bool) :=
      fun h => by simpa using h.2
    have hm : Measurable (fun m : Matching d => (true,m)) := measurable_const.prodMk measurable_id
    rw [Measure.dirac_apply' _ (hS.inter (measurable_fst (measurableSet_singleton true))),
      Set.indicator_of_notMem he,
      Measure.map_apply hm (hS.inter (measurable_fst (measurableSet_singleton true))),
      Measure.map_apply hm hS]
    have hx : (fun m : Matching d => (true,m)) ⁻¹'
        (Prod.fst ⁻¹' ({true} : Set Bool)) = univ := by ext m; simp
    rw [Set.preimage_inter,hx,Set.inter_univ,smul_zero,zero_add]

variable {d : ℕ} {sites : Finset (Site d)}

/-- Exact law of the original marked table at a fixed tagged site.
The uniform raw matching at the root is retained even when its
unconditioned mark would have been false. -/
theorem markedPhysicalDraw_map_restrict (root : sites) (p : I) (hp : 0 < (p : ℝ)) :
    ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
        (Measure.infinitePi (fun _ : Site d => uniformMatching d))).map
      (fun z => sites.restrict (markedPhysicalDraw root.val z.1 z.2)) =
        cond (markedBoxLaw sites p) {z | (z root).1 = true} := by
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
  let ν := Measure.infinitePi (fun _ : Site d => uniformMatching d)
  let flag (F : Site d ⊕ ℕ → Bool) (i : sites) := F (.inl i.val)
  let make (i : sites) (a : Bool × Matching d) :=
    if i = root then (true,a.2) else realizeMarkedSite a
  let taggedLaw (i : sites) := if i = root then
    (uniformMatching d).map (fun m => (true,m)) else markedSiteLaw d p
  let raw := Ber(true,false,p).prod (uniformMatching d)
  let cart := MeasurableEquiv.arrowProdEquivProdArrow Bool (Matching d) sites
  have hflag : Measurable flag := measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inl i.val : Site d ⊕ ℕ)
  have hres : Measurable (sites.restrict : (Site d → Matching d) → _) := sites.measurable_restrict
  have hmake : Measurable (fun a : sites → Bool × Matching d => fun i => make i (a i)) :=
    measurable_pi_iff.2 fun i => (measurable_of_countable (make i)).comp (measurable_pi_apply i)
  have hd : (fun z : (Site d ⊕ ℕ → Bool) × (Site d → Matching d) =>
      sites.restrict (markedPhysicalDraw root.val z.1 z.2)) =
      (fun a : sites → Bool × Matching d => fun i => make i (a i)) ∘ cart.symm ∘
        Prod.map flag sites.restrict := by
    funext z i
    change markedPhysicalDraw root.val z.1 z.2 i.val = make i (z.1 (.inl i.val),z.2 i.val)
    by_cases hi : i = root
    · subst i
      simp [make,markedPhysicalDraw,markedRootField,realizeMarkedSite,cart,flag,Finset.restrict]
    · have hv : i.val ≠ root.val := fun h => hi (Subtype.ext h)
      simp [make,markedPhysicalDraw,markedRootField,hi,hv,cart,flag,Finset.restrict]
  have hν : ν.map sites.restrict = Measure.pi (fun _ : sites => uniformMatching d) :=
    Measure.infinitePi_map_restrict _
  have hμ : μ.map flag = Measure.pi (fun _ : sites => Ber(true,false,p)) :=
    iid_restrict_map _ _ (Sum.inl_injective.comp Subtype.val_injective)
  have hcart : ((Measure.pi (fun _ : sites => Ber(true,false,p))).prod
      (Measure.pi (fun _ : sites => uniformMatching d))).map cart.symm = Measure.pi (fun _ : sites => raw) :=
    (measurePreserving_arrowProdEquivProdArrow Bool (Matching d) sites
      (fun _ => Ber(true,false,p)) (fun _ => uniformMatching d)).symm.map_eq
  change (μ.prod ν).map _ = _
  rw [hd,← Measure.map_map hmake (cart.symm.measurable.comp (hflag.prodMap hres)),
    ← Measure.map_map cart.symm.measurable (hflag.prodMap hres),
    ← Measure.map_prod_map _ _ hflag hres,hμ,hν,hcart]
  have hcoord (i : sites) : raw.map (make i) = taggedLaw i := by
    by_cases hi : i = root
    · subst i
      have he : make root = (fun m : Matching d => (true,m)) ∘ Prod.snd := by funext a; simp [make]
      rw [he,← Measure.map_map (measurable_of_countable _) measurable_snd]
      simp [raw,taggedLaw]
    · simpa [make,taggedLaw,hi,raw] using realizeMarkedSite_law d p
  haveI (i : sites) : SigmaFinite (raw.map (make i)) := by
    rw [hcoord]
    unfold taggedLaw
    split <;> infer_instance
  rw [Measure.pi_map_pi (fun i => (measurable_of_countable (make i)).aemeasurable)]
  simp_rw [hcoord]
  let C (i : sites) : Set (Bool × Matching d) := if i = root then Prod.fst ⁻¹' {true} else univ
  have hC : {z : MarkedSample sites | (z root).1 = true} = univ.pi C := by
    ext z
    simp only [Set.mem_setOf_eq,mem_pi,mem_univ,true_implies]
    constructor
    · intro h i
      by_cases hi : i = root <;> simp [C,hi,h]
    · intro h
      simpa [C] using h root
  have hsite (i : sites) : (markedSiteLaw d p).restrict (C i) =
      (if i = root then ENNReal.ofReal (p : ℝ) else 1) • taggedLaw i := by
    by_cases hi : i = root <;> simp [C,taggedLaw,hi,restrict_markedSiteLaw]
  have hmass : markedBoxLaw sites p (univ.pi C) = ENNReal.ofReal (p : ℝ) := by
    rw [markedBoxLaw,Measure.pi_pi]
    have hpoint (i : sites) : markedSiteLaw d p (C i) =
        if i = root then ENNReal.ofReal (p : ℝ) else 1 := by
      rw [← Measure.restrict_apply_univ,hsite,Measure.smul_apply]
      have hl : taggedLaw i univ = 1 := by
        by_cases hi : i = root <;> simp [taggedLaw,hi,Measure.map_apply (measurable_of_countable _)]
      rw [hl,smul_eq_mul,mul_one]
    simp_rw [hpoint]
    simp
  rw [hC]
  refine Measure.pi_eq fun S hS => ?_
  rw [cond_apply (MeasurableSet.pi Set.countable_univ (fun _ _ => MeasurableSet.of_discrete)),hmass,
    markedBoxLaw,show univ.pi C ∩ univ.pi S = univ.pi (fun i => C i ∩ S i) by
      ext z; simp only [Set.mem_inter_iff,mem_pi,mem_univ,true_implies,forall_and],Measure.pi_pi]
  have hr (i : sites) : markedSiteLaw d p (C i ∩ S i) =
      (if i = root then ENNReal.ofReal (p : ℝ) else 1) * taggedLaw i (S i) := by
    rw [Set.inter_comm,← Measure.restrict_apply (hS i),hsite,Measure.smul_apply,smul_eq_mul]
  simp_rw [hr]
  rw [Finset.prod_mul_distrib]
  have he : (∏ i : sites, if i = root then ENNReal.ofReal (p : ℝ) else 1) = ENNReal.ofReal (p : ℝ) := by simp
  rw [he,← mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top,one_mul]

/-- The original site mass at any specified sampled root equals p. -/
theorem markedBoxLaw_root_marked_mass (root : sites) (p : I) :
    markedBoxLaw sites p {z | (z root).1 = true} = ENNReal.ofReal (p : ℝ) := by
  let A : Set (Bool × Matching d) := Prod.fst ⁻¹' {true}
  have hmap : (markedBoxLaw sites p).map (fun z => z root) = markedSiteLaw d p :=
    (measurePreserving_eval (fun _ : sites => markedSiteLaw d p) root).map_eq
  have hmap' := Measure.map_apply (μ := markedBoxLaw sites p) (measurable_pi_apply root)
    (Set.toFinite A).measurableSet
  rw [hmap] at hmap'
  change markedBoxLaw sites p ((fun z => z root) ⁻¹' A) = _
  rw [← hmap',← Measure.restrict_apply_univ]
  exact congrArg (fun μ : Measure (Bool × Matching d) => μ univ) (restrict_markedSiteLaw d p) |>.trans
    (by simp [Measure.smul_apply,Measure.map_apply (measurable_of_countable _)])

/-- The same original conditional root expectation can be evaluated
by uniform physical root, independent cuts, and the original table
conditioned only at that root. The factors of p cancel exactly. -/
theorem integral_markedRoot_by_tag [Nonempty sites] (p rate : I) (hp : 0 < (p : ℝ))
    (f : MarkedRootSample sites → ℝ) (hs : ∀ z, z ∉ finiteRootMarked sites → f z = 0) :
    (∫ z, f z ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) =
      (∑ root : sites, ∫ cuts, ∫ z, f ((z,cuts),root)
        ∂cond (markedBoxLaw sites p) {z | (z root).1 = true} ∂cutLaw sites rate) / sites.card := by
  let μ := markedBoxLaw sites p
  haveI : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  let A (root : sites) : Set (MarkedSample sites) := {z | (z root).1 = true}
  have hscale (root : sites) (cuts : CutSample sites) :
      (∫ z, f ((z,cuts),root) ∂μ) =
        (p : ℝ)*(∫ z, f ((z,cuts),root) ∂cond μ (A root)) := by
    have hind : (A root).indicator (fun z => f ((z,cuts),root)) = fun z => f ((z,cuts),root) := by
      funext z
      by_cases hz : z ∈ A root
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz,hs _ hz]
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      ← integral_indicator (Set.toFinite (A root)).measurableSet,hind]
    have hn : μ (A root) = ENNReal.ofReal (p : ℝ) := markedBoxLaw_root_marked_mass root p
    rw [hn,ENNReal.toReal_ofReal hp.le,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rw [integral_conditioned_finiteRoot sites p rate hp p.property.2 f hs,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hf (root : sites) :
      (∫ z, f (z,root) ∂markedFiniteLaw sites p rate) =
        (p : ℝ)*(∫ cuts, ∫ z, f ((z,cuts),root) ∂cond μ (A root) ∂cutLaw sites rate) := by
    rw [markedFiniteLaw,integral_prod_symm _ Integrable.of_finite,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (hscale root))
  simp_rw [hf,← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hp.ne']

/-- The physical marked realization is measurable in the unconditioned
raw flags and independent latent matchings. -/
theorem measurable_markedPhysicalDraw (root : Site d) :
    Measurable (fun z : (Site d ⊕ ℕ → Bool) × (Site d → Matching d) =>
      markedPhysicalDraw root z.1 z.2) := by
  apply measurable_pi_iff.2
  intro x
  have hflag : Measurable (fun F : Site d ⊕ ℕ → Bool => markedRootField root F x) := by
    by_cases hx : x = root
    · simpa [markedRootField,hx] using (measurable_const (a := true) :
        Measurable (fun _ : Site d ⊕ ℕ → Bool => true))
    · simpa [markedRootField,hx] using measurable_pi_apply (Sum.inl x : Site d ⊕ ℕ)
  exact (measurable_of_countable (realizeMarkedSite (d := d))).comp
    ((hflag.comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd))

/-- The exact projected tagged law with the independent physical cuts
attached to the same raw sample. -/
theorem markedPhysicalDraw_map_withCuts (root : sites) (p rate : I) (hp : 0 < (p : ℝ)) :
    (((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
        (Measure.infinitePi (fun _ : Site d => uniformMatching d))).prod (cutLaw sites rate)).map
      (fun z => (sites.restrict (markedPhysicalDraw root.val z.1.1 z.1.2),z.2)) =
        (cond (markedBoxLaw sites p) {z | (z root).1 = true}).prod (cutLaw sites rate) := by
  let f (z : (Site d ⊕ ℕ → Bool) × (Site d → Matching d)) :=
    sites.restrict (markedPhysicalDraw root.val z.1 z.2)
  have hf : Measurable f := sites.measurable_restrict.comp (measurable_markedPhysicalDraw root.val)
  change Measure.map (Prod.map f id) _ = _
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id,
    markedPhysicalDraw_map_restrict root p hp]

/-- All observables supported on the original marked roots can be
read on the live raw simulation and physical cuts, with uniform root
index and exactly the original normalization. -/
theorem integral_markedRoot_from_raw [Nonempty sites] (p rate : I) (hp : 0 < (p : ℝ))
    (f : MarkedRootSample sites → ℝ) (hs : ∀ z, z ∉ finiteRootMarked sites → f z = 0) :
    let μ := ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
      (Measure.infinitePi (fun _ : Site d => uniformMatching d))).prod (cutLaw sites rate)
    (∫ z, f z ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) =
      (∑ root : sites, ∫ w, f ((sites.restrict (markedPhysicalDraw root.val w.1.1 w.1.2),w.2),root) ∂μ)
        / sites.card := by
  intro μ
  rw [integral_markedRoot_by_tag p rate hp f hs]
  congr 1
  apply Finset.sum_congr rfl
  intro root _
  let g : MarkedSample sites × CutSample sites → ℝ := fun w => f (w,root)
  let pick (z : ((Site d ⊕ ℕ → Bool) × (Site d → Matching d)) × CutSample sites) :=
    (sites.restrict (markedPhysicalDraw root.val z.1.1 z.1.2),z.2)
  have hm : Measurable pick :=
    (sites.measurable_restrict.comp (measurable_markedPhysicalDraw root.val)).prodMap measurable_id
  change _ = ∫ w, g (pick w) ∂μ
  rw [← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    markedPhysicalDraw_map_withCuts root p rate hp,integral_prod_symm _ Integrable.of_finite]

end
end LorentzMirror.Affine.Raw
