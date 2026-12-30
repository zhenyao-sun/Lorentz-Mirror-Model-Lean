import LorentzMirror.Affine.LocalSigns
import LorentzMirror.Affine.PhysicalFlags
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Affine

section ProductSeeds

variable {S A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
variable {L : Type*} [Fintype L]

/-- Restrict an i.i.d. field to a finite list of distinct coordinates.
The output is the product law on the whole list. -/
theorem iid_restrict_map (pick : L → S) (hp : Function.Injective pick) :
    (Measure.infinitePi (fun _ : S => ν)).map (fun f l => f (pick l)) =
      Measure.pi (fun _ : L => ν) := by
  have hi : iIndepFun (fun (i : S) (f : S → A) => f i) (Measure.infinitePi (fun _ : S => ν)) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  rw [(hi.precomp hp).map_fun_eq_pi_map (fun l => (measurable_pi_apply (pick l)).aemeasurable)]
  simp only [Measure.infinitePi_map_eval]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]

/-- Sampling a list of coordinates depending on earlier information is
measurable. Countability permits partitioning by the queried coordinate. -/
theorem measurable_read_at (pick : X → S) (hp : Measurable pick) :
    Measurable (fun z : X × (S → A) => z.2 (pick z.1)) := by
  intro s hs
  have h : (fun z : X × (S → A) => z.2 (pick z.1)) ⁻¹' s =
      ⋃ i : S, ((pick ∘ Prod.fst) ⁻¹' {i}) ∩ ((fun z : X × (S → A) => z.2 i) ⁻¹' s) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff,
      Function.comp_apply]
    exact ⟨fun h => ⟨pick z.1,rfl,h⟩,fun ⟨_,hi,h⟩ => hi ▸ h⟩
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    ((hp.comp measurable_fst) (measurableSet_singleton i)).inter
      (((measurable_pi_apply i).comp measurable_snd) hs)

/-- On a successful report, share the entire coordinate list. On a
failed report, complete all ideal coordinates with a fresh field. -/
noncomputable def shareSeeds (good : Set X) (pick : X → L → S)
    (x : X) (s : (S → A) × (L → A)) : L → A :=
  fun l => if x ∈ good then s.1 (pick x l) else s.2 l

theorem shareSeeds_measurable (good : Set X) (hg : MeasurableSet good)
    (pick : X → L → S) (hp : ∀ l, Measurable (fun x => pick x l)) :
    Measurable (Function.uncurry (shareSeeds (A := A) good pick)) := by
  apply measurable_pi_iff.2
  intro l
  let f : X × ((S → A) × (L → A)) → X × (S → A) :=
    fun z => (z.1,z.2.1)
  have h₁ : Measurable f := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h₂ := (measurable_read_at (A := A) (fun x => pick x l) (hp l)).comp h₁
  exact h₂.ite (measurable_fst hg)
    ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))

/-- Conditional on the earlier information, sharing adaptive coordinates
on the good event and using fresh seeds elsewhere has the same product
law. In particular disjoint ideal windows are independent even if the
good report uses both windows. -/
theorem shareSeeds_preserves_joint_law (good : Set X) (hg : MeasurableSet good)
    (pick : X → L → S) (hp : ∀ l, Measurable (fun x => pick x l))
    (hinj : ∀ x ∈ good, Function.Injective (pick x)) :
    let src := (Measure.infinitePi (fun _ : S => ν)).prod (Measure.pi (fun _ : L => ν))
    MeasurePreserving (fun z : X × ((S → A) × (L → A)) =>
      (z.1,shareSeeds good pick z.1 z.2)) (μ.prod src)
      (μ.prod (Measure.pi (fun _ : L => ν))) := by
  classical
  apply (MeasurePreserving.id μ).skew_product (shareSeeds_measurable good hg pick hp)
  apply ae_of_all
  intro x
  by_cases hx : x ∈ good
  · have he : shareSeeds (A := A) good pick x =
      (fun f l => f (pick x l)) ∘ Prod.fst := by
      funext z l
      exact if_pos hx
    rw [he, ← Measure.map_map (measurable_pi_iff.2 fun l => measurable_pi_apply (pick x l)) measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,iid_restrict_map ν (pick x) (hinj x hx)]
  · have he : shareSeeds (A := A) good pick x = Prod.snd := by
      funext z l
      exact if_neg hx
    rw [he,Measure.map_snd_prod,measure_univ,one_smul]

end ProductSeeds

/-- A latent uniform matching is retained at a marked site, while a
blank site reads as the straight matching. -/
def realizeMarkedSite {d : ℕ} (b : Bool × Matching d) : Bool × Matching d :=
  (b.1, if b.1 then b.2 else Matching.straight d)

theorem realizeMarkedSite_law (d : ℕ) (p : I) :
    ((Ber(true,false,p)).prod (uniformMatching d)).map (realizeMarkedSite (d := d)) =
      Retention.markedSiteLaw d (p : ℝ) := by
  have hm : Measurable (realizeMarkedSite (d := d)) := measurable_of_countable _
  have hs : ((unitInterval.symm p : I) : ℝ) = 1 - (p : ℝ) := rfl
  rw [Retention.markedSiteLaw,density_of_mem p.property,bernoulliMeasure_def,
    Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable,Measure.dirac_prod,Measure.dirac_prod,
    Measure.map_map hm (measurable_of_countable (Prod.mk true : Matching d → _)),
    Measure.map_map hm (measurable_of_countable (Prod.mk false : Matching d → _))]
  rw [show (realizeMarkedSite (d := d) ∘ Prod.mk true) = Prod.mk true from by funext m; rfl,
    show (realizeMarkedSite (d := d) ∘ Prod.mk false) = fun _ => (false,Matching.straight d)
      from by funext m; rfl, Measure.map_const,measure_univ,one_smul,add_comm]
  rw [← hs, ← unitInterval.coe_toNNReal p, ← unitInterval.coe_toNNReal (unitInterval.symm p)]
  simp only [ENNReal.ofReal_coe_nnreal]
  rfl

/-- Complete forest of ideal matchings for both windows, with one label
per ideal vertex. The labels can be a disjoint sum of window labels. -/
noncomputable def idealMatchingLaw (d : ℕ) (L : Type*) [Fintype L] : Measure (L → Matching d) :=
  Measure.pi fun _ => uniformMatching d

/-- Zipping two independent fields gives the product of the sitewise
products. Restriction to each finite box uses the exact finite product
equivalence, so the identity also holds on the infinite lattice. -/
theorem iid_zip_map {S A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi (fun _ : S => μ)).prod (Measure.infinitePi (fun _ : S => ν))).map
      (fun z i => (z.1 i,z.2 i)) = Measure.infinitePi (fun _ : S => μ.prod ν) := by
  let src := (Measure.infinitePi (fun _ : S => μ)).prod (Measure.infinitePi (fun _ : S => ν))
  let zip (z : (S → A) × (S → B)) (i : S) := (z.1 i,z.2 i)
  have hz : Measurable zip := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : S => μ.prod ν)).unique
  intro s
  let E := MeasurableEquiv.arrowProdEquivProdArrow A B s
  let restrictBoth : (S → A) × (S → B) → (s → A) × (s → B) :=
    Prod.map s.restrict s.restrict
  have hrA : Measurable (s.restrict : (S → A) → _) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hrB : Measurable (s.restrict : (S → B) → _) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hr : Measurable restrictBoth := hrA.prodMap hrB
  have hrZ : Measurable (s.restrict : (S → A × B) → _) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hE := (measurePreserving_arrowProdEquivProdArrow A B s (fun _ => μ) (fun _ => ν)).symm
  change (src.map zip).map s.restrict = _
  rw [Measure.map_map hrZ hz]
  change src.map (E.symm ∘ restrictBoth) = _
  rw [← Measure.map_map E.symm.measurable hr]
  change (((Measure.infinitePi (fun _ : S => μ)).prod
    (Measure.infinitePi (fun _ : S => ν))).map (Prod.map s.restrict s.restrict)).map E.symm = _
  rw [← Measure.map_prod_map _ _ hrA hrB,
    Measure.infinitePi_map_restrict,Measure.infinitePi_map_restrict]
  exact hE.map_eq

/-- The adaptive raw flags and independent latent uniform matchings
realize the actual infinite-volume marked law. Random bits in the
fictitious coordinates have no effect on the physical field. -/
theorem realizeAdaptiveMarkedField_law (d : ℕ) (p : I) :
    ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
      (Measure.infinitePi (fun _ : Site d => uniformMatching d))).map
        (fun z x => realizeMarkedSite (z.1 (.inl x),z.2 x)) =
      Retention.markedEnvironmentLaw d (p : ℝ) := by
  let restrict (f : Site d ⊕ ℕ → Bool) (x : Site d) := f (.inl x)
  let zip (z : (Site d → Bool) × (Site d → Matching d)) (x : Site d) := (z.1 x,z.2 x)
  let realize (z : Site d → Bool × Matching d) (x : Site d) := realizeMarkedSite (z x)
  have hr : Measurable restrict := measurable_pi_iff.2 fun x => measurable_pi_apply (Sum.inl x : Site d ⊕ ℕ)
  have hz : Measurable zip := measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply x).comp measurable_snd)
  have hm : Measurable (realizeMarkedSite (d := d)) := measurable_of_countable _
  have hf : Measurable realize := measurable_pi_iff.2 fun x => hm.comp (measurable_pi_apply x)
  change ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
    (Measure.infinitePi (fun _ : Site d => uniformMatching d))).map
      (realize ∘ zip ∘ Prod.map restrict id) = _
  rw [← Measure.map_map hf (hz.comp (hr.prodMap measurable_id)),
    ← Measure.map_map hz (hr.prodMap measurable_id), ← Measure.map_prod_map _ _ hr measurable_id,
    Measure.map_id,show (Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).map restrict =
      (Retention.markedEnvironmentLaw d (p : ℝ)).map (fun η x => (η x).1)
      from adaptive_real_flags_law d p,markedEnvironmentLaw_map_flags,iid_zip_map]
  rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
  simp only [realizeMarkedSite_law,Retention.markedEnvironmentLaw]

end LorentzMirror.Affine
