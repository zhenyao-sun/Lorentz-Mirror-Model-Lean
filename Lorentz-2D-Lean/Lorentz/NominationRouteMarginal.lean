module

public import Lorentz.NominationRouteWeight
public import Lorentz.ArmCollisionSums.Arms

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory Lorentz.Surgery
open scoped ENNReal

/-- Integrating all other nominations and all clocks leaves exactly the
physical cylinder mass times the observed tile factors. -/
theorem finiteExposureLaw_route_atom {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (x : sites → Pairing) (observed : Finset ι) (record : observed → Option Vertex) :
    finiteExposureLaw sites exterior tile q hq c hcap
      {z | z.1 = x ∧ ∀ i : observed, z.2.1 i.val = record i} =
        iidLaw q hq (patternCylinder sites (fill sites exterior x)) *
        routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior x) record := by
  classical
  let value (i : ι) : Option Vertex := if hi : i ∈ observed then record ⟨i,hi⟩ else none
  let N := (↑observed : Set ι).pi (fun i ↦ ({value i} : Set (Option Vertex)))
  have hN : MeasurableSet N :=
    (measurableSet_pi observed.finite_toSet.countable).mpr
      (Or.inl fun i _ ↦ measurableSet_singleton (value i))
  have hEq : {z : ExposureOutcome ι sites | z.1 = x ∧ ∀ i : observed, z.2.1 i.val = record i} =
      {x} ×ˢ (N ×ˢ Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_prod,Set.mem_singleton_iff,Set.mem_univ,and_true,
      N,Set.mem_pi,Finset.mem_coe]
    constructor
    · rintro ⟨h,hr⟩
      exact ⟨h,fun i hi ↦ by simpa [value,hi] using hr ⟨i,hi⟩⟩
    · rintro ⟨h,hr⟩
      exact ⟨h,fun i ↦ by simpa [value,i.property] using hr i i.property⟩
  have hPartial (f : sites → Pairing) :
      nominationsLaw tile q c (fill sites exterior f) (hcap f) N =
        routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior f) record := by
    dsimp only [nominationsLaw,N]
    rw [Measure.pi_pi_finset]
    unfold routeNominationMass
    rw [← Finset.prod_attach observed,Finset.attach_eq_univ]
    exact Finset.prod_congr rfl (fun i _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),NominationTile.law_apply]
      simp [value,i.property])
  rw [hEq,finiteExposureLaw,Measure.bind_apply
    ((measurableSet_singleton x).prod (hN.prod MeasurableSet.univ))
    (measurable_of_finite _).aemeasurable]
  simp only [Measure.prod_prod, measure_univ,mul_one,hPartial]
  let μ := Measure.pi fun _ : sites ↦ pairingLaw q hq
  let mass := routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior x) record
  have hfun : (fun f : sites → Pairing ↦ Measure.dirac f {x} *
      routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior f) record) =
      ({x} : Set (sites → Pairing)).indicator (fun _ ↦ mass) := by
    funext f
    by_cases h : f = x
    · subst f
      simp [mass]
    · simp [h,Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hfun,lintegral_indicator_const (measurableSet_singleton x)]
  have hμ : μ {x} = iidLaw q hq (patternCylinder sites (fill sites exterior x)) := by
    dsimp only [μ]
    rw [Measure.pi_singleton,iidLaw_patternCylinder,← Finset.prod_attach sites,Finset.attach_eq_univ]
    exact Finset.prod_congr rfl (fun v _ ↦ by simp [fill,v.property])
  rw [hμ,mul_comm]

/-- The mass of a finite route event can be counted on the physical
fillings and the observed tile records alone. -/
theorem finiteExposureLaw_route_finite_event {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior f) y) ≤ 1)
    (observed : Finset ι) (E : Finset ((sites → Pairing) × (observed → Option Vertex))) :
    finiteExposureLaw sites exterior tile q hq c hcap
      {z | (z.1,fun i : observed ↦ z.2.1 i.val) ∈ E} =
        ∑ a ∈ E, iidLaw q hq (patternCylinder sites (fill sites exterior a.1)) *
          routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior a.1) a.2 := by
  classical
  let read (z : ExposureOutcome ι sites) := (z.1,fun i : observed ↦ z.2.1 i.val)
  have hread : Measurable read := measurable_fst.prodMk
    (.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd.fst)
  have hEvents : {z : ExposureOutcome ι sites | read z ∈ E} =
      ⋃ a ∈ E, read ⁻¹' {a} := by ext z; simp [read]
  have hPair : Set.PairwiseDisjoint (E : Set ((sites → Pairing) × (observed → Option Vertex)))
      (fun a ↦ read ⁻¹' {a}) :=
    fun a _ b _ he ↦ (Set.disjoint_singleton.mpr he).preimage _
  change finiteExposureLaw sites exterior tile q hq c hcap {z | read z ∈ E} = _
  rw [hEvents,measure_biUnion_finset hPair (fun a _ ↦ hread (measurableSet_singleton a))]
  apply Finset.sum_congr rfl
  intro a _
  have e : read ⁻¹' {a} = {z | z.1 = a.1 ∧ ∀ i : observed, z.2.1 i.val = a.2 i} := by
    ext z
    rcases a with ⟨f,record⟩
    simp only [Set.mem_preimage,Set.mem_singleton_iff,read,Set.mem_ofPred_eq,Prod.mk.injEq]
    rw [funext_iff (f := fun i : observed ↦ z.2.1 i.val) (g := record)]
  rw [e,finiteExposureLaw_route_atom]

/-- A finite exposed event with many certified changes into bounded-inverse
output records pays only the finite-energy ratio and the record fiber cap.
All other tile nominations and all clocks are already integrated out. -/
theorem finiteExposureLaw_route_count {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior f) y) ≤ 1)
    (observed : Finset ι) (E F : Finset ((sites → Pairing) × (observed → Option Vertex)))
    (changes : E → Finset sites)
    (output : (a : E) → changes a → (sites → Pairing) × (observed → Option Vertex))
    (m cap : ℕ) (hcount : ∀ a, m ≤ (changes a).card)
    (hOut : ∀ a x, output a x ∈ F)
    (hrec : ∀ a x, a.val.2 = (output a x).2)
    (havoid : ∀ (a : E) (x : changes a) (i : observed), x.val.val ∉ (tile i.val).sites)
    (hagree : ∀ a x y, y ≠ x.val.val →
      fill sites exterior a.val.1 y = fill sites exterior (output a x).1 y)
    (hFiber : ∀ o ∈ F,
      ((E.attach.sigma changes).attach.filter (fun a ↦ ∃ h,
        output a.val.1 ⟨a.val.2,h⟩ = o)).card ≤ cap) :
    (m : ℝ≥0∞) * finiteExposureLaw sites exterior tile q hq c hcap
      {z | (z.1,fun i : observed ↦ z.2.1 i.val) ∈ E} ≤
        (cap : ℝ≥0∞) * finiteEnergy q := by
  classical
  let pairs := E.attach.sigma changes
  let readOut (a : pairs) := output a.val.1 ⟨a.val.2,(Finset.mem_sigma.mp a.property).2⟩
  let W (a : (sites → Pairing) × (observed → Option Vertex)) :=
    iidLaw q hq (patternCylinder sites (fill sites exterior a.1)) *
      routeNominationMass (fun i : observed ↦ tile i.val) q c (fill sites exterior a.1) a.2
  have he := finiteExposureLaw_route_finite_event sites exterior tile q hq c hcap observed E
  have hf := finiteExposureLaw_route_finite_event sites exterior tile q hq c hcap observed F
  have hh : ∑ a ∈ pairs, W a.1.val = ∑ a ∈ pairs.attach, W a.val.1.val :=
    (Finset.sum_attach pairs _).symm
  calc
    _ = (m : ℝ≥0∞) * ∑ a ∈ E, W a := by rw [he]
    _ ≤ ∑ a ∈ pairs, W a.1.val := by
      rw [Finset.mul_sum,← Finset.sum_attach E]
      dsimp only [pairs]
      rw [← Finset.sum_sigma' E.attach changes (fun a _ ↦ W a.val)]
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul' (Nat.cast_le.mpr (hcount a)) le_rfl
    _ = ∑ a ∈ pairs.attach, W a.val.1.val := hh
    _ ≤ (cap : ℝ≥0∞) * finiteEnergy q * ∑ o ∈ F, W o := by
      exact nominated_route_sum_le (fun i : observed ↦ tile i.val) q hq c sites
        pairs.attach F readOut (fun a ↦ fill sites exterior a.val.1.val.1)
        (fun a ↦ fill sites exterior a.1) (fun a ↦ a.val.2)
        (fun a ↦ a.val.1.val.2) Prod.snd cap
        (fun a _ ↦ hOut _ _) (fun a _ ↦ hrec _ _)
        (fun a _ ↦ havoid a.val.1 ⟨a.val.2,(Finset.mem_sigma.mp a.property).2⟩)
        (fun a _ ↦ hagree a.val.1 ⟨a.val.2,(Finset.mem_sigma.mp a.property).2⟩) (fun o ho ↦ by
          apply (Finset.card_le_card ?_).trans (hFiber o ho)
          intro a ha
          obtain ⟨hu,hEq⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hu,⟨(Finset.mem_sigma.mp a.property).2,hEq⟩⟩)
    _ ≤ _ := by
      have hmass : (∑ o ∈ F, W o) ≤ 1 := by
        rw [← hf]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      exact (mul_le_mul' le_rfl hmass).trans_eq (mul_one _)

end Lorentz.Exposure
