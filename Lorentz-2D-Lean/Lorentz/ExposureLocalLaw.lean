module

public import Lorentz.ExposureLaw
public import Lorentz.ExposureCells
public import Lorentz.LocalCounts.DisjointWindows
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The restrictions of a finite product law to disjoint blocks are
independent, even when different coordinates have different state spaces. -/
theorem pi_map_blockRestrictions {ι W : Type*} [Fintype ι] [Fintype W]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (block : W → Finset ι) (hd : Pairwise fun j k ↦ Disjoint (block j) (block k)) :
    (Measure.pi μ).map (fun (ω : ∀ i, A i) (j : W) (i : block j) ↦ ω i) =
      Measure.pi (fun j ↦ Measure.pi (fun i : block j ↦ μ i)) := by
  classical
  let index : (Σ j, block j) → ι := fun ji ↦ ji.2
  have hi : Function.Injective index := by
    rintro ⟨j, i⟩ ⟨k, l⟩ he
    change (i : ι) = (l : ι) at he
    have hjk : j = k := by
      by_contra h
      exact Finset.disjoint_left.mp (hd h) i.property (he ▸ l.property)
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext he)
  let R := fun (ω : ∀ i, A i) (j : W) (i : block j) ↦ ω i
  change (Measure.pi μ).map R = _
  simp_rw [← Measure.infinitePi_eq_pi]
  rw [show R = (MeasurableEquiv.piCurry (fun j (i : block j) ↦ A i)) ∘
      (fun (ω : ∀ i, A i) (k : Σ j, block j) ↦ ω (index k)) by rfl,
    ← Measure.map_map (MeasurableEquiv.measurable _) (Measurable.of_eval
      fun k ↦ measurable_pi_apply (index k)),
    Measure.map_infinitePi_infinitePi_of_inj hi]
  exact Measure.infinitePi_map_piCurry (fun j (i : block j) ↦ μ (i : ι))

/-- Each auxiliary coordinate is a nomination, a lifetime, or a mark. -/
abbrev ExposureAuxType (ι : Type*) : ι ⊕ (ι ⊕ ι) → Type
  | .inl _ => Option Vertex
  | .inr _ => ℝ

instance {ι : Type*} (i : ι ⊕ (ι ⊕ ι)) : MeasurableSpace (ExposureAuxType ι i) :=
  match i with
  | .inl _ => inferInstanceAs (MeasurableSpace (Option Vertex))
  | .inr _ => inferInstanceAs (MeasurableSpace ℝ)

/-- The auxiliary coordinate product at a fixed physical filling. -/
noncomputable def exposureAuxFactor {ι : Type*} (tile : ι → NominationTile)
    (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1) :
    ∀ i, Measure (ExposureAuxType ι i)
  | .inl i => ((tile i).law q c ω (hcap i)).toMeasure
  | .inr k => expMeasure (exposureClockRate k)

instance {ι : Type*} (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞)
    (ω : Config) (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (i : ι ⊕ (ι ⊕ ι)) : IsProbabilityMeasure (exposureAuxFactor tile q c ω hcap i) := by
  cases i with
  | inl i =>
    change IsProbabilityMeasure (((tile i).law q c ω (hcap i)).toMeasure)
    infer_instance
  | inr k =>
    change IsProbabilityMeasure (expMeasure (exposureClockRate k))
    exact isProbabilityMeasure_expMeasure (by cases k <;> norm_num [exposureClockRate])

/-- Each event can read an arbitrary measurable function of its designated
auxiliary block. Conditional on the physical filling, disjoint blocks
of the actual nomination and clock law factor. -/
theorem exposureAux_measure_local_inter {ι W : Type*} [Fintype ι] [Fintype W]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (blocks : W → Finset (ι ⊕ (ι ⊕ ι)))
    (hd : Pairwise fun j k ↦ Disjoint (blocks j) (blocks k))
    (E : ∀ j, Set (∀ i : blocks j, ExposureAuxType ι i)) (hE : ∀ j, MeasurableSet (E j)) :
    ((nominationsLaw tile q c ω hcap).prod (clockLaw ι))
      (⋂ j, {a | (fun i : blocks j ↦ (MeasurableEquiv.sumPiEquivProdPi
        (ExposureAuxType ι)).symm a i) ∈ E j}) =
      ∏ j, (Measure.pi fun i : blocks j ↦ exposureAuxFactor tile q c ω hcap i) (E j) := by
  let pack := (MeasurableEquiv.sumPiEquivProdPi (ExposureAuxType ι)).symm
  let blockMap := fun (a : ∀ i, ExposureAuxType ι i) (j : W) (i : blocks j) ↦ a i
  have hm : Measurable blockMap :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  let R := blockMap ∘ pack
  have hR : Measurable R := hm.comp pack.measurable
  have hprod : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
  have hpre : R ⁻¹' (Set.univ.pi E) = ⋂ j, {a | (fun i : blocks j ↦ pack a i) ∈ E j} := by
    ext a
    simp [R, blockMap]
  have hpack : ((nominationsLaw tile q c ω hcap).prod (clockLaw ι)).map pack =
      Measure.pi (exposureAuxFactor tile q c ω hcap) :=
    (measurePreserving_sumPiEquivProdPi_symm (exposureAuxFactor tile q c ω hcap)).map_eq
  change ((nominationsLaw tile q c ω hcap).prod (clockLaw ι))
    (⋂ j, {a | (fun i : blocks j ↦ pack a i) ∈ E j}) = _
  rw [← hpre, ← Measure.map_apply hR hprod, ← Measure.map_map hm pack.measurable,
    hpack, pi_map_blockRestrictions _ blocks hd, Measure.pi_pi]

/-- Test local values of the physical filling and local auxiliary
coordinates in the joint exposure. -/
def localExposureEvent {ι : Type*} {sites : Finset Vertex} (physical : Finset sites)
    (aux : Finset (ι ⊕ (ι ⊕ ι)))
    (E : (physical → Pairing) → Set (∀ i : aux, ExposureAuxType ι i)) :
    Set (ExposureOutcome ι sites) :=
  {a | (fun i : aux ↦ (MeasurableEquiv.sumPiEquivProdPi (ExposureAuxType ι)).symm a.2 i) ∈
    E (fun x : physical ↦ a.1 x)}

theorem measurableSet_localExposureEvent {ι : Type*} {sites : Finset Vertex}
    (physical : Finset sites) (aux : Finset (ι ⊕ (ι ⊕ ι)))
    (E : (physical → Pairing) → Set (∀ i : aux, ExposureAuxType ι i))
    (hE : ∀ x, MeasurableSet (E x)) :
    MeasurableSet (localExposureEvent physical aux E) := by
  let p := fun (a : ExposureOutcome ι sites) (x : physical) ↦ a.1 x
  let r := fun (a : ExposureOutcome ι sites) (i : aux) ↦
    (MeasurableEquiv.sumPiEquivProdPi (ExposureAuxType ι)).symm a.2 i
  have hp : Measurable p := Measurable.of_eval fun x ↦
    (measurable_pi_apply x.val).comp measurable_fst
  have hr : Measurable r := Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp
    ((MeasurableEquiv.sumPiEquivProdPi (ExposureAuxType ι)).symm.measurable.comp measurable_snd)
  have he : localExposureEvent physical aux E = ⋃ z, (p ⁻¹' {z}) ∩ r ⁻¹' E z := by
    ext a
    simp only [localExposureEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    change (r a ∈ E (p a)) ↔ ∃ z, p a = z ∧ r a ∈ E z
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨z, he, hz⟩ ↦ he ▸ hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun z ↦ (hp (measurableSet_singleton _)).inter (hr (hE z))

theorem finiteExposureLaw_apply_sections {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    {E : Set (ExposureOutcome ι sites)} (hE : MeasurableSet E) :
    finiteExposureLaw sites exterior tile q hq c hcap E =
      ∫⁻ x : sites → Pairing,
        ((nominationsLaw tile q c (fill sites exterior x) (hcap x)).prod (clockLaw ι))
          (Prod.mk x ⁻¹' E) ∂(Measure.pi fun _ : sites ↦ pairingLaw q hq) := by
  rw [finiteExposureLaw, Measure.bind_apply hE (measurable_of_finite _).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE]

private theorem exposureAux_measure_local {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (aux : Finset (ι ⊕ (ι ⊕ ι))) (E : Set (∀ i : aux, ExposureAuxType ι i))
    (hE : MeasurableSet E) :
    ((nominationsLaw tile q c ω hcap).prod (clockLaw ι))
      {a | (fun i : aux ↦ (MeasurableEquiv.sumPiEquivProdPi
        (ExposureAuxType ι)).symm a i) ∈ E} =
      (Measure.pi fun i : aux ↦ exposureAuxFactor tile q c ω hcap i) E := by
  simpa [Set.iInter_const] using exposureAux_measure_local_inter tile q c ω hcap (fun _ : Unit ↦ aux)
    (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim) (fun _ ↦ E) (fun _ ↦ hE)

private theorem exposureAuxFactor_congr {ι : Type*} (tile : ι → NominationTile)
    (q : ℝ) (c : ℝ≥0∞) (ω ω' : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (hcap' : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω' y) ≤ 1)
    (k : ι ⊕ (ι ⊕ ι))
    (h : ∀ i, k = .inl i → ∀ y ∈ (tile i).sites, ω y = ω' y) :
    exposureAuxFactor tile q c ω hcap k = exposureAuxFactor tile q c ω' hcap' k := by
  cases k with
  | inr => rfl
  | inl i =>
    simp only [exposureAuxFactor]
    congr 1
    ext n
    simp only [NominationTile.law_apply]
    exact (tile i).mass_congr_on_sites q c ω ω' (h i rfl) n

set_option maxHeartbeats 1500000 in
/-- Actual finite exposure events are independent when their field and
auxiliary blocks are disjoint and each block contains the tiles read by
its nomination coordinates. This criterion permits a test to use its
whole local field, all its local clocks, and all its local nominations. -/
theorem finiteExposureLaw_measure_local_inter {ι W : Type*} [Fintype ι] [Fintype W]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (physical : W → Finset sites) (aux : W → Finset (ι ⊕ (ι ⊕ ι)))
    (hphys : Pairwise fun j k ↦ Disjoint (physical j) (physical k))
    (haux : Pairwise fun j k ↦ Disjoint (aux j) (aux k))
    (htile : ∀ j i, Sum.inl i ∈ aux j → ∀ y ∈ (tile i).sites,
      ∃ v ∈ physical j, (v : Vertex) = y)
    (E : ∀ j, (physical j → Pairing) → Set (∀ i : aux j, ExposureAuxType ι i))
    (hE : ∀ j x, MeasurableSet (E j x)) :
    finiteExposureLaw sites exterior tile q hq c hcap
        (⋂ j, localExposureEvent (physical j) (aux j) (E j)) =
      ∏ j, finiteExposureLaw sites exterior tile q hq c hcap
        (localExposureEvent (physical j) (aux j) (E j)) := by
  classical
  let μ := Measure.pi fun _ : sites ↦ pairingLaw q hq
  let R := fun (x : sites → Pairing) (j : W) (y : physical j) ↦ x y
  let extFill := fun (j : W) (x : physical j → Pairing) (y : sites) ↦
    if h : y ∈ physical j then x ⟨y, h⟩ else Pairing.straight
  let p := fun (j : W) (z : physical j → Pairing) ↦
    (Measure.pi fun i : aux j ↦ exposureAuxFactor tile q c
      (fill sites exterior (extFill j z)) (hcap (extFill j z)) i) (E j z)
  have hprob (x : sites → Pairing) (j : W) :
      (Measure.pi fun i : aux j ↦ exposureAuxFactor tile q c (fill sites exterior x) (hcap x) i)
        (E j (R x j)) = p j (R x j) := by
    change _ = (Measure.pi fun i : aux j ↦ exposureAuxFactor tile q c
      (fill sites exterior (extFill j (R x j))) (hcap (extFill j (R x j))) i) (E j (R x j))
    congr 2
    funext k
    apply exposureAuxFactor_congr
    intro i hi y hy
    obtain ⟨v, hv, rfl⟩ := htile j i (hi ▸ k.property) y hy
    simp [fill, R, extFill, hv, v.property]
  have hmeas (j : W) : MeasurableSet (localExposureEvent (physical j) (aux j) (E j)) :=
    measurableSet_localExposureEvent _ _ _ (hE j)
  have hsingle (j : W) :
      finiteExposureLaw sites exterior tile q hq c hcap
          (localExposureEvent (physical j) (aux j) (E j)) =
        ∫⁻ x, p j (R x j) ∂μ := by
    rw [finiteExposureLaw_apply_sections _ _ _ _ _ _ _ (hmeas j)]
    apply lintegral_congr
    intro x
    exact (exposureAux_measure_local tile q c _ (hcap x) (aux j)
      (E j (R x j)) (hE j _)).trans (hprob x j)
  have hjoint : finiteExposureLaw sites exterior tile q hq c hcap
      (⋂ j, localExposureEvent (physical j) (aux j) (E j)) = ∫⁻ x, ∏ j, p j (R x j) ∂μ := by
    rw [finiteExposureLaw_apply_sections _ _ _ _ _ _ _ (MeasurableSet.iInter hmeas)]
    apply lintegral_congr
    intro x
    rw [Set.preimage_iInter]
    exact (exposureAux_measure_local_inter tile q c _ (hcap x) aux haux
      (fun j ↦ E j (R x j)) (fun j ↦ hE j _)).trans
      (Finset.prod_congr rfl fun j _ ↦ hprob x j)
  let ν := Measure.pi fun j ↦ Measure.pi (fun _ : physical j ↦ pairingLaw q hq)
  have hR : Measurable R := Measurable.of_eval fun _ ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hmap : μ.map R = ν := pi_map_blockRestrictions _ _ hphys
  have hpmeas (j : W) : Measurable (fun z : ∀ j, physical j → Pairing ↦ p j (z j)) :=
    (measurable_of_finite (p j)).comp (measurable_pi_apply j)
  have hpind : iIndepFun (fun j (z : ∀ j, physical j → Pairing) ↦ p j (z j)) ν :=
    iIndepFun_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hmap_single (j : W) :
      (∫⁻ x, p j (R x j) ∂μ) = ∫⁻ z, p j (z j) ∂ν := by
    rw [← hmap]
    exact (lintegral_map (hpmeas j) hR).symm
  calc
    _ = ∫⁻ x, ∏ j, p j (R x j) ∂μ := hjoint
    _ = ∫⁻ z, ∏ j, p j (z j) ∂ν := by
      rw [← hmap]
      exact (lintegral_map (Finset.univ.measurable_prod fun j _ ↦ hpmeas j) hR).symm
    _ = ∏ j, ∫⁻ z, p j (z j) ∂ν :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hpind hpmeas
    _ = _ := Finset.prod_congr rfl fun j _ ↦ ((hsingle j).trans (hmap_single j)).symm

/-- The nomination, lifetime, and auxiliary mark of one potential center
have the same spatial location. -/
def exposureAuxCenter {ι : Type*} (center : ι → Vertex) : ι ⊕ (ι ⊕ ι) → Vertex
  | .inl i | .inr (.inl i) | .inr (.inr i) => center i

set_option maxHeartbeats 650000 in
/-- Connected-cell exceptional probability under the actual joint law,
using the physical and auxiliary radius-ten neighborhoods and a
one-cell failure estimate. -/
theorem finiteExposureLaw_badConnectedCellEvent_tail {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (center : ι → Vertex) (origin : Vertex) {step : ℕ} (ht : 0 < step)
    (physical : Vertex → Finset sites) (aux : Vertex → Finset (ι ⊕ (ι ⊕ ι)))
    (hphys : ∀ j (v : sites), v ∈ physical j →
      (v : Vertex) ∈ square (entranceCellCenter origin step j) (10 * step))
    (haux : ∀ j i, i ∈ aux j →
      exposureAuxCenter center i ∈ square (entranceCellCenter origin step j) (10 * step))
    (htile : ∀ j i, Sum.inl i ∈ aux j → ∀ y ∈ (tile i).sites,
      ∃ v ∈ physical j, (v : Vertex) = y)
    (E : ∀ j, (physical j → Pairing) → Set (∀ i : aux j, ExposureAuxType ι i))
    (hE : ∀ j x, MeasurableSet (E j x)) (domain : Finset Vertex) (m : ℕ)
    (hfail : ∀ j ∈ domain, finiteExposureLaw sites exterior tile q hq c hcap
      (localExposureEvent (physical j) (aux j) (E j)) ≤ ((324 : ℝ≥0∞)⁻¹) ^ 882) :
    finiteExposureLaw sites exterior tile q hq c hcap
      (⋃ n : ℕ, badConnectedCellEvent (fun j ↦
        localExposureEvent (physical j) (aux j) (E j)) domain (882 + m + n)) ≤
      (domain.card : ℝ≥0∞) * 162 ^ 882 * (2 : ℝ≥0∞)⁻¹ ^ m * 2 := by
  apply measure_badConnectedCellEvent_tail
  intro color b hsub hcolor
  have hd (j k : b) (h : j ≠ k) :
      Disjoint (square (entranceCellCenter origin step j) (10 * step))
        (square (entranceCellCenter origin step k) (10 * step)) :=
    entranceCellColor_disjoint ht ((hcolor j j.property).trans (hcolor k k.property).symm)
      (fun he ↦ h (Subtype.ext he))
  have hdp : Pairwise fun j k : b ↦ Disjoint (physical j) (physical k) := by
    intro j k hjk
    exact Finset.disjoint_left.mpr fun v hv hv' ↦
      Finset.disjoint_left.mp (hd j k hjk) (hphys j v hv) (hphys k v hv')
  have hda : Pairwise fun j k : b ↦ Disjoint (aux j) (aux k) := by
    intro j k hjk
    exact Finset.disjoint_left.mpr fun i hi hi' ↦
      Finset.disjoint_left.mp (hd j k hjk) (haux j i hi) (haux k i hi')
  have hset : (⋂ j ∈ b, localExposureEvent (physical j) (aux j) (E j)) =
      ⋂ j : b, localExposureEvent (physical j) (aux j) (E j) := by ext; simp
  rw [hset, finiteExposureLaw_measure_local_inter sites exterior tile q hq c hcap
    (fun j : b ↦ physical j) (fun j : b ↦ aux j) hdp hda (fun j ↦ htile j)
    (fun j ↦ E j) (fun j ↦ hE j)]
  calc
    _ ≤ ∏ _j : b, ((324 : ℝ≥0∞)⁻¹) ^ 882 :=
      Finset.prod_le_prod fun j _ ↦ hfail j (hsub j.property)
    _ = _ := by simp

end Lorentz.Exposure
