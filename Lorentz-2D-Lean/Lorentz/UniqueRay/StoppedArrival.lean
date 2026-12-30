module

public import Lorentz.UniqueRay.HalfPlane

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped ENNReal

/-- The incoming dart, the arrival time and the prescribed finite pattern
visited by the exploration, including kernel-independent initial reads. -/
abbrev ArrivalKey := ℕ × Dart × Finset (Vertex × Pairing)

noncomputable def arrivalKey (ω : Config) (root : Dart) (extra : Finset Vertex) (n : ℕ) :
    ArrivalKey :=
  (n, (successor ω)^[n] root,
    (arrivalReadSites ω root n ∪ extra).image fun x ↦ (x, ω x))

def arrivalFiber (root : Dart) (inside extra : Finset Vertex) (key : ArrivalKey) : Set Config :=
  {ω | FirstArrival ω root inside key.1 ∧ arrivalKey ω root extra key.1 = key}

theorem firstArrival_unique {ω : Config} {root : Dart} {inside : Finset Vertex} {n m : ℕ}
    (hn : FirstArrival ω root inside n) (hm : FirstArrival ω root inside m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hn.1 (hm.2 n h)).elim
  · exact h
  · exact (hm.1 (hn.2 m h)).elim

theorem arrivalFiber_eq_cylinder {ω : Config} {root : Dart} {inside extra : Finset Vertex}
    {n : ℕ} (h : FirstArrival ω root inside n) :
    arrivalFiber root inside extra (arrivalKey ω root extra n) =
      patternCylinder (arrivalReadSites ω root n ∪ extra) ω := by
  ext ω'
  change (FirstArrival ω' root inside n ∧ arrivalKey ω' root extra n = arrivalKey ω root extra n) ↔ _
  constructor
  · rintro ⟨_, hkey⟩ x hx
    have hpair := congrArg (fun k : ArrivalKey ↦ k.2.2) hkey
    have hmem : (x, ω x) ∈ (arrivalReadSites ω' root n ∪ extra).image (fun y ↦ (y, ω' y)) := by
      rw [show (arrivalReadSites ω' root n ∪ extra).image (fun y ↦ (y, ω' y)) =
          (arrivalReadSites ω root n ∪ extra).image (fun y ↦ (y, ω y)) from hpair]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
    have hyx : y = x := congrArg Prod.fst hy
    subst y
    exact congrArg Prod.snd hy
  · intro hω
    obtain ⟨harrive, hd, hreads⟩ := h.replay fun x hx ↦ (hω x (Finset.mem_union_left extra hx)).symm
    refine ⟨harrive, ?_⟩
    simp only [arrivalKey, Prod.mk.injEq, true_and, hd, hreads]
    apply Finset.image_congr
    intro x hx
    exact Prod.ext rfl (hω x hx)

theorem measurableSet_arrivalFiber (root : Dart) (inside extra : Finset Vertex)
    (key : ArrivalKey) : MeasurableSet (arrivalFiber root inside extra key) := by
  by_cases h : (arrivalFiber root inside extra key).Nonempty
  · obtain ⟨ω, hω, hkey⟩ := h
    rw [← hkey, arrivalFiber_eq_cylinder hω]
    exact measurableSet_patternCylinder _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact MeasurableSet.empty

theorem pairwise_disjoint_arrivalFiber (root : Dart) (inside extra : Finset Vertex) :
    Pairwise (fun a b ↦ Disjoint (arrivalFiber root inside extra a)
      (arrivalFiber root inside extra b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro ω ⟨ha, ah⟩ ⟨hb, bh⟩
  have he := firstArrival_unique ha hb
  rw [he] at ah
  exact hab (ah.symm.trans bh)

theorem iUnion_arrivalFiber (root : Dart) (inside extra : Finset Vertex) :
    (⋃ key : ArrivalKey, arrivalFiber root inside extra key) =
      {ω | ∃ n, FirstArrival ω root inside n} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨key, h, _⟩
    exact ⟨key.1, h⟩
  · rintro ⟨n, h⟩
    exact ⟨arrivalKey ω root extra n, h, rfl⟩

def arrivalHit (root : Dart) (inside : Finset Vertex) : Set Config :=
  {ω | ∃ n, FirstArrival ω root inside n}

def stoppedTest (root : Dart) (inside extra : Finset Vertex)
    (test : ArrivalKey → Set Config) : Set Config :=
  ⋃ key, arrivalFiber root inside extra key ∩ test key

theorem measurableSet_stoppedTest (root : Dart) (inside extra : Finset Vertex)
    {test : ArrivalKey → Set Config} (htest : ∀ key, MeasurableSet (test key)) :
    MeasurableSet (stoppedTest root inside extra test) :=
  MeasurableSet.iUnion fun key ↦ (measurableSet_arrivalFiber root inside extra key).inter (htest key)

/-- Sum bounds over the disjoint countable stopped records. The initial
observation event is intersected with every record. -/
theorem measure_stoppedTest_bounds (μ : Measure Config) (root : Dart) (inside extra : Finset Vertex)
    {A : Set Config} (hA : MeasurableSet A)
    {test : ArrivalKey → Set Config} (htest : ∀ key, MeasurableSet (test key))
    {lo hi : ℝ≥0∞}
    (hlo : ∀ key, μ (A ∩ arrivalFiber root inside extra key) * lo ≤
      μ ((A ∩ arrivalFiber root inside extra key) ∩ test key))
    (hhi : ∀ key, μ ((A ∩ arrivalFiber root inside extra key) ∩ test key) ≤
      μ (A ∩ arrivalFiber root inside extra key) * hi) :
    μ (A ∩ arrivalHit root inside) * lo ≤ μ (A ∩ stoppedTest root inside extra test) ∧
      μ (A ∩ stoppedTest root inside extra test) ≤ μ (A ∩ arrivalHit root inside) * hi := by
  let fiber (key : ArrivalKey) := A ∩ arrivalFiber root inside extra key
  let event (key : ArrivalKey) := fiber key ∩ test key
  have hdis : Pairwise fun k l ↦ Disjoint (fiber k) (fiber l) :=
    fun _ _ h ↦ (pairwise_disjoint_arrivalFiber root inside extra h).mono
      Set.inter_subset_right Set.inter_subset_right
  have hdis' : Pairwise fun k l ↦ Disjoint (event k) (event l) :=
    fun _ _ h ↦ (hdis h).mono Set.inter_subset_left Set.inter_subset_left
  have hf : μ (A ∩ arrivalHit root inside) = ∑' k, μ (fiber k) := by
    rw [arrivalHit, ← iUnion_arrivalFiber root inside extra, Set.inter_iUnion]
    exact measure_iUnion hdis fun k ↦ hA.inter (measurableSet_arrivalFiber root inside extra k)
  have he : μ (A ∩ stoppedTest root inside extra test) = ∑' k, μ (event k) := by
    rw [stoppedTest, Set.inter_iUnion]
    simp_rw [← Set.inter_assoc]
    exact measure_iUnion hdis' fun k ↦
      (hA.inter (measurableSet_arrivalFiber root inside extra k)).inter (htest k)
  rw [hf, he, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  exact ⟨ENNReal.tsum_le_tsum hlo, ENNReal.tsum_le_tsum hhi⟩

end Lorentz.UniqueRay
