module

public import Lorentz.Transport.PreclockCircuitCount
public import Lorentz.Transport.ContactCatalog
public import Lorentz.CollisionRankProbability

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Function
open scoped Classical ENNReal

/-- Localized catalog on the original global supporting-line grid.
Its physical window need not be centered at the grid origin. -/
def localTransportCatalog (extrema : Finset Vertex) (v : ℕ) : Finset TransportCatalogKey :=
  (Finset.univ ×ˢ extrema).image fun p ↦ transportCatalogKey v p.1 p.2

private theorem ediv_near_int {x c : ℤ} {s : ℕ} (hs : 0 < s) (B : ℕ)
    (hl : c - (B : ℤ)*s ≤ x) (hu : x ≤ c + (B : ℤ)*s) :
    c / (s : ℤ) - B ≤ x / (s : ℤ) ∧ x / (s : ℤ) ≤ c / (s : ℤ) + B := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hLo := Int.ediv_le_ediv hs' hl
  have hHi := Int.ediv_le_ediv hs' hu
  rw [Int.sub_mul_ediv_right _ _ hs'.ne'] at hLo
  rw [Int.add_mul_ediv_right _ _ hs'.ne'] at hHi
  exact ⟨hLo,hHi⟩

/-- The number of supporting templates in a local box depends on its
side measured in route units, with no dependence on its translation. -/
theorem localTransportCatalog_card_le (extrema : Finset Vertex) (c : Vertex) (r v B : ℕ)
    (hv : 530 ≤ v) (hbox : extrema ⊆ square c r)
    (hroom : r ≤ transportRouteUnit v 0 * B) :
    (localTransportCatalog extrema v).card ≤ 256 * (2*B+1)^2 := by
  classical
  let cells (k : Fin 256) :=
    let t := transportRouteUnit v k
    let a := externalLineIndex (-c.2) t
    let b := supportingTangentIndex c.1 t
    Finset.Icc (a-B) (a+B) ×ˢ Finset.Icc (b-B) (b+B)
  let slots := Finset.univ.sigma cells
  let toSlots (x : TransportCatalogKey) := (⟨x.1,x.2⟩ : Σ _ : Fin 256, ℤ × ℤ)
  have hinj : Function.Injective toSlots := by
    intro p q he
    exact Prod.ext (congrArg Sigma.fst he) ((Sigma.mk.inj_iff.mp he).2.eq)
  have hmaps : Set.MapsTo toSlots (localTransportCatalog extrema v) slots := by
    intro key hkey
    obtain ⟨⟨k,x⟩,hx,rfl⟩ := Finset.mem_image.mp hkey
    have hX := (mem_square _ _ _).mp (hbox (Finset.mem_product.mp hx).2)
    change c.1 - (r : ℤ) ≤ x.1 ∧ x.1 ≤ c.1 + (r : ℤ) ∧
      c.2 - (r : ℤ) ≤ x.2 ∧ x.2 ≤ c.2 + (r : ℤ) at hX
    let t := transportRouteUnit v k
    have ht : 0 < t := by unfold t transportRouteUnit; positivity
    have hU : transportRouteUnit v 0 ≤ t := by
      unfold t
      rw [transportRouteUnit_eq v 0 hv,transportRouteUnit_eq v k hv]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hh : (r : ℤ) ≤ (B : ℤ)*t := by
      exact_mod_cast ((hroom.trans (Nat.mul_le_mul_right B hU)).trans_eq (Nat.mul_comm _ _))
    have hy := ediv_near_int ht B (show -c.2 - (B : ℤ)*t ≤ -x.2 by omega)
      (show -x.2 ≤ -c.2 + (B : ℤ)*t by omega)
    have hx := ediv_near_int ht B (show c.1 - (B : ℤ)*t ≤ x.1 by omega)
      (show x.1 ≤ c.1 + (B : ℤ)*t by omega)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_Icc.mpr
      change (-c.2)/(t : ℤ) + 2 - (B : ℤ) ≤ (-x.2)/(t : ℤ) + 2 ∧
        (-x.2)/(t : ℤ) + 2 ≤ (-c.2)/(t : ℤ) + 2 + (B : ℤ)
      exact ⟨by omega,by omega⟩
    · exact Finset.mem_Icc.mpr hx
  apply (Finset.card_le_card_of_injOn toSlots hmaps hinj.injOn).trans_eq
  rw [Finset.card_sigma]
  have hc (k : Fin 256) : (cells k).card = (2*B+1)^2 := by
    simp only [cells,Finset.card_product,Int.card_Icc]
    have he (x : ℤ) : (x+(B : ℤ)+1-(x-(B : ℤ))).toNat = 2*B+1 := by omega
    rw [he,he,pow_two]
  simp [hc]

private theorem pointRadius_sup_dist (x y : Point) : pointRadius x y = dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  unfold pointRadius
  rw [abs_sub_comm y.1,abs_sub_comm y.2]

theorem lowerReturnTrace_head_mem_tubeBox {cut : Finset Vertex} {ω : Config}
    (near : Vertex) {s : ℕ} (hs : 0 < s)
    {stub : CutStub cut} (hst : stub ∈ lowerReturnStarts cut near s ω)
    {e : Dart} (he : e ∈ stub.trace ω) : e.head ∈ square near (9*s) := by
  have ht := (lowerReturnSupply cut near s ω).tube ⟨stub,hst⟩ e he
  have hRad := (roundedReturn_vertex_radius hs ht
    (show e.head = e.tail ∨ e.head = e.head from Or.inr rfl)).2
  apply vertex_mem_square_of_dist
  rw [pointRadius_sup_dist] at hRad
  push_cast
  linarith only [hRad,show (0 : ℝ) ≤ s from Nat.cast_nonneg _]

/-- The global stopped return test is already measurable on a local
fixed box. A successful trace reads only the physical bonds in its
support tube, and replay proves the converse in the other field. -/
theorem lowerReturnTrace_eq_of_tube_agree {cut : Finset Vertex} {ω η : Config}
    (near : Vertex) {s : ℕ} (hs : 0 < s) (hagree : ∀ x ∈ square near (9*s), ω x = η x)
    {stub : CutStub cut} (hst : stub ∈ lowerReturnStarts cut near s ω) :
    stub.trace ω = stub.trace η := by
  apply stub.trace_eq_of_agree_on_reads
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hidx := Finset.mem_range.mp hi
  let e := (successor ω)^[i] stub.dart
  have he : e ∈ stub.trace ω := by
    unfold CutStub.trace
    exact List.mem_ofFn.mpr ⟨⟨i,by omega⟩,rfl⟩
  exact hagree _ (lowerReturnTrace_head_mem_tubeBox near hs hst he)

theorem lowerReturnStarts_eq_of_tube_agree {cut : Finset Vertex} {ω η : Config}
    (near : Vertex) {s : ℕ} (hs : 0 < s) (hagree : ∀ x ∈ square near (9*s), ω x = η x) :
    lowerReturnStarts cut near s ω = lowerReturnStarts cut near s η := by
  classical
  have hSub {a b : Config} (h : ∀ x ∈ square near (9*s), a x = b x) :
      lowerReturnStarts cut near s a ⊆ lowerReturnStarts cut near s b := by
    intro w hw
    have hh := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lowerReturnTrace_eq_of_tube_agree near hs h hw) ▸ hh⟩
  exact Finset.Subset.antisymm (hSub hagree) (hSub fun x hx ↦ (hagree x hx).symm)

/-- A bad return catalog depends only on the union of its local tube
boxes, even if its supporting cut has a much larger boundary. -/
theorem badLocalTransportReturns_congr (extrema : Finset Vertex) (r v m : ℕ)
    {ω η : Config}
    (hagree : ∀ k : Fin 256, ∀ x ∈ extrema, ∀ y ∈ square x (9 * transportRouteUnit v k), ω y = η y) :
    (∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ω).card < m) ↔
    (∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) η).card < m) := by
  apply exists_congr
  intro k
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [lowerReturnStarts_eq_of_tube_agree x (by unfold transportRouteUnit; positivity) (hagree k x hx)]


/-- Every local rounded template inherits the actual uniform axial
return mean. Counting translated cells on the fixed global lattice gives
the union tail for this local part of the physical transport window. -/
theorem exists_localTransportCatalog_return_tail (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      ∀ (extrema : Finset Vertex) (r v : ℕ), extrema ⊆ square 0 r → K ≤ κ q hq v →
        ∃ m : ℕ, (ζ/4) * κ q hq v ≤ m ∧
          (iidLaw q hq).real {ω | ∃ k : Fin 256, ∃ x ∈ extrema,
            (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
              (transportRouteUnit v k) ω).card < m} ≤
            ((localTransportCatalog extrema v).card : ℝ) * Real.exp (-(ζ * κ q hq v)/1536) := by
  classical
  obtain ⟨ζ,K,hζ,hK,hTail⟩ := exists_mesh_catalog_return_tails q hq 530
  refine ⟨ζ,K,hζ,hK,?_⟩
  intro extrema r v hext hKv
  let cat := localTransportCatalog extrema v
  have hrep (key : cat) : ∃ x ∈ extrema, transportCatalogKey v key.val.1 x = key.val := by
    obtain ⟨⟨k,x⟩,hx,heq⟩ := Finset.mem_image.mp key.property
    exact ⟨x,(Finset.mem_product.mp hx).2,(congrArg Prod.fst heq) ▸ heq⟩
  let x (key : cat) := Classical.choose (hrep key)
  let w (key : cat) := transportRouteCatalogIndex v key.val.1
  let cut (key : cat) := transportSupportCut r (x key) (transportRouteUnit v key.val.1)
  obtain ⟨m,hm,hP⟩ := hTail (Finset.univ : Finset cat) v w x cut hKv
    (fun key _ ↦ transportRouteCatalog_gap v key.val.1)
    (fun key _ ↦ lowerUCut_subset_transportSupportCut r _ (by dsimp [w]; positivity)
      (x key) (hext (Classical.choose_spec (hrep key)).1))
    (fun key _ p hp ↦ (Finset.mem_filter.mp hp).2)
  refine ⟨m,hm,?_⟩
  rw [Finset.card_univ,Fintype.card_coe] at hP
  refine (measureReal_mono (fun ω hw ↦ ?_)).trans hP
  obtain ⟨k,y,hy,hy'⟩ := hw
  have hmem : transportCatalogKey v k y ∈ cat :=
    Finset.mem_image.mpr ⟨(k,y),Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  let key : cat := ⟨transportCatalogKey v k y,hmem⟩
  have he : transportCatalogKey v k (x key) = transportCatalogKey v k y :=
    (Classical.choose_spec (hrep key)).2
  have hcounts := transportCatalog_returnCount_eq r v k (x key) y he ω
  exact ⟨key,Finset.mem_univ _,hcounts.trans_lt hy'⟩

/-- The localized return failure keeps the same iid probability under
the actual finite exposure law. Only read vertices inside the fixed
tube boxes have to lie in the sampled domain. -/
theorem finiteExposureLaw_localTransportReturns_eq_iid {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (extrema : Finset Vertex) (r v m : ℕ)
    (hsites : ∀ k : Fin 256, ∀ x ∈ extrema, square x (9 * transportRouteUnit v k) ⊆ sites) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) (fill sites exterior a.1)).card < m} =
    iidLaw q hq {ω | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ω).card < m} := by
  classical
  let E : Set (sites → Pairing) := {a | ∃ k : Fin 256, ∃ x ∈ extrema,
    (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
      (transportRouteUnit v k) (fill sites exterior a)).card < m}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  change finiteExposureLaw sites exterior tile q hq mass hcap (Prod.fst ⁻¹' E) = _
  rw [← Measure.map_apply measurable_fst hE,finiteExposureLaw_physical_marginal,
    Measure.map_apply (Measurable.of_eval (fun x ↦ measurable_pi_apply x.val)) hE]
  congr 1
  ext ω
  exact badLocalTransportReturns_congr extrema r v m
    (fun k x hx y hy ↦ by simp [fill,hsites k x hx hy])

/-- A rotation chart reads exactly the inverse images of its local
tube sites in the original physical domain. -/
theorem rotatedConfig_eq_at_of_inverse_agree (turn : ℕ) {ω η : Config} (x : Vertex)
    (h : ω ((rotateVertex.symm^[turn]) x) = η ((rotateVertex.symm^[turn]) x)) :
    (rotateConfig^[turn]) ω x = (rotateConfig^[turn]) η x := by
  induction turn generalizing x with
  | zero => exact h
  | succ turn ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    change Pairing.swapTurns ((rotateConfig^[turn]) ω (rotateVertex.symm x)) =
      Pairing.swapTurns ((rotateConfig^[turn]) η (rotateVertex.symm x))
    apply congrArg Pairing.swapTurns
    apply ih
    simpa only [iterate_succ_apply] using h

theorem measurableSet_localTransportFailure (extrema : Finset Vertex) (r v m : ℕ) :
    MeasurableSet {ω : Config | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ω).card < m} := by
  let V := Finset.univ.biUnion fun k : Fin 256 ↦
    extrema.biUnion fun x ↦ square x (9 * transportRouteUnit v k)
  let E : Set (V → Pairing) := {a | ∃ k : Fin 256, ∃ x ∈ extrema,
    (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
      (transportRouteUnit v k) (fill V (fun _ ↦ .straight) a)).card < m}
  let read (ω : Config) : V → Pairing := fun x ↦ ω x.val
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  have he : read ⁻¹' E = {ω : Config | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ω).card < m} := by
    ext ω
    exact badLocalTransportReturns_congr extrema r v m (fun k x hx y hy ↦ by
      have hmem : y ∈ V := Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨x,hx,hy⟩⟩
      simp [fill,hmem,read])
  rw [← he]
  exact (Measurable.of_eval fun x ↦ measurable_pi_apply x.val) hE

/-- The return catalog in any normal has the same actual finite-exposure
probability as the corresponding unrotated iid catalog. -/
theorem finiteExposureLaw_rotatedLocalTransportReturns_eq_iid {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (extrema : Finset Vertex) (r v m turn : ℕ)
    (hsites : ∀ k : Fin 256, ∀ x ∈ extrema, ∀ y ∈ square x (9 * transportRouteUnit v k),
      (rotateVertex.symm^[turn]) y ∈ sites) :
    finiteExposureLaw sites exterior tile q hq mass hcap {a | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ((rotateConfig^[turn]) (fill sites exterior a.1))).card < m} =
    iidLaw q hq {ω | ∃ k : Fin 256, ∃ x ∈ extrema,
      (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
        (transportRouteUnit v k) ω).card < m} := by
  let E : Set (sites → Pairing) := {a | ∃ k : Fin 256, ∃ x ∈ extrema,
    (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
      (transportRouteUnit v k) ((rotateConfig^[turn]) (fill sites exterior a))).card < m}
  let B : Set Config := {ω | ∃ k : Fin 256, ∃ x ∈ extrema,
    (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v k)) x
      (transportRouteUnit v k) ω).card < m}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  change finiteExposureLaw sites exterior tile q hq mass hcap (Prod.fst ⁻¹' E) = iidLaw q hq B
  rw [← Measure.map_apply measurable_fst hE,finiteExposureLaw_physical_marginal,
    Measure.map_apply (Measurable.of_eval (fun x ↦ measurable_pi_apply x.val)) hE]
  have he : sites.restrict ⁻¹' E = (rotateConfig^[turn]) ⁻¹' B := by
    ext ω
    exact badLocalTransportReturns_congr extrema r v m (fun k x hx y hy ↦
      rotatedConfig_eq_at_of_inverse_agree turn y (by simp [fill,hsites k x hx y hy]))
  rw [he,← Measure.map_apply (measurable_rotateConfig.iterate turn)
    (measurableSet_localTransportFailure extrema r v m),iidLaw_map_rotate_iterate]

end Lorentz.Transport
