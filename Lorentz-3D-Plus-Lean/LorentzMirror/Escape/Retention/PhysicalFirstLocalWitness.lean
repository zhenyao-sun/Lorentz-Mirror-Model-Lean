import LorentzMirror.Escape.Retention.ClippedProbeFirstLocalTest
import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import LorentzMirror.Escape.Retention.DisjointWitnessEventProduct
import LorentzMirror.Moments.SupersetExpansion

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory LorentzMirror.Moments.CutVolume
open scoped Classical Topology ENNReal BigOperators ProbabilityTheory

local instance (p : ℝ) : NeZero (box p) := ⟨by
  obtain ⟨n,hn⟩ := odd_box p
  omega⟩

variable {d : ℕ}

/-- The exact row-cap and trail-cap part of the local bad-cell test,
with trails confined to the physical clipped triple. -/
noncomputable def physicalFirstLocalFailure (ambient : Finset (Site d)) (origin cell : Site d)
    (p : ℝ) : Set (Site d → Bool × Matching d) :=
  let B := box p
  let corner : Site d := fun i => origin i+(B:ℤ)*cell i
  let triple := clippedTripleCell ambient origin B cell
  {η | (∃ row : CellLine d B, 2*p*(B:ℝ) <
          ((Finset.univ.filter fun k : Fin B => (η (row.site corner k)).1).card:ℝ)) ∨
    (∃ m ≤ B, ∃ trail : LinkedBondTrail d m,
      (∀ t, (trail.state t).1 ∈ triple) ∧
      trailEncounterConstant d*p*(B:ℝ) < ((trail.markedTimes η m).card:ℝ) ∧
      ∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
        (trail.state t.succ).2 = (trail.state t.castSucc).2)}

/-- The first actual local failure depends only on flags in its
own clipped triple, once the proposed full central cell is in range. -/
theorem physicalFirstLocalFailure_congr (ambient : Finset (Site d)) (origin cell : Site d)
    (p : ℝ) {η ξ : Site d → Bool × Matching d}
    (hcell : cellSites (fun i => origin i+((box p:ℕ):ℤ)*cell i) (box p) ⊆ ambient)
    (ha : ∀ x ∈ clippedTripleCell ambient origin (box p) cell, (η x).1 = (ξ x).1) :
    η ∈ physicalFirstLocalFailure ambient origin cell p ↔
      ξ ∈ physicalFirstLocalFailure ambient origin cell p := by
  let B := box p
  let corner : Site d := fun i => origin i+(B:ℤ)*cell i
  let triple := clippedTripleCell ambient origin B cell
  have ht : ∀ row : CellLine d B, ∀ k : Fin B, row.site corner k ∈ triple := by
    intro row k
    have hx := row.site_mem_cell corner k
    refine Finset.mem_inter.mpr ⟨mem_cellSites_iff_coordinates.mpr ?_,hcell hx⟩
    intro i
    have h := (mem_cellSites_iff_coordinates.mp hx) i
    dsimp [corner] at h
    push_cast
    constructor <;> nlinarith only [h.1,h.2,Nat.cast_nonneg (α := ℤ) B]
  have hr (row : CellLine d B) :
      (Finset.univ.filter fun k : Fin B => (η (row.site corner k)).1) =
        (Finset.univ.filter fun k : Fin B => (ξ (row.site corner k)).1) := by
    ext k
    simp [ha _ (ht row k)]
  have htrail {m : ℕ} (trail : LinkedBondTrail d m) (hin : ∀ t, (trail.state t).1 ∈ triple) :
      trail.markedTimes η m = trail.markedTimes ξ m := by
    ext t
    simp [LinkedBondTrail.markedTimes,ha _ (hin t.succ)]
  have hb {m : ℕ} (trail : LinkedBondTrail d m) (hin : ∀ t, (trail.state t).1 ∈ triple) :
      (∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
        (trail.state t.succ).2 = (trail.state t.castSucc).2) ↔
      (∀ t : Fin m, (ξ (trail.state t.succ).1).1 = false →
        (trail.state t.succ).2 = (trail.state t.castSucc).2) := by
    exact forall_congr' fun t => by rw [ha _ (hin t.succ)]
  unfold physicalFirstLocalFailure
  simp only [Set.mem_ofPred_eq]
  apply or_congr
  · exact exists_congr fun row => by rw [hr row]
  · exact exists_congr fun m => and_congr_right fun _ => exists_congr fun trail =>
      and_congr_right fun h => by rw [htrail trail h,hb trail h]

/-- The first actual local failure has the uniform original-mass
tail. Both row families and initial directed bonds are enumerated
within the capacities of the physical triple cell. -/
theorem measure_physicalFirstLocalFailure_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (ambient : Finset (Site d)) (origin cell : Site d),
      markedEnvironmentLaw d p (physicalFirstLocalFailure ambient origin cell p) ≤
        ENNReal.ofReal (Real.exp (-p*(box p:ℝ)/24)) := by
  filter_upwards [measure_firstLocalTest_failure_eventually d hd]
    with p hp ambient origin cell
  let B := box p
  let corner : Site d := fun i => origin i+(B:ℤ)*cell i
  let triple := clippedTripleCell ambient origin B cell
  let line (L : CellLine d B) := Finset.univ.image (L.site corner)
  let rows := (Finset.univ : Finset (CellLine d B)).image line
  let starts := triple ×ˢ (Finset.univ : Finset (Port d))
  have hB : 0 < B := NeZero.pos B
  have hline (L : CellLine d B) : (line L).card = B := by
    unfold line
    rw [Finset.card_image_of_injective _ (L.site_injective corner),Finset.card_univ,Fintype.card_fin]
  have hrows : ∀ row ∈ rows, row.card ≤ B := by
    rintro _ h
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp h
    exact (hline L).le
  have hrowsCap : rows.card ≤ 2*d*(3*B)^d := by
    have hc := Finset.card_image_le (s := (Finset.univ : Finset (CellLine d B))) (f := line)
    rw [Finset.card_univ,card_cellLine (by omega)] at hc
    have he : B^(d-1) ≤ (3*B)^d :=
      (Nat.pow_le_pow_right hB (by omega)).trans (Nat.pow_le_pow_left (by omega) d)
    exact hc.trans ((Nat.mul_le_mul_left d he).trans (Nat.mul_le_mul_right _ (by omega)))
  have ht : triple.card ≤ (3*B)^d := by
    refine (Finset.card_le_card (show triple ⊆ cellSites (fun i => origin i+(B:ℤ)*(cell i-1)) (3*B)
      from Finset.inter_subset_left)).trans ?_
    unfold cellSites
    exact Finset.card_image_le.trans_eq (by simp)
  have hstarts : starts.card ≤ 2*d*(3*B)^d := by
    simp only [starts,Finset.card_product,Finset.card_univ]
    rw [show Fintype.card (Port d) = 2*d by simp [Port,mul_comm],mul_comm]
    exact Nat.mul_le_mul_left _ ht
  refine (measure_mono ?_).trans (hp rows starts hrows hrowsCap hstarts)
  rintro η (⟨row,hrow⟩ | ⟨m,hm,trail,hin,hcount,hblank⟩)
  · refine Or.inl ⟨line row,Finset.mem_image.mpr ⟨row,Finset.mem_univ _,rfl⟩,?_⟩
    have hh : (line row).filter (fun x => (η x).1 = true) =
        (Finset.univ.filter fun k : Fin B => (η (row.site corner k)).1 = true).image
          (row.site corner) := by
      ext x
      simp only [line,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨t,rfl⟩,ht⟩
        exact ⟨t,ht,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,rfl⟩,ht⟩
    rwa [hh,Finset.card_image_of_injective _ (row.site_injective corner)]
  · exact Or.inr ⟨m,hm.trans (Nat.le_succ _),trail,
      Finset.mem_product.mpr ⟨hin 0,Finset.mem_univ _⟩,hcount,hblank⟩


/-- First-test exceptions on prescribed disjoint clipped triples
multiply under the original marked field. There is no conditioning
on activity or on the routes whose witnesses select the triples. -/
theorem measure_simultaneousFirstLocalFailures_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {I : Type} [Fintype I],
      ∀ (ambient : Finset (Site d)) (origin : Site d) (cell : I → Site d),
      (∀ j, cellSites (fun i => origin i+((box p:ℕ):ℤ)*cell j i) (box p) ⊆ ambient) →
      Pairwise (fun i j => Disjoint (clippedTripleCell ambient origin (box p) (cell i))
        (clippedTripleCell ambient origin (box p) (cell j))) →
      markedEnvironmentLaw d p (⋂ j, physicalFirstLocalFailure ambient origin (cell j) p) ≤
        ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*p*(box p:ℝ)/24)) := by
  filter_upwards [measure_physicalFirstLocalFailure_eventually d hd]
    with p hp I inst ambient origin cell hcell hdis
  let block (j : I) := clippedTripleCell ambient origin (box p) (cell j)
  let flag (x : Site d) (η : Site d → Bool × Matching d) := (η x).1
  let extend (j : I) (f : block j → Bool) (x : Site d) : Bool × Matching d :=
    (if h : x ∈ block j then f ⟨x,h⟩ else false,Matching.straight d)
  let event (j : I) := (extend j) ⁻¹' physicalFirstLocalFailure ambient origin (cell j) p
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by
    unfold μ markedEnvironmentLaw
    infer_instance
  have hi : iIndepFun flag μ :=
    iIndepFun_infinitePi (P := fun _ : Site d => markedSiteLaw d p) (X := fun _ => Prod.fst)
      (fun _ => measurable_fst)
  have he (j : I) :
      (fun η => (block j).restrict (fun x => flag x η)) ⁻¹' event j =
        physicalFirstLocalFailure ambient origin (cell j) p := by
    ext η
    apply physicalFirstLocalFailure_congr ambient origin (cell j) p (hcell j)
    intro x hx
    change (extend j ((block j).restrict (fun x => flag x η)) x).1 = (η x).1
    change x ∈ block j at hx
    simp [extend,hx,flag,Finset.restrict_def]
  have hprod := measure_disjoint_block_restrictions μ flag hi
    (fun x => measurable_fst.comp (measurable_pi_apply x))
    block hdis event (Finset.univ : Finset I)
  simp_rw [he] at hprod
  simp only [Finset.mem_univ,Set.iInter_true] at hprod
  rw [hprod]
  calc
    _ ≤ ∏ _ : I, ENNReal.ofReal (Real.exp (-p*(box p:ℝ)/24)) :=
      Finset.prod_le_prod' fun j _ => hp ambient origin (cell j)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
      congr 2
      ring

end LorentzMirror.Retention.ClippedProbeScale
