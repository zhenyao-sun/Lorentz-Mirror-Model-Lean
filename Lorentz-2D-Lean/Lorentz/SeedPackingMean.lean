module

public import Lorentz.SeedPacking

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory
open scoped BigOperators

private theorem card_le_packing_of_indexed {I : Type*} [Fintype I] (ω : Config)
    (W : Finset Vertex) (region : Set Point) (span : ℝ) (piece : I → List Dart)
    (hw : ∀ i d, d ∈ piece i → d ∈ windowDarts W)
    (ha : ∀ i, TraceSegment.admissible ω region span (piece i))
    (hd : Pairwise fun i j ↦ Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j))) :
    Fintype.card I ≤ packingNumber ω W region span := by
  classical
  let S (i : I) := TraceSegment.support (piece i)
  have hinj : Function.Injective S := by
    intro i j he
    by_contra hne
    obtain ⟨b, hb⟩ := traceSupport_nonempty (ha i).1
    refine Finset.disjoint_left.mp (hd hne) hb ?_
    change b ∈ S j
    rw [← he]
    exact hb
  have hp : PackingFamily ω W region span (Finset.univ.image S) := by
    refine ⟨?_, ?_⟩
    · intro s hs t ht hst
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact hd (fun he ↦ hst (congrArg S he))
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨piece i, hw i, ha i, rfl⟩
  simpa only [Finset.card_image_of_injOn hinj.injOn, Finset.card_univ] using hp.card_le_packingNumber

/-- Every maximal square packing splits into input traces captured by the
fixed seed family and inputs that consume m distinct small packing pieces. -/
theorem squarePacking_le_seed_crossings_add_small_at
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      (∀ a ∈ T, (1 + δ/2) * (seedHeight a.val + 4 * (δ/128)) ≤ seedWidth a.val - 4 * (δ/128)) ∧
      ∀ (c : Vertex) (R r : ℕ), 0 < r → 1 / (r : ℝ) ≤ δ →
        ∀ mesh : ℝ, 0 < mesh → mesh ≤ 1/4 → (3/4 : ℝ) ≤ mesh * r →
        mesh * ((R+1 : ℕ) : ℝ) ≤ 8 → ∀ V : Finset Vertex, square c (R+1) ⊆ V → ∀ (ω : Config),
        m * packingNumber ω (square c (R+1)) (squarePoints c R) r ≤
          m * (∑ a ∈ T, (seedCrossings V (Vertex.toPoint c) mesh
            (δ/128) a.val ω).card) +
          packingNumber ω (square c (R+1)) (squarePoints c (R+1)) ((r : ℝ)/16) := by
  classical
  obtain ⟨T, hshape, hT⟩ := seed_crossings_cover δ hδ (by linarith)
  refine ⟨T, hshape, ?_⟩
  intro c R r hr hmesh mesh hmp hm4 hunit hbox V hWV ω
  let W := square c (R+1)
  let O := Vertex.toPoint c
  let μ := mesh
  let C := ∑ a ∈ T, (seedCrossings V O μ (δ/128) a.val ω).card
  let N := packingNumber ω W (squarePoints c (R+1)) ((r : ℝ)/16)
  obtain ⟨S, hS, hcard⟩ := exists_packingFamily_card ω W (squarePoints c R) r
  have hex (s : S) := hS.2 s.val s.property
  choose l hl ha hs using hex
  let good (s : S) := ∃ u : List Dart, u.Sublist (l s) ∧ LatticeSeedWitness δ W O μ ω u
  let G : Finset S := Finset.univ.filter good
  let B : Finset S := Finset.univ.filter fun s ↦ ¬good s
  have hg (s : G) : ∃ u, u.Sublist (l s.val) ∧ LatticeSeedWitness δ W O μ ω u :=
    (Finset.mem_filter.mp s.property).2
  choose elong hel hseed using hg
  have hd (s t : S) (hne : s ≠ t) : Disjoint (TraceSegment.support (l s)) (TraceSegment.support (l t)) := by
    rw [hs s, hs t]
    exact hS.1 s.property t.property (fun he ↦ hne (Subtype.ext he))
  have hne (s : G) : elong s ≠ [] := by
    obtain ⟨e, _, he, _⟩ := hseed s
    intro hh
    rw [hh] at he
    simp at he
  have hinj : Function.Injective elong := by
    intro s t he
    by_contra hst
    have hd' := (hd s.val t.val (fun h ↦ hst (Subtype.ext h))).mono
      (traceSupport_mono (hel s)) (traceSupport_mono (hel t))
    obtain ⟨bond, hb⟩ := traceSupport_nonempty (hne s)
    exact Finset.disjoint_left.mp hd' hb ((congrArg TraceSegment.support he) ▸ hb)
  let P := (Finset.univ : Finset G).image elong
  have hG : G.card ≤ C := by
    have hPc : P.card = G.card := by
      simp only [P, Finset.card_image_of_injOn hinj.injOn, Finset.card_univ, Fintype.card_coe]
    rw [← hPc]
    apply hT V O μ hmp hm4 ω P
    · intro u hu
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      exact (hseed s).mono_window hWV
    · intro u hu v hv hne
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hd s.val t.val (fun hh ↦ hne (congrArg elong (Subtype.ext hh)))).mono
        (traceSupport_mono (hel s)) (traceSupport_mono (hel t))
  have hb (s : B) :
      ∃ piece : Fin m → List Dart,
        (∀ i, (piece i).Sublist (l s.val) ∧
          TraceSegment.admissible ω (squarePoints c (R+1)) ((r : ℝ)/16) (piece i)) ∧
        Pairwise (fun i j ↦ Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j))) :=
    (packing_trace_seed_or_small_pieces_at δ hδ hδ' m hcount c R r hr hmesh mesh hmp hunit hbox ω (l s.val)
      (hl s.val) (ha s.val)).resolve_left (Finset.mem_filter.mp s.property).2
  choose small hsmall hsep using hb
  have hB : m * B.card ≤ N := by
    let piece (p : B × Fin m) := small p.1 p.2
    have hbnd := card_le_packing_of_indexed ω W _ _ piece
      (fun p d hd ↦ hl p.1.val d ((hsmall p.1 p.2).1.subset hd))
      (fun p ↦ (hsmall p.1 p.2).2) (by
        intro p q hpq
        by_cases he : p.1 = q.1
        · have htail : p.2 ≠ q.2 := fun hh ↦ hpq (Prod.ext he hh)
          change Disjoint (TraceSegment.support (small p.1 p.2))
            (TraceSegment.support (small q.1 q.2))
          rw [← he]
          exact hsep p.1 htail
        · exact (hd p.1.val q.1.val (fun hh ↦ he (Subtype.ext hh))).mono
            (traceSupport_mono (hsmall p.1 p.2).1) (traceSupport_mono (hsmall q.1 q.2).1))
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm, N] using hbnd
  have hsplit : G.card + B.card = S.card := by
    simpa only [G, B, Finset.card_univ, Fintype.card_coe] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) good)
  change m * packingNumber ω W (squarePoints c R) r ≤ m * C + N
  rw [← hcard, ← hsplit, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hG) hB

/-- The equal-radius specialization with mesh `1/r`. -/
theorem squarePacking_le_seed_crossings_add_small
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      (∀ a ∈ T, (1 + δ/2) * (seedHeight a.val + 4 * (δ/128)) ≤ seedWidth a.val - 4 * (δ/128)) ∧
      ∀ (c : Vertex) (r : ℕ), 0 < r → 1 / (r : ℝ) ≤ δ → ∀ (ω : Config),
        m * packingNumber ω (square c (r+1)) (squarePoints c r) r ≤
          m * (∑ a ∈ T, (seedCrossings (square c (r+1)) (Vertex.toPoint c) (1/(r : ℝ))
            (δ/128) a.val ω).card) +
          packingNumber ω (square c (r+1)) (squarePoints c (r+1)) ((r : ℝ)/16) := by
  obtain ⟨T, hshape, hT⟩ := squarePacking_le_seed_crossings_add_small_at δ hδ hδ' m hcount
  refine ⟨T, hshape, ?_⟩
  intro c r hr hmesh ω
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hunit : (3/4 : ℝ) ≤ (1 / (r : ℝ)) * r := by
    rw [div_mul_cancel₀ _ hr'.ne']
    norm_num
  have hbox : (1 / (r : ℝ)) * ((r+1 : ℕ) : ℝ) ≤ 8 := by
    push_cast
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hr').mpr
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact hT c r r hr hmesh (1/(r : ℝ)) (one_div_pos.mpr hr') (hmesh.trans (by linarith)) hunit hbox _ (by rfl) ω

/-- Packing numbers in a finite lattice window are integrable under any finite law. -/
theorem integrable_packingNumber (W : Finset Vertex) (region : Set Point) (span : ℝ)
    (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ (packingNumber ω W region span : ℝ)) μ := by
  let restr (ω : Config) (v : W) := ω v
  have hm : Measurable restr := .of_eval fun v ↦ measurable_pi_apply v.val
  let F (x : W → Pairing) : ℝ := packingNumber (Adaptive.extendFilling W x) W region span
  have hF : Integrable F (μ.map restr) := Integrable.of_finite
  refine (hF.comp_aemeasurable hm.aemeasurable).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (packingNumber (Adaptive.extendFilling W (restr ω)) W region span : ℝ) =
    packingNumber ω W region span
  congr 1
  exact packingNumber_congr (fun v hv ↦ by simp [Adaptive.extendFilling, hv, restr]) _ _

/-- Concrete seed mean lower bound from a large-square packing mean and an
upper bound on the smaller packing in the same enlarged window. -/
theorem exists_seed_crossing_mean_of_squarePacking_at
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hm : 0 < m) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      ∀ (μ : Measure Config) [IsFiniteMeasure μ]
        (c : Vertex) (R r : ℕ), 0 < r → 1 / (r : ℝ) ≤ δ →
        ∀ mesh : ℝ, 0 < mesh → mesh ≤ 1/4 → (3/4 : ℝ) ≤ mesh * r →
        mesh * ((R+1 : ℕ) : ℝ) ≤ 8 → ∀ V : Finset Vertex, square c (R+1) ⊆ V → ∀ (K : ℝ), 0 < K →
        K + (∫ ω, (packingNumber ω (square c (R+1)) (squarePoints c (R+1))
          ((r : ℝ)/16) : ℝ) ∂μ) / m ≤
            ∫ ω, (packingNumber ω (square c (R+1)) (squarePoints c R) r : ℝ) ∂μ →
        ∃ a ∈ T, (1 + δ/2) * (seedHeight a.val + 4 * (δ/128)) ≤ seedWidth a.val - 4 * (δ/128) ∧
          K / T.card ≤ ∫ ω, ((seedCrossings V (Vertex.toPoint c) mesh
            (δ/128) a.val ω).card : ℝ) ∂μ := by
  classical
  obtain ⟨T, hshape, hcover⟩ := squarePacking_le_seed_crossings_add_small_at δ hδ hδ' m hcount
  refine ⟨T, ?_⟩
  intro μ _ c R r hr hmesh mesh hmp hm4 hunit hbox V hWV K hK hlower
  let W := square c (R+1)
  let A (ω : Config) : ℝ := packingNumber ω W (squarePoints c R) r
  let B (ω : Config) : ℝ := packingNumber ω W (squarePoints c (R+1)) ((r : ℝ)/16)
  let C (a : seedDomain δ) (ω : Config) : ℝ :=
    (seedCrossings V (Vertex.toPoint c) mesh (δ/128) a.val ω).card
  have hA : Integrable A μ := integrable_packingNumber _ _ _ μ
  have hB : Integrable B μ := integrable_packingNumber _ _ _ μ
  have hC (a : seedDomain δ) : Integrable (C a) μ := integrable_seedCrossings _ _ _ _ _ μ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpt (ω : Config) : A ω ≤ (∑ a ∈ T, C a ω) + B ω / m := by
    have h : (m : ℝ) * A ω ≤ (m : ℝ) * (∑ a ∈ T, C a ω) + B ω := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, A, B, C, W] using
        (Nat.cast_le.mpr (hcover c R r hr hmesh mesh hmp hm4 hunit hbox V hWV ω) :
          ((m * packingNumber ω W (squarePoints c R) r : ℕ) : ℝ) ≤
            ↑(m * (∑ a ∈ T, (seedCrossings V (Vertex.toPoint c) mesh
              (δ/128) a.val ω).card) +
              packingNumber ω W (squarePoints c (R+1)) ((r : ℝ)/16) : ℕ))
    have hd : A ω - (∑ a ∈ T, C a ω) ≤ B ω / m :=
      (le_div_iff₀ hm').mpr (by nlinarith only [h])
    linarith
  have hmono := integral_mono hA
    ((integrable_finsetSum T (fun a _ ↦ hC a)).add (hB.div_const (m : ℝ))) hpt
  change (∫ ω, A ω ∂μ) ≤ ∫ ω, (∑ a ∈ T, C a ω) + B ω / (m : ℝ) ∂μ at hmono
  rw [integral_add (integrable_finsetSum T (fun a _ ↦ hC a)) (hB.div_const _),
    integral_finsetSum T (fun a _ ↦ hC a), integral_div] at hmono
  have hsum : K ≤ ∑ a ∈ T, ∫ ω, C a ω ∂μ := by
    change K + (∫ ω, B ω ∂μ) / m ≤ ∫ ω, A ω ∂μ at hlower
    linarith
  have hT : T.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hsum
    linarith
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image (fun a ↦ ∫ ω, C a ω ∂μ) hT
  refine ⟨a, ha, hshape a ha, (div_le_iff₀ (Nat.cast_pos.mpr hT.card_pos)).mpr ?_⟩
  simpa only [nsmul_eq_mul, mul_comm] using hsum.trans (Finset.sum_le_card_nsmul T _ _ hmax)


/-- The equal-radius mean bound with mesh `1/r`. -/
theorem exists_seed_crossing_mean_of_squarePacking
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hm : 0 < m) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      ∀ (μ : Measure Config) [IsFiniteMeasure μ]
        (c : Vertex) (r : ℕ), 0 < r → 1 / (r : ℝ) ≤ δ → ∀ (K : ℝ), 0 < K →
        K + (∫ ω, (packingNumber ω (square c (r+1)) (squarePoints c (r+1))
          ((r : ℝ)/16) : ℝ) ∂μ) / m ≤
            ∫ ω, (packingNumber ω (square c (r+1)) (squarePoints c r) r : ℝ) ∂μ →
        ∃ a ∈ T, (1 + δ/2) * (seedHeight a.val + 4 * (δ/128)) ≤ seedWidth a.val - 4 * (δ/128) ∧
          K / T.card ≤ ∫ ω, ((seedCrossings (square c (r+1)) (Vertex.toPoint c) (1/(r : ℝ))
            (δ/128) a.val ω).card : ℝ) ∂μ := by
  obtain ⟨T, hT⟩ := exists_seed_crossing_mean_of_squarePacking_at δ hδ hδ' m hm hcount
  refine ⟨T, ?_⟩
  intro μ _ c r hr hmesh K hK hgap
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hunit : (3/4 : ℝ) ≤ (1 / (r : ℝ)) * r := by
    rw [div_mul_cancel₀ _ hr'.ne']
    norm_num
  have hbox : (1 / (r : ℝ)) * ((r+1 : ℕ) : ℝ) ≤ 8 := by
    push_cast
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hr').mpr
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact hT μ c r r hr hmesh (1/(r : ℝ)) (one_div_pos.mpr hr') (hmesh.trans (by linarith))
    hunit hbox _ (by rfl) K hK hgap

/-- Promote the concrete seed mean bound to an iid crossing count lower tail. -/
theorem exists_seed_crossing_lower_tail
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hm : 0 < m) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (c : Vertex) (r : ℕ), 0 < r →
        1 / (r : ℝ) ≤ δ → ∀ (K : ℝ), 0 < K →
        K + (∫ ω, (packingNumber ω (square c (r+1)) (squarePoints c (r+1))
          ((r : ℝ)/16) : ℝ) ∂iidLaw q hq) / m ≤
            ∫ ω, (packingNumber ω (square c (r+1)) (squarePoints c r) r : ℝ) ∂iidLaw q hq →
        ∃ a ∈ T, (1 + δ/2) * (seedHeight a.val + 4 * (δ/128)) ≤ seedWidth a.val - 4 * (δ/128) ∧
          (iidLaw q hq).real {ω | ((seedCrossings (square c (r+1)) (Vertex.toPoint c) (1/(r : ℝ))
            (δ/128) a.val ω).card : ℝ) ≤ (K / T.card) / 2} ≤
            Real.exp (-(K / T.card) / 1536) := by
  obtain ⟨T, hT⟩ := exists_seed_crossing_mean_of_squarePacking δ hδ hδ' m hm hcount
  refine ⟨T, ?_⟩
  intro q hq c r hr hmesh K hK hgap
  obtain ⟨a, ha, hshape, hmean⟩ := hT (iidLaw q hq) c r hr hmesh K hK hgap
  refine ⟨a, ha, hshape, ?_⟩
  let W := square c (r+1)
  let cut := seedCut W (Vertex.toPoint c) (1/(r : ℝ)) (δ/128) a.val
  let test := SeedGateCrossing (Vertex.toPoint c) (1/(r : ℝ)) (δ/128) a.val
  have hsub : cut ⊆ W := fun _ h ↦ (Finset.mem_filter.mp h).1
  exact LocalCounts.windowCount_lower_tail_half_scale (sites := W)
    (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ test)
    (fun _ ↦ hsub) (fun u v hne ↦ (hne (Subsingleton.elim u v)).elim)
    (fun _ _ h ↦ LocalCounts.stub_eq_of_dart_eq h) q hq (K / T.card) hmean

end Lorentz.Geometry
