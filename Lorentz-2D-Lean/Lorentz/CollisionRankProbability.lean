module

public import Lorentz.CollisionReturnSupply
public import Lorentz.WestRankProbability

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.BackwardMoments Lorentz.Adaptive MeasureTheory
open scoped ENNReal BigOperators

theorem unrotate_iterate_rotate_iterate (ω : Config) (n : ℕ) :
    (unrotateConfig^[n]) ((rotateConfig^[n]) ω) = ω := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply', unrotate_rotate_config, ih]

theorem rotate_iterate_unrotate_iterate (ω : Config) (n : ℕ) :
    (rotateConfig^[n]) ((unrotateConfig^[n]) ω) = ω := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply', rotate_unrotate_config, ih]

theorem measurable_rotateConfig : Measurable rotateConfig := .of_eval fun x ↦
  (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm x))

theorem iidLaw_map_rotate_iterate (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ) :
    (iidLaw q hq).map (rotateConfig^[n]) = iidLaw q hq := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ', ← Measure.map_map measurable_rotateConfig (measurable_rotateConfig.iterate k), ih, iidLaw_rotate]

theorem iid_real_rotate_iterate_preimage (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ)
    (E : Set Config) (he : MeasurableSet E) :
    (iidLaw q hq).real ((rotateConfig^[n]) ⁻¹' E) = (iidLaw q hq).real E := by
  simp only [measureReal_def]
  rw [← Measure.map_apply (measurable_rotateConfig.iterate n) he, iidLaw_map_rotate_iterate]

theorem unrotate_iterate_preserves_agreement {ω ω' : Config} {r : ℕ}
    (h : ∀ x ∈ square 0 r, ω x = ω' x) (n : ℕ) :
    ∀ x ∈ square 0 r, (unrotateConfig^[n]) ω x = (unrotateConfig^[n]) ω' x := by
  induction n with
  | zero => exact h
  | succ k ih =>
    intro x hx
    rw [iterate_succ_apply', iterate_succ_apply']
    change Pairing.swapTurns ((unrotateConfig^[k]) ω (rotateVertex x)) =
      Pairing.swapTurns ((unrotateConfig^[k]) ω' (rotateVertex x))
    rw [ih _ ((rotateVertex_mem_centered_square _ _).mpr hx)]

private noncomputable def rotatedRankTag (u cap n : ℕ) (i : Fin cap) (ω : Config) : Option Dart :=
  (rankTag u cap ((unrotateConfig^[n]) ω) i).map (Dart.rotate^[n])

private theorem rotatedRankTag_stable (u cap n : ℕ) (i : Fin cap) (ω : Config) (z : Vertex) (p : Pairing)
    (hz : z ∉ smallCut u) : rotatedRankTag u cap n i (switch ω z p) = rotatedRankTag u cap n i ω := by
  unfold rotatedRankTag
  congr 1
  apply rankTag_congr
  apply unrotate_iterate_preserves_agreement
  intro x hx
  exact switch_eq_of_ne _ _ _ _ (fun he ↦ hz (he ▸ hx))

private theorem supportOuter_subset (v : ℕ) : outerCut v ⊆ square 0 (4*2^v) :=
  square_mono _ (Nat.mul_le_mul_right (2^v) (by decide))

private theorem backwardLine_exists (u v : ℕ) (hu : 11 ≤ u) (hv : u ≤ v) (near : Vertex)
    (hn : near ∈ outerCut v) :
    ∃ L : BackwardSupportLine u v,
      westLineCut u v L = rankSupportCut v (lowerSupportRow near.2 (backwardSupportMesh u)) := by
  have hn' : (-near.2,near.1) ∈ outerCut v := (rotateVertex_mem_centered_square _ _).mpr hn
  have hk := (Finset.mem_product.mp (backwardSupport_template_mem_of_outer u v hu hv
    (-near.2,near.1) hn' Direction.west)).1
  exact ⟨⟨_,hk⟩,rfl⟩

private def circuitAtRank (u v cap m n : ℕ) (i : Fin cap) (Ω : Config) : Prop :=
  ∃ L : BackwardSupportLine u v, ∃ tag actual : Dart, rotatedRankTag u cap n i Ω = some tag ∧
    actual.bond = tag.bond ∧
    ∃ S : SupportingCircuitSupply (westLineCut u v L) (smallCut u) Ω actual, m ≤ S.returns.card

private def arcAtRanks (u v cap m n : ℕ) (i j : Fin cap) (Ω : Config) : Prop :=
  ∃ L : BackwardSupportLine u v, ∃ tagI tagJ first last : Dart,
    rotatedRankTag u cap n i Ω = some tagI ∧ rotatedRankTag u cap n j Ω = some tagJ ∧
    ((first.bond = tagI.bond ∧ last.bond = tagJ.bond) ∨
      (first.bond = tagJ.bond ∧ last.bond = tagI.bond)) ∧
    ∃ S : TaggedArcLineSupply (westLineCut u v L) (smallCut u) Ω first last, m ≤ S.returns.card

private theorem returnSupplies_yield_rank_records {u v cap m : ℕ} {ω : Config} {i j : Fin cap}
    (A : LowerCollisionSupport u v cap ω i j) (hu : 15 ≤ u) (huv : u ≤ v)
    (hGood : westReturnsGood u v m ((rotateConfig^[A.turn.val]) ω)) :
    let Ω := (rotateConfig^[A.turn.val]) ω
    arcAtRanks u v cap m A.turn.val i j Ω ∨
      circuitAtRank u v cap m A.turn.val i Ω ∨ circuitAtRank u v cap m A.turn.val j Ω := by
  let n := A.turn.val
  let Ω := (rotateConfig^[n]) ω
  let E := Dart.rotate^[n]
  have hI : rotatedRankTag u cap n i Ω = some (E A.arc.tagI) := by
    change (rankTag u cap ((unrotateConfig^[n]) ((rotateConfig^[n]) ω)) i).map E = _
    rw [unrotate_iterate_rotate_iterate, A.arc.rankI]
    rfl
  have hJ : rotatedRankTag u cap n j Ω = some (E A.arc.tagJ) := by
    change (rankTag u cap ((unrotateConfig^[n]) ((rotateConfig^[n]) ω)) j).map E = _
    rw [unrotate_iterate_rotate_iterate, A.arc.rankJ]
    rfl
  obtain ⟨L,hL⟩ := backwardLine_exists u v (by omega) huv A.near A.nearOuter
  have hm := hGood A.near A.nearOuter
  have htags := A.arc.tags
  rcases A.returnSupplies hu huv with ⟨S,he⟩ | ⟨S,he⟩
  · have hT : ((E A.arc.first).bond = (E A.arc.tagI).bond ∧ (E A.arc.last).bond = (E A.arc.tagJ).bond) ∨
        ((E A.arc.first).bond = (E A.arc.tagJ).bond ∧ (E A.arc.last).bond = (E A.arc.tagI).bond) :=
      htags.imp (fun h ↦ ⟨iterated_rotateDart_bond_eq h.1 n,iterated_rotateDart_bond_eq h.2 n⟩)
        (fun h ↦ ⟨iterated_rotateDart_bond_eq h.1 n,iterated_rotateDart_bond_eq h.2 n⟩)
    refine Or.inl ⟨L,_,_,_,_,hI,hJ,hT,?_⟩
    rw [hL]
    exact ⟨S,he.symm ▸ hm⟩
  · rcases htags with h | h
    · refine Or.inr (Or.inl ⟨L,_,_,hI,iterated_rotateDart_bond_eq h.1 n,?_⟩)
      rw [hL]
      exact ⟨S,he.symm ▸ hm⟩
    · refine Or.inr (Or.inr ⟨L,_,_,hJ,iterated_rotateDart_bond_eq h.1 n,?_⟩)
      rw [hL]
      exact ⟨S,he.symm ▸ hm⟩

theorem circuitCandidatesAtLine_eq_of_bond (cut : Finset Vertex) (Ω : Config)
    {a b : Dart} (h : a.bond = b.bond) :
    circuitCandidatesAtLine cut Ω a = circuitCandidatesAtLine cut Ω b := by
  simp only [circuitCandidatesAtLine, terminalStartsThroughTag, markedCircuitCandidatesAtTag, terminalTagTime, h]

private theorem circuit_rank_record_weight (u v cap m n : ℕ) (i : Fin cap) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (sites : Finset Vertex) (hsites : ∀ L : BackwardSupportLine u v, westLineCut u v L ⊆ sites)
    (E : Finset (sites → Pairing)) (hE : ∀ f ∈ E, circuitAtRank u v cap m n i (extendFilling sites f)) :
    (m : ℝ≥0∞) * iidLaw q hq (sites.restrict ⁻¹' (E : Set (sites → Pairing))) ≤
      4 * finiteEnergy q * (Fintype.card (BackwardSupportLine u v) : ℝ≥0∞) := by
  classical
  have he (f : E) := hE f.val f.property
  choose L tag actual hTag hBond S hCount using he
  have sw (f : E) := (S f).switches (hsites (L f))
  choose C hC hSwitch using sw
  let contacts (f : sites → Pairing) := if hf : f ∈ E then C ⟨f,hf⟩ else ∅
  let line (f : sites → Pairing) (_ : sites) : BackwardSupportLine u v :=
    if hf : f ∈ E then L ⟨f,hf⟩ else Classical.choice inferInstance
  have hp (f : E) (x : sites) : ∃ p : Pairing, x ∈ C f → p ≠ f.val x ∧
      extendFilling sites f.val ∈ circuitCandidatesAtLine (westLineCut u v (L f))
        (switch (extendFilling sites f.val) x.val p) (tag f) := by
    by_cases hx : x ∈ C f
    · obtain ⟨_,p,hp,hb⟩ := hSwitch f x hx
      rw [circuitCandidatesAtLine_eq_of_bond _ _ (hBond f)] at hb
      exact ⟨p,fun _ ↦ ⟨by simpa using hp,hb⟩⟩
    · exact ⟨.straight,fun hh ↦ (hx hh).elim⟩
  choose p hp using hp
  let pairing (f : sites → Pairing) (z : sites) := if hf : f ∈ E then p ⟨f,hf⟩ z else .straight
  exact circuit_loss_weight_of_tagReader sites (smallCut u) (westLineCut u v) (rotatedRankTag u cap n i)
    (rotatedRankTag_stable u cap n i) q hq E m contacts line pairing
    (fun f hf ↦ by simpa [contacts,hf,hC] using hCount ⟨f,hf⟩)
    (fun f hf x hx ↦ by
      simp only [contacts,dite_eq_left hf] at hx
      exact (hSwitch ⟨f,hf⟩ x hx).1)
    (fun f hf x hx ↦ by
      simp only [contacts,dite_eq_left hf] at hx
      simpa [pairing,hf] using (hp ⟨f,hf⟩ x hx).1)
    (fun f hf x hx ↦ by
      simp only [contacts,dite_eq_left hf] at hx
      exact ⟨tag ⟨f,hf⟩,hTag ⟨f,hf⟩,by simpa [line,pairing,hf] using (hp ⟨f,hf⟩ x hx).2⟩)

private theorem arc_rank_record_weight (u v cap m n : ℕ) (i j : Fin cap) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (sites : Finset Vertex) (hsites : ∀ L : BackwardSupportLine u v, westLineCut u v L ⊆ sites)
    (E : Finset (sites → Pairing)) (hE : ∀ f ∈ E, arcAtRanks u v cap m n i j (extendFilling sites f)) :
    (m : ℝ≥0∞) * iidLaw q hq (sites.restrict ⁻¹' (E : Set (sites → Pairing))) ≤
      16 * finiteEnergy q * (Fintype.card (BackwardSupportLine u v) : ℝ≥0∞) := by
  exact arc_collision_of_supporting_returns_of_tagReaders sites (smallCut u) (westLineCut u v) hsites
    (rotatedRankTag u cap n i) (rotatedRankTag u cap n j) (rotatedRankTag_stable u cap n i)
    (rotatedRankTag_stable u cap n j) q hq E m (fun f ↦ hE f.val f.property)

private theorem measurableSet_westReturns_bad (u v m : ℕ) : MeasurableSet {ω | ¬westReturnsGood u v m ω} := by
  classical
  let S := square 0 (4*2^v)
  let E := (Finset.univ : Finset (S → Pairing)).filter fun f ↦ ¬westReturnsGood u v m (extendFilling S f)
  have h : {ω | ¬westReturnsGood u v m ω} = S.restrict ⁻¹' (E : Set (S → Pairing)) := by
    ext ω
    have he (x : Vertex) (hx : x ∈ S) : extendFilling S (S.restrict ω) x = ω x := extendFilling_apply _ ⟨x,hx⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [westReturnsGood_congr he]
  rw [h]
  exact E.finite_toSet.measurableSet.preimage (Finset.measurable_restrict S)

set_option maxHeartbeats 800000 in
/-- The canonical pair-collision probability from the actual lower-return
tails. Four coordinate rotations and both types of supporting inverse are
included in the count. Distinct ranks are needed to force the marked segment
outside their middle square. -/
theorem rankCollision_measureReal_le_of_return_tails (u v cap m : ℕ) (i j : Fin cap)
    (hne : i ≠ j) (hu : 15 ≤ u) (huv : u ≤ v) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (K B a A ρ : ℝ) (hK : 0 < K) (hB : B = (2 : ℝ)^(v-u)) (hBK : B ≤ K)
    (ha : 0 < a) (hA : 0 ≤ A) (hρ : 0 < ρ) (hm : ρ*K ≤ m)
    (hbad : ∀ near ∈ outerCut v,
      let s := backwardSupportMesh u
      (iidLaw q hq).real {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card < m} ≤
        A * Real.exp (-a*K)) :
    (iidLaw q hq).real (rankCollision u v cap i j) ≤
      4 * (24 * (finiteEnergy q).toReal * 32772 / ρ + 4*268500996*A/a^2) * (B/K) := by
  classical
  let μ := iidLaw q hq
  let sites := square 0 (4*2^v)
  let FA (n : Fin 4) := (Finset.univ : Finset (sites → Pairing)).filter
    fun f ↦ arcAtRanks u v cap m n.val i j (extendFilling sites f)
  let FC (n : Fin 4) (k : Fin cap) := (Finset.univ : Finset (sites → Pairing)).filter
    fun f ↦ circuitAtRank u v cap m n.val k (extendFilling sites f)
  let arc (n : Fin 4) := (sites.restrict : Config → (sites → Pairing)) ⁻¹' (FA n : Set (sites → Pairing))
  let circ (n : Fin 4) (k : Fin cap) := (sites.restrict : Config → (sites → Pairing)) ⁻¹' (FC n k : Set (sites → Pairing))
  let bad := {ω | ¬westReturnsGood u v m ω}
  let union (n : Fin 4) := arc n ∪ (circ n i ∪ (circ n j ∪ bad))
  let pre (n : Fin 4) := (rotateConfig^[n.val]) ⁻¹' union n
  have hsites (L : BackwardSupportLine u v) : westLineCut u v L ⊆ sites :=
    fun _ hx ↦ (mem_rankSupportCut _ _ _).mp hx |>.1
  have hCover : rankCollision u v cap i j ⊆ ⋃ n ∈ (Finset.univ : Finset (Fin 4)), pre n := by
    intro ω hω
    have hu₀ : 1 ≤ (2^u/8 : ℕ) := by
      have h : (2 : ℕ)^3 ≤ (2 : ℕ)^u := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨S⟩ := exists_lowerCollisionSupport hu₀ huv hne hω
    let n := S.turn
    let Ω := (rotateConfig^[n.val]) ω
    refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change Ω ∈ arc n ∪ (circ n i ∪ (circ n j ∪ bad))
    by_cases hG : westReturnsGood u v m Ω
    · let f : sites → Pairing := sites.restrict Ω
      let Ω' := extendFilling sites f
      let ω' := (unrotateConfig^[n.val]) Ω'
      have hfield (x : Vertex) (hx : x ∈ sites) : Ω x = Ω' x := (extendFilling_apply f ⟨x,hx⟩).symm
      have hw (x : Vertex) (hx : x ∈ outerCut v) : ω x = ω' x := by
        have hall := unrotate_iterate_preserves_agreement hfield n.val x (supportOuter_subset v hx)
        rwa [show (unrotateConfig^[n.val]) Ω = ω from unrotate_iterate_rotate_iterate ω _] at hall
      let T := S.of_agree huv hw
      have ht : (rotateConfig^[n.val]) ω' = Ω' := rotate_iterate_unrotate_iterate Ω' _
      have hg' := (westReturnsGood_congr hfield).mp hG
      have hg : westReturnsGood u v m ((rotateConfig^[T.turn.val]) ω') := by
        change westReturnsGood u v m ((rotateConfig^[n.val]) ω')
        rwa [ht]
      have hh := returnSupplies_yield_rank_records T hu huv hg
      change arcAtRanks u v cap m n.val i j ((rotateConfig^[n.val]) ω') ∨
        circuitAtRank u v cap m n.val i ((rotateConfig^[n.val]) ω') ∨
        circuitAtRank u v cap m n.val j ((rotateConfig^[n.val]) ω') at hh
      rw [ht] at hh
      rcases hh with ha | hi | hj
      · apply Or.inl
        change f ∈ FA n
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      · apply Or.inr
        apply Or.inl
        change f ∈ FC n i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      · apply Or.inr
        apply Or.inr
        apply Or.inl
        change f ∈ FC n j
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    · exact Or.inr (Or.inr (Or.inr hG))
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hcard : (Fintype.card (BackwardSupportLine u v) : ℝ) ≤ 32772*B := by
    rw [Fintype.card_coe, hB]
    exact_mod_cast (backwardSupport_catalog_card u v).1
  let η := (finiteEnergy q).toReal
  have hArc (n : Fin 4) : μ.real (arc n) ≤ (16 * η * 32772 / ρ) * (B/K) := by
    have h := measureReal_le_of_support_weight μ (arc n) q hq m (Fintype.card (BackwardSupportLine u v))
      16 hK hρ hm hcard (arc_rank_record_weight u v cap m n.val i j q hq sites hsites (FA n)
        (fun f hf ↦ (Finset.mem_filter.mp hf).2))
    simpa [η] using h
  have hCirc (n : Fin 4) (k : Fin cap) : μ.real (circ n k) ≤ (4 * η * 32772 / ρ) * (B/K) := by
    have h := measureReal_le_of_support_weight μ (circ n k) q hq m (Fintype.card (BackwardSupportLine u v))
      4 hK hρ hm hcard (circuit_rank_record_weight u v cap m n.val k q hq sites hsites (FC n k)
        (fun f hf ↦ (Finset.mem_filter.mp hf).2))
    simpa [η] using h
  have hb := measureReal_westReturns_bad u v m (by omega : 11 ≤ u) huv μ (A*Real.exp (-a*K))
    (by positivity) hbad
  change μ.real bad ≤ _ at hb
  rw [← hB] at hb
  have hratio := mul_le_mul_of_nonneg_left (quadratic_exp_le_ratio ha hB₀ hBK hK)
    (show (0 : ℝ) ≤ 268500996*A by positivity)
  have hBad : μ.real bad ≤ (4*268500996*A/a^2) * (B/K) := by
    calc
      _ ≤ 268500996*A*(B^2*Real.exp (-a*K)) := hb.trans_eq (by ring)
      _ ≤ 268500996*A*((4/a^2)*(B/K)) := hratio
      _ = _ := by ring
  let term := (24 * η * 32772 / ρ + 4*268500996*A/a^2) * (B/K)
  have hPre (n : Fin 4) : μ.real (pre n) ≤ term := by
    have hAm : MeasurableSet (arc n) := (FA n).finite_toSet.measurableSet.preimage (Finset.measurable_restrict _)
    have hCm (k : Fin cap) : MeasurableSet (circ n k) :=
      (FC n k).finite_toSet.measurableSet.preimage (Finset.measurable_restrict _)
    have hUm : MeasurableSet (union n) :=
      hAm.union ((hCm i).union ((hCm j).union (measurableSet_westReturns_bad u v m)))
    change μ.real ((rotateConfig^[n.val]) ⁻¹' union n) ≤ _
    rw [iid_real_rotate_iterate_preimage q hq _ _ hUm]
    change μ.real (arc n ∪ (circ n i ∪ (circ n j ∪ bad))) ≤ _
    have h₁ := measureReal_union_le (μ := μ) (arc n) (circ n i ∪ (circ n j ∪ bad))
    have h₂ := measureReal_union_le (μ := μ) (circ n i) (circ n j ∪ bad)
    have h₃ := measureReal_union_le (μ := μ) (circ n j) bad
    have ha' := hArc n
    have hi' := hCirc n i
    have hj' := hCirc n j
    calc
      _ ≤ μ.real (arc n) + μ.real (circ n i) + μ.real (circ n j) + μ.real bad := by
        linarith only [h₁,h₂,h₃]
      _ ≤ _ + _ + _ + _ := add_le_add (add_le_add (add_le_add ha' hi') hj') hBad
      _ = term := by dsimp [term]; ring
  calc
    _ ≤ μ.real (⋃ n ∈ (Finset.univ : Finset (Fin 4)), pre n) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ n : Fin 4, μ.real (pre n) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _n : Fin 4, term := Finset.sum_le_sum fun n _ ↦ hPre n
    _ = _ := by simp [term,η,nsmul_eq_mul,mul_assoc]

end Lorentz.Geometry
