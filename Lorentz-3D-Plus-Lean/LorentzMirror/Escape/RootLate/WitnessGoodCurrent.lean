import LorentzMirror.Escape.Retention.PhysicalRetainedGround

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- Every edge carrying current joins two elementary cells satisfying the given test. -/
def GoodEdgeSupport {d : ℕ} (s : Finset (Site d)) (base : Site d → Prop)
    (J : (positiveTileLevel s).Edge → ℝ) : Prop :=
  ∀ e, J e ≠ 0 →
    base ((positiveTileLevel s).tail e).val ∧ base ((positiveTileLevel s).head e).val

namespace GoodEdgeSupport

theorem extend {d : ℕ} {s t : Finset (Site d)} {base : Site d → Prop}
    {J : (positiveTileLevel s).Edge → ℝ} (h : GoodEdgeSupport s base J) (hst : s ⊆ t) :
    GoodEdgeSupport t base ((positiveTileEmbedding hst).extend J) := by
  let f := positiveTileEmbedding hst
  intro e he
  have hr : e ∈ Set.range f.edge := by
    by_contra hnot
    exact he (f.extend_eq_zero_outside J e hnot)
  obtain ⟨a,rfl⟩ := hr
  have ha := h a (fun hz => he ((f.extend_at_edge_eq_zero_iff J a).mpr hz))
  rw [f.tail_eq,f.head_eq,positiveTileEmbedding_vertex_val,positiveTileEmbedding_vertex_val]
  cases hb : f.aligned a
  · simpa only [hb,Bool.false_eq_true,ite_false] using ha.symm
  · simpa only [hb,ite_true] using ha

theorem add {d : ℕ} {s : Finset (Site d)} {base : Site d → Prop}
    {J K : (positiveTileLevel s).Edge → ℝ}
    (hJ : GoodEdgeSupport s base J) (hK : GoodEdgeSupport s base K) :
    GoodEdgeSupport s base (fun e => J e+K e) := by
  intro e he
  by_cases hj : J e = 0
  · apply hK e
    simpa only [hj,zero_add] using he
  · exact hJ e hj

theorem scale {d : ℕ} {s : Finset (Site d)} {base : Site d → Prop}
    {J : (positiveTileLevel s).Edge → ℝ} (h : GoodEdgeSupport s base J) (c : ℝ) :
    GoodEdgeSupport s base (fun e => c*J e) :=
  fun e he => h e fun hz => he (by simp [hz])

end GoodEdgeSupport

private theorem extended_pair_energy {d : ℕ} {s t U : Finset (Site d)}
    (hs : s ⊆ U) (ht : t ⊆ U) (h : Disjoint s t)
    (J : (positiveTileLevel s).Edge → ℝ) (K : (positiveTileLevel t).Edge → ℝ) :
    (positiveTileLevel U).energy (fun e => (positiveTileEmbedding hs).extend J e +
      (positiveTileEmbedding ht).extend K e) =
      (positiveTileLevel s).energy J+(positiveTileLevel t).energy K := by
  let ej := positiveTileEmbedding hs
  let ek := positiveTileEmbedding ht
  rw [← ej.energy_extend J,← ek.energy_extend K]
  unfold energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hj : e ∈ Set.range ej.edge
  · have hk : e ∉ Set.range ek.edge := by
      obtain ⟨a,ha⟩ := hj
      rintro ⟨b,hb⟩
      exact Finset.disjoint_left.mp h (ha ▸ positiveTileEmbedding_tail_mem hs a)
        (hb ▸ positiveTileEmbedding_tail_mem ht b)
    change (ej.extend J e+ek.extend K e)^2 = _
    simp [ek.extend_eq_zero_outside K e hk]
  · change (ej.extend J e+ek.extend K e)^2 = _
    simp [ej.extend_eq_zero_outside J e hj]

private theorem divergence_add (G : CurrentLevel) (J K : G.Edge → ℝ) (x : G.Vertex) :
    G.divergence (fun e => J e+K e) x = G.divergence J x+G.divergence K x := by
  unfold divergence currentDivergence
  have he (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a+b else 0) = (if q then a else 0)+(if q then b else 0) := by split <;> simp
  simp only [he,Finset.sum_add_distrib]
  ring

private theorem divergence_scale (G : CurrentLevel) (J : G.Edge → ℝ) (c : ℝ) (x : G.Vertex) :
    G.divergence (fun e => c*J e) x = c*G.divergence J x := by
  simp only [divergence,currentDivergence,mul_sub,Finset.mul_sum,mul_ite,mul_zero]

private theorem energy_scale (G : CurrentLevel) (J : G.Edge → ℝ) (c : ℝ) :
    G.energy (fun e => c*J e) = c^2*G.energy J := by
  unfold energy
  simp [mul_pow,Finset.mul_sum]

private theorem witnessTreeNorm_nonneg (b d h : ℕ) (η : ℝ) :
    0 ≤ witnessTreeNorm b d h η := by unfold witnessTreeNorm; positivity

private theorem witnessTreeNorm_step (b d h : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    Real.sqrt (2*(witnessTreeNorm b d h η)^2) +
      Real.sqrt (((2 : ℝ)^h)^2*(η^h*(8*(b : ℝ)^d))) =
      witnessTreeNorm b d (h+1) η := by
  have hb : 0 ≤ (b : ℝ)^d := by positivity
  have h2 : 0 ≤ (2 : ℝ)^h := by positivity
  have hs (n : ℕ) : Real.sqrt ((2*η)^n) = (Real.sqrt (2*η))^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg (by positivity) _),ih]
  have hfirst : Real.sqrt ((2 : ℝ)^h) * Real.sqrt 2 = Real.sqrt ((2 : ℝ)^(h+1)) := by
    rw [← Real.sqrt_mul h2,pow_succ]
  have hscale : ((2 : ℝ)^h)^2*(η^h*(8*(b : ℝ)^d)) =
      (2 : ℝ)^(h+1) * (4*(b : ℝ)^d) * (2*η)^h := by
    rw [pow_succ,mul_pow]
    ring
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (witnessTreeNorm_nonneg b d h η), hscale,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),hs]
  unfold witnessTreeNorm
  rw [pow_succ (2 : ℝ) h,Real.sqrt_mul h2,Finset.sum_range_succ]
  ring

set_option maxHeartbeats 1800000 in
/-- The coherent recursive bad-good witness algorithm produces a
single actual physical current from all its good leaf endpoints
to the refined good root. This is the contribution before attaching
the good root to the artificial ground copy. -/
theorem TileWitness.treeFlow_goodEdges {b n : ℕ} (hb : 3 ≤ b) (base : Site (n+3) → Prop)
    (h : ℕ) (w : TileWitness b base h) :
    let support := fullTileSupport b {w.bad,w.good} h
    let L := positiveTileLevel support
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ leafs : Finset (Site (n+3)), leafs ⊆ support ∧ leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3),
        Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, base x ∧ ¬base (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ support) ∧
      ∃ code : BadWitnessCode b (n+3) h, leafs.image badNeighbor = code.leaves h w.bad ∧
      ∃ J : L.Edge → ℝ,
        (∀ x : L.Vertex, L.divergence J x =
          (if x.val ∈ leafs then 1 else 0) -
            (2 : ℝ)^h*physicalTileMass b h base w.good h x.val) ∧
        L.energy J ≤ (witnessTreeNorm b (n+3) h η)^2 ∧
        GoodEdgeSupport support base J := by
  classical
  induction h with
  | zero =>
    intro support L η
    refine ⟨{w.good},by simp [support,fullTileSupport_zero],by simp,fun _ => w.bad,?_,?_,
      (),by simp [BadWitnessCode.leaves],fun _ => 0,?_,?_,?_⟩
    · intro a ha c hc _
      simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hc).symm
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨w.good_test,w.bad_test,w.edge.symm,by simp [support,fullTileSupport_zero]⟩
    · intro x
      simp [divergence,currentDivergence,physicalTileMass,physicalDescendantWeight]
    · simp [energy,witnessTreeNorm]
    · intro e he
      exact (he rfl).elim
  | succ h ih =>
    intro support L η
    have hb0 : 0 < b := by omega
    let s := TileWitness.chooseSplit b n h hb base w
    let w₀ := s.witness false
    let w₁ := s.witness true
    let A := fullTileSupport b {w₀.bad,w₀.good} h
    let B := fullTileSupport b {w₁.bad,w₁.good} h
    let C := physicalTileFrontier b h base
      (goodChildren b w.bad (physicalTileGood b base h) ∪
        goodChildren b w.good (physicalTileGood b base h)) h
    have hA : A ⊆ support := s.child_support_fits hb0 false
    have hB : B ⊆ support := s.child_support_fits hb0 true
    have hC : C ⊆ support := s.rectangle_fits hb0
    have hAB : Disjoint A B := s.child_supports_disjoint hb0
    obtain ⟨S,hSA,hcardS,badS,hSInj,hSBad,codeS,hcodeS,J,hJ,hEJ,hgoodJ⟩ := ih w₀
    obtain ⟨T,hTB,hcardT,badT,hTInj,hTBad,codeT,hcodeT,K,hK,hEK,hgoodK⟩ := ih w₁
    obtain ⟨Q,hQ,hEQ⟩ := s.current_down_mass hb h le_rfl
    let FJ := (positiveTileEmbedding hA).extend J
    let FK := (positiveTileEmbedding hB).extend K
    let FQ := (positiveTileEmbedding hC).extend Q
    let f := fun e => FJ e+FK e
    let q := fun e => (2 : ℝ)^h*FQ e
    have hST := hAB.mono hSA hTB
    let badNeighbor (x : Site (n+3)) := if x ∈ S then badS x else badT x
    obtain ⟨code,hcode⟩ := exists_badWitnessCode_join hb0 w.bad w₀.bad w₁.bad
      (s.child false).deadParent (s.child true).deadParent codeS codeT
    have hcodeUnion : (S ∪ T).image badNeighbor = code.leaves (h+1) w.bad := by
      have heS : S.image badNeighbor = S.image badS := Finset.image_congr
        (fun x hx => if_pos hx)
      have heT : T.image badNeighbor = T.image badT := Finset.image_congr
        (fun x hx => if_neg (fun hxS => Finset.disjoint_left.mp hST hxS hx))
      rw [Finset.image_union,heS,heT,hcodeS,hcodeT,hcode]
    refine ⟨S ∪ T,Finset.union_subset (hSA.trans hA) (hTB.trans hB),?_,badNeighbor,?_,?_,
      code,hcodeUnion,fun e => f e+q e,?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hST,hcardS,hcardT,pow_succ]
      omega
    · intro x hx y hy he
      change x ∈ S ∪ T at hx
      change y ∈ S ∪ T at hy
      by_cases hSx : x ∈ S <;> by_cases hSy : y ∈ S
      · exact hSInj hSx hSy (by simpa [badNeighbor,hSx,hSy] using he)
      · have hTy := (Finset.mem_union.mp hy).resolve_left hSy
        have he' : badS x = badT y := by simpa [badNeighbor,hSx,hSy] using he
        exact (Finset.disjoint_left.mp hAB (hSBad x hSx).2.2.2
          (he'.symm ▸ (hTBad y hTy).2.2.2)).elim
      · have hTx := (Finset.mem_union.mp hx).resolve_left hSx
        have he' : badT x = badS y := by simpa [badNeighbor,hSx,hSy] using he
        exact (Finset.disjoint_left.mp hAB (hSBad y hSy).2.2.2
          (he' ▸ (hTBad x hTx).2.2.2)).elim
      · have hTx := (Finset.mem_union.mp hx).resolve_left hSx
        have hTy := (Finset.mem_union.mp hy).resolve_left hSy
        exact hTInj hTx hTy (by simpa [badNeighbor,hSx,hSy] using he)
    · intro x hx
      by_cases hxS : x ∈ S
      · obtain ⟨hg,hb',he,hm⟩ := hSBad x hxS
        simpa [badNeighbor,hxS] using And.intro hg (And.intro hb' (And.intro he (hA hm)))
      · have hxT := (Finset.mem_union.mp hx).resolve_left hxS
        obtain ⟨hg,hb',he,hm⟩ := hTBad x hxT
        simpa [badNeighbor,hxS] using And.intro hg (And.intro hb' (And.intro he (hB hm)))
    · intro x
      have hJa := extend_ambient_divergence hA J
        (fun y => (if y ∈ S then 1 else 0) - (2 : ℝ)^h*physicalTileMass b h base w₀.good h y) hJ
        (fun y hy => by
          have he : y ∉ S := fun hy' => hy (hSA hy')
          rw [ite_eq_right he,physicalTileMass_zero_off_full hb0 base
            (show w₀.good ∈ ({w₀.bad,w₀.good} : Finset (Site (n+3))) by simp) h y hy]
          ring) x
      have hKa := extend_ambient_divergence hB K
        (fun y => (if y ∈ T then 1 else 0) - (2 : ℝ)^h*physicalTileMass b h base w₁.good h y) hK
        (fun y hy => by
          have he : y ∉ T := fun hy' => hy (hTB hy')
          rw [ite_eq_right he,physicalTileMass_zero_off_full hb0 base
            (show w₁.good ∈ ({w₁.bad,w₁.good} : Finset (Site (n+3))) by simp) h y hy]
          ring) x
      have hChild (i : Bool) : (s.child i).live ∈
          goodChildren b w.bad (physicalTileGood b base h) ∪ goodChildren b w.good (physicalTileGood b base h) := by
        obtain h | h := (s.child i).liveParent
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨(mem_physicalChildren hb0 _ _).mpr h,(s.child i).liveGood⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨(mem_physicalChildren hb0 _ _).mpr h,(s.child i).liveGood⟩))
      have hQa := extend_ambient_divergence hC Q
        (fun y => physicalTileMass b h base (s.child false).live h y +
          physicalTileMass b h base (s.child true).live h y -
          2*physicalTileMass b (h+1) base w.good (h+1) y) hQ
        (fun y hy => by
          have hzero (i : Bool) : physicalTileMass b h base (s.child i).live h y = 0 := by
            unfold physicalTileMass
            refine physicalDescendantWeight_eq_zero_outside hb0 base
              (goodChildren b w.bad (physicalTileGood b base h) ∪
                goodChildren b w.good (physicalTileGood b base h)) _ ?_ h y hy
            intro z hz
            have he : z ≠ (s.child i).live := fun ht => hz (ht.symm ▸ hChild i)
            simp [he]
          have hgood : physicalTileMass b (h+1) base w.good (h+1) y = 0 := by
            unfold physicalTileMass
            rw [physicalDescendantWeight_from_child_level _ _ _ _ _ le_rfl]
            refine physicalDescendantWeight_eq_zero_outside hb0 base
              (goodChildren b w.bad (physicalTileGood b base h) ∪
                goodChildren b w.good (physicalTileGood b base h)) _ ?_ h y hy
            intro z hz
            rw [physicalDescendantWeight_point_first hb0]
            exact ite_eq_right (fun hh => hz (Finset.mem_union.mpr (Or.inr hh)))
          rw [hzero false,hzero true,hgood]
          ring) x
      have hsum : (if x.val ∈ S ∪ T then (1:ℝ) else 0) =
          (if x.val ∈ S then 1 else 0)+(if x.val ∈ T then 1 else 0) := by
        by_cases hS : x.val ∈ S <;> by_cases hT : x.val ∈ T
        · exact (Finset.disjoint_left.mp hST hS hT).elim
        · simp [hS,hT]
        · simp [hS,hT]
        · simp [hS,hT]
      change L.divergence (fun e => f e+q e) x = _
      rw [divergence_add]
      unfold f q
      rw [divergence_add,divergence_scale]
      rw [hJa,hKa,hQa,hsum,pow_succ]
      dsimp only [w₀,w₁,Split.witness]
      ring
    · have hf : L.energy f ≤ 2*(witnessTreeNorm b (n+3) h η)^2 := by
        unfold f FJ FK
        rw [extended_pair_energy hA hB hAB]
        exact (add_le_add hEJ hEK).trans_eq (by ring)
      have hq : L.energy q ≤ ((2 : ℝ)^h)^2*(η^h*(8*(b : ℝ)^(n+3))) := by
        unfold q FQ
        rw [energy_scale,EdgeEmbedding.energy_extend]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [η] using hEQ
      have hl := current_energy_sqrt_add L f q
      have hh := hl.trans (add_le_add (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hq))
      have hη : 0 ≤ η := by dsimp [η]; positivity
      rw [witnessTreeNorm_step _ _ _ hη] at hh
      have h0 : 0 ≤ L.energy (fun e => f e+q e) := by unfold energy; positivity
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
      rwa [Real.sq_sqrt h0] at hsq

    · have hfront : ∀ x ∈ C, base x := by
        intro x hx
        have hr (z) (hz : z ∈ goodChildren b w.bad (physicalTileGood b base h) ∪
            goodChildren b w.good (physicalTileGood b base h)) : physicalTileGood b base h z := by
          rcases Finset.mem_union.mp hz with hz | hz
          · exact (Finset.mem_filter.mp hz).2
          · exact (Finset.mem_filter.mp hz).2
        have := physicalTileFrontier_good hb0 base _ hr h le_rfl x hx
        simpa only [Nat.sub_self, physicalTileGood, goodAt] using this
      have hgoodQ : GoodEdgeSupport C base Q :=
        fun e _ => ⟨hfront _ ((positiveTileLevel C).tail e).property, hfront _ ((positiveTileLevel C).head e).property⟩
      exact GoodEdgeSupport.add (hgoodJ.extend hA |>.add (hgoodK.extend hB))
        ((hgoodQ.extend hC).scale ((2 : ℝ)^h))

private theorem ancestor_mass_difference_zero
    {d b h : ℕ} (hb : 0 < b) (base : Site d → Prop) (parent child : Site d)
    (hchild : child ∈ goodChildren b parent (physicalTileGood b base h))
    (x : Site d)
    (hx : x ∉ physicalTileFrontier b h base
      (goodChildren b parent (physicalTileGood b base h)) h) :
    physicalTileMass b h base child h x - physicalTileMass b (h+1) base parent (h+1) x = 0 := by
  unfold physicalTileMass
  rw [physicalDescendantWeight_from_child_level b h base _ h le_rfl,← physicalDescendantWeight_sub]
  refine physicalDescendantWeight_eq_zero_outside hb base
    (goodChildren b parent (physicalTileGood b base h)) _ ?_ h x ?_
  · intro y hy
    have hne : y ≠ child := fun he => hy (he.symm ▸ hchild)
    rw [physicalDescendantWeight_point_first hb]
    simp [hy,hne]
  · exact hx

private theorem parent_ground_difference_zero {d b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (root ghost x : Site d)
    (hx : x ∉ physicalTileFrontier b H base {root,ghost} H) :
    physicalTileMass b H base root H x - physicalTileMass b H base ghost H x = 0 := by
  unfold physicalTileMass
  rw [← physicalDescendantWeight_sub]
  refine physicalDescendantWeight_eq_zero_outside hb base {root,ghost} _ ?_ H x hx
  intro y hy
  have hn₁ : y ≠ root := fun h => hy (by simp [h])
  have hn₂ : y ≠ ghost := fun h => hy (by simp [h])
  simp [hn₁,hn₂]

/-- A physical witness below the top sends all its good leaf
sources to artificial ground through the retained ancestors of
its good member. The bound is uniform in the number of ancestors. -/
theorem TileWitness.treeFlow_through_retainedAncestors_goodEdges
    (b n h m : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root : ℕ → Site (n+3))
    (ghost : Site (n+3)) (axis : Fin (n+3))
    (htop : physicalTileGood b base (h+m) (root m))
    (hface : axisStep (root m) ghost axis)
    (w : TileWitness b (groundAugmentedGood b (h+m) ghost base) h)
    (hw : w.good = root 0) :
    let good := groundAugmentedGood b (h+m) ghost base
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let ancSupport := ((Finset.range m).biUnion fun r =>
      physicalTileFrontier b (h+r) good
        (goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) (h+r)) ∪
      physicalTileFrontier b (h+m) good {root m,ghost} (h+m)
    let treeSupport := fullTileSupport b {w.bad,w.good} h
    let G := positiveTileLevel (treeSupport ∪ ancSupport)
    (∀ r < m, root r ∈ goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) →
    (∀ r < m, ((physicalChildren b (root (r+1))).filter
      fun x => ¬physicalTileGood b good (h+r) x).card ≤ 1) →
    2*η < 1 →
    ∃ leafs : Finset (Site (n+3)), leafs ⊆ treeSupport ∧ leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3),
        Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, good x ∧ ¬good (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ treeSupport) ∧
      ∃ code : BadWitnessCode b (n+3) h, leafs.image badNeighbor = code.leaves h w.bad ∧
      ∃ J : G.Edge → ℝ,
        (∀ x : G.Vertex, G.divergence J x = (if x.val ∈ leafs then 1 else 0) -
          (2 : ℝ)^h * physicalTileMass b (h+m) good ghost (h+m) x.val) ∧
        G.energy J ≤ (2 : ℝ)^h * (Real.sqrt (4*(b : ℝ)^(n+3)) /
          (1-Real.sqrt (2*η)) + Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 ∧
        GoodEdgeSupport (treeSupport ∪ ancSupport) good J := by
  classical
  intro good η ancSupport treeSupport G hchild hhole hη₂
  have hb0 : 0 < b := by omega
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη' : η < 1 := by linarith
  let C := Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1
  let A := Real.sqrt (4*(b : ℝ)^(n+3))/(1-Real.sqrt (2*η))
  have hC : 0 ≤ C := by
    have he := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hη')
    unfold C
    exact add_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr he.le)) zero_le_one
  have hA : 0 ≤ A := by
    have he := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hη₂)
    unfold A
    exact div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr he.le)
  obtain ⟨J,hJ,hJE⟩ := physicalRetainedCurrent_to_artificial b n h m hb base root ghost axis
    htop hface hchild hhole hη'
  obtain ⟨leafs,hleafs,hcard,near,hinj,hnear,code,hcode,K,hK,hKE,hgoodK⟩ := w.treeFlow_goodEdges hb good h
  let j := positiveTileEmbedding (Finset.subset_union_right (s₁ := treeSupport) (s₂ := ancSupport))
  let k := positiveTileEmbedding (Finset.subset_union_left (s₁ := treeSupport) (s₂ := ancSupport))
  let w₁ x := (if x ∈ leafs then 1 else 0) - (2 : ℝ)^h * physicalTileMass b h good w.good h x
  let w₂ x := physicalTileMass b h good (root 0) h x -
    physicalTileMass b (h+m) good ghost (h+m) x
  have hw₁ : ∀ x ∉ treeSupport, w₁ x = 0 := by
    intro x hx
    have hn : x ∉ leafs := fun he => hx (hleafs he)
    have hz := physicalTileMass_zero_off_full (h := h) hb0 good
      (show w.good ∈ ({w.bad,w.good} : Finset (Site (n+3))) by simp) h x hx
    simp [w₁,hn,hz]
  have hw₂ : ∀ x ∉ ancSupport, w₂ x = 0 := by
    intro x hx
    cases m with
    | zero =>
        have ha := parent_ground_difference_zero (H := h) hb0 good (root 0) ghost x
        apply ha
        exact fun hm => hx (Finset.mem_union.mpr (Or.inr hm))
    | succ m =>
        have hl (r : ℕ) (hr : r < m+1) :=
          ancestor_mass_difference_zero hb0 good (root (r+1)) (root r) (hchild r hr) x
            (fun hm => hx (Finset.mem_union.mpr (Or.inl
              (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr hr,hm⟩))))
        have htop := parent_ground_difference_zero hb0 good (root (m+1)) ghost x
          (fun hm => hx (Finset.mem_union.mpr (Or.inr hm)))
        let a r := physicalTileMass b (h+r) good (root r) (h+r) x
        have step (r : ℕ) (hr : r < m+1) : a r = a (r+1) := by
          apply sub_eq_zero.mp
          simpa only [a,Nat.add_assoc] using hl r hr
        have chain (r : ℕ) (hr : r ≤ m+1) : a 0 = a r := by
          induction r with
          | zero => rfl
          | succ r ih => exact (ih (by omega)).trans (step r (by omega))
        change a 0 - _ = 0
        rw [chain (m+1) le_rfl]
        exact htop
  let s := (2 : ℝ)^h
  let flow : G.Edge → ℝ := fun e => k.extend K e+s*j.extend J e
  refine ⟨leafs,hleafs,hcard,near,hinj,hnear,code,hcode,flow,?_,?_,?_⟩
  · intro x
    have h₁ := extend_ambient_divergence Finset.subset_union_left K w₁ hK hw₁ x
    have h₂ := extend_ambient_divergence Finset.subset_union_right J w₂ hJ hw₂ x
    have scale (f : G.Edge → ℝ) :
        G.divergence (fun e => s*f e) x = s*G.divergence f x := by
      simp only [divergence,currentDivergence,mul_sub,Finset.mul_sum,mul_ite,mul_zero]
    change G.divergence (fun e => k.extend K e+s*j.extend J e) x = _
    rw [divergence_add,scale,h₁,h₂]
    simp only [w₁,w₂,hw,s]
    ring
  · have hs : 0 ≤ s := by unfold s; positivity
    have hboundK : Real.sqrt (G.energy (k.extend K)) ≤ Real.sqrt s * A := by
      rw [k.energy_extend]
      refine (Real.sqrt_le_sqrt hKE).trans ?_
      have hnorm : 0 ≤ witnessTreeNorm b (n+3) h η := by unfold witnessTreeNorm; positivity
      rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hnorm]
      unfold witnessTreeNorm A
      let θ := Real.sqrt (2*η)
      have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
      have hθ : θ < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa [θ] using hη₂)
      have hgeom : ∑ i ∈ Finset.range h, θ^i ≤ 1/(1-θ) := by
        apply (le_div_iff₀ (sub_pos.mpr hθ)).mpr
        exact (geom_sum_mul_of_le_one hθ.le h).le.trans (sub_le_self _ (pow_nonneg hθ0 _))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      calc
        _ ≤ Real.sqrt (4*(b : ℝ)^(n+3)) * (1/(1-θ)) :=
          mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hscale : G.energy (fun e => s*j.extend J e) = s^2*G.energy (j.extend J) := by
      simp [energy,mul_pow,Finset.mul_sum]
    have hboundJ : Real.sqrt (G.energy (fun e => s*j.extend J e)) ≤ Real.sqrt s * C := by
      rw [hscale,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq_eq_abs,abs_of_nonneg hs,j.energy_extend]
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJE) hs).trans ?_
      change s * Real.sqrt (η^h*C^2) ≤ _
      rw [Real.sqrt_mul (pow_nonneg hη _),Real.sqrt_sq_eq_abs,abs_of_nonneg hC,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hC
      have ht : s * η^h ≤ 1 := by
        change (2 : ℝ)^h*η^h ≤ 1
        rw [← mul_pow]
        exact pow_le_one₀ (by positivity) hη₂.le
      have hv := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hs)
      rw [mul_one,← mul_assoc,← pow_two s,Real.sqrt_mul (sq_nonneg s),
        Real.sqrt_sq_eq_abs,abs_of_nonneg hs] at hv
      exact hv
    have hnorm : Real.sqrt (G.energy flow) ≤ Real.sqrt s * (A+C) := by
      refine (current_energy_sqrt_add G _ _).trans ?_
      rw [mul_add]
      exact add_le_add hboundK hboundJ
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
    rw [Real.sq_sqrt (show 0 ≤ G.energy flow by unfold energy; positivity),
      mul_pow,Real.sq_sqrt hs] at hsq
    simpa only [s,A,C,add_assoc] using hsq

  · have hgoodAnc (x : Site (n+3)) (hx : x ∈ ancSupport) : good x := by
      have hout {k : ℕ} {r : Finset (Site (n+3))} (hh : ∀ z ∈ r, physicalTileGood b good k z)
          (hx : x ∈ physicalTileFrontier b k good r k) : good x := by
        have := physicalTileFrontier_good hb0 good r hh k le_rfl x hx
        simpa only [Nat.sub_self,physicalTileGood,goodAt] using this
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hx
        exact hout (fun _ hz => (Finset.mem_filter.mp hz).2) hr
      · exact hout (groundAugmentedGood_roots hb0 base (root m) ghost htop) hx
    have hgoodJ : GoodEdgeSupport ancSupport good J :=
      fun e _ => ⟨hgoodAnc _ ((positiveTileLevel ancSupport).tail e).property,
        hgoodAnc _ ((positiveTileLevel ancSupport).head e).property⟩
    exact (hgoodK.extend Finset.subset_union_left).add
      ((hgoodJ.extend Finset.subset_union_right).scale s)

end LorentzMirror.Retention
