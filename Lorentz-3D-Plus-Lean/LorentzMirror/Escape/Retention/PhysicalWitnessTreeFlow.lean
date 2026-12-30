import LorentzMirror.Escape.Retention.PhysicalWitnessSupport
import LorentzMirror.Escape.Retention.WitnessScaleSum
import LorentzMirror.Escape.Retention.PhysicalGroundTile
import LorentzMirror.Escape.Retention.PhysicalWitnessFamilyCount

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

theorem extend_ambient_divergence {d : ℕ} {s t : Finset (Site d)}
    (hst : s ⊆ t) (J : (positiveTileLevel s).Edge → ℝ) (w : Site d → ℝ)
    (hin : ∀ x : (positiveTileLevel s).Vertex, (positiveTileLevel s).divergence J x = w x.val)
    (hout : ∀ x ∉ s, w x = 0) (x : (positiveTileLevel t).Vertex) :
    (positiveTileLevel t).divergence ((positiveTileEmbedding hst).extend J) x = w x.val := by
  let e := positiveTileEmbedding hst
  by_cases h : x.val ∈ s
  · let a : (positiveTileLevel s).Vertex := ⟨x.val,h⟩
    have he : e.vertex a = x := Subtype.ext (positiveTileEmbedding_vertex_val hst a)
    exact (congrArg ((positiveTileLevel t).divergence (e.extend J)) he).symm.trans
      ((e.divergence_extend_at J a).trans (hin a))
  · have hn : x ∉ Set.range e.vertex := by
      rintro ⟨a,ha⟩
      have he := (congrArg (fun y : ↥t => y.val) ha)
      apply h
      rw [← he,positiveTileEmbedding_vertex_val]
      exact a.property
    exact (e.divergence_extend_outside J x hn).trans (hout x.val h).symm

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

/-- The explicit geometric norm budget for a recursive witness
at the elementary scale. -/
noncomputable def witnessTreeNorm (b d h : ℕ) (η : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ)^h) * Real.sqrt (4*(b : ℝ)^d) *
    (∑ i ∈ Finset.range h, (Real.sqrt (2*η))^i)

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
theorem TileWitness.treeFlowWithCode {b n : ℕ} (hb : 3 ≤ b) (base : Site (n+3) → Prop)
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
        L.energy J ≤ (witnessTreeNorm b (n+3) h η)^2 := by
  classical
  induction h with
  | zero =>
    intro support L η
    refine ⟨{w.good},by simp [support,fullTileSupport_zero],by simp,fun _ => w.bad,?_,?_,
      (),by simp [BadWitnessCode.leaves],fun _ => 0,?_,?_⟩
    · intro a ha c hc _
      simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hc).symm
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨w.good_test,w.bad_test,w.edge.symm,by simp [support,fullTileSupport_zero]⟩
    · intro x
      simp [divergence,currentDivergence,physicalTileMass,physicalDescendantWeight]
    · simp [energy,witnessTreeNorm]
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
    obtain ⟨S,hSA,hcardS,badS,hSInj,hSBad,codeS,hcodeS,J,hJ,hEJ⟩ := ih w₀
    obtain ⟨T,hTB,hcardT,badT,hTInj,hTBad,codeT,hcodeT,K,hK,hEK⟩ := ih w₁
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
      code,hcodeUnion,fun e => f e+q e,?_,?_⟩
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
      change L.divergence FJ x+L.divergence FK x+(2 : ℝ)^h*L.divergence FQ x = _
      rw [hJa,hKa,hQa,hsum,pow_succ]
      change _ = _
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

/-- The witness current with the same divergence and energy, forgetting
the finite code for its bad leaf family. -/
theorem TileWitness.treeFlow {b n : ℕ} (hb : 3 ≤ b) (base : Site (n+3) → Prop)
    (h : ℕ) (w : TileWitness b base h) :
    let support := fullTileSupport b {w.bad,w.good} h
    let L := positiveTileLevel support
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ leafs : Finset (Site (n+3)), leafs ⊆ support ∧ leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3),
        Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, base x ∧ ¬base (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ support) ∧
      ∃ J : L.Edge → ℝ,
        (∀ x : L.Vertex, L.divergence J x =
          (if x.val ∈ leafs then 1 else 0) -
            (2 : ℝ)^h*physicalTileMass b h base w.good h x.val) ∧
        L.energy J ≤ (witnessTreeNorm b (n+3) h η)^2 := by
  intro support L η
  obtain ⟨leafs,hleafs,hcard,near,hinj,hnear,_,_,J,hJ,hE⟩ := w.treeFlowWithCode hb base h
  exact ⟨leafs,hleafs,hcard,near,hinj,hnear,J,hJ,hE⟩

theorem physicalGroundTile_current_mass (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis) :
    let good := groundAugmentedGood b h ghost base
    let L := positiveTileLevel (physicalTileFrontier b h good {root,ghost} h)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : L.Edge → ℝ,
      (∀ x : L.Vertex, L.divergence J x =
        physicalTileMass b h good root h x.val - physicalTileMass b h good ghost h x.val) ∧
      L.energy J ≤ η^h := by
  intro good L η
  obtain ⟨J,hJ,hE⟩ := physicalGroundTile_current b n h hb base root ghost axis hroot hface
  refine ⟨J,?_,hE⟩
  intro x
  have he := congrFun hJ x
  unfold physicalTileMass
  rw [← physicalDescendantWeight_sub]
  have hh := descendantWeights_eq_physicalDescendantWeight (by omega : 0 < b) good
    ({root,ghost} : Finset (Site (n+3)))
    (fun y => (if y = root then 1 else 0)-(if y = ghost then 1 else 0)) h x
  refine he.trans ?_
  refine Eq.trans ?_ hh
  congr 1
  funext y
  exact congrArg₂ (·-·) (ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))
    (ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))

set_option maxHeartbeats 1600000 in
/-- A top-level witness adjacent through its good member to the
artificial copy can send all `2^h` good leaf sources to that copy.
Both physical current systems are embedded into the same full
elementary lattice graph and the refined good-root mass cancels. -/
theorem TileWitness.treeFlow_to_artificialWithCode (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (ghost : Site (n+3)) (axis : Fin (n+3))
    (w : TileWitness b (groundAugmentedGood b h ghost base) h)
    (hroot : physicalTileGood b base h w.good) (hface : axisStep w.good ghost axis) :
    let good := groundAugmentedGood b h ghost base
    let support := fullTileSupport b {w.bad,w.good,ghost} h
    let L := positiveTileLevel support
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ leafs : Finset (Site (n+3)), leafs ⊆ support ∧ leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3), Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, good x ∧ ¬good (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ support) ∧
      ∃ code : BadWitnessCode b (n+3) h, leafs.image badNeighbor = code.leaves h w.bad ∧
      ∃ J : L.Edge → ℝ,
        (∀ x : L.Vertex, L.divergence J x =
          (if x.val ∈ leafs then 1 else 0) - (2 : ℝ)^h * physicalTileMass b h good ghost h x.val) ∧
        L.energy J ≤ (witnessTreeNorm b (n+3) h η +
          Real.sqrt (((2 : ℝ)^h)^2*η^h))^2 := by
  classical
  intro good support L η
  have hb0 : 0 < b := by omega
  let A := fullTileSupport b {w.bad,w.good} h
  let C := physicalTileFrontier b h good {w.good,ghost} h
  have hA : A ⊆ support := fullTileSupport_mono hb0 (by simp) h
  have hC : C ⊆ support := physicalTileFrontier_subset_full hb0 good (by simp) h
  obtain ⟨S,hS,hcard,bad,hbad,hinfo,code,hcode,J,hJ,hEJ⟩ := w.treeFlowWithCode hb good h
  obtain ⟨K,hK,hEK⟩ := physicalGroundTile_current_mass b n h hb base w.good ghost axis hroot hface
  let f := (positiveTileEmbedding hA).extend J
  let q := fun e => (2 : ℝ)^h*(positiveTileEmbedding hC).extend K e
  refine ⟨S,hS.trans hA,hcard,bad,hbad,?_,code,hcode,fun e => f e+q e,?_,?_⟩
  · intro x hx
    obtain ⟨hh,hb',he,hm⟩ := hinfo x hx
    exact ⟨hh,hb',he,hA hm⟩
  · intro x
    have hf := extend_ambient_divergence hA J
      (fun y => (if y ∈ S then 1 else 0)-(2 : ℝ)^h*physicalTileMass b h good w.good h y) hJ
      (fun y hy => by
        have hn : y ∉ S := fun he => hy (hS he)
        have hz := physicalTileMass_zero_off_full (h := h) hb0 good
          (show w.good ∈ ({w.bad,w.good} : Finset (Site (n+3))) by simp) h y hy
        simp [hn,hz]) x
    have hk := extend_ambient_divergence hC K
      (fun y => physicalTileMass b h good w.good h y-physicalTileMass b h good ghost h y) hK
      (fun y hy => by
        have hz (z : Site (n+3)) (hz : z ∈ ({w.good,ghost} : Finset (Site (n+3)))) :
            physicalTileMass b h good z h y = 0 := by
          unfold physicalTileMass
          refine physicalDescendantWeight_eq_zero_outside hb0 good
            ({w.good,ghost} : Finset (Site (n+3))) _ ?_ h y hy
          intro x hx
          have hne : x ≠ z := fun he => hx (he.symm ▸ hz)
          simp [hne]
        simp [hz w.good (by simp),hz ghost (by simp)]) x
    rw [divergence_add]
    unfold f q
    rw [divergence_scale,hf,hk]
    ring
  · have hJ' : L.energy f ≤ (witnessTreeNorm b (n+3) h η)^2 := by
      unfold f
      rwa [EdgeEmbedding.energy_extend]
    have hK' : L.energy q ≤ ((2 : ℝ)^h)^2*η^h := by
      unfold q
      rw [energy_scale,EdgeEmbedding.energy_extend]
      exact mul_le_mul_of_nonneg_left hEK (by positivity)
    have hn := (current_energy_sqrt_add L f q).trans
      (add_le_add (Real.sqrt_le_sqrt hJ') (Real.sqrt_le_sqrt hK'))
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (witnessTreeNorm_nonneg ..)] at hn
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rwa [Real.sq_sqrt (show 0 ≤ L.energy (fun e => f e+q e) by unfold energy; positivity)] at hsq

/-- Forget the finite leaf-family code of the top witness current. -/
theorem TileWitness.treeFlow_to_artificial (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (ghost : Site (n+3)) (axis : Fin (n+3))
    (w : TileWitness b (groundAugmentedGood b h ghost base) h)
    (hroot : physicalTileGood b base h w.good) (hface : axisStep w.good ghost axis) :
    let good := groundAugmentedGood b h ghost base
    let support := fullTileSupport b {w.bad,w.good,ghost} h
    let L := positiveTileLevel support
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ leafs : Finset (Site (n+3)), leafs ⊆ support ∧ leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3), Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, good x ∧ ¬good (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ support) ∧
      ∃ J : L.Edge → ℝ,
        (∀ x : L.Vertex, L.divergence J x =
          (if x.val ∈ leafs then 1 else 0) - (2 : ℝ)^h * physicalTileMass b h good ghost h x.val) ∧
        L.energy J ≤ (witnessTreeNorm b (n+3) h η +
          Real.sqrt (((2 : ℝ)^h)^2*η^h))^2 := by
  intro good support L η
  obtain ⟨S,hS,hcard,bad,hbad,hinfo,_,_,J,hJ,hEJ⟩ :=
    treeFlow_to_artificialWithCode b n h hb base ghost axis w hroot hface
  exact ⟨S,hS,hcard,bad,hbad,hinfo,J,hJ,hEJ⟩

/-- The norm budget of the entire physical witness tree plus the
top transfer has squared cost proportional to the number of leaves
when the physical refinement factor satisfies `2*η < 1`. -/
theorem witnessTree_ground_budget_le (b d h : ℕ) {η : ℝ} (hη : 0 ≤ η) (hη' : 2*η < 1) :
    (witnessTreeNorm b d h η+Real.sqrt (((2 : ℝ)^h)^2*η^h))^2 ≤
      (2 : ℝ)^h*(Real.sqrt (4*(b : ℝ)^d)/(1-Real.sqrt (2*η))+1)^2 := by
  let s := (2 : ℝ)^h
  let a := Real.sqrt (4*(b : ℝ)^d)
  let q := Real.sqrt (2*η)
  have hs : 0 ≤ s := by positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq' : q < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hη')
  have hsum : (∑ i ∈ Finset.range h, q^i) ≤ 1/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    exact (geom_sum_mul_of_le_one hq'.le h).le.trans (sub_le_self _ (pow_nonneg hq _))
  have htree : witnessTreeNorm b d h η ≤ Real.sqrt s*(a/(1-q)) := by
    change (Real.sqrt s*a)*_ ≤ _
    rw [← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsum) (by positivity)
  have htop : Real.sqrt (s^2*η^h) ≤ Real.sqrt s := by
    apply Real.sqrt_le_sqrt
    rw [pow_two,mul_assoc]
    change s*((2 : ℝ)^h*η^h) ≤ s
    rw [← mul_pow]
    have hp : (2*η)^h ≤ 1 := pow_le_one₀ (by positivity) hη'.le
    simpa using mul_le_mul_of_nonneg_left hp hs
  have he : witnessTreeNorm b d h η+Real.sqrt (s^2*η^h) ≤
      Real.sqrt s*(a/(1-q)+1) := by
    rw [mul_add,mul_one]
    exact add_le_add htree htop
  have hnonneg : 0 ≤ witnessTreeNorm b d h η+Real.sqrt (s^2*η^h) :=
    add_nonneg (witnessTreeNorm_nonneg ..) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ hnonneg he 2
  rwa [mul_pow,Real.sq_sqrt hs] at hsq

/-- A concrete branching scale sufficient for the geometric witness
bound in dimension `n+3`. It is independent of the tree height. -/
theorem physical_witness_eta_lt_half (b n : ℕ)
    (hb : 4*(n+3)*(12+30*(n+6)) < b) :
    2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))) < 1 := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpowNat : b ≤ b^(n+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < b by omega)
      (show 1 ≤ n+1 by omega)
  have hpow : (b : ℝ) ≤ (b : ℝ)^(n+1) := by exact_mod_cast hpowNat
  have hn : 4*((n : ℝ)+3)*(12+30*((n : ℝ)+6)) < (b : ℝ) := by exact_mod_cast hb
  push_cast
  rw [← mul_div_assoc,← mul_div_assoc]
  exact (div_lt_one (pow_pos hb0 _)).mpr (by nlinarith only [hn,hpow])

end LorentzMirror.Retention
