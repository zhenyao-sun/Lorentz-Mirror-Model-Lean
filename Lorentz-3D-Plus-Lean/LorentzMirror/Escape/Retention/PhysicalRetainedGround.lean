import LorentzMirror.Escape.Retention.PhysicalRetainedAncestorCurrent
import LorentzMirror.Escape.Retention.PhysicalWitnessTreeFlow

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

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

private theorem divergence_add (G : CurrentLevel) (J K : G.Edge → ℝ) (x : G.Vertex) :
    G.divergence (fun e => J e+K e) x = G.divergence J x+G.divergence K x := by
  unfold divergence currentDivergence
  have he (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a+b else 0) = (if q then a else 0)+(if q then b else 0) := by split <;> simp
  simp only [he,Finset.sum_add_distrib]
  ring

private theorem divergence_sum (G : CurrentLevel) (m : ℕ)
    (J : ℕ → G.Edge → ℝ) (x : G.Vertex) :
    G.divergence (fun e => ∑ r ∈ Finset.range m, J r e) x =
      ∑ r ∈ Finset.range m, G.divergence (J r) x := by
  induction m with
  | zero => simp [divergence,currentDivergence]
  | succ m ih => simp_rw [Finset.sum_range_succ,divergence_add,ih]

/-- Route an arbitrary retained tile through every good sibling
grid on its ancestor chain, then to an adjacent artificial top
tile. Every local current is the refined physical current. -/
theorem physicalRetainedCurrent_to_artificial
    (b n h m : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root : ℕ → Site (n+3))
    (ghost : Site (n+3)) (axis : Fin (n+3))
    (htop : physicalTileGood b base (h+m) (root m))
    (hface : axisStep (root m) ghost axis) :
    let good := groundAugmentedGood b (h+m) ghost base
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let loc (r : ℕ) := physicalTileFrontier b (h+r) good
      (goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) (h+r)
    let topSupport := physicalTileFrontier b (h+m) good {root m,ghost} (h+m)
    let support := ((Finset.range m).biUnion loc) ∪ topSupport
    let G := positiveTileLevel support
    (∀ r < m, root r ∈ goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) →
    (∀ r < m, ((physicalChildren b (root (r+1))).filter
      fun x => ¬physicalTileGood b good (h+r) x).card ≤ 1) →
    η < 1 →
    ∃ J : G.Edge → ℝ,
      (∀ x : G.Vertex, G.divergence J x = physicalTileMass b h good (root 0) h x.val -
        physicalTileMass b (h+m) good ghost (h+m) x.val) ∧
      G.energy J ≤ η^h*(Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 := by
  classical
  intro good η loc topSupport support G hchild hhole hη'
  have hb0 : 0 < b := by omega
  have hη : 0 ≤ η := by dsimp [η]; positivity
  let D := ((b^(n+3) : ℕ) : ℝ)
  let ancestorMass r := fun x : G.Vertex => physicalTileMass b (h+r) good (root r) (h+r) x.val
  let ground := fun x : G.Vertex => physicalTileMass b (h+m) good ghost (h+m) x.val
  have localFlow (r : ℕ) (hr : r < m) : ∃ J : G.Edge → ℝ,
      (∀ x, G.divergence J x = ancestorMass r x - ancestorMass (r+1) x) ∧ G.energy J ≤ η^(h+r)*D := by
    obtain ⟨J,hJ,hE⟩ := physicalRetainedAncestor_current b n (h+r) hb good (root (r+1)) (root r)
      (hchild r hr) (hhole r hr)
    have hs : loc r ⊆ support := fun x hx =>
      Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr hr,hx⟩))
    let e := positiveTileEmbedding hs
    let w x := physicalTileMass b (h+r) good (root r) (h+r) x -
      physicalTileMass b (h+r+1) good (root (r+1)) (h+r+1) x
    refine ⟨e.extend J,?_,(e.energy_extend J).le.trans hE⟩
    intro x
    simpa only [w,ancestorMass,Nat.add_assoc] using extend_ambient_divergence hs J w hJ
      (ancestor_mass_difference_zero hb0 _ _ _ (hchild r hr)) x
  let K r : G.Edge → ℝ := if hr : r < m then (localFlow r hr).choose else fun _ => 0
  have hK (r : ℕ) (hr : r < m) :
      (∀ x, G.divergence (K r) x = ancestorMass r x - ancestorMass (r+1) x) ∧
        G.energy (K r) ≤ η^(h+r)*D := by
    simpa only [K,dif_pos hr] using (localFlow r hr).choose_spec
  obtain ⟨g,hg,hgE⟩ := physicalGroundTile_current_mass b n (h+m) hb base (root m) ghost axis htop hface
  have hs : topSupport ⊆ support := Finset.subset_union_right
  let ge := positiveTileEmbedding hs
  let top := ge.extend g
  have htopDiv (x : G.Vertex) : G.divergence top x = ancestorMass m x-ground x :=
    extend_ambient_divergence hs g _ hg (parent_ground_difference_zero hb0 good _ _) x
  have htopE : G.energy top ≤ η^(h+m) := (ge.energy_extend g).le.trans hgE
  let flow : G.Edge → ℝ := fun e => (∑ r ∈ Finset.range m, K r e)+top e
  refine ⟨flow,?_,?_⟩
  · intro x
    change G.divergence (fun e => (∑ r ∈ Finset.range m, K r e)+top e) x = _
    rw [divergence_add,divergence_sum,htopDiv]
    have hsum : (∑ r ∈ Finset.range m, G.divergence (K r) x) = ancestorMass 0 x-ancestorMass m x := by
      calc
        _ = ∑ r ∈ Finset.range m, (ancestorMass r x-ancestorMass (r+1) x) :=
          Finset.sum_congr rfl fun r hr => (hK r (Finset.mem_range.mp hr)).1 x
        _ = _ := by
          have hf (k : ℕ) : (∑ r ∈ Finset.range k, (ancestorMass r x-ancestorMass (r+1) x)) = ancestorMass 0 x-ancestorMass k x := by
            induction k with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ,ih]; ring
          exact hf m
    rw [hsum]
    change ancestorMass 0 x-ancestorMass m x+(ancestorMass m x-ground x) = ancestorMass 0 x-ground x
    ring
  · let θ := Real.sqrt η
    have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
    have hθ : θ < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hη')
    have hθpow (k : ℕ) : Real.sqrt (η^k) = θ^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg hη _),ih]
    have hsgeom : ∑ r ∈ Finset.range m, θ^r ≤ 1/(1-θ) := by
      apply (le_div_iff₀ (sub_pos.mpr hθ)).mpr
      exact (geom_sum_mul_of_le_one hθ.le m).le.trans (sub_le_self _ (pow_nonneg hθ0 _))
    have hnorm : Real.sqrt (G.energy (fun e => ∑ r ∈ Finset.range m, K r e)) ≤
        θ^h * (Real.sqrt D/(1-θ)) := by
      refine (current_energy_sqrt_sum G _ _).trans ?_
      calc
        _ ≤ ∑ r ∈ Finset.range m, (θ^h*Real.sqrt D)*θ^r := by
          refine Finset.sum_le_sum fun r hr =>
            (Real.sqrt_le_sqrt (hK r (Finset.mem_range.mp hr)).2).trans_eq ?_
          rw [Real.sqrt_mul (pow_nonneg hη _),hθpow,pow_add]
          ring
        _ ≤ _ := by
          rw [← Finset.mul_sum,← mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsgeom) (mul_nonneg (pow_nonneg hθ0 _) (Real.sqrt_nonneg _))
    have htopnorm : Real.sqrt (G.energy top) ≤ θ^h := by
      refine (Real.sqrt_le_sqrt htopE).trans ?_
      rw [hθpow,pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0 hθ.le) (pow_nonneg hθ0 _)).trans_eq (mul_one _)
    have hsum := (current_energy_sqrt_add G (fun e => ∑ r ∈ Finset.range m, K r e) top).trans
      (add_le_add hnorm htopnorm)
    have hsum' : Real.sqrt (G.energy flow) ≤ θ^h*(Real.sqrt D/(1-θ)+1) := by
      rw [mul_add,mul_one]
      exact hsum
    have hn : 0 ≤ G.energy flow := by unfold energy; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum' 2
    rw [Real.sq_sqrt hn,mul_pow,← pow_mul,mul_comm h 2,pow_mul,Real.sq_sqrt hη] at hsq
    exact hsq

/-- A physical witness below the top sends all its good leaf
sources to artificial ground through the retained ancestors of
its good member. The bound is uniform in the number of ancestors. -/
theorem TileWitness.treeFlow_through_retainedAncestorsWithCode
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
    ∃ leafs : Finset (Site (n+3)), leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3),
        Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, good x ∧ ¬good (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ treeSupport) ∧
      ∃ code : BadWitnessCode b (n+3) h, leafs.image badNeighbor = code.leaves h w.bad ∧
      ∃ J : G.Edge → ℝ,
        (∀ x : G.Vertex, G.divergence J x = (if x.val ∈ leafs then 1 else 0) -
          (2 : ℝ)^h * physicalTileMass b (h+m) good ghost (h+m) x.val) ∧
        G.energy J ≤ (2 : ℝ)^h * (Real.sqrt (4*(b : ℝ)^(n+3)) /
          (1-Real.sqrt (2*η)) + Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 := by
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
  obtain ⟨leafs,hleafs,hcard,near,hinj,hnear,code,hcode,K,hK,hKE⟩ := w.treeFlowWithCode hb good h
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
  refine ⟨leafs,hcard,near,hinj,hnear,code,hcode,flow,?_,?_⟩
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

/-- Forget the finite leaf-family code of the grounded ancestor current. -/
theorem TileWitness.treeFlow_through_retainedAncestors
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
    ∃ leafs : Finset (Site (n+3)), leafs.card = 2^h ∧
      ∃ badNeighbor : Site (n+3) → Site (n+3),
        Set.InjOn badNeighbor leafs ∧
        (∀ x ∈ leafs, good x ∧ ¬good (badNeighbor x) ∧
          (tileGrid (n+3)).Adj x (badNeighbor x) ∧ badNeighbor x ∈ treeSupport) ∧
      ∃ J : G.Edge → ℝ,
        (∀ x : G.Vertex, G.divergence J x = (if x.val ∈ leafs then 1 else 0) -
          (2 : ℝ)^h * physicalTileMass b (h+m) good ghost (h+m) x.val) ∧
        G.energy J ≤ (2 : ℝ)^h * (Real.sqrt (4*(b : ℝ)^(n+3)) /
          (1-Real.sqrt (2*η)) + Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 := by
  intro good η ancSupport treeSupport G hchild hhole hη₂
  obtain ⟨leafs,hcard,near,hinj,hnear,_,_,J,hJ,hEJ⟩ :=
    treeFlow_through_retainedAncestorsWithCode b n h m hb base root ghost axis htop hface w hw
      hchild hhole hη₂
  exact ⟨leafs,hcard,near,hinj,hnear,J,hJ,hEJ⟩

end LorentzMirror.Retention
