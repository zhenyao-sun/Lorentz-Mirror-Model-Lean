import LorentzMirror.Homogenization.SignedErgodicity.AncestorMeanGround

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- Split mass is nonnegative everywhere, including away from the
retained frontier. -/
theorem physicalTileMass_nonneg {d : ℕ} (b h : ℕ) (base : Site d → Prop)
    (a : Site d) (k : ℕ) (x : Site d) : 0 ≤ physicalTileMass b h base a k x := by
  unfold physicalTileMass
  induction k generalizing x with
  | zero => simp [physicalDescendantWeight]; positivity
  | succ k ih =>
    unfold physicalDescendantWeight
    split
    · exact div_nonneg (ih _) (Nat.cast_nonneg _)
    · exact le_rfl

/-- Each retained descendant receives at least the mass of one site
under the uniform split on the complete tile tree. -/
theorem physicalTileMass_lower {d b h : ℕ} (hb : 0 < b) (base : Site d → Prop)
    (a : Site d) (k : ℕ) (x : Site d) (hx : x ∈ physicalTileFrontier b h base {a} k) :
    ((b : ℝ)^d)^k * physicalTileMass b h base a k x ≥ 1 := by
  classical
  induction k generalizing x with
  | zero =>
    change x ∈ ({a} : Finset (Site d)) at hx
    rw [Finset.mem_singleton.mp hx]
    simp [physicalTileMass,physicalDescendantWeight]
  | succ k ih =>
    obtain ⟨hp,ht⟩ := (mem_retainedTileChildren hb _ _ _).mp hx
    let children := goodChildren b (tileParent b x) (physicalChildTest b h base k)
    have hchild : x ∈ children :=
      Finset.mem_filter.mpr ⟨(mem_physicalChildren hb _ _).mpr rfl,ht⟩
    have hpos : (0 : ℝ) < children.card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hchild⟩
    have hc : (children.card : ℝ) ≤ (b : ℝ)^d := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (physicalChildren_card _)
    have hprev := ih (tileParent b x) hp
    change 1 ≤ ((b : ℝ)^d)^(k+1) *
      (if physicalChildTest b h base k x then
        physicalTileMass b h base a k (tileParent b x) / (children.card : ℝ) else 0)
    rw [if_pos ht,← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    rw [one_mul,pow_succ]
    have hA := mul_le_mul_of_nonneg_right hprev (pow_nonneg (by positivity : (0 : ℝ) ≤ b) d)
    calc
      _ ≤ _ := hc
      _ ≤ _ := by nlinarith only [hA]

/-- Each globally retained elementary cell belongs to the local retained
descendants of its own level-h ancestor. -/
theorem retained_descends_from_own_ancestor {d b H h : ℕ} (hb : 0 < b) (hh : h ≤ H)
    (base : Site d → Prop) (roots : Finset (Site d)) {z : Site d}
    (hz : z ∈ physicalTileFrontier b H base roots H) :
    z ∈ physicalTileFrontier b h base {(tileParent b)^[h] z} h := by
  let parent := (tileParent b)^[h] z
  have ha : parent ∈ physicalTileFrontier b H base roots (H-h) := by
    apply frontier_ancestor hb base roots (H-h) h
    rwa [Nat.sub_add_cancel hh]
  have hp : ({parent} : Finset (Site d)) ⊆ physicalTileFrontier b H base roots (H-h) :=
    Finset.singleton_subset_iff.mpr ha
  have he := physicalTileFrontier_shift_mem hb base roots {parent} (H-h) (Nat.sub_le _ _) hp h z
  rw [Nat.sub_sub_self hh, Nat.sub_add_cancel hh] at he
  exact he.mpr ⟨hz,Finset.mem_singleton_self _⟩

end LorentzMirror.Moments

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- A nonnegative weighted elementary-cell load is dominated by one
actual split mass per selected ancestor. The bound is quadratic in
the total load, with the retained-current decay in the ancestor level. -/
theorem physicalAncestorCoveredMeanGround (b n H h : ℕ) (hb : 3 ≤ b) (hh : h ≤ H)
    (base : Site (n+3) → Prop) (a ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base H a) (hface : axisStep a ghost axis)
    (S : Finset ↥(physicalTileFrontier b H base {a} H))
    (w : ↥(physicalTileFrontier b H base {a} H) → ℝ) (M₀ : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ M₀) (hM₀ : 0 ≤ M₀)
    (U : ↥(physicalTileFrontier b H base {a} H) → ℝ) (hU : ∀ x, 0 ≤ U x) :
    let real := physicalTileFrontier b H base {a} H
    let A := S.image (fun x => (tileParent b)^[h] x.val)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := tileCurrentLevel (projectionGroundSites b H {a} real)
    let v := projectionZeroExtend U
    η < 1 →
    (∑ x ∈ S, w x * U x)^2 ≤
      (M₀*((b : ℝ)^(n+3))^h*A.card)^2 *
        (η^h*(Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2) *
          ∑ e : G.Edge, (v (G.tail e).val-v (G.head e).val)^2 := by
  intro real A η G v hη
  let good := groundAugmentedGood b H ghost base
  let mass (c : Site (n+3)) (x : ↥real) := physicalTileMass b h good c h x.val
  let avg (c : Site (n+3)) := ∑ x : real, mass c x * U x
  let q (x : ↥real) := (tileParent b)^[h] x.val
  let Z := ((b : ℝ)^(n+3))^h
  let K := η^h*(Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
  let E := ∑ e : G.Edge, (v (G.tail e).val-v (G.head e).val)^2
  have hb₀ : 0 < b := by omega
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hK : 0 ≤ K := by dsimp [K,η]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmass (c : Site (n+3)) (x : ↥real) : 0 ≤ mass c x :=
    physicalTileMass_nonneg b h good c h x.val
  have havg (c : Site (n+3)) (hc : c ∈ A) : avg c ≤ √(K*E) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    exact Real.le_sqrt_of_sq_le
      (physicalAncestorMeanGround_test b n H h hb hh base a ghost axis hroot hface x U hη)
  have hleaf (x : ↥real) : 1 ≤ Z*mass (q x) x := by
    have hsub : physicalTileFrontier b H base {a} H ⊆ physicalTileFrontier b H good {a} H :=
      physicalTileFrontier_mono_base hb₀ (fun _ hz => Or.inl hz) {a} H
    have hx := hsub x.property
    exact physicalTileMass_lower hb₀ good (q x) h x.val
      (retained_descends_from_own_ancestor hb₀ hh good {a} hx)
  have hcover (x : ↥real) (hx : x ∈ S) : 1 ≤ Z*(∑ c ∈ A, mass c x) := by
    exact (hleaf x).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun c => mass c x) (fun c _ => hmass c x)
        (Finset.mem_image.mpr ⟨x,hx,rfl⟩)) hZ)
  have hsum : (∑ x ∈ S, w x*U x) ≤ M₀*Z*(A.card : ℝ)*√(K*E) := by
    calc
      _ ≤ ∑ x ∈ S, M₀*(Z*(∑ c ∈ A, mass c x))*U x := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_right
          ((hw x hx).2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcover x hx) hM₀))
          (hU x)
      _ = M₀*Z*∑ c ∈ A, ∑ x ∈ S, mass c x*U x := by
        simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ M₀*Z*∑ c ∈ A, avg c := by
        gcongr with c hc
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (hmass c x) (hU x))
      _ ≤ _ := by
        rw [mul_assoc (M₀*Z),← nsmul_eq_mul,← Finset.sum_const]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum havg) (by positivity)
  have hn : 0 ≤ ∑ x ∈ S, w x*U x :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (hw x hx).1 (hU x))
  have hs := pow_le_pow_left₀ hn hsum 2
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ K*E),← mul_assoc] at hs
  exact hs

end LorentzMirror.Moments
