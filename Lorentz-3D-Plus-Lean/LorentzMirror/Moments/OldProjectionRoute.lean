import LorentzMirror.Moments.PhysicalGroundedDual

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel SimpleGraph
open scoped Classical BigOperators

/-- Larger base tests retain every previously retained cell at each
depth in the physical hierarchy. -/
theorem physicalTileFrontier_mono_base {d b top : ℕ} (hb : 0 < b)
    {old new : Site d → Prop} (hbase : ∀ x, old x → new x) (roots : Finset (Site d)) (k : ℕ) :
    physicalTileFrontier b top old roots k ⊆ physicalTileFrontier b top new roots k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    intro x hx
    change x ∈ retainedTileChildren b (physicalTileFrontier b top old roots k)
      (physicalChildTest b top old k) at hx
    change x ∈ retainedTileChildren b (physicalTileFrontier b top new roots k)
      (physicalChildTest b top new k)
    obtain ⟨hp, ht⟩ := (mem_retainedTileChildren hb _ _ _).mp hx
    refine (mem_retainedTileChildren hb _ _ _).mpr ⟨ih hp, fun hk => ?_⟩
    exact goodAt_mono (L := fun _ => Site d) (fun _ => physicalChildren b) hbase _ _ (ht hk)

/-- The path from a new retained cell to its old projected destination
lies in the new retained descendants of the first old retained
ancestor. Its unit current is supported in that single block. -/
theorem RetainedProjection.oldToNew_unit (b n top : ℕ) (hb : 3 ≤ b)
    {old new : Site (n+3) → Prop} (hbase : ∀ x, old x → new x) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b old top x)
    {x : FullBottom b top roots} (q : RetainedProjection b top old roots x)
    (hx : x.val ∈ physicalTileFrontier b top new roots top) :
    let s := physicalTileFrontier b top new roots top
    let M := tileCurrentLevel s
    let y : s := ⟨q.target.val, physicalTileFrontier_mono_base (by omega : 0 < b) hbase roots top q.target.property⟩
    ∃ J : M.Edge → ℝ,
      (∀ v, M.divergence J v = (if (⟨x.val,hx⟩ : s) = v then 1 else 0) - (if y = v then 1 else 0)) ∧
      M.energy J ≤ (b : ℝ)^((n+3)*q.level) ∧
      ∀ e, J e ≠ 0 → (J e)^2 = 1 ∧
        (tileParent b)^[q.level] (M.tail e).val = (tileParent b)^[q.level] x.val := by
  classical
  intro s M y
  have hb' : 0 < b := by omega
  let j := q.level
  let a := (tileParent b)^[j] x.val
  let region := physicalTileFrontier b j new {a} j
  have ha : a ∈ physicalTileFrontier b top new roots (top-j) :=
    physicalTileFrontier_mono_base hb' hbase roots _ q.retainedAncestor
  have hsub : ({a} : Finset (Site (n+3))) ⊆ physicalTileFrontier b top new roots (top-j) := by
    simpa only [Finset.singleton_subset_iff] using ha
  have hr (z : Site (n+3)) : z ∈ region ↔ z ∈ s ∧ (tileParent b)^[j] z = a := by
    have he := physicalTileFrontier_shift_mem hb' new roots {a} (top-j) (Nat.sub_le _ _) hsub j z
    simpa only [Nat.sub_sub_self q.bounded, Nat.sub_add_cancel q.bounded,
      Finset.mem_singleton, region, s, j] using he
  have hg : ∀ z ∈ ({a} : Finset (Site (n+3))), physicalTileGood b new j z := by
    intro z hz
    have hroot (z) (hz : z ∈ roots) := goodAt_mono (L := fun _ => Site (n+3)) (fun _ => physicalChildren b) hbase top z (hgood z hz)
    have he := physicalTileFrontier_good hb' new roots hroot (top-j) (Nat.sub_le _ _) z (hsub hz)
    simpa only [Nat.sub_sub_self q.bounded, j] using he
  let u : region := ⟨x.val, (hr _).mpr ⟨hx,rfl⟩⟩
  let w : region := ⟨y.val, (hr _).mpr ⟨y.property,q.targetAncestor⟩⟩
  have hconn : ∀ x ∈ ({a} : Finset (Site (n+3))), ∀ y ∈ ({a} : Finset (Site (n+3))),
      Relation.ReflTransGen (fun u v => (tileGrid (n+3)).Adj u v ∧ v ∈ ({a} : Finset _)) x y := by
    intro s hs t ht
    rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]
  obtain ⟨p, hp, hlen⟩ := retainedFrontier_simplePath (x := u) (y := w)
    (physicalTileFrontier_reachable b n j hb new {a} hg hconn j _ u.property _ w.property)
  obtain ⟨J, hJ, hnorm, hs⟩ := finiteTilePath_unit_on_support region s p hp
    (fun z _ => ((hr _).mp z.property).1)
  have hcard := physicalAncestorBlock_card b j hb' region x.val (fun z hz => ((hr z).mp hz).2)
  have hlen' : p.length ≤ b^((n+3)*j) := by
    rw [Nat.mul_comm, pow_mul]
    exact hlen.le.trans hcard
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [hnorm]
    exact_mod_cast hlen'
  · intro e he
    obtain ⟨he',z,hz,ht⟩ := hs e he
    exact ⟨he',ht ▸ ((hr _).mp z.property).2⟩

variable {d : ℕ} in
/-- When one route starts at each distinct physical cell and stays
inside one ancestor block, the congestion factor is two. -/
theorem ancestorRouting_energy {E F : Type*} [Fintype E] [Fintype F]
    (b h : ℕ) (hb : 2 ≤ b) (source : F ↪ Site d) (level : F → ℕ)
    (hlevel : ∀ f, level f ≤ h) (z : E → Site d) (a : E → F → ℝ)
    (ha : ∀ e f, a e f ≠ 0 → (a e f) ^ 2 = 1)
    (hconf : ∀ e f, a e f ≠ 0 →
      (tileParent b)^[level f] (source f) = (tileParent b)^[level f] (z e))
    (hlen : ∀ f, (∑ e, (a e f) ^ 2) ≤ (b : ℝ) ^ (d * level f))
    (flow : F → ℝ) :
    (∑ e, (∑ f, a e f * flow f) ^ 2) ≤
      2 * ∑ f, (b : ℝ) ^ ((2 * d + 1) * level f) * (flow f) ^ 2 := by
  classical
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb₂ : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  let w (f : F) := (b : ℝ)^((d + 1) * level f)
  have hw (f : F) : 0 < w f := pow_pos hb₀ _
  have hgroup (e : E) (j : ℕ) :
      (∑ f ∈ Finset.univ.filter (fun f : F => level f = j), (a e f)^2 / w f) ≤
        ((b : ℝ)⁻¹)^j := by
    let S := Finset.univ.filter (fun f : F => level f = j ∧ a e f ≠ 0)
    let U := S.image source
    have hU : U.card ≤ (b ^ j) ^ d := by
      apply physicalAncestorBlock_card b j (by omega) U (z e)
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hf).2
      simpa only [he] using hconf e f hn
    have hS : S.card ≤ (b ^ j) ^ d := by
      simpa only [U, Finset.card_image_of_injective _ source.injective] using hU
    have hsum :
        (∑ f ∈ Finset.univ.filter (fun f : F => level f = j), (a e f)^2 / w f) =
          (S.card : ℝ) / (b : ℝ)^((d + 1) * j) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun f : F => level f = j)) (fun f => a e f ≠ 0)]
      have hz : ∑ f ∈ (Finset.univ.filter (fun f : F => level f = j)).filter
          (fun f => ¬a e f ≠ 0), (a e f)^2 / w f = 0 := by
        exact Finset.sum_eq_zero (fun f hf => by
          have hz : a e f = 0 := not_not.mp (Finset.mem_filter.mp hf).2
          simp [hz])
      rw [hz, add_zero]
      have heq : (Finset.univ.filter (fun f : F => level f = j)).filter
          (fun f => a e f ≠ 0) = S := by simp [S, Finset.filter_filter]
      rw [heq]
      have heq' : (∑ f ∈ S, (a e f)^2 / w f) = ∑ _f ∈ S, (1 : ℝ) / (b : ℝ)^((d + 1) * j) :=
        Finset.sum_congr rfl (fun f hf => by
          obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hf).2
          rw [ha e f hn]
          simp [w, he])
      rw [heq', Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum]
    have hcast : (S.card : ℝ) ≤ ((b : ℝ)^j)^d := by exact_mod_cast hS
    apply (div_le_iff₀ (pow_pos hb₀ _)).mpr
    have hm : ((b : ℝ)⁻¹)^j * (b : ℝ)^((d + 1) * j) = (b : ℝ)^(d * j) := by
      rw [add_mul, one_mul, pow_add, inv_pow]
      field_simp
    rw [hm]
    simpa only [← pow_mul, Nat.mul_comm j d] using hcast
  have hcong (e : E) : ∑ f, (a e f)^2 / w f ≤ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset F)) (t := Finset.range (h + 1))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevel f)))]
    calc
      _ ≤ ∑ j ∈ Finset.range (h + 1), ((b : ℝ)⁻¹)^j :=
        Finset.sum_le_sum (fun j _ => hgroup e j)
      _ ≤ _ := by
        have hsmall : (b : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hb₂
        have hgeo : (∑ i ∈ Finset.range (h + 1), ((b : ℝ)⁻¹)^i) ≤ 2 := by
          calc
            _ ≤ ∑ i ∈ Finset.range (h + 1), ((2 : ℝ)⁻¹)^i := Finset.sum_le_sum
              (fun i _ => pow_le_pow_left₀ (by positivity) hsmall i)
            _ ≤ _ := by
              rw [← Nat.Ico_zero_eq_range]
              have he := geom_sum_Ico_le_of_lt_one (m := 0) (n := h + 1)
                (x := ((2 : ℝ)⁻¹)) (by norm_num) (by norm_num)
              norm_num at he
              simpa [one_div] using he
        exact hgeo
  calc
    _ ≤ (2) * ∑ f, w f * (flow f)^2 * ∑ e, (a e f)^2 :=
      routed_flow_energy a w flow _ (fun e f hf => (ha e f hf).ge) hw (by positivity) hcong
    _ ≤ _ := by
      calc
        _ ≤ (2) * ∑ f, w f * (flow f)^2 * ((b : ℝ)^(d * level f)) := by
          gcongr with f
          exact hlen f
        _ = ∑ f, (2) * (w f * (flow f)^2 * ((b : ℝ)^(d * level f))) := by
          rw [Finset.mul_sum]
        _ = ∑ f, 2 * ((b : ℝ) ^ ((2 * d + 1) * level f) * (flow f)^2) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [show (2 * d + 1) * level f = (d + 1) * level f + d * level f by ring, pow_add]
          dsimp [w]
          ring
        _ = _ := by rw [Finset.mul_sum]


/-- Simultaneous deterministic charge for routing one flow unit per
newly retained cell to its old projected cell, with arbitrary
multiplicities in the source weights. -/
theorem oldToNew_projection_dual (b n top : ℕ) (hb : 3 ≤ b)
    {old new : Site (n+3) → Prop} (hbase : ∀ x, old x → new x) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b old top x) :
    let s := physicalTileFrontier b top new roots top
    let M := tileCurrentLevel s
    let x : s → FullBottom b top roots := fun i => ⟨i.val, by
      have hx := frontier_ancestor (by omega : 0 < b) new roots 0 top
        (by simpa only [Nat.zero_add] using i.property)
      exact hx⟩
    let q := fun i => retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      old roots hgood (x i)
    let y : s → s := fun i => ⟨(q i).target.val,
      physicalTileFrontier_mono_base (by omega : 0 < b) hbase roots top (q i).target.property⟩
    ∀ U flow : s → ℝ,
      (∑ i, flow i * (U i - U (y i)))^2 ≤
        (2 * ∑ e : M.Edge, (U (M.tail e) - U (M.head e))^2) *
          ∑ i, (b : ℝ)^((2*(n+3)+1)*(q i).level) * (flow i)^2 := by
  classical
  intro s M x q y U flow
  have hunit (i : s) := (q i).oldToNew_unit b n top hb hbase roots hgood i.property
  choose J hJ hlen hloc using hunit
  let drop (e : M.Edge) := U (M.tail e) - U (M.head e)
  have htel (i : s) : U i - U (y i) = ∑ e, J i e * drop e := by
    have he := sum_currentDivergence_mul M.tail M.head (J i) U
    change (∑ z, M.divergence (J i) z * U z) = _ at he
    have hJi (z : s) : M.divergence (J i) z = (if i = z then 1 else 0) - (if y i = z then 1 else 0) := by
      have hk := hJ i z
      have he₁ : (⟨(x i).val,i.property⟩ : s) = i := rfl
      have he₂ : (⟨(q i).target.val, physicalTileFrontier_mono_base (by omega : 0 < b)
          hbase roots top (q i).target.property⟩ : s) = y i := rfl
      rw [he₁, he₂] at hk
      by_cases h₁ : i = z <;> by_cases h₂ : y i = z <;>
        simpa only [h₁, h₂, ite_true, ite_false] using hk
    have hsum : (∑ z : s, M.divergence (J i) z * U z) =
        ∑ z : s, ((if i = z then 1 else 0) - (if y i = z then 1 else 0)) * U z :=
      Finset.sum_congr rfl fun z _ => congrArg (fun r : ℝ => r * U z) (hJi z)
    have he' := hsum.symm.trans he
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul] at he'
    have hs (v : s) : (∑ z : s, if v = z then U z else 0) = U v := by
      rw [Finset.sum_eq_single v]
      · exact ite_eq_left rfl
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    rw [hs, hs] at he'
    exact he'
  have htest : (∑ i, flow i * (U i - U (y i))) =
      ∑ e, drop e * ∑ i, J i e * flow i := by
    simp only [htel, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  rw [htest]
  have he := ancestorRouting_energy b top (by omega) (⟨Subtype.val,Subtype.val_injective⟩ : s ↪ Site (n+3))
    (fun i => (q i).level) (fun i => (q i).bounded) (fun e : M.Edge => (M.tail e).val)
    (fun e i => J i e) (fun e i he => (hloc i e he).1) (fun e i he => (hloc i e he).2.symm) hlen flow
  calc
    _ ≤ (∑ e, (drop e)^2) * ∑ e, (∑ i, J i e * flow i)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ e, (drop e)^2) * (2 * ∑ i, (b : ℝ)^((2*(n+3)+1)*(q i).level) * (flow i)^2) :=
      mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun e _ => sq_nonneg (drop e))
    _ = _ := by dsimp only [drop]; ring

end LorentzMirror.Moments
