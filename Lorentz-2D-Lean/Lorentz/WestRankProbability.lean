module

public import Lorentz.WestSupportCatalog

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.BackwardMoments Lorentz.Adaptive MeasureTheory
open scoped ENNReal

/-- Undo a quarter turn of the iid field, including its exchange of turns. -/
def unrotateConfig (ω : Config) : Config := fun x ↦ Pairing.swapTurns (ω (rotateVertex x))

@[simp] theorem unrotate_rotate_config (ω : Config) : unrotateConfig (rotateConfig ω) = ω := by
  funext x
  simp [unrotateConfig, rotateConfig, Equiv.symm_apply_apply]
  cases ω x <;> rfl

@[simp] theorem rotate_unrotate_config (ω : Config) : rotateConfig (unrotateConfig ω) = ω := by
  funext x
  simp [unrotateConfig, rotateConfig, Equiv.apply_symm_apply]
  cases ω x <;> rfl

theorem measurable_unrotateConfig : Measurable unrotateConfig := .of_eval fun x ↦
  (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex x))

theorem iidLaw_unrotate (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (iidLaw q hq).map unrotateConfig = iidLaw q hq := by
  have hr : Measurable rotateConfig := .of_eval fun x ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm x))
  calc
    _ = ((iidLaw q hq).map rotateConfig).map unrotateConfig := by rw [iidLaw_rotate]
    _ = _ := by
      rw [Measure.map_map measurable_unrotateConfig hr]
      simp [Function.comp_def]

/-- Per-rank loss read in the west-support coordinates. -/
def westRankLoss (u v cap : ℕ) (i : Fin cap) : Set Config :=
  unrotateConfig ⁻¹' rankLoss u v cap i

theorem iid_measureReal_westRankLoss (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u v cap : ℕ) (i : Fin cap) :
    (iidLaw q hq).real (westRankLoss u v cap i) = (iidLaw q hq).real (rankLoss u v cap i) := by
  unfold westRankLoss
  simp only [measureReal_def]
  rw [← Measure.map_apply measurable_unrotateConfig (measurableSet_rankLoss _ _ _ _), iidLaw_unrotate]

private theorem rankLoss_congr_on_eventSites {u v cap : ℕ} {i : Fin cap} {ω ω' : Config}
    (h : ∀ x ∈ eventSites u v, ω x = ω' x) : ω ∈ rankLoss u v cap i ↔ ω' ∈ rankLoss u v cap i := by
  change (selected u cap ω i ∧ ¬ rankSurvives u v cap ω i) ↔
    (selected u cap ω' i ∧ ¬ rankSurvives u v cap ω' i)
  rw [selected_congr i (fun x hx ↦ h x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    (fun x hx ↦ h x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))), rankSurvives_congr i h]

private theorem eventSites_in_supportSquare {u v : ℕ} (huv : u ≤ v) :
    eventSites u v ⊆ square 0 (4 * 2^v) := by
  have hpow : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
  have h₁ : (2^u / 8 : ℕ) ≤ 4 * 2^v := (Nat.div_le_self _ _).trans (by omega)
  have h₂ : (2^u : ℕ) ≤ 4 * 2^v := by omega
  have h₃ : (2*2^v : ℕ) ≤ 4*2^v := by omega
  intro x hx
  simp only [eventSites, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · exact square_mono _ h₁ hx
  · exact square_mono _ h₂ hx
  · exact square_mono _ h₃ hx

private theorem westRankLoss_congr {u v cap : ℕ} {i : Fin cap} {ω ω' : Config}
    (huv : u ≤ v) (h : ∀ x ∈ square 0 (4 * 2^v), ω x = ω' x) :
    ω ∈ westRankLoss u v cap i ↔ ω' ∈ westRankLoss u v cap i := by
  apply rankLoss_congr_on_eventSites
  intro x hx
  change Pairing.swapTurns (ω (rotateVertex x)) = Pairing.swapTurns (ω' (rotateVertex x))
  rw [h _ ((rotateVertex_mem_centered_square _ _).mpr (eventSites_in_supportSquare huv hx))]

theorem westReturnsGood_congr {u v m : ℕ} {ω ω' : Config}
    (h : ∀ x ∈ square 0 (4 * 2^v), ω x = ω' x) : westReturnsGood u v m ω ↔ westReturnsGood u v m ω' := by
  have hN (p : Vertex) :
      lowerReturnStarts (rankSupportCut v (lowerSupportRow p.2 (backwardSupportMesh u))) p (backwardSupportMesh u) ω =
      lowerReturnStarts (rankSupportCut v (lowerSupportRow p.2 (backwardSupportMesh u))) p (backwardSupportMesh u) ω' := by
    classical
    unfold lowerReturnStarts
    apply Finset.filter_congr
    intro a _
    rw [a.trace_eq_of_agree (fun x hx ↦ h x ((mem_rankSupportCut _ _ _).mp hx).1)]
  simp only [westReturnsGood, hN]

private noncomputable def westRankTag (u cap : ℕ) (i : Fin cap) (ω : Config) : Option Dart :=
  (rankTag u cap (unrotateConfig ω) i).map Dart.rotate

private theorem westRankTag_stable (u cap : ℕ) (i : Fin cap) (ω : Config) (z : Vertex) (p : Pairing)
    (hz : z ∉ smallCut u) : westRankTag u cap i (switch ω z p) = westRankTag u cap i ω := by
  unfold westRankTag
  congr 1
  apply rankTag_congr
  intro x hx
  change Pairing.swapTurns (switch ω z p (rotateVertex x)) = Pairing.swapTurns (ω (rotateVertex x))
  have hne : rotateVertex x ≠ z := fun he ↦ hz (he ▸ (rotateVertex_mem_centered_square _ _).mpr hx)
  rw [switch_eq_of_ne _ _ _ _ hne]

abbrev BackwardSupportLine (u v : ℕ) := supportingLines (backwardSupportRadius u v)

instance (u v : ℕ) : Nonempty (BackwardSupportLine u v) := by
  refine ⟨⟨(.west, 2), ?_⟩⟩
  simp [BackwardSupportLine, supportingLines]

def westLineCut (u v : ℕ) (L : BackwardSupportLine u v) : Finset Vertex :=
  rankSupportCut v (-(L.val.2 * (backwardSupportMesh u : ℤ)))

/-- The canonical loss probability on the good west-return event, with
only the grid line in the inverse. The underlying loss is the actual iid
rank loss conjugated by the quarter turn. -/
theorem westRankLoss_good_weight (u v cap m : ℕ) (i : Fin cap) (hu : 15 ≤ u) (huv : u ≤ v)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (m : ℝ≥0∞) * iidLaw q hq (westRankLoss u v cap i ∩ {ω | westReturnsGood u v m ω}) ≤
      4 * finiteEnergy q * (Fintype.card (BackwardSupportLine u v) : ℝ≥0∞) := by
  classical
  let sites := square 0 (4 * 2^v)
  let E := (Finset.univ : Finset (sites → Pairing)).filter fun f ↦
    extendFilling sites f ∈ westRankLoss u v cap i ∧ westReturnsGood u v m (extendFilling sites f)
  have hE : (fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (E : Set (sites → Pairing)) =
      westRankLoss u v cap i ∩ {ω | westReturnsGood u v m ω} := by
    ext ω
    let Ω := extendFilling sites (fun x : sites ↦ ω x)
    have he (x : Vertex) (hx : x ∈ sites) : Ω x = ω x := extendFilling_apply _ ⟨x,hx⟩
    simp only [Set.mem_preimage, Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (Ω ∈ westRankLoss u v cap i ∧ westReturnsGood u v m Ω) ↔ _
    rw [westRankLoss_congr huv he, westReturnsGood_congr he]
  rw [← hE]
  apply circuit_loss_of_supporting_returns_of_tagReader sites (smallCut u) (westLineCut u v)
    (fun _ _ hx ↦ (mem_rankSupportCut _ _ _).mp hx |>.1) (westRankTag u cap i)
    (westRankTag_stable u cap i) q hq E m
  intro f
  let Ω := extendFilling sites f.val
  obtain ⟨hLoss, hGood⟩ := (Finset.mem_filter.mp f.property).2
  obtain ⟨tag, near, htag, hnear, S, he⟩ := rankLoss_west_returns_supply hu huv
    (show unrotateConfig Ω ∈ rankLoss u v cap i from hLoss)
  let s := backwardSupportMesh u
  let key : Direction × ℤ := (.west, externalLineIndex (-near.2) s)
  have hnear' : (-near.2,near.1) ∈ outerCut v := (rotateVertex_mem_centered_square _ _).mpr hnear
  have hk : key ∈ supportingLines (backwardSupportRadius u v) :=
    (Finset.mem_product.mp (backwardSupport_template_mem_of_outer u v (by omega) huv
      (-near.2,near.1) hnear' Direction.west)).1
  let L : BackwardSupportLine u v := ⟨key,hk⟩
  have hcut : westLineCut u v L = rankSupportCut v (lowerSupportRow near.2 s) := rfl
  have hsmall : rotateConfig (unrotateConfig Ω) = Ω := rotate_unrotate_config Ω
  have hcontact : m ≤ S.returns.card := by
    rw [he, hsmall]
    exact hGood near hnear
  refine ⟨L, tag.rotate, ?_, ?_⟩
  · change (rankTag u cap (unrotateConfig Ω) i).map Dart.rotate = _
    simp [htag]
  · change ∃ supply : SupportingCircuitSupply (westLineCut u v L) (smallCut u) Ω tag.rotate,
      m ≤ supply.returns.card
    rw [hcut, ← hsmall]
    exact ⟨S,hcontact⟩

/-- The backward one-rank loss bound from the actual catalog and the
individual fixed-route failure estimate. -/
theorem rankLoss_measureReal_le_of_west_return_tails (u v cap m : ℕ) (i : Fin cap)
    (hu : 15 ≤ u) (huv : u ≤ v) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (K B a A ρ : ℝ) (hK : 0 < K) (hB : B = (2 : ℝ)^(v-u)) (hBK : B ≤ K)
    (ha : 0 < a) (hA : 0 ≤ A) (hρ : 0 < ρ) (hm : ρ*K ≤ m)
    (hbad : ∀ near ∈ outerCut v,
      let s := backwardSupportMesh u
      (iidLaw q hq).real {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card < m} ≤
        A * Real.exp (-a*K)) :
    (iidLaw q hq).real (rankLoss u v cap i) ≤
      (4 * (finiteEnergy q).toReal * 32772 / ρ + 4*268500996*A/a^2) * (B/K) := by
  let μ := iidLaw q hq
  let good := westRankLoss u v cap i ∩ {ω | westReturnsGood u v m ω}
  let bad := {ω | ¬westReturnsGood u v m ω}
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hcard : (Fintype.card (BackwardSupportLine u v) : ℝ) ≤ 32772*B := by
    rw [Fintype.card_coe, hB]
    exact_mod_cast (backwardSupport_catalog_card u v).1
  have hgood := measureReal_le_of_support_weight μ good q hq m (Fintype.card (BackwardSupportLine u v))
    4 hK hρ hm hcard (by simpa [μ,good] using westRankLoss_good_weight u v cap m i hu huv q hq)
  have hb := measureReal_westReturns_bad u v m (by omega : 11 ≤ u) huv μ (A*Real.exp (-a*K))
    (by positivity) hbad
  change μ.real bad ≤ _ at hb
  rw [← hB] at hb
  have hratio := mul_le_mul_of_nonneg_left (quadratic_exp_le_ratio ha hB₀ hBK hK)
    (show (0 : ℝ) ≤ 268500996*A by positivity)
  have hb' : μ.real bad ≤ (4*268500996*A/a^2) * (B/K) := by
    calc
      _ ≤ 268500996*A*(B^2*Real.exp (-a*K)) := hb.trans_eq (by ring)
      _ ≤ 268500996*A*((4/a^2)*(B/K)) := hratio
      _ = _ := by ring
  have hcover : westRankLoss u v cap i ⊆ good ∪ bad := by
    intro ω hω
    by_cases h : westReturnsGood u v m ω
    · exact Or.inl ⟨hω,h⟩
    · exact Or.inr h
  rw [← iid_measureReal_westRankLoss q hq u v cap i]
  have hUnion := (measureReal_mono (μ := μ) hcover (measure_ne_top μ _)).trans (measureReal_union_le good bad)
  exact hUnion.trans (by push_cast at hgood; linarith)

end Lorentz.Geometry
