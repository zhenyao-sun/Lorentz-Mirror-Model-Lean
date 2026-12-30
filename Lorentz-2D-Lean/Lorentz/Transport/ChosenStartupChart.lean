module

public import Lorentz.Transport.RetainedContactChart
public import Lorentz.Transport.ChosenContactCatalogTail

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Filter Function
open scoped Classical ENNReal

/-- The fixed grid chart of a pre-clock circuit contains all of its
lower returns. The chart location is determined before clocks are read. -/
noncomputable def chartReturnSupply (ω : Config) (tag : Dart) (turn : Fin 4) (r v : ℕ) (k : Fin 256) :
    let near := (circuitChartNear ω tag turn).getD 0
    LowerGridReturns (transportSupportCut r near (transportRouteUnit v k))
      ((rotateConfig^[turn.val]) ω) near (transportRouteUnit v k) :=
  lowerReturnSupply _ _ _ _

/-- Startup is tested only when the pre-clock count is within the
packing cap and every canonical return family is nonempty. -/
noncomputable def goodPreclockWindow (code : Dart ↪ ℕ) (window : Finset Vertex) (N r v : ℕ)
    (ω : Config) : Prop :=
  (preclockCircuits code window ω v).card ≤ N ∧
  ∀ e ∈ preclockCircuits code window ω v, ∀ b : Fin 4, ∀ k : Fin 256,
    (chartReturnSupply ω e b r v k).returns.Nonempty

noncomputable def actualChartStartupFailure {ι : Type*} (tile : ι → NominationTile)
    (code : Dart ↪ ℕ) (window : Finset Vertex) (N r v : ℕ) (S : ℝ)
    (ω : Config) (t : ι ⊕ ι → ℝ) : Prop :=
  goodPreclockWindow code window N r v ω ∧
  ∃ e ∈ preclockCircuits code window ω v, ∃ b : Fin 4,
    t ∈ badTransportStartupSection (fun i ↦ (rotateContactTile^[b.val]) (tile i))
      ((rotateConfig^[b.val]) ω) ((Dart.rotate^[b.val]) e) v ((circuitChartNear ω e b).getD 0)
      (fun k ↦ transportSupportCut r ((circuitChartNear ω e b).getD 0) (transportRouteUnit v k))
      (chartReturnSupply ω e b r v) S

/-- The actual startup clock estimate uses four deterministic normal
charts per circuit and the original exposure measure. There is no
factor for the length of a supporting row or for choices after clocks. -/
theorem finiteExposure_actualChartStartupFailure_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ x ∈ (tile i).sites,
      (tile i).siteMass q mass (fill sites exterior p) x) ≤ 1)
    (fallback : ι) (hdis : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (center : ι → Vertex) {radius : ℝ}
    (htile : ∀ i x, x ∈ (tile i).sites → dist (center i).toPoint x.toPoint ≤ radius)
    (code : Dart ↪ ℕ) (window : Finset Vertex) (N r v : ℕ) (hv : 530 ≤ v)
    (hwide : ∀ k : Fin 256, 2 * radius < (transportRouteUnit v k : ℝ))
    {S : ℝ} (hS : 0 ≤ S) :
    finiteExposureLaw sites exterior tile q hq mass hcap {o |
      actualChartStartupFailure tile code window N r v S (fill sites exterior o.1) o.2.2} ≤
      (N : ℝ≥0∞) * 4 * (2 * ENNReal.ofReal (Real.exp (-S)))^256 := by
  let F : Finset (sites → Pairing) := Finset.univ.filter fun p ↦
    goodPreclockWindow code window N r v (fill sites exterior p)
  let C (p : F) := preclockCircuits code window (fill sites exterior p.val) v
  let field (p : F) := fill sites exterior p.val
  let near (p : F) (e : C p) (b : Fin 4) := (circuitChartNear (field p) e.val b).getD 0
  let cut (p : F) (e : C p) (b : Fin 4) (k : Fin 256) :=
    transportSupportCut r (near p e b) (transportRouteUnit v k)
  have hF (p : F) := (Finset.mem_filter.mp p.property).2
  have h := finiteExposureLaw_chartStartup_le sites exterior tile q hq mass hcap fallback
    (fun (b : Fin 4) i ↦ (rotateContactTile^[b.val]) (tile i))
    (fun b ↦ iteratedRotateContactTile_disjoint b.val tile hdis)
    (fun b i ↦ (rotateVertex^[b.val]) (center i))
    (fun b ↦ iteratedRotateContactTile_radius b.val tile center htile)
    (fun b ↦ rotateConfig^[b.val]) (fun b ↦ Dart.rotate^[b.val])
    F C N v hv (fun p ↦ (hF p).1) hwide near cut
    (fun p e b k ↦ chartReturnSupply (field p) e.val b r v k)
    (fun p e b k ↦ (hF p).2 e.val e.property b k) hS
  simp only [Fintype.card_fin,Nat.cast_ofNat] at h
  refine (measure_mono (fun o ho ↦ ?_)).trans h
  obtain ⟨hG,e,he,b,hb⟩ := ho
  let p : F := ⟨o.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG⟩⟩
  let z : C p := ⟨e,he⟩
  exact ⟨p,z,b,rfl,hb⟩

open ScaleParameterBudget in
/-- At the actual scales, the full four-normal startup union has
inverse-60 probability even after counting all pre-clock circuits. -/
theorem chosenActualChartStartupFailure_eventually
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (window : Finset Vertex)
      (r v : ℕ) (s : ℝ), v ∈ chosenTransportBand q hq n j s →
      0 ≤ startTime q hq n j →
      (∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
          x.toPoint ≤ mesh q hq n j) →
      finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap {o |
        actualChartStartupFailure input.tile code window ⌈(moderate q hq n j)^52⌉₊ r v
          (startTime q hq n j) (fill input.sites input.exterior o.1) o.2.2} ≤
        ENNReal.ofReal (((moderate q hq n j)^60)⁻¹) := by
  filter_upwards [chosenTransportRouteUnits_eventually q hq n h 2,
    chosenBadStartup_power_budget_eventually q hq n h 4 60 (by decide)] with j hunit hPower
  intro input code window r v s hv hS htile
  let layout := chosenRemovalLayout input htile
  let default : Center q hq n j := ⟨0,by simp [centerIndices,mem_square]⟩
  obtain ⟨hScale,hWide⟩ := hunit s v (Finset.mem_filter.mp hv).2.1
  exact (finiteExposure_actualChartStartupFailure_le input.sites input.exterior input.tile q hq input.mass
    input.cap default layout.pairwise_disjoint _ htile code window _ r v hScale hWide hS).trans hPower

end Lorentz.Transport
