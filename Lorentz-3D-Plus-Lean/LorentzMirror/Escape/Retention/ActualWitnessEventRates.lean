import LorentzMirror.Escape.Retention.PhysicalExpansionWitnessProduct
import LorentzMirror.Escape.Retention.PhysicalFirstLocalWitness
import LorentzMirror.Escape.Retention.PhysicalSpacingWitnessProduct
import LorentzMirror.Escape.Retention.PhysicalSliceWitnessDefect
import LorentzMirror.Escape.Retention.ClippedPhysicalWitnessDefect

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory LorentzMirror.Moments LorentzMirror.Moments.CutVolume ClippedUnionExterior
open scoped Classical ENNReal Topology

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

/-- A specified transverse line and axis enumerate an entire plane's
rows for the slice test of the physical witness cell. -/
noncomputable def rootSliceFails (p : ℝ) (V : CutVolume (n+3)) (ω : Environment (n+3))
    (corner : Site (n+3)) (hc : cellSites corner (box p) ⊆ V.sites)
    (row : CellLine (n+3) (box p)) (j : Fin (n+3)) : Prop :=
  j ≠ row.axis ∧ expansionSliceQuota p <
    (Finset.univ.filter (fun k : Fin (box p) =>
      CellLine.atOffset j (Function.update row.base row.axis k) ∉
        V.actualCompleteLines corner hc ω)).card

/-- A specified slice with two distinct varying axes. It is a finite
physical choice, independent of the matching field. -/
abbrev WitnessPlaneSpec (n B : ℕ) [NeZero B] :=
  {w : CellLine (n+3) B × Fin (n+3) // w.1.axis ≠ w.2}

namespace WitnessPlaneSpec

variable {B : ℕ} [NeZero B]

def row (z : WitnessPlaneSpec n B) : CellLine (n+3) B := z.val.1
def axis (z : WitnessPlaneSpec n B) : Fin (n+3) := z.val.2

noncomputable def frame (z : WitnessPlaneSpec n B) : Fin (n+1) ⊕ Bool ≃ Fin (n+3) :=
  (witnessPlaneFrame z.row.axis z.axis z.property).val

noncomputable def anchor (z : WitnessPlaneSpec n B) (corner : Site (n+3)) : Site (n+3) :=
  physicalSlicePlaneOrigin corner z.frame z.row

instance : Nonempty (WitnessPlaneSpec n B) := by
  let a : Fin (n+3) := ⟨0,by omega⟩
  let b : Fin (n+3) := ⟨1,by omega⟩
  exact ⟨⟨(CellLine.atOffset a (fun _ => 0),b),by
    intro h
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)⟩⟩

theorem card_le :
    (Fintype.card (WitnessPlaneSpec n B):ℝ) ≤ ((n+3:ℕ):ℝ)^2*(B:ℝ)^(n+2) := by
  have he : Fintype.card (WitnessPlaneSpec n B) ≤ (n+3)^2*B^(n+2) := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [Fintype.card_prod,card_cellLine (by omega),Fintype.card_fin,
      show n+3-1 = n+2 by omega]
    ring_nf
    exact le_rfl
  exact_mod_cast he

end WitnessPlaneSpec

noncomputable def witnessCellCorner (origin : Site (n+3)) (B : ℕ) (x : Site (n+3)) : Site (n+3) :=
  fun i => origin i+(B:ℤ)*x i

noncomputable def witnessOriginalTriple (origin : Site (n+3)) (B : ℕ) (x : Site (n+3)) :
    Finset (Site (n+3)) :=
  cellSites (fun i => origin i+(B:ℤ)*(x i-1)) (3*B)

theorem witnessCell_subset_originalTriple (origin : Site (n+3)) (B : ℕ) (x : Site (n+3)) :
    cellSites (witnessCellCorner origin B x) B ⊆ witnessOriginalTriple origin B x := by
  intro z hz
  refine mem_cellSites_iff_coordinates.mpr fun i => ?_
  have hh := (mem_cellSites_iff_coordinates.mp hz) i
  have hB : 0 ≤ (B:ℤ) := by positivity
  dsimp [witnessCellCorner] at hh
  change origin i+(B:ℤ)*(x i-1) ≤ z i ∧ z i < origin i+(B:ℤ)*(x i-1)+((3*B:ℕ):ℤ)
  push_cast
  constructor <;> nlinarith only [hh.1,hh.2,hB]

noncomputable def witnessSpacingEvent (p : ℝ) (corner : Site (n+3))
    (plane : WitnessPlaneSpec n (box p)) : Set (Site (n+3) → Bool × Matching (n+3)) :=
  fullPlaneSpacingFailure p (plane.frame (.inr true)) ((plane.anchor corner) (plane.frame (.inr true))-1)
    (incomingPlaneRows plane.frame (plane.anchor corner) (box p))

/-- The three local tests on a prescribed elementary cell. Only
the spacing exception uses the extra finite plane specification. -/
noncomputable def witnessLocalEvent (p c : ℝ) (V : CutVolume (n+3))
    (origin x : Site (n+3)) (hc : cellSites (witnessCellCorner origin (box p) x) (box p) ⊆ V.sites)
    (plane : WitnessPlaneSpec n (box p)) (tag : Fin 3) :
    Set (Site (n+3) → Bool × Matching (n+3)) :=
  if tag = 0 then physicalFirstLocalFailure V.sites origin x p
  else if tag = 1 then witnessSpacingEvent p (witnessCellCorner origin (box p) x) plane
  else {η | markedExpansionException p c V (witnessCellCorner origin (box p) x) hc
    (fun z => (η z).2) (V.sites.restrict η)}

/-- The original mass of any one local failure type on a fixed
family of disjoint original triples has one uniform exponential rate. -/
theorem measure_witnessLocalBatches_eventually (n : ℕ) :
    ∃ c localRate : ℝ, 0 < c ∧ 0 < localRate ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ {I : Type} [Fintype I] (V : CutVolume (n+3)) (origin : Site (n+3)) (cells : I → Site (n+3))
        (hc : ∀ j, cellSites (witnessCellCorner origin (box p) (cells j)) (box p) ⊆ V.sites)
        (hdis : Pairwise fun i j => Disjoint (witnessOriginalTriple origin (box p) (cells i))
          (witnessOriginalTriple origin (box p) (cells j)))
        (plane : I → WitnessPlaneSpec n (box p)) (tag : Fin 3),
      markedEnvironmentLaw (n+3) p (⋂ j, witnessLocalEvent p c V origin (cells j) (hc j) (plane j) tag) ≤
        ENNReal.ofReal (Real.exp (-localRate*(Fintype.card I:ℝ)*p*(box p:ℝ))) := by
  obtain ⟨c,hc₀,hcprob⟩ := measure_originalSimultaneousMarkedExpansionExceptions_eventually (n+3) (by omega)
  let localRate : ℝ := min c (1/24)
  have hlocalRate : 0 < localRate := lt_min hc₀ (by norm_num)
  refine ⟨c,localRate,hc₀,hlocalRate,?_⟩
  filter_upwards [self_mem_nhdsWithin,hcprob,measure_simultaneousFirstLocalFailures_eventually (n+3) (by omega),
      measure_simultaneousFullPlaneSpacingFailures_eventually]
    with p hp hmark hfirst hspace I inst V origin cells hc hdis plane tag
  change 0 < p at hp
  let B := box p
  let corner := fun j => witnessCellCorner origin B (cells j)
  have hcells : Pairwise fun i j => Disjoint (cellSites (corner i) B) (cellSites (corner j) B) :=
    fun _ _ hij => (hdis hij).mono (witnessCell_subset_originalTriple _ _ _) (witnessCell_subset_originalTriple _ _ _)
  have hclips : Pairwise fun i j => Disjoint (clippedTripleCell V.sites origin B (cells i))
      (clippedTripleCell V.sites origin B (cells j)) :=
    fun _ _ hij => (hdis hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hrate (r : ℝ) (hr : localRate ≤ r) :
      ENNReal.ofReal (Real.exp (-r*(Fintype.card I:ℝ)*p*(B:ℝ))) ≤
        ENNReal.ofReal (Real.exp (-localRate*(Fintype.card I:ℝ)*p*(B:ℝ))) := by
    have hb := mul_le_mul_of_nonneg_right hr (show 0 ≤ (Fintype.card I:ℝ)*p*(B:ℝ) by positivity)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  by_cases h₀ : tag = 0
  · rw [h₀]
    simp only [witnessLocalEvent,if_pos rfl]
    have ht := hfirst V.sites origin cells hc hclips
    exact ht.trans (by convert hrate (1/24) (min_le_right _ _) using 3 <;> ring)
  · by_cases h₁ : tag = 1
    · simp only [witnessLocalEvent,h₀,h₁,if_false,if_true,witnessSpacingEvent]
      let axes (j : I) := (plane j).frame (.inr true)
      let offset (j : I) := (plane j).anchor (corner j)
      let rows (j : I) := incomingPlaneRows (plane j).frame (offset j) B
      have ht := hspace (n+3) axes (fun j => offset j (axes j)-1) rows
        (fun j => witnessOriginalTriple origin B (cells j))
        (fun j => incomingPlaneRows_card_le _ _ _) hdis ?_
      · exact ht.trans (by convert hrate (1/16) ((min_le_right _ _).trans (by norm_num)) using 3 <;> ring)
      · intro j x hx t ht
        have hx' : x ∈ incomingPlaneRows (plane j).frame (offset j) B := hx
        have he := physicalSliceFullRow_mem_originalTriple (corner j) (plane j).frame (plane j).row x hx' t ht
        simpa only [witnessOriginalTriple,corner,witnessCellCorner,mul_sub,mul_one,add_sub_assoc] using he
    · simp only [witnessLocalEvent,h₀,h₁,if_false]
      exact (hmark V corner hc hcells).trans
        (by convert hrate c (min_le_left _ _) using 3 <;> ring)

end LorentzMirror.Retention.ClippedProbeScale
