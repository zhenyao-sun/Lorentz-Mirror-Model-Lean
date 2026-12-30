import LorentzMirror.Homogenization.RetainedRootStability
import LorentzMirror.Moments.SupersetExpansion

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B : ℕ} [NeZero B]

/-- The local test counts marked arrivals along the physical linked trail.
The outgoing terminal bond is included in the bond-distinctness test. -/
structure MarkedTestTrail (mark : Site d → Bool) (n : ℕ) where
  site : Fin (n+1) → Site d
  port : Fin (n+1) → Port d
  step : ∀ i : Fin n, site i.succ = site i.castSucc + Port.displacement (port i.castSucc)
  distinct : Function.Injective fun i => physicalBond (site i,port i)
  straight : ∀ i : Fin n, mark (site i.succ) = false → port i.succ = port i.castSucc

def markedCellTriple (B : ℕ) (corner : Site d) : Finset (Site d) :=
  CutVolume.cellSites (fun j => corner j - B) (3 * B)

noncomputable def completeMarkedLines (B : ℕ) [NeZero B] (corner : Site d)
    (activity : State d → Prop) : Finset (CutVolume.CellLine d B) :=
  Finset.univ.filter fun L => ∀ (k : Fin B) (side : Bool), activity (L.site corner k,L.axis,side)

private theorem completeMarkedLines_mono (corner : Site d) {a b : State d → Prop}
    (h : ∀ s, a s → b s) : completeMarkedLines B corner a ⊆ completeMarkedLines B corner b := by
  intro L hL
  simp only [completeMarkedLines, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
  exact fun k side => h _ (hL k side)

/-- In a coordinate two-plane the tested parallel lines lie along axis
`i`, with all transverse coordinates except `j` fixed by `offset`. -/
def cellPlaneLine (i j : Fin d) (offset : Fin d → Fin B) (L : CutVolume.CellLine d B) : Prop :=
  L.axis = i ∧ ∀ k, k ≠ i → k ≠ j → L.base k = offset k

/-- The actual graph of marked line contacts, in the same full-cell
offset labels as the finite marked expansion theorem. -/
noncomputable def markedCellContacts (B : ℕ) (corner : Site d) (mark : Site d → Bool) :
    Finset (CutVolume.CellLine.FullContact d B) :=
  Finset.univ.filter fun e => mark (fun j => corner j + (e.2 j).val) = true

/-- The three base-cell tests using the mark field, the clipped triple,
and the actual set of complete lines. -/
def MarkedCellGood (B : ℕ) [NeZero B] (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (box : Finset (Site d)) (corner : Site d)
    (activity : State d → Prop) : Prop :=
  (∀ L : CutVolume.CellLine d B,
    ((Finset.univ.filter fun k : Fin B => mark (L.site corner k) = true).card : ℝ) ≤ lineCap) ∧
  (∀ n ≤ B, ∀ w : MarkedTestTrail mark n, (∀ i, w.site i ∈ box ∩ markedCellTriple B corner) →
    ((Finset.univ.filter fun i : Fin n => mark (w.site i.succ) = true).card : ℝ) ≤ trailCap) ∧
  (∀ (i j : Fin d), i ≠ j → ∀ offset : Fin d → Fin B,
    ((Finset.univ.filter fun L =>
      cellPlaneLine i j offset L ∧ L ∉ completeMarkedLines B corner activity).card : ℝ) ≤ incompleteCap) ∧
  (∀ U : Finset (CutVolume.CellLine d B), completeMarkedLines B corner activity ⊆ U →
    ∀ S ⊆ U, 2 * S.card ≤ U.card →
      expansion * S.card ≤
        (contactsCut (markedCellContacts B corner mark) CutVolume.CellLine.fullContactTail
          CutVolume.CellLine.fullContactHead U S).card)

theorem markedCellGood_mono (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (corner : Site d) {box₁ box₂ : Finset (Site d)}
    (hbox : box₂ ∩ markedCellTriple B corner ⊆ box₁ ∩ markedCellTriple B corner) {a b : State d → Prop} (h : ∀ s, a s → b s) :
    MarkedCellGood B lineCap trailCap incompleteCap expansion mark box₁ corner a →
      MarkedCellGood B lineCap trailCap incompleteCap expansion mark box₂ corner b := by
  rintro ⟨hline,htrail,hplane,hexpand⟩
  have hcomplete := completeMarkedLines_mono (B := B) corner h
  refine ⟨hline,?_,?_,?_⟩
  · intro n hn w hw
    exact htrail n hn w fun i => hbox (hw i)
  · intro i j hij off
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hplane i j hij off)
    intro L hL
    have hmem := (Finset.mem_filter.mp hL).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem.1,fun hc => hmem.2 (hcomplete hc)⟩
  · intro U hU S hS hhalf
    exact hexpand U (hcomplete.trans hU) S hS hhalf

theorem markedCellGood_congr (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (corner : Site d) {box₁ box₂ : Finset (Site d)}
    (ht : box₁ ∩ markedCellTriple B corner = box₂ ∩ markedCellTriple B corner)
    {a b : State d → Prop} (h : ∀ z ∈ CutVolume.cellSites corner B, ∀ p, a (z,p) ↔ b (z,p)) :
    MarkedCellGood B lineCap trailCap incompleteCap expansion mark box₁ corner a ↔
      MarkedCellGood B lineCap trailCap incompleteCap expansion mark box₂ corner b := by
  have hcomplete : completeMarkedLines B corner a = completeMarkedLines B corner b := by
    ext L
    simp only [completeMarkedLines, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun ha k side => (h _ (L.site_mem_cell corner k) _).mp (ha k side)
    · exact fun hb k side => (h _ (L.site_mem_cell corner k) _).mpr (hb k side)
  unfold MarkedCellGood
  rw [hcomplete,ht]

/-- Each actual marked base report stabilizes on a finite exhaustion.
The clipped trail cap eventually sees the full triple. -/
theorem markedCellGood_eventually_ae (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (corner : Site d) (ω : Environment d) (rate : I)
    (hpos : 0 < (rate : ℝ)) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      MarkedCellGood B lineCap trailCap incompleteCap expansion mark (boxes n) corner
        (Active ω (keptBonds (boxes n) (cutSet cut))) ↔
      MarkedCellGood B lineCap trailCap incompleteCap expansion mark
        (markedCellTriple B corner) corner (Active ω (infiniteKept cut)) := by
  filter_upwards [eventually_boxActivity_iff_ae ω rate hpos boxes hex] with cut ha
  have hCell : ∀ᶠ n in atTop, ∀ x ∈ CutVolume.cellSites corner B, ∀ p,
      Active ω (keptBonds (boxes n) (cutSet cut)) (x,p) ↔ Active ω (infiniteKept cut) (x,p) :=
    (eventually_all_finite (CutVolume.cellSites corner B).finite_toSet).mpr fun x _ =>
      eventually_all.mpr fun p => ha (x,p)
  have hTriple : ∀ᶠ n in atTop, markedCellTriple B corner ⊆ boxes n :=
    (eventually_all_finite (markedCellTriple B corner).finite_toSet).mpr fun x _ => hex x
  filter_upwards [hCell,hTriple] with n hn ht
  exact markedCellGood_congr lineCap trailCap incompleteCap expansion mark corner
    (by rw [Finset.inter_eq_right.mpr ht, Finset.inter_self]) hn

end LorentzMirror.Homogenization
