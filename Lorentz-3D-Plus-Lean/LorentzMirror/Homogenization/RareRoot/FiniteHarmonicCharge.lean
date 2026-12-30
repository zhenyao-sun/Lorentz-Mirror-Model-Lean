import LorentzMirror.Homogenization.PhysicalWalkHarmonic
import LorentzMirror.Homogenization.RootCharging
import LorentzMirror.Homogenization.GridCoreStability

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

abbrev PositiveRootSlot (d : ℕ) := Site d × Fin d

def PositiveRootSlot.state (c : PositiveRootSlot d) : State d := (c.1,c.2,true)

def PositiveRootSlot.bond (c : PositiveRootSlot d) : PhysicalBond d := physicalBond c.state

theorem positiveRootSlot_bond_injective : Function.Injective (PositiveRootSlot.bond (d := d)) := by
  intro a b h
  rcases physicalBond_eq_iff.mp h with h | h
  · exact Prod.ext (congrArg (fun t : State d => t.1) h.symm)
      (congrArg (fun t : State d => t.2.1) h.symm)
  · have he := congrArg (fun t => t.2.2) h
    simp [PositiveRootSlot.state,reverseState,Port.opposite] at he

variable (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω C s
local notation "G" => V.directed ω C O

/-- Endpoint allocations use the actual marked site in the interior
and the positive physical cut-bond representative at a terminal. -/
def finiteHarmonicEndpointCell (B : ℕ) :
    V.Interior ω C ⊕ V.Terminal → Site d :=
  Sum.elim (fun x => gridCellIndex B x.val.val) fun t =>
    gridCellIndex B (if t.val.state.2.2 then t.val.state.1 else (reverseState t.val.state).1)

/-- Actual signed sources at the two halves of a single physical cut. -/
def finiteDoubleSource (r : PositiveRootSlot d) : Prop :=
  V.cut r.bond = true ∧
    ∃ t u : V.Terminal, t.val.state = r.state ∧ u.val.state = reverseState r.state ∧
      V.IsSource ω C O t ∧ V.IsSource ω C O u

/-- There is exactly one sink per physical stopped piece, including
pieces whose two distinct labels have the same spatial midpoint. -/
theorem finiteHarmonic_sinkCount_eq_half :
    (∑ t : V.Terminal, if V.IsSource ω C O t then (0 : ℝ) else 1) =
      (Fintype.card V.Terminal : ℝ) / 2 := by
  let source (t : V.Terminal) := V.IsSource ω C O t
  let e := (V.terminalExit_involutive ω).toPerm (V.terminalExit ω)
  have he := Equiv.sum_comp e (fun t => if source t then (0 : ℝ) else 1)
  have hflip (t : V.Terminal) :
      (if source (e t) then (0 : ℝ) else 1) = if source t then 1 else 0 := by
    change (if source (V.terminalExit ω t) then (0 : ℝ) else 1) = _
    have ht := V.isSource_terminalExit_iff ω C s t
    change source (V.terminalExit ω t) ↔ ¬source t at ht
    by_cases h : source t <;> simp [ht,h]
  simp only [hflip] at he
  have hsum : (∑ t : V.Terminal, (1 : ℝ)) =
      (∑ t : V.Terminal, if source t then (0 : ℝ) else 1) +
        ∑ t : V.Terminal, if source t then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by by_cases h : source t <;> simp [h]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  change (∑ t : V.Terminal, if source t then (0 : ℝ) else 1) =
    (Fintype.card V.Terminal : ℝ) / 2
  linarith

/-- Endpoint energy charged to all qualifying physical roots in a
finite volume. An edge contributes at each of its in-window endpoints. -/
noncomputable def finiteDoubleSourceEndpointCharge (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop)
    (wt : V.Arrow ω C O → ℝ) : ℝ :=
    let cell (r : PositiveRootSlot d) := gridCellIndex B r.1
    let good (r : PositiveRootSlot d) := finiteDoubleSource V ω C s r ∧ extra r ∧
      (roots.filter fun c => V.cut c.bond = true ∧
        cellWithin (R + R) (cell c) (cell r)).card ≤ H
    ∑ r ∈ roots, ∑ e : V.Arrow ω C O,
      ((if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).head e))
        then wt e else 0) +
      (if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).tail e))
        then wt e else 0))

/-- Each endpoint observable can be charged at most once per qualifying
physical root under the window cut cap. -/
theorem finiteDoubleSource_endpoint_charge (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop)
    (wt : V.Arrow ω C O → ℝ) (hwt : ∀ e, 0 ≤ wt e) :
    finiteDoubleSourceEndpointCharge V ω C s B R H roots extra wt ≤
      (2 * H : ℝ) * ∑ e, wt e := by
  unfold finiteDoubleSourceEndpointCharge
  extract_lets cell good
  have hcap (y : Site d) : (roots.filter fun r => good r ∧ cellWithin R (cell r) y).card ≤ H := by
    have h := charged_root_slots_card_le roots cell (fun r => V.cut r.bond = true) good y R H
      (fun r _ h => h.1.1) (fun r _ h _ => by
        convert h.2.2 using 2 <;> ext z <;> simp only [Finset.mem_filter])
    convert h using 2 <;> ext z <;> simp only [Finset.mem_filter]
  have hcharge (L : V.Arrow ω C O → Site d) :
      (∑ r ∈ roots, ∑ e : V.Arrow ω C O,
        if good r ∧ cellWithin R (cell r) (L e) then wt e else 0) ≤
        (H : ℝ) * ∑ e : V.Arrow ω C O, wt e := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap (L e)) (hwt e)
  calc
    (∑ r ∈ roots, ∑ e : V.Arrow ω C O,
      ((if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).head e))
        then wt e else 0) +
      (if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).tail e))
        then wt e else 0))) =
      (∑ r ∈ roots, ∑ e : V.Arrow ω C O,
          if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).head e))
          then wt e else 0) +
        (∑ r ∈ roots, ∑ e : V.Arrow ω C O,
          if good r ∧ cellWithin R (cell r) (finiteHarmonicEndpointCell V ω C B ((G).tail e))
          then wt e else 0) := by simp_rw [Finset.sum_add_distrib]
    _ ≤ (H : ℝ) * (∑ e, wt e) + (H : ℝ) * (∑ e, wt e) :=
      add_le_add (hcharge (fun e => finiteHarmonicEndpointCell V ω C B ((G).head e)))
        (hcharge (fun e => finiteHarmonicEndpointCell V ω C B ((G).tail e)))
    _ = (2 * H : ℝ) * ∑ e, wt e := by ring

/-- Finite endpoint charging for the actual, ungrounded harmonic walk. -/
noncomputable def finiteDoubleSourceHarmonicCharge (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop)
    (payoff : State d → ℂ) : ℝ :=
  let u := physicalHarmonicWalk V ω C s payoff
  finiteDoubleSourceEndpointCharge V ω C s B R H roots extra
    (fun e => Complex.normSq (u ((G).head e) - u ((G).tail e)))

/-- Finite form of the energy charging in (25). Each root satisfies
the local physical cut cap. The actual endpoint energies of the
harmonic walk are charged at most twice that cap. -/
theorem finiteDoubleSource_harmonic_charge (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop)
    (payoff : State d → ℂ) (hf : ∀ a, ‖payoff a‖ ≤ 1) :
    finiteDoubleSourceHarmonicCharge V ω C s B R H roots extra payoff ≤
      (2 * H : ℝ) * ∑ t : V.Terminal, if V.IsSource ω C O t then (0 : ℝ) else 1 := by
  let u := physicalHarmonicWalk V ω C s payoff
  let wt (e : V.Arrow ω C O) := Complex.normSq (u ((G).head e) - u ((G).tail e))
  have hE : (∑ e : V.Arrow ω C O, wt e) ≤
      ∑ t : V.Terminal, if V.IsSource ω C O t then (0 : ℝ) else 1 := by
    apply physical_harmonic_energy_le_sinkCount V ω C s u
      (physicalHarmonicWalk_star_zero V ω C s payoff (by norm_num) hf)
    intro t ht
    change Complex.normSq (physicalHarmonicWalk V ω C s payoff (.inr t)) ≤ 1
    simp only [physicalHarmonicWalk,Sum.elim_inr,dif_neg ht,← Complex.sq_norm]
    exact (pow_le_one₀ (norm_nonneg _) (hf _) : ‖payoff t.val.state‖ ^ (2 : ℕ) ≤ 1)
  exact (finiteDoubleSource_endpoint_charge V ω C s B R H roots extra wt
    (fun _ => Complex.normSq_nonneg _)).trans (mul_le_mul_of_nonneg_left hE (by positivity))

end LorentzMirror.Homogenization
