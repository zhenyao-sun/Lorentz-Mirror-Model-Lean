import LorentzMirror.Homogenization.GridObservedReports
import LorentzMirror.Homogenization.PhysicalStoppedCylinder

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero B]

/-- On two genuine cut halves, the true exits and both fixed-depth
outgoing walk traces agree jointly on the common marked-grid sample.
The walk starts at the actual first-return head of each source. -/
theorem markedGrid_cutSource_cylinder_eventually_ae
    (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool)
    (ω : Environment d) (digits : Fin d → ℕ → Fin b) (hb : 0 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (a : Fin 2 → State d) (coins : Fin 2 → ℕ → PortCoin d) (N : ℕ) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      (∀ j, cut (physicalBond (a j)) = true) →
      let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      let K := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      let A := infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits)
      ∃ (length : Fin 2 → ℕ) (ends : Fin 2 → State d)
          (initialLength : Fin 2 → ℕ) (starts : Fin 2 → PhysicalDart d),
        (∀ j, terminalReadout ω (infiniteKept cut) (reverseState (a j)) = some (length j,ends j)) ∧
        (∀ j, namedReturn ω cut (K cut) (.inr (a j)) = some (initialLength j,starts j)) ∧
        ∀ᶠ n in atTop, let V := CutVolume.mk (digitRootBox B digits n) cut
          let s := sharedPhysicalPathSigns V ω rank hr bits
          let O := V.orientationFromSigns ω (core cut n) s
          let Aₙ := physicalPortWalkChart V ω (core cut n) O
          ∀ j, ∃ t : V.Terminal, t.val.state = a j ∧
            (V.terminalExit ω t).val.state = ends j ∧
            O.forward (V.terminalJump ω (core cut n) t) = sharedPathForward rank bits (a j) (ends j) ∧
            let e := V.terminalJump ω (core cut n) t
            ∀ k ≤ N, Aₙ.headAt (finiteDartName V (V.reverseJump ω (core cut n) e).val.val)
              (coins j) k = A.headAt (starts j) (coins j) k := by
  let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
  let K := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
  have hcore := markedGridCore_eventually_ae lineCap trailCap incompleteCap expansion mark ω digits
    hb rate hpos hex
  filter_upwards [cutSource_readout_eventually_ae ω rate hpos rank hr bits (digitRootBox B digits) hex,
    cutSource_firstHead_eventually_ae ω rate hpos (digitRootBox B digits) core K hex hcore,
    markedGrid_portWalkChart_eventually_ae lineCap trailCap incompleteCap expansion mark ω digits
      hb rate hpos rank hr bits hex] with cut hExit hInit hChart hCut
  choose length ends hTrue hf using (fun j : Fin 2 => hExit (a j) (hCut j))
  choose len starts hStart hi using (fun j : Fin 2 => hInit (a j) (hCut j))
  let A := infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits)
  let V (n : ℕ) := CutVolume.mk (digitRootBox B digits n) cut
  let s (n : ℕ) := sharedPhysicalPathSigns (V n) ω rank hr bits
  let O (n : ℕ) := (V n).orientationFromSigns ω (core cut n) (s n)
  let Aₙ (n : ℕ) := physicalPortWalkChart (V n) ω (core cut n) (O n)
  refine ⟨length,ends,len,starts,hTrue,hStart,?_⟩
  have hTrace (j : Fin 2) : ∀ᶠ n in atTop, ∀ k ≤ N,
      (Aₙ n).headAt (starts j) (coins j) k = A.headAt (starts j) (coins j) k :=
    A.headAt_eventually_eq Aₙ (starts j) (fun _ => starts j) (coins j)
      (Eventually.of_forall fun _ => rfl) hChart.1 hChart.2 N
  filter_upwards [eventually_all.mpr hf,eventually_all.mpr hi,eventually_all.mpr hTrace]
    with n hF hI hT
  dsimp only
  intro j
  obtain ⟨t,ht,he,hs⟩ := hF j
  have hhead := (hI j t ht).2
  exact ⟨t,ht,he,hs _,fun k hk => by rw [hhead]; exact hT j k hk⟩

end LorentzMirror.Homogenization
