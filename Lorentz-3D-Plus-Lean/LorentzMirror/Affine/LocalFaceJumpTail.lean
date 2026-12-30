import LorentzMirror.Affine.PhysicalLocalTrial
import LorentzMirror.Affine.RawFootprintBound
import LorentzMirror.Affine.TruncatedJumpTail

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork Raw

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)
local notation "G" => V.directed ω core O

/-- Testing only the site darts in a deterministic lattice window
controls the genuine physical trial flux on the specified bond. -/
theorem abs_bondScore_of_dart_window (axis : Fin d) (p : ℝ) (hp : 0 ≤ p) (K D : ℕ)
    (x : V.PortAt)
    (hwindow : ∀ y : V.PortAt, y.1.val ∈ inspectionBox x.1.val ((K+1)*(D+2)) →
      V.dartJumpDiameter ω core (.inl y) ≤ D) :
    let a := fun e => p * V.displacement ω core O axis e
    |bondScore V ω core O ((G).fluxWeight a (trial (G) a K)) x| ≤
      ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) := by
  intro a
  apply abs_bondScore_local V ω core O axis p (D+2) hp (by positivity) K x
  · intro z hz
    let y := departure V ω core O z
    let u := arrival V ω core O z
    have hd : V.route ω core z.1.val.val z.2 = .inl y := route_eq_departure V ω core O z
    have hdist (j : Fin d) : |y.1.val j - x.1.val j| ≤ (1 : ℤ) := by
      unfold positiveBond at hz
      split at hz
      · simp [y,hz]
      · have hc : V.cross (.inl y) = .inl u := route_cross_eq_arrival V ω core O z
        have ht : ¬ V.IsTerminated y := by intro ht; simp [Moments.CutVolume.cross,ht] at hc
        rw [Moments.CutVolume.cross,dite_eq_right ht,Sum.inl.injEq] at hc
        have hh := congrArg (fun q : V.PortAt => q.1.val j) hc
        change y.1.val j + y.2.displacement j = u.1.val j at hh
        rw [← hz]
        change |y.1.val j - u.1.val j| ≤ _
        rw [← hh]
        by_cases hj : j = y.2.1 <;> cases hb : y.2.2 <;>
          simp [Port.displacement,hj,hb]
    have hw : y.1.val ∈ inspectionBox x.1.val ((K+1)*(D+2)) := by
      apply mem_inspectionBox.mpr
      intro j
      exact (hdist j).trans (by exact_mod_cast (show 1 ≤ (K+1)*(D+2) from Nat.mul_pos (by omega) (by omega)))
    have hj := V.jumpSiteDiameter_le_dart ω core z.1.val.val z.2
    rw [hd] at hj
    exact add_le_add (Nat.cast_le.mpr (hj.trans (hwindow y hw))) le_rfl
  · intro e y hy hybox
    change V.activeTail ω core e.val = .inl y at hy
    have hsite : ∃ v : V.PortAt, e.val.val.val = .inl v ∧ v.1 = y.val := by
      unfold Moments.CutVolume.activeTail at hy
      split at hy
      · rename_i z hz
        change V.endpoint e.val.val.val = .inl z at hz
        cases hd : e.val.val.val with
        | inl v =>
          have hv : v.1 = z := by simpa [Moments.CutVolume.endpoint,hd] using hz
          exact ⟨v,rfl,hv.trans (congrArg Subtype.val (Sum.inl.inj hy))⟩
        | inr t => simp [Moments.CutVolume.endpoint,hd] at hz
      · contradiction
    obtain ⟨v,hv,hvy⟩ := hsite
    have hw : v.1.val ∈ inspectionBox x.1.val ((K+1)*(D+2)) := by
      apply mem_inspectionBox.mpr
      intro j
      rw [hvy]
      have hh := hybox j
      have hr : (D : ℝ)+2+(K : ℝ)*((D : ℝ)+2) = (((K+1)*(D+2) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hr] at hh
      exact_mod_cast hh
    let k : Fin ((V.alternating ω core).length e.val) :=
      ⟨0,(V.alternating ω core).length_pos e.val⟩
    have hj := V.jumpSiteDiameter_le_dart ω core e.val k
    have hstart : V.route ω core e.val k = .inl v := hv
    rw [hstart] at hj
    exact add_le_add (Nat.cast_le.mpr (hj.trans (hwindow v hw))) le_rfl

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine

open Moments

variable {d : ℕ}

/-- Original-law tail transfer at a specified physical face bond.
The window is deterministic at each threshold, so the union bound
does not condition on the locations reached by an adaptive walk. -/
theorem markedFiniteLaw_bondScore_tail (sites : Finset (Site d)) (p : ℝ) (hp : 0 ≤ p)
    (rate : I) (axis : Fin d) (K D : ℕ) (root : sites × Port d)
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (O : ∀ z, (sampleVolume sites z.2).Orientation (extendSample sites (fun x => (z.1 x).2)) (core z))
    (cost : ℝ≥0∞)
    (htail : ∀ y : sites × Port d,
      (markedFiniteLaw sites p rate)
        {z | D < (sampleVolume sites z.2).dartJumpDiameter
          (extendSample sites (fun x => (z.1 x).2)) (core z) (.inl y)} ≤ cost) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    let flux := fun z =>
      let G := (V z).directed (ω z) (core z) (O z)
      let a := fun e => p * (V z).displacement (ω z) (core z) (O z) axis e
      CutVolume.bondScore (V z) (ω z) (core z) (O z) (G.fluxWeight a (trial G a K)) root
    μ {z | ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) < |flux z|} ≤
      ((2*d : ℕ) : ℝ≥0∞) * ((2*((K+1)*(D+2))+1 : ℕ) : ℝ≥0∞)^d * cost := by
  intro μ V ω flux
  let R := (K+1)*(D+2)
  let window := Raw.inspectionBox root.1.val R
  let F := (Finset.univ : Finset (sites × Port d)).filter fun y => y.1.val ∈ window
  let event (y : sites × Port d) := {z | D < (V z).dartJumpDiameter (ω z) (core z) (.inl y)}
  have hsub : {z | ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) < |flux z|} ⊆ ⋃ y ∈ F, event y := by
    intro z hz
    by_contra hn
    have hw (y : (V z).PortAt) (hy : y.1.val ∈ window) :
        (V z).dartJumpDiameter (ω z) (core z) (.inl y) ≤ D := by
      have hh : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
      exact le_of_not_gt fun h => hn (Set.mem_iUnion₂.mpr ⟨y,hh,h⟩)
    exact (not_lt_of_ge (CutVolume.abs_bondScore_of_dart_window (V z) (ω z) (core z) (O z)
      axis p hp K D root hw)) hz
  have hF : F.card ≤ window.card*(2*d) := by
    have hh : F.card ≤ (window ×ˢ (Finset.univ : Finset (Port d))).card :=
      Finset.card_le_card_of_injOn (fun y : sites × Port d => (y.1.val,y.2))
        (fun _ hy => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hy).2,Finset.mem_univ _⟩)
        (fun a _ b _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Site d × Port d => z.2) h))
    simpa [Finset.card_product,Port,Nat.mul_comm] using hh
  calc
    _ ≤ μ (⋃ y ∈ F, event y) := measure_mono hsub
    _ ≤ ∑ y ∈ F, μ (event y) := measure_biUnion_finset_le _ _
    _ ≤ F.card * cost := by simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := F) fun y _ => htail y)
    _ ≤ _ := by
      rw [mul_comm ((2*d : ℕ) : ℝ≥0∞), ← Nat.cast_pow, ← Nat.cast_mul]
      gcongr
      exact hF.trans (Nat.mul_le_mul_right _ (Raw.inspectionBox_card _ _))

end LorentzMirror.Affine
