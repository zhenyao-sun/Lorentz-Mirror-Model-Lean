import LorentzMirror.Homogenization.PhysicalWaveSymmetry
import LorentzMirror.Homogenization.SignedRetainedBaseSymmetry
import LorentzMirror.Homogenization.SignedHierarchySymmetry
import LorentzMirror.Homogenization.RootedInfiniteChartMeasurable
import LorentzMirror.Homogenization.FullHarmonicWalk

open Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B] [NeZero b]

/-- Both activity orientations transport with the physical cuts. -/
theorem active_infiniteKept_signedCellState_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (cut : PhysicalBond d → Bool) (a : State d) :
    Retention.Active (fun x => (signedMarkedEnvironment B e flip f x).2)
      (infiniteKept (signedCutField B e flip cut)) (signedCellState B e flip a) ↔
    Retention.Active (fun x => (f x).2) (infiniteKept cut) a := by
  have hcut (s : State d) :
      signedCutField B e flip cut (physicalBond (signedCellState B e flip s)) =
        cut (physicalBond s) := by
    rw [signedCellState_bond]
    exact congrArg cut ((signedCellBondEquiv B e flip).symm_apply_apply _)
  have hstate (s : State d) (n : ℕ) :
      signedCellState B e flip (stateAt (fun x => (f x).2) s n) =
        stateAt (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellState B e flip s) n := by
    exact (signedCellState_stateAtInt B e flip f s (n : ℤ)).symm
  unfold Retention.Active
  simp_rw [signedCellState_reverse,← hstate,physicalBond_mem_infiniteKept,hcut]

private theorem completeLineAtSite_signed_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (q x : Site d) (old new : State d → Prop)
    (hact : ∀ a, new (signedCellState B e flip a) ↔ old a) :
    completeLineAtSite (B := B) (gridCellCorner B (signedCellName e flip q))
      (signedCellSite B e flip x) new ↔ completeLineAtSite (B := B) (gridCellCorner B q) x old := by
  let E := signedCellLineEquiv (B := B) e flip
  have hl (l : CellLine d B) (k : Fin B) :
      (E l).site (gridCellCorner B (signedCellName e flip q))
        (signedAxisOffset flip (e l.axis) k) = signedCellSite B e flip (l.site (gridCellCorner B q) k) :=
    (signedCellLine_site e flip q l k).symm
  constructor
  · rintro ⟨l,k,hk,ha⟩
    obtain ⟨l,rfl⟩ := E.surjective l
    obtain ⟨k,rfl⟩ := (signedAxisOffset (B := B) flip (e l.axis)).surjective k
    have hx : l.site (gridCellCorner B q) k = x := by
      apply (signedCellSiteEquiv B e flip).injective
      rw [signedCellSiteEquiv_apply,signedCellSiteEquiv_apply]
      exact (hl l k).symm.trans hk
    have hnew : E l ∈ completeMarkedLines B (gridCellCorner B (signedCellName e flip q)) new :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    have hold := (signedCellLine_complete_iff (B := B) e flip q l old new hact).mp hnew
    exact ⟨l,k,hx,(Finset.mem_filter.mp hold).2⟩
  · rintro ⟨l,k,hk,ha⟩
    have hold : l ∈ completeMarkedLines B (gridCellCorner B q) old :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    have hnew := (signedCellLine_complete_iff (B := B) e flip q l old new hact).mpr hold
    exact ⟨E l,signedAxisOffset flip (e l.axis) k,(hl l k).trans (congrArg (signedCellSite B e flip) hk),
      (Finset.mem_filter.mp hnew).2⟩

/-- The retained positive-cut core is transported on the actual
hierarchical digit sample, with no limiting symmetry assertion. -/
theorem infiniteMarkedGridCore_signed_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (cut : PhysicalBond d → Bool) (digits : GridDigits b d)
    (L M K h : ℝ) (x : Site d) :
    signedCellSite B e flip x ∈ infiniteMarkedGridCore (B := B) L M K h
      (fun y => (signedMarkedEnvironment B e flip f y).1)
      (fun y => (signedMarkedEnvironment B e flip f y).2)
      (fun i j => signedGridDigits e flip digits (i,j)) (signedCutField B e flip cut) ↔
    x ∈ infiniteMarkedGridCore (B := B) L M K h
      (fun y => (f y).1) (fun y => (f y).2) (fun i j => digits (i,j)) cut := by
  let F := signedMarkedEnvironment B e flip f
  let C := signedCutField B e flip cut
  let old := infiniteMarkedGridBase (B := B) L M K h (fun y => (f y).1) (fun y => (f y).2) cut
  let new := infiniteMarkedGridBase (B := B) L M K h (fun y => (F y).1) (fun y => (F y).2) C
  have hbase (q : Site d) : new (signedCellName e flip q) ↔ old q :=
    signedMarkedCellGood_iff e flip f q L M K h _ _ (active_infiniteKept_signedCellState_iff e flip f cut)
  have hmark : (F (signedCellSite B e flip x)).1 = (f x).1 := by
    unfold F signedMarkedEnvironment
    rw [← signedCellSiteEquiv_apply,Equiv.symm_apply_apply]
  have hcell := gridCellIndex_signedCellSite (NeZero.pos B) e flip x
  unfold infiniteMarkedGridCore
  change ((F (signedCellSite B e flip x)).1 = true ∧ _ ∧ _) ↔ ((f x).1 = true ∧ _ ∧ _)
  rw [hmark,hcell]
  exact and_congr_right fun _ => and_congr
    (forall_congr' fun j => by
      rw [alignedAncestor_signedGridDigits]
      exact signedGrid_goodAt_iff e flip digits old new hbase j _)
    (completeLineAtSite_signed_iff e flip (gridCellIndex B x) x _ _
      (active_infiniteKept_signedCellState_iff e flip f cut))

/-- First return is carried by the exact named-dart permutation. -/
theorem namedReturn_signedCellDart (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (cut : PhysicalBond d → Bool) (K : Set (Site d))
    (a : PhysicalDart d) :
    namedReturn (fun x => (signedMarkedEnvironment B e flip f x).2)
      (signedCutField B e flip cut) (signedCellSiteEquiv B e flip '' K) (signedCellDart B e flip a) =
      (namedReturn (fun x => (f x).2) cut K a).map (Prod.map id (signedCellDart B e flip)) := by
  let J := signedCellDart B e flip
  let ω := fun x => (f x).2
  let ω' := fun x => (signedMarkedEnvironment B e flip f x).2
  let cut' := signedCutField B e flip cut
  let K' := signedCellSiteEquiv B e flip '' K
  let A := namedStep ω cut K
  let A' := namedStep ω' cut' K'
  have ht : Function.Semiconj J (namedTurn ω K) (namedTurn ω' K') :=
    namedTurn_signedCellDart B e flip f K
  have hs : Function.Semiconj J A A' := namedStep_signedCellDart B e flip f cut K
  have hi (n : ℕ) : J ((A^[n]) a) = (A'^[n]) (J a) := hs.iterate_right n a
  have hf (n : ℕ) : namedTurn ω' K' ((A'^[n]) (J a)) = (A'^[n]) (J a) ↔
      namedTurn ω K ((A^[n]) a) = (A^[n]) a := by
    rw [← hi n,← ht,(J.injective).eq_iff]
  change namedReturn ω' cut' K' (J a) = (namedReturn ω cut K a).map (Prod.map id J)
  by_cases he : ∃ n, 0 < n ∧ namedTurn ω K ((A^[n]) a) = (A^[n]) a
  · let m := Nat.find he
    have hm := Nat.find_spec he
    have hp k (hk : 0 < k) (hkm : k < m) : namedTurn ω K ((A^[k]) a) ≠ (A^[k]) a :=
      fun h => (Nat.not_lt_of_ge (Nat.find_min' he ⟨hk,h⟩)) hkm
    rw [namedReturn_eq_of_witness ω' cut' K' (J a) m hm.1 ((hf m).mpr hm.2)
      (fun k hk hkm => (not_congr (hf k)).mpr (hp k hk hkm)),
      namedReturn_eq_of_witness ω cut K a m hm.1 hm.2 hp]
    simp only [Option.map_some,Prod.map_apply,id_eq]
    exact congrArg (fun t => some (m,t)) (hi m).symm
  · have hz : ¬ ∃ n, 0 < n ∧ namedTurn ω' K' ((A'^[n]) (J a)) = (A'^[n]) (J a) :=
      fun ⟨n,hn,h⟩ => he ⟨n,hn,(hf n).mp h⟩
    unfold namedReturn
    rw [dite_eq_right he,dite_eq_right hz]
    rfl

/-- Reordering the physical ports preserves the finite walk payoff
by the uniform port average, hence also the infinite walk mean. -/
theorem chartWalkMean_signedCellDart (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (A C : PortWalkChart d)
    (hout : ∀ x, C.outgoing (signedCellSiteEquiv B e flip x) =
      (A.outgoing x).image (signedLatticeSymmetry e flip).port)
    (hend : ∀ a, C.jumpEnd (signedCellState B e flip a) = signedCellDart B e flip (A.jumpEnd a))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    chartWalkMean C (signedCellDart B e flip a) f =
      chartWalkMean A a (f ∘ signedCellState B e flip) := by
  let J := signedCellDart B e flip
  let S := signedCellState B e flip
  let g := signedLatticeSymmetry e flip
  let H (D : PortWalkChart d) (f : State d → ℂ) (n : ℕ) (a : PhysicalDart d) :=
    ∫ coins, chartExitPrefix D a f n coins ∂walkCoinLaw d
  have he (n : ℕ) (a : PhysicalDart d) : H C f n (J a) = H A (f ∘ S) n a := by
    induction n generalizing a with
    | zero =>
      cases a <;> simp [H,J,S,chartExitPrefix,PortWalkChart.headAt,signedCellDart]
    | succ n ih =>
      unfold H
      rw [chartWalkPrefix_first_step,chartWalkPrefix_first_step]
      cases a with
      | inr t =>
        change (∑ (_ : PortCoin d), H C f n (J (.inr t))) / _ =
          (∑ (_ : PortCoin d), H A (f ∘ S) n (.inr t)) / _
        simp only [ih]
      | inl a =>
        obtain ⟨x,v⟩ := a
        change (∑ c : PortCoin d, H C f n (C.nextHead (.inl (signedCellSiteEquiv B e flip x,g.port v)) c)) / _ =
          (∑ c : PortCoin d, H A (f ∘ S) n (A.nextHead (.inl (x,v)) c)) / _
        by_cases hx : (A.outgoing x).Nonempty
        · have hc : (C.outgoing (signedCellSiteEquiv B e flip x)).Nonempty := by
            rw [hout]
            exact hx.image _
          rw [chartNextHead_average _ _ _ _ hc,chartNextHead_average _ _ _ _ hx,hout,
            Finset.card_image_of_injective _ g.port.injective,Finset.sum_image g.port.injective.injOn]
          congr 1
          apply Finset.sum_congr rfl
          intro q _
          rw [show (signedCellSiteEquiv B e flip x,g.port q) = S (x,q) from rfl,hend,ih]
        · have ha : A.outgoing x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
          have hc : C.outgoing (signedCellSiteEquiv B e flip x) = ∅ := by rw [hout,ha,Finset.image_empty]
          have haStep (c : PortCoin d) : A.nextHead (.inl (x,v)) c = .inl (x,v) := by
            simp [PortWalkChart.nextHead,ha,selectPhysicalPort]
          have hcStep (c : PortCoin d) :
              C.nextHead (.inl (signedCellSiteEquiv B e flip x,g.port v)) c = J (.inl (x,v)) := by
            simp [PortWalkChart.nextHead,hc,selectPhysicalPort,J,signedCellDart]
            rfl
          simp_rw [haStep,hcStep,ih]
  exact tendsto_nhds_unique
    (chartWalkMean_tendsto_prefix C (J a) f zero_le_one hf)
    ((chartWalkMean_tendsto_prefix A a (f ∘ S) zero_le_one (fun s => hf (S s))).congr
      (fun n => (he n a).symm))

/-- The signed affine action on samples transports both the outward
port set and each literal first-return name of the positive chart. -/
theorem rootedInfiniteChart_signedPositiveSample (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (L M K h : ℝ) (rank : State d → ℕ) (z : RootedSignedSample b d) :
    let A := rootedInfiniteChart (B := B) L M K h rank z
    let S := signedCellState B e flip
    let C := rootedInfiniteChart (B := B) L M K h (rank ∘ S.symm) (signedPositiveSample B e flip z)
    (∀ x, C.outgoing (signedCellSiteEquiv B e flip x) =
      (A.outgoing x).image (signedLatticeSymmetry e flip).port) ∧
    ∀ a, C.jumpEnd (S a) = signedCellDart B e flip (A.jumpEnd a) := by
  intro A S C
  let f := z.1.2.1
  let cut := sampleCut z.1
  let D := rootedInfiniteCore (B := B) L M K h z
  let z' := signedPositiveSample B e flip z
  let D' := rootedInfiniteCore (B := B) L M K h z'
  let P := signedCellSiteEquiv B e flip
  let g := signedLatticeSymmetry e flip
  have hcore (x : Site d) : P x ∈ D' ↔ x ∈ D := by
    change signedCellSiteEquiv B e flip x ∈ D' ↔ x ∈ D
    rw [signedCellSiteEquiv_apply]
    exact infiniteMarkedGridCore_signed_iff (B := B) e flip f cut z.1.1 L M K h x
  have he : D' = P '' D := by
    ext x
    obtain ⟨y,rfl⟩ := P.surjective x
    rw [hcore]
    exact ⟨fun h => ⟨y,h,rfl⟩,fun ⟨u,hu,h⟩ => (P.injective h) ▸ hu⟩
  constructor
  · intro x
    ext v
    obtain ⟨v,rfl⟩ := g.port.surjective v
    have hv : g.port v ∈ (A.outgoing x).image g.port ↔ v ∈ A.outgoing x := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨w,hw,he⟩ => g.port.injective he ▸ hw,fun h => ⟨v,h,rfl⟩⟩
    rw [hv]
    unfold A C rootedInfiniteChart
    rw [mem_infinitePhysicalOutgoingPorts_iff,mem_infinitePhysicalOutgoingPorts_iff]
    change (P x ∈ D' ∧ Retention.Active (sampleMatching z'.1) (infiniteKept (sampleCut z'.1)) (S (x,v)) ∧
      decide (hasOutgoingPathWitness (rank ∘ S.symm) (S (x,v)) z') = true) ↔
      x ∈ D ∧ Retention.Active (sampleMatching z.1) (infiniteKept cut) (x,v) ∧
      decide (hasOutgoingPathWitness rank (x,v) z) = true
    simp only [decide_eq_true_eq,hcore]
    exact and_congr_right fun _ => and_congr (active_infiniteKept_signedCellState_iff e flip f cut (x,v))
      (hasOutgoingPathWitness_signedPositiveSample B e flip rank z (x,v))
  · intro a
    change ((namedReturn (sampleMatching z'.1) (sampleCut z'.1) D' (.inl (S a))).map Prod.snd).getD
      (.inl (S a)) =
      signedCellDart B e flip (((namedReturn (sampleMatching z.1) cut D (.inl a)).map Prod.snd).getD (.inl a))
    rw [he]
    have hh := namedReturn_signedCellDart (B := B) e flip f cut D (.inl a)
    change namedReturn (sampleMatching z'.1) (sampleCut z'.1) (P '' D) (.inl (S a)) =
      (namedReturn (sampleMatching z.1) cut D (.inl a)).map (Prod.map id (signedCellDart B e flip)) at hh
    rw [hh]
    cases namedReturn (sampleMatching z.1) cut D (.inl a) <;> rfl

end LorentzMirror.Homogenization
