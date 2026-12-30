import LorentzMirror.Homogenization.RareRoot.PlantedSplitTopology
import LorentzMirror.Homogenization.RareRoot.ExclusionJumpWindows

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B]

/-- An actual split return with two core endpoints is exactly its
uncut original return. A planted cut encountered on the original
first segment would instead have produced a terminal endpoint. -/
theorem PlantedChartInput.uncut_namedReturn_of_core_mate {ω : Environment d}
    {K : Set (Site d)} {root : State d} (P : PlantedChartInput ω K root)
    (a : PlantedDart ω K root) {x y : State d}
    (hx : a.val = .inl x) (hy : (P.mate a).val = .inl y) :
    ∃ j, namedReturn ω (fun _ => false) K (.inl x) = some (j,.inl y) := by
  have ha := a.property
  rw [hx] at ha
  let j := P.hitIndex x ha.2
  have havoc := P.hitIndex_before x ha.2
  have hhit := P.hitIndex_spec x ha.2
  have hs : ∃ n, namedReturn ω (plantedSingleCut root) K (.inl x) = some (n,.inl y) := by
    let q := plantedMatePair ω K root P.escapes P.firstHit P.rank P.rank_injective P.bits a
    have hr := q.property.1
    change namedReturn ω (plantedSingleCut root) K a.val = some (q.val.1, (P.mate a).val) at hr
    exact ⟨q.val.1, by simpa only [hx,hy] using hr⟩
  obtain ⟨n,hn⟩ := hs
  have hfree : ∀ k ≤ j, plantedSingleCut root (physicalBond (stateAt ω x k)) = false := by
    by_contra! h
    have hcut : ∃ k ≤ j, plantedSingleCut root (physicalBond (stateAt ω x k)) = true := by simpa using h
    let k := Nat.find hcut
    have hk := Nat.find_spec hcut
    have hp (t : ℕ) (ht : t < k) : plantedSingleCut root (physicalBond (stateAt ω x t)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      exact Nat.find_min hcut ht ⟨ht.le.trans hk.1,hc⟩
    have hterm := namedReturn_of_frozen_firstCut ω (plantedSingleCut root) K x k hp
      (fun t ht htk => havoc t ht (htk.trans hk.1)) hk.2
    have he := congrArg Prod.snd (Option.some.inj (hn.symm.trans hterm))
    cases he
  have hret := namedReturn_of_frozen_firstHit ω (plantedSingleCut root) K x j hfree havoc hhit
  have huncut := namedReturn_of_frozen_firstHit ω (fun _ => false) K x j (fun _ _ => rfl) havoc hhit
  have he := congrArg Prod.snd (Option.some.inj (hret.symm.trans hn))
  exact ⟨j+1, huncut.trans (congrArg (fun a => some (j+1,a)) he)⟩

/-- The physical radial jump condition needed by (27) follows from
the uncut original jump-span tests. The two planted-source jumps
each have a fixed finite displacement. -/
theorem plantedSplit_radialJump_le [NeZero b]
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (root : State d) (R ell : ℕ)
    (P : PlantedChartInput (fun x => (z.2 x).2) (zeroSampleCore (B := B) L M K h z) root)
    (hsmall : ∀ a : State d, exclusionCellRadius (gridCellIndex B a.1) < R →
      ∀ i, |zeroGeometryDisplacement (B := B) L M K h a i z| < (ell:ℝ)+1)
    (hroot : ∀ s, exclusionCellRadius (gridCellIndex B (P.rootEnd s).val) ≤ ell+1) :
    ∀ x y : zeroSampleCore (B := B) L M K h z ⊕ Bool, P.graph.Undirected x y →
      exclusionCellRadius (splitRootCell B _ x) < R →
      exclusionCellRadius (splitRootCell B _ y) ≤ exclusionCellRadius (splitRootCell B _ x) + (ell+1) := by
  let core := zeroSampleCore (B := B) L M K h z
  let ω := fun x => (z.2 x).2
  let ρ (x : core ⊕ Bool) := exclusionCellRadius (splitRootCell B core x)
  have step (a : PlantedDart ω core root)
      (hnear : ρ (plantedDartOwner ω core root a) < R) :
      ρ (plantedDartOwner ω core root (P.mate a)) ≤ ρ (plantedDartOwner ω core root a) + (ell+1) := by
    cases hx : a.val with
    | inr t =>
      have hs : ∃ s, a = plantedTerminalDart ω core root s := by
        let s := decide (t ≠ root)
        refine ⟨s, Finset.mem_singleton.mp ((mem_plantedDartSlots ω core root a (.inr s)).mpr ?_)⟩
        rcases a with ⟨u,hu⟩
        simp only at hx
        subst u
        rfl
      obtain ⟨s,rfl⟩ := hs
      have hm : P.mate (plantedTerminalDart ω core root s) = P.rootEndDart s := by
        cases s
        · exact P.mate_of_return _ _ _ P.rootSurgery.1
        · exact P.mate_of_return _ _ _ P.rootSurgery.2.1
      rw [hm]
      change exclusionCellRadius (gridCellIndex B (P.rootEnd s).val) ≤ _
      exact (hroot s).trans (Nat.le_add_left _ _)
    | inl x =>
      cases hy : (P.mate a).val with
      | inr y =>
        have he : (P.mate a) = plantedTerminalDart ω core root
            (decide (y ≠ root)) := by
          have hd : (P.mate a) ∈ plantedDartSlots ω core root (.inr (decide (y ≠ root))) := by
            apply (mem_plantedDartSlots _ _ _ _ _).mpr
            generalize P.mate a = ar at hy ⊢
            rcases ar with ⟨u,hu⟩
            simp only at hy
            subst u
            rfl
          exact Finset.mem_singleton.mp hd
        rw [he,plantedDartOwner_terminal]
        simp [ρ,splitRootCell,exclusionCellRadius]
      | inl y =>
        obtain ⟨j,hret⟩ := P.uncut_namedReturn_of_core_mate a hx hy
        have ha := a.property
        rw [hx] at ha
        have hrad (a : PlantedDart ω core root) (x : State d) (hx : a.val = .inl x) :
            ρ (plantedDartOwner ω core root a) = exclusionCellRadius (gridCellIndex B x.1) := by
          rcases a with ⟨a,ha⟩
          cases hx
          rfl
        rw [hrad _ _ hy,hrad _ _ hx]
        exact namedJump_cellRadius_le_of_displacement L M K h z x y j ell ha.1 ha.2 hret
          (hsmall x (hrad _ _ hx ▸ hnear))
  intro x y he hx
  rcases he with ⟨e,he | he⟩
  · rw [← he.1] at hx
    rw [← he.1,← he.2]
    exact step e.val hx
  · rw [← he.2] at hx
    rw [← he.2,← he.1]
    change ρ (plantedDartOwner ω core root e.val) ≤ ρ (plantedDartOwner ω core root (P.mate e.val)) + _
    simpa only [P.mate_involutive e.val] using step (P.mate e.val) hx

end LorentzMirror.Homogenization
