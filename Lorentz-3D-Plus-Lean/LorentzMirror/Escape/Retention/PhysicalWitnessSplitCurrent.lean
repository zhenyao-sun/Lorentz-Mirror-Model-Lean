import LorentzMirror.Escape.Retention.PhysicalWitnessSuperposition

namespace LorentzMirror.Retention

open CurrentLevel SimpleGraphCurrent
open scoped Classical BigOperators

/-- The coherent split of a witness includes the common good
child and both actual connection paths. -/
structure TileWitness.Split {b n h : ℕ} {base : Site (n+3) → Prop}
    (w : TileWitness b base (h+1)) where
  root : Site (n+3)
  rootParent : tileParent b root = w.good
  rootGood : physicalTileGood b base h root
  child : Bool → PhysicalWitnessPair b w.bad w.good root (physicalTileGood b base h)
  liveDistinct : (child false).live ≠ (child true).live
  deadDistinct : (child false).dead ≠ (child true).dead

noncomputable def TileWitness.chooseSplit (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (w : TileWitness b base (h+1)) : w.Split := by
  classical
  let he := TileWitness.branchPaths b n hb base h w
  let r := he.choose
  have hr := he.choose_spec
  let u := hr.2.2.choose
  let v := hr.2.2.choose_spec.choose
  have huv := hr.2.2.choose_spec.choose_spec
  exact ⟨r,hr.1,hr.2.1,fun q => if q then v else u,by simpa using huv.1,by simpa using huv.2⟩

def TileWitness.Split.witness {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) (i : Bool) : TileWitness b base h :=
  let u := s.child i
  ⟨u.dead,u.live,u.edge.symm,u.deadBad,u.liveGood⟩

theorem TileWitness.Split.witness_disjoint {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) :
    (s.witness false).disjoint (s.witness true) := by
  intro x hx hy
  have h₁ : x = (s.child false).dead ∨ x = (s.child false).live := by simpa [witness] using hx
  have h₂ : x = (s.child true).dead ∨ x = (s.child true).live := by simpa [witness] using hy
  rcases h₁ with ha | ha <;> rcases h₂ with hc | hc
  · exact s.deadDistinct (ha.symm.trans hc)
  · exact (s.child false).deadBad ((ha.symm.trans hc).symm ▸ (s.child true).liveGood)
  · exact (s.child true).deadBad ((hc.symm.trans ha).symm ▸ (s.child false).liveGood)
  · exact s.liveDistinct (ha.symm.trans hc)

private theorem level_energy_add_two (G : CurrentLevel) (J K : G.Edge → ℝ) :
    G.energy (fun e => J e + K e) ≤ 2*(G.energy J + G.energy K) := by
  unfold energy
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by nlinarith only [sq_nonneg (J e-K e)]

private theorem level_divergence_add_two (G : CurrentLevel) (J K : G.Edge → ℝ) (x : G.Vertex) :
    G.divergence (fun e => J e + K e) x = G.divergence J x + G.divergence K x := by
  unfold divergence currentDivergence
  have he (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a+b else 0) = (if q then a else 0)+(if q then b else 0) := by split <;> simp
  simp only [he,Finset.sum_add_distrib]
  ring

/-- Two child witness masses reach the same uniform good-child
measure through the actual parent rectangle. The paths from the
two children can overlap; the energy bound accounts for that
overlap before adding different disjoint parent rectangles. -/
theorem TileWitness.Split.current_down {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) (hb : 3 ≤ b) (k : ℕ) :
    let good := physicalTileGood b base h
    let roots := goodChildren b w.bad good ∪ goodChildren b w.good good
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h base roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h base roots j)
        (physicalChildTest b h base j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let localDivergence (i : Bool) (x : ↥roots) :=
      (if x.val = (s.child i).live then 1 else 0) -
        uniformOn ((goodChildren b w.good good).attach.image
          (fun y => (⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩ : ↥roots))) x
    ∃ J : (levels k).Edge → ℝ,
      (∀ x, (levels k).divergence J x =
        descendantWeights (L := fun j => (levels j).Vertex) p (localDivergence false) k x +
        descendantWeights (L := fun j => (levels j).Vertex) p (localDivergence true) k x) ∧
      (levels k).energy J ≤ η^k*((8*b^(n+3) : ℕ) : ℝ) := by
  classical
  intro good roots levels p η localDivergence
  have hroot : s.root ∈ goodChildren b w.good good := by
    exact Finset.mem_filter.mpr ⟨(mem_physicalChildren (by omega) _ _).mpr s.rootParent,s.rootGood⟩
  obtain ⟨J,hJ,hEJ⟩ := physicalWitnessPair_current_down b n h hb base w.bad w.good s.root
    (s.child false) hroot w.good_test k
  obtain ⟨K,hK,hEK⟩ := physicalWitnessPair_current_down b n h hb base w.bad w.good s.root
    (s.child true) hroot w.good_test k
  refine ⟨fun e => J e+K e,?_,?_⟩
  · intro x
    exact (level_divergence_add_two (levels k) J K x).trans
      (congrArg₂ (·+·) (congrFun hJ x) (congrFun hK x))
  · refine (level_energy_add_two (levels k) J K).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hEJ hEK) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    change 2*(η^k*((2*b^(n+3) : ℕ) : ℝ)+η^k*((2*b^(n+3) : ℕ) : ℝ)) =
      η^k*((8*b^(n+3) : ℕ) : ℝ)
    push_cast
    ring

end LorentzMirror.Retention
