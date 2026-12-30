import LorentzMirror.Moments.FullBoxPhysicalCells

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
  {corner : Site d} {inside : cellSites corner B ⊆ V.sites} {L K M : ℕ} {h : ℝ}

/-- Partition a face by its physical two-plane slices. Each slice
loses at most K ports, and there are exactly B^(d-2) slices. -/
theorem MomentCellGood.faceLoss_le (good : MomentCellGood V ω mark corner inside L K M h)
    (a j : Fin d) (haj : a ≠ j) :
    (Finset.univ \ V.completeFacePorts ω inside a).card ≤ K * B^(d-2) := by
  classical
  let P : Finset (Fin d) := Finset.univ \ {a,j}
  let coord (u : P → Fin B) (i : Fin d) : Fin B := if hi : i ∈ P then u ⟨i,hi⟩ else 0
  let line (u : P → Fin B) : CellLine d B := ⟨j,coord u,by simp [coord,P]⟩
  let missing (u : P → Fin B) := Finset.univ.filter fun k : Fin B =>
    CellLine.atOffset a (Function.update (line u).base j k) ∉ V.actualCompleteLines corner inside ω
  have hmiss (u) : (missing u).card ≤ K := good.slices (line u) a haj
  let bad := (Finset.univ \ V.completeFacePorts ω inside a : Finset (FacePort a B))
  let key (f : bad) (i : P) := f.val.val.base i.val
  have hline (f : bad) :
      CellLine.atOffset a (Function.update (line (key f)).base j (f.val.val.base j)) = f.val.val := by
    have ha : f.val.val.axis = a := f.val.property
    obtain ⟨⟨⟨i,x,hx⟩,hi⟩,hm⟩ := f
    change i = a at hi
    subst i
    apply (CellLine.mk.injEq ..).mpr
    refine ⟨rfl, funext fun v => ?_⟩
    by_cases hva : v = a
    · subst v
      simpa [CellLine.atOffset] using (Fin.ext (show (x a).val = (0 : Fin B).val from hx)).symm
    · by_cases hvj : v = j
      · subst v
        simp [CellLine.atOffset,haj.symm]
      · simp [CellLine.atOffset,hva,hvj,line,coord,key,P]
  let f (x : bad) : Σ u : P → Fin B, missing u :=
    ⟨key x,⟨x.val.val.base j,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [hline x]
      intro hcomplete
      apply (Finset.mem_sdiff.mp x.property).2
      apply (V.mem_completeFacePorts ω inside a x.val).mpr
      exact (Finset.mem_filter.mp hcomplete).2⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    have hk : key x = key y := congrArg Sigma.fst he
    have hj : x.val.val.base j = y.val.val.base j :=
      congrArg (fun z : Σ u : P → Fin B, missing u => z.2.val) he
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hline x,← hline y,hk,hj]
  have hP : P.card = d-2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simp [haj]
  have he := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma,Fintype.card_coe] at he
  calc
    bad.card ≤ ∑ u : P → Fin B, Fintype.card (missing u) := he
    _ ≤ ∑ _ : P → Fin B, K := Finset.sum_le_sum fun u _ => by simpa using hmiss u
    _ = _ := by simp [Fintype.card_fun,hP,Nat.mul_comm]

end LorentzMirror.Moments.CutVolume
