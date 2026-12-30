import LorentzMirror.Escape.Retention.PhysicalSlicePlane
import LorentzMirror.Moments.SupersetExpansion
import LorentzMirror.Moments.CompletePorts

namespace LorentzMirror.Retention

open LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators

variable {d B : ℕ} [NeZero B]

abbrev SliceOffset (a t : Fin d) := {i : Fin d // i ≠ a ∧ i ≠ t}

private theorem card_sliceOffsets {a t : Fin d} (hat : a ≠ t) :
    Fintype.card (SliceOffset a t → Fin B) = B^(d-2) := by
  let P : Finset (Fin d) := {a,t}
  have hP : P.card = 2 := Finset.card_pair hat
  have e : SliceOffset a t ≃ ↥(Pᶜ) :=
    Equiv.subtypeEquivRight fun j => by simp [P]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_congr e,Fintype.card_coe,
    Finset.card_compl,hP,Fintype.card_fin]

/-- The exact per-plane quota on missing complete rows gives a
whole-face loss at most B^(d-2) times that quota. -/
theorem completeFacePorts_loss_le_of_slice_quota
    (V : LorentzMirror.Moments.CutVolume d) (ω : Environment d) (corner : Site d)
    (hcell : cellSites corner B ⊆ V.sites) (a t : Fin d) (hat : a ≠ t) (K : ℕ)
    (hslice : ∀ l : CellLine d B, ∀ j : Fin d, j ≠ l.axis →
      ((Finset.univ : Finset (Fin B)).filter fun k =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉ V.actualCompleteLines corner hcell ω).card ≤ K) :
    (Finset.univ \ V.completeFacePorts ω hcell a).card ≤ B^(d-2)*K := by
  classical
  let cut : Finset (FacePort a B) := Finset.univ \ V.completeFacePorts ω hcell a
  let Q := SliceOffset a t → Fin B
  let plane (L : FacePort a B) : Q := fun i => L.val.base i.val
  have hplane (q : Q) : (cut.filter fun L => plane L = q).card ≤ K := by
    let z : Fin B := 0
    let base (i : Fin d) : Fin B := if h : i ≠ a ∧ i ≠ t then q ⟨i,h⟩ else z
    let row : CellLine d B := ⟨t,base,by simp [base,z]⟩
    let missing := Finset.univ.filter fun k : Fin B =>
      CellLine.atOffset a (Function.update row.base row.axis k) ∉ V.actualCompleteLines corner hcell ω
    have hmiss : missing.card ≤ K := hslice row a hat
    let coordinate (L : cut.filter fun L => plane L = q) : Fin B := L.val.val.base t
    have hr (L : cut.filter fun L => plane L = q) :
        CellLine.atOffset a (Function.update row.base row.axis (coordinate L)) = L.val.val := by
      obtain ⟨_,hq⟩ := Finset.mem_filter.mp L.property
      rcases L with ⟨⟨⟨axis,x,hx⟩,ha⟩,hL⟩
      change axis = a at ha
      subst axis
      have hupdate : Function.update (Function.update base t (x t)) a (0:Fin B) = x := by
        funext i
        by_cases hi : i = a
        · subst i
          exact (Function.update_self _ _ _).trans (Fin.ext hx).symm
        · by_cases hit : i = t
          · subst i
            simp [Function.update_of_ne hat.symm]
          · have hqi := congrFun hq ⟨i,hi,hit⟩
            simp only [plane] at hqi
            simp [base,hi,hit,Function.update_of_ne,hqi]
      change (⟨a,Function.update (Function.update base t (x t)) a 0, _⟩ : CellLine d B) = _
      simp [hupdate]
    let f (L : cut.filter fun L => plane L = q) : missing := by
      refine ⟨coordinate L,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [hr L]
      have hn : L.val ∉ V.completeFacePorts ω hcell a :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp L.property).1).2
      exact fun h => hn (V.mem_completeFacePorts ω hcell a L.val |>.mpr
        ((Finset.mem_filter.mp h).2))
    have hf : Function.Injective f := by
      intro L R h
      have he := congrArg (Subtype.val : missing → Fin B) h
      apply Subtype.ext
      apply Subtype.ext
      rw [← hr L,← hr R]
      exact congrArg (fun u => CellLine.atOffset a (Function.update row.base row.axis u)) he
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_coe] at hc
    exact hc.trans hmiss
  change cut.card ≤ B^(d-2)*K
  rw [Finset.card_eq_sum_card_fiberwise (f := plane)
    (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)]
  exact (Finset.sum_le_sum fun q _ => hplane q).trans_eq
    (by simp [Q,card_sliceOffsets (B := B) hat])

end LorentzMirror.Retention
