import LorentzMirror.Escape.Retention.ProbeBoundaryCount

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
    {lower : I → Site d} {positive : I → Fin d → Bool}

/-- The most populous signed face carries at least a 1/(2d) share
of the given physical killing ports. It supplies the actual
signed armed rows of the survival kernel. -/
theorem signedArmedRows_of_killingPorts (report : ClippedUnionExterior (width := width) lower positive)
    (ports : ∀ j, Finset (ClippedGrid (width j) × Port d))
    (hne : ∀ j, (ports j).Nonempty)
    (hboundary : ∀ j a, a ∈ ports j → ClippedBoundary (lower j) (positive j) a)
    (hkill : ∀ j a, a ∈ ports j → report.link (⟨j,a.1⟩,a.2) = none) :
    ∃ arms : report.exteriorLinks.UnionArmedRows,
      ∀ j, (ports j).card ≤ 2*d*(arms.rows j).card := by
  classical
  let fiber (j : I) (a : Port d) := (ports j).filter fun b => b.2 = a
  have hx (j : I) : (Finset.univ : Finset (Port d)).Nonempty := ⟨(hne j).choose.2,Finset.mem_univ _⟩
  have hmax (j : I) := Finset.exists_max_image Finset.univ (fun a => (fiber j a).card) (hx j)
  let face (j : I) := (hmax j).choose
  have hmax' (j : I) (a : Port d) : (fiber j a).card ≤ (fiber j (face j)).card :=
    (hmax j).choose_spec.2 a (Finset.mem_univ _)
  have hshare (j : I) : (ports j).card ≤ 2*d*(fiber j (face j)).card := by
    calc
      _ = ∑ a, (fiber j a).card := by
        simpa [fiber] using
          (Finset.sum_card_fiberwise_eq_card_filter
            (ports j) (Finset.univ : Finset (Port d)) Prod.snd).symm
      _ ≤ ∑ _ : Port d, (fiber j (face j)).card :=
        Finset.sum_le_sum fun a _ => hmax' j a
      _ = _ := by simp [Port,Nat.mul_comm d 2]
  have hfne (j : I) : (fiber j (face j)).Nonempty := by
    by_contra! he
    have hh := hshare j
    rw [he,Finset.card_empty,mul_zero] at hh
    exact (Finset.card_pos.mpr (hne j)).not_ge hh
  let rows (j : I) := (fiber j (face j)).image Prod.fst
  let z (j : I) := (hfne j).choose.1 (face j).1
  have hrowsne (j : I) : (rows j).Nonempty := (hfne j).image _
  have hcoord (j : I) (a : ClippedGrid (width j) × Port d) (ha : a ∈ fiber j (face j)) :
      if (face j).2 then (a.1 (face j).1).val+1 = width j (face j).1
      else (a.1 (face j).1).val = 0 := by
    have h := Finset.mem_filter.mp ha
    rw [← h.2]
    exact boundary_forces_index (lower := lower) (positive := positive) j a.1 a.2 (hboundary j a h.1)
  have hrows (j : I) (x : ClippedGrid (width j)) (hx : x ∈ rows j) :
      x (face j).1 = z j := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have h₁ := hcoord j a ha
    have h₂ := hcoord j (hfne j).choose (hfne j).choose_spec
    apply Fin.ext
    change (a.1 (face j).1).val = ((hfne j).choose.1 (face j).1).val
    cases hs : (face j).2 <;> simp [hs] at h₁ h₂ <;> omega
  have hrowkill (j : I) (x : ClippedGrid (width j)) (hx : x ∈ rows j)
      (k : Fin (width j (face j).1)) (hk : k.val+1 = width j (face j).1) :
      report.link (⟨j,Function.update x (face j).1 (signedClippedRowIndex (face j).2 _ k)⟩,face j) = none := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hport := Finset.mem_filter.mp ha
    have hpoint : signedClippedRowIndex (face j).2 _ k = a.1 (face j).1 := by
      have hc := hcoord j a ha
      apply Fin.ext
      cases hs : (face j).2 <;> simp [signedClippedRowIndex,hs,Fin.val_rev] at hc ⊢ <;> omega
    rw [hpoint,Function.update_eq_self,← hport.2]
    exact hkill j a hport.1
  let arms := report.signedArmedRows (fun j => (face j).1) (fun j => (face j).2) z rows
    hrowsne hrows (by
      intro j x hx k hk
      exact hrowkill j x hx k hk)
  refine ⟨arms,?_⟩
  intro j
  have he : (rows j).card = (fiber j (face j)).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  change (ports j).card ≤ 2*d*(rows j).card
  rw [he]
  exact hshare j

end LorentzMirror.Retention.ClippedUnionExterior
