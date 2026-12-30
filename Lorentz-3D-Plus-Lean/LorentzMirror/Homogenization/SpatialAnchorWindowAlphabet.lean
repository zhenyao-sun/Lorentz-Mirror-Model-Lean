import LorentzMirror.Homogenization.WithinCellAnchorExpense
import Mathlib.Data.Set.Finite.List

open Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero B]

/-- In a deterministic physical comparison window, all eligible
original words range over a finite collection, uniformly across
the original geometries and anchor positions. -/
theorem finite_originalRouteEligible_windowWords
    (L M K slope : ℝ) (q : Site d) (R : ℕ) :
    {w : OriginalRouteWord d | ∃ (z : AnchorGeometrySample b d) (x y : Site d),
      originalRouteEligible (B := B) L M K slope z q R x y w}.Finite := by
  let S := anchorWindowSites B q R
  let home := gridCellCorner B q
  let Letter := {x // x ∈ S} × Fin d × Fin (S.card+1) × Bool
  let decode : Letter → OriginalRouteLetter d :=
    fun a => (a.1.val - home,a.2.1,a.2.2.1.val,a.2.2.2)
  have hl {z : AnchorGeometrySample b d} {a : OriginalRouteLetter d}
      (ha : originalRouteLetterValid (B := B) L M K slope z q R a) : a ∈ Set.range decode := by
    have hsite (m : ℕ) (hm : m ≤ a.2.2.1) : a.site home m ∈ S :=
      mem_anchorWindowSites_of_within q _ R (ha.2.2.2.1 m hm)
    let position (m : Fin (a.2.2.1+1)) : {x // x ∈ S} :=
      ⟨a.site home m,hsite m (by omega)⟩
    have hi : Function.Injective position := by
      intro m m' hh
      have h := congrArg (fun t : {x // x ∈ S} => t.val a.2.1) hh
      simp only [position,OriginalRouteLetter.site,Pi.add_apply,Pi.smul_apply,Port.displacement,
        if_pos rfl,smul_eq_mul,mul_one,add_right_inj] at h
      simp at h
      exact Fin.ext h
    have hc : a.2.2.1 + 1 ≤ S.card := by
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective position hi
    refine ⟨(⟨a.site home 0,hsite 0 (Nat.zero_le _)⟩,a.2.1,⟨a.2.2.1,by omega⟩,a.2.2.2),?_⟩
    dsimp only [decode]
    rw [show a.site home 0 = home + a.1 by simp [OriginalRouteLetter.site]]
    congr 1
    abel
  refine ((List.finite_length_le Letter S.card).image (List.map decode)).subset ?_
  rintro w ⟨z,x,y,hw⟩
  have hmem (a : OriginalRouteLetter d) (ha : a ∈ w) : a ∈ Set.range decode :=
    hl (hw.2.2 a ha)
  choose key hkey using fun a : {a // a ∈ w} => hmem a.val a.property
  let v := w.attach.map key
  refine ⟨v,?_,?_⟩
  · simpa only [Set.mem_ofPred_eq,v,List.length_map,List.length_attach] using
      originalRouteEligible_length_le_window (B := B) L M K slope z q x y R w hw
  · simp only [v,List.map_map]
    exact (List.map_congr_left (fun a _ => hkey a)).trans ((List.attach_map_val (f := id)).trans (List.map_id _))

end LorentzMirror.Homogenization
