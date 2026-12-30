import LorentzMirror.Escape.RootLate.GridRouting
import LorentzMirror.Escape.RootLate.LinkedSelfReturnCharge

open scoped BigOperators Classical
namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

theorem mem_gridRegion_iff (low : Site d) (forward : Fin d → Bool) (z : Site d) :
    z ∈ gridRegion low forward B ↔ ∀ i, low i ≤ z i ∧ z i < low i + B := by
  constructor
  · intro hz i
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    have hi := (y i).isLt
    unfold gridSite
    split <;> omega
  · intro h
    let v (i : Fin d) : ℤ := if forward i then z i-low i else (B:ℤ)-1-(z i-low i)
    have hlo (i : Fin d) : 0 ≤ v i := by unfold v; split <;> have := h i <;> omega
    have hhi (i : Fin d) : v i < B := by unfold v; split <;> have := h i <;> omega
    let y (i : Fin d) : Fin B := ⟨(v i).toNat,by have := hlo i; have := hhi i; omega⟩
    refine Finset.mem_image.mpr ⟨y,Finset.mem_univ _,?_⟩
    funext i
    have hy : ((y i).val:ℤ) = v i := Int.toNat_of_nonneg (hlo i)
    unfold gridSite
    rw [hy]
    unfold v
    split <;> simp_all <;> omega

/-- The outgoing ports that really cross the box boundary. -/
noncomputable def gridCrossingPorts (low : Site d) (forward : Fin d → Bool) (B : ℕ) :
    Finset (GridState (gridRegion low forward B)) :=
  Finset.univ.filter fun x => x.1.val + x.2.displacement ∉ gridRegion low forward B

theorem crossing_face_value (low : Site d) (forward : Fin d → Bool)
    (a : GridState (gridRegion low forward B)) (ha : a ∈ gridCrossingPorts low forward B) :
    a.1.val a.2.1 = if a.2.2 then low a.2.1+B-1 else low a.2.1 := by
  obtain ⟨⟨x,hx⟩,j,b⟩ := a
  have ha' : x + (Port.displacement (j,b)) ∉ gridRegion low forward B := (Finset.mem_filter.mp ha).2
  have hx' := (mem_gridRegion_iff low forward x).mp hx
  have hj := hx' j
  by_cases he : b = true
  · simp only [he,ite_true]
    by_contra hn
    apply ha'
    apply (mem_gridRegion_iff low forward _).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simp [Port.displacement,he]
      omega
    · simpa [Port.displacement,hi] using hx' i
  · have hef := Bool.eq_false_of_not_eq_true he
    simp only [hef,ite_false,Bool.false_eq_true]
    by_contra hn
    apply ha'
    apply (mem_gridRegion_iff low forward _).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simp [Port.displacement,hef]
      omega
    · simpa [Port.displacement,hi] using hx' i

/-- There are at most two oriented face ports per axis and
transverse coordinate tuple. This counts actual directed exits. -/
theorem gridCrossingPorts_card (low : Site d) (forward : Fin d → Bool) (B : ℕ) :
    (gridCrossingPorts low forward B).card ≤ (2*d)*B^(d-1) := by
  let S := gridCrossingPorts low forward B
  let e := gridSiteEquiv (B := B) low forward
  let T := Σ a : Port d, ({i : Fin d // i ≠ a.1} → Fin B)
  let f (z : ↥S) : T := ⟨z.1.2,fun i => e.symm z.1.1 i.val⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x,p⟩,hx⟩ ⟨⟨y,q⟩,hy⟩ h
    have ha : p = q := congrArg Sigma.fst h
    subst q
    have hsame : (fun i : {i : Fin d // i ≠ p.1} => e.symm x i.val) =
        (fun i => e.symm y i.val) := by
      exact eq_of_heq (Sigma.mk.inj h).2
    apply Subtype.ext
    change (x,p) = (y,p)
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext i
    by_cases hi : i = p.1
    · subst i
      exact (crossing_face_value low forward (x,p) hx).trans
        (crossing_face_value low forward (y,p) hy).symm
    · have hh := congrFun hsame ⟨i,hi⟩
      have hxy : (e (e.symm x)).val i = (e (e.symm y)).val i := by
        change gridSite low forward (e.symm x) i = gridSite low forward (e.symm y) i
        simp only [gridSite,hh]
      simpa only [Equiv.apply_symm_apply] using hxy
  have hT : Fintype.card T = (2*d)*B^(d-1) := by
    have hc (a : Port d) : Fintype.card {i : Fin d // i ≠ a.1} = d-1 := by
      rw [Fintype.card_subtype_compl]
      simp
    simp [T,Fintype.card_sigma,Fintype.card_fun,hc,Port,Nat.mul_comm]
  have h := Fintype.card_le_of_injective f hf
  rw [hT,Fintype.card_coe] at h
  exact h

end LorentzMirror.Escape.RootLate
