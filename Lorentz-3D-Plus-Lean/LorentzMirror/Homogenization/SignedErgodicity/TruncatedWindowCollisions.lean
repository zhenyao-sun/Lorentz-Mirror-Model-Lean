import LorentzMirror.Homogenization.SignedErgodicity.ChronologicalCollisionCharge
import LorentzMirror.Homogenization.SignedErgodicity.FiniteWindowCollisionCount

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open Moments.CutVolume Retention

variable {d : ℕ}

/-- The finite window at a translated observation cell uses the same
physical offset labels as the window at the origin. -/
noncomputable def shiftSignWindow (B : ℕ) (win : Finset (State d)) (q : Site d) : Finset (State d) :=
  win.image (shiftState (cellOffset B q))

/-- A local cutoff retains exactly the windows whose queried rays have
a core witness or a positive circuit period by the cutoff time. -/
def HasTruncatedSignWitness (ω : Environment d) (K : Set (Site d)) (R : ℕ)
    (win : Finset (State d)) : Prop :=
  ∀ a ∈ win, (∃ m, 0 < m ∧ m ≤ R ∧ stateAt ω a m = a) ∨
    (Nonreturning ω a ∧ ∃ m, m ≤ R ∧ (stateAt ω a m).1 ∈ K)

/-- On the retained collection of actual windows, every colliding
pair is charged to a short circuit or two named core incidences.
The chronological cap and the one-cell geometry are independent of
the size of the observation block. -/
theorem truncatedWindowCollision_card_le (ω : Environment d) (K : Set (Site d))
    {B side R J margin : ℕ} (hB : 0 < B) (hR : R+1 ≤ B*J) (win : Finset (State d))
    (hwin : ∀ a ∈ win, a.1 ∈ cellSites (fun _ => -(B : ℤ)*(margin : ℤ)) (B*(2*margin+1)))
    (I : Finset (Site d)) (hI : I ⊆ cellSites 0 side)
    (hgood : ∀ q ∈ I, HasTruncatedSignWitness ω K R (shiftSignWindow B win q)) :
    ((I ×ˢ I).filter (fun qr => ZeroWindowCollision ω
      (shiftSignWindow B win qr.1) (shiftSignWindow B win qr.2))).card ≤
      I.card*(win.card^2*R*2) + (win.card*(R+1))^2*
        zeroCoreCollisionCount ω K
          (cellSites (fun _ => -(B : ℤ)*((J+margin : ℕ) : ℤ)) (B*(side+2*(J+margin))) ×ˢ
            (Finset.univ : Finset (Port d))) := by
  let W := shiftSignWindow B win
  let WI (q : Site d) := (W q).filter (Nonreturning ω)
  let A := (I ×ˢ I).filter (fun qr => ZeroWindowCollision ω (W qr.1) (W qr.2))
  let C := (I ×ˢ I).filter (fun qr => ShortCircuitWindowCollision ω B R win qr.1 qr.2)
  let P := (I ×ˢ I).filter (fun qr => ZeroWindowCollision ω (WI qr.1) (WI qr.2))
  let S := cellSites (fun _ : Fin d => -(B : ℤ)*((J+margin : ℕ) : ℤ)) (B*(side+2*(J+margin))) ×ˢ
    (Finset.univ : Finset (Port d))
  have hsub : A ⊆ C ∪ P := by
    rintro ⟨q,r⟩ hqr
    obtain ⟨hm,⟨a,ha,b,hb,he⟩⟩ := Finset.mem_filter.mp hqr
    have hq := (Finset.mem_product.mp hm).1
    rcases hgood q hq a ha with ⟨m,hm',hmR,hret⟩ | ⟨hna,_⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hm,x,hx,y,hy,m,hm',hmR,hret,he⟩))
    · have hnb := (nonreturning_sameTrajectory_iff ω a b he).mp hna
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hm,a,Finset.mem_filter.mpr ⟨ha,hna⟩,b,Finset.mem_filter.mpr ⟨hb,hnb⟩,he⟩))
  have hreach (q : Site d) (hq : q ∈ I) (a : State d) (ha : a ∈ WI q) :
      ∃ e ∈ S, e.1 ∈ K ∧ Nonreturning ω e ∧ trajectoryBonds ω e = trajectoryBonds ω a ∧
        ChronologicalReach ω B (R+1) win q e := by
    obtain ⟨hwinq,hna⟩ := Finset.mem_filter.mp ha
    rcases hgood q hq a hwinq with ⟨m,hm,_,he⟩ | ⟨_,m,hm,hcore⟩
    · exact (hna m hm he).elim
    · let e := stateAt ω a m
      have hR' : ChronologicalReach ω B (R+1) win q e := by
        obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hwinq
        refine ⟨t,ht,m,by omega,?_⟩
        change stateAtInt ω (shiftState (cellOffset B q) t) (m : ℤ) = e
        rw [he]
        rfl
      have hmem := chronologicalReach_site_mem_general_enlargement ω hR win hwin q (hI hq) e hR'
      exact ⟨e,Finset.mem_product.mpr ⟨hmem,Finset.mem_univ _⟩,hcore,
        (nonreturning_stateAt_iff ω a m).mpr hna,trajectoryBonds_shift ω a (m : ℤ),hR'⟩
  have hP : P.card ≤ (win.card*(R+1))^2*zeroCoreCollisionCount ω K S := by
    apply windowCollision_card_le_coreCollision I ω WI K S _
      (ChronologicalReach ω B (R+1) win) (chronologicalReach_card_le ω hB (R+1) win I)
    intro q hq r hr hqr
    obtain ⟨a,ha,b,hb,he⟩ := hqr
    obtain ⟨x,hx,hkx,hnx,hxe,hxr⟩ := hreach q hq a ha
    obtain ⟨y,hy,hky,hny,hye,hyr⟩ := hreach r hr b hb
    exact ⟨x,hx,y,hy,hkx,hky,hnx,hny,hxe.trans (he.trans hye.symm),hxr,hyr⟩
  calc
    A.card ≤ (C ∪ P).card := Finset.card_le_card hsub
    _ ≤ C.card+P.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (shortCircuitWindowCollision_card_le ω hB R win I) hP

end LorentzMirror.Homogenization
