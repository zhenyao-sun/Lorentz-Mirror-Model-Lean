import LorentzMirror.Homogenization.SignedErgodicity.UnsignedCylinders

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The actual shift of the iid marked-matching field. -/
def shiftMarkedSites (q : Site d) (ω : Site d → Bool × Matching d) :=
  fun x => ω (cellOffset B q + x)

/-- Shift a finite set of read sites in physical lattice coordinates. -/
def shiftedReadSites (q : Site d) (S : Finset (Site d)) : Finset (Site d) :=
  S.image (fun x => cellOffset B q + x)

theorem markedRead_indep_shifted (p : ℝ) (S T : Finset (Site d)) (q : Site d)
    (h : Disjoint S (shiftedReadSites (B := B) q T)) :
    IndepFun S.restrict (fun ω => T.restrict (shiftMarkedSites (B := B) q ω))
      (markedEnvironmentLaw d p) := by
  let U := shiftedReadSites (B := B) q T
  have hi : iIndepFun (fun x (ω : Site d → Bool × Matching d) => ω x) (markedEnvironmentLaw d p) :=
    iIndepFun_infinitePi (X := fun _ ω => ω) (fun _ => measurable_id)
  let pick (ω : U → Bool × Matching d) (i : T) :=
    ω ⟨cellOffset B q+i.val,Finset.mem_image.mpr ⟨i,i.property,rfl⟩⟩
  have hpick : Measurable pick := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  exact (hi.indepFun_finset S U h (fun x => measurable_pi_apply x)).comp measurable_id hpick

/-- A prescribed residue has arbitrarily remote physical representatives.
A representative can separate any two given finite read sets. -/
theorem exists_separated_residue_shift (hd : 0 < d) (n : ℕ)
    (r : AmbientCell d (b^n)) (S T : Finset (Site d)) :
    ∃ q : Site d, Disjoint S (shiftedReadSites (B := B) q T) ∧
      ∀ c : AmbientCell d (b^n),
        translateAmbientResidue q n c = translateAmbientResidue (fun j => (r j).val) n c := by
  let i : Fin d := ⟨0,hd⟩
  let f (m : ℤ) : ℤ := (B : ℤ)*((r i).val+(b : ℤ)^n*m)
  have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have hb : (0 : ℤ) < b := by exact_mod_cast NeZero.pos b
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    have he' := (mul_left_cancel₀ hB.ne' he)
    exact mul_left_cancel₀ (pow_pos hb n).ne' (add_left_cancel he')
  let bad := (S.product T : Finset (Site d × Site d)).image (fun xy => xy.1 i-xy.2 i)
  have hbad : (f ⁻¹' (bad : Set ℤ)).Finite := bad.finite_toSet.preimage hf.injOn
  obtain ⟨m,hm⟩ := hbad.exists_notMem
  let q : Site d := fun j => (r j).val + (b : ℤ)^n*(if j = i then m else 0)
  refine ⟨q,Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hx'
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx'
    apply hm
    apply Finset.mem_image.mpr
    refine ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩
    have h := congrFun he i
    simp only [cellOffset,q,Pi.add_apply,if_pos rfl,if_true] at h
    dsimp [f]
    linarith
  · intro c
    funext j
    apply Fin.ext
    have he₁ := translateAmbientResidue_apply q n c j
    have he₂ := translateAmbientResidue_apply (fun j => (r j).val) n c j
    apply Int.ofNat_inj.mp
    rw [he₁,he₂]
    dsimp [q]
    rw [← add_assoc,Int.add_mul_emod_self_left]

/-- Each fixed starting residue sees all residues exactly once when the
translation residues are traversed once. -/
theorem ambientResidue_sum_translate (n : ℕ) (c : AmbientCell d (b^n))
    (u : AmbientCell d (b^n) → ℝ) :
    (∑ r : AmbientCell d (b^n), u (translateAmbientResidue (fun j => (r j).val) n c)) = ∑ r, u r := by
  let f : AmbientCell d (b^n) → AmbientCell d (b^n) := translateAmbientResidue (b := b) (fun j => (c j).val) n
  have he (r : AmbientCell d (b^n)) :
      translateAmbientResidue (fun j => (r j).val) n c = f r := by
    funext j
    apply Fin.ext
    apply Int.ofNat_inj.mp
    dsimp only [f]
    rw [translateAmbientResidue_apply,translateAmbientResidue_apply,add_comm]
  simp_rw [he]
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective (f := f)).mp
    (translateAmbientResidue_injective _ _))
  exact e.sum_comp u

end LorentzMirror.Homogenization
