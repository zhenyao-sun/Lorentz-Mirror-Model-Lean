import LorentzMirror.Homogenization.SignedCellContactTests
import LorentzMirror.Homogenization.SignedPhysicalOrientations
import LorentzMirror.Homogenization.ZeroCutGridCore

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d : ℕ} [NeZero B]

/-- The four original base-cell tests transport along the affine
physical map. This includes the contact expansion of every superset
of the actual complete lines. -/
theorem signedMarkedCellGood_forward (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (L M K h : ℝ)
    (old new : State d → Prop)
    (hact : ∀ a, new (signedCellState B e flip a) ↔ old a) :
    MarkedCellGood B L M K h (fun x => (f x).1) (markedCellTriple B (gridCellCorner B q))
      (gridCellCorner B q) old →
      MarkedCellGood B L M K h (fun x => (signedMarkedEnvironment B e flip f x).1)
        (markedCellTriple B (gridCellCorner B (signedCellName e flip q)))
        (gridCellCorner B (signedCellName e flip q)) new := by
  rintro ⟨hline,htrail,hplane,hexpand⟩
  let E := signedCellLineEquiv (B := B) e flip
  let oldCorner := gridCellCorner B q
  let newCorner := gridCellCorner B (signedCellName e flip q)
  let oldMark (x : Site d) := (f x).1
  let newMark (x : Site d) := (signedMarkedEnvironment B e flip f x).1
  refine ⟨?_,?_,?_,?_⟩
  · intro line
    obtain ⟨l,rfl⟩ := E.surjective line
    change (((Finset.univ.filter fun k : Fin B => newMark ((signedCellLine e flip l).site newCorner k)).card) : ℝ) ≤ L
    rw [signedCellLine_markCount e flip f q l]
    exact hline l
  · intro m hm w hw
    let w' := signedMarkedTestTrail_pullback e flip f m w
    have hf j : w'.site j ∈ markedCellTriple B oldCorner ∩ markedCellTriple B oldCorner := by
      have he : signedCellSite B e flip (w'.site j) = w.site j := by
        rw [← signedCellSiteEquiv_apply]
        exact (signedCellSiteEquiv B e flip).apply_symm_apply _
      have hh := (signedCellSite_mem_markedCellTriple (B := B) e flip q (w'.site j)).mp
        (he.symm ▸ (Finset.mem_inter.mp (hw j)).1)
      exact Finset.mem_inter.mpr ⟨hh,hh⟩
    have htest := htrail m hm w' hf
    simpa only [w',oldMark,signedMarkedTestTrail_pullback_markCount] using htest
  · intro i j hij v
    obtain ⟨i₀,rfl⟩ := e.surjective i
    obtain ⟨j₀,rfl⟩ := e.surjective j
    obtain ⟨v₀,rfl⟩ := (signedCellResidue e flip).surjective v
    rw [signedCellPlane_incompleteCount e flip q i₀ j₀ v₀ old new hact]
    exact hplane _ _ (fun hj => hij (congrArg e hj)) _
  · intro U hU S hS hhalf
    let U₀ := U.image E.symm
    let S₀ := S.image E.symm
    have hu : U₀.image E = U := by rw [Finset.image_image]; simp [U₀,E]
    have hs : S₀.image E = S := by rw [Finset.image_image]; simp [S₀,E]
    have hU₀ : completeMarkedLines B oldCorner old ⊆ U₀ := by
      intro l hl
      exact Finset.mem_image.mpr ⟨E l,hU ((signedCellLine_complete_iff e flip q l old new hact).mpr hl),
        E.symm_apply_apply _⟩
    have hS₀ : S₀ ⊆ U₀ := Finset.image_subset_image hS
    have hcards : U₀.card = U.card ∧ S₀.card = S.card :=
      ⟨Finset.card_image_of_injective _ E.symm.injective,Finset.card_image_of_injective _ E.symm.injective⟩
    have ho := hexpand U₀ hU₀ S₀ hS₀ (by simpa only [hcards.1,hcards.2] using hhalf)
    rw [hcards.2] at ho
    rw [← hu,← hs]
    rw [Finset.card_image_of_injective _ E.injective]
    rw [← hcards.2] at ho
    exact (signedFullContact_cut_count e flip f q U₀ S₀).symm ▸ ho

theorem zeroCutMarkedGridBase_signed_forward (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (L M K h : ℝ) :
    zeroCutMarkedGridBase (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2) q →
      zeroCutMarkedGridBase (B := B) L M K h (fun x => (signedMarkedEnvironment B e flip f x).1)
        (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellName e flip q) := by
  apply signedMarkedCellGood_forward
  intro a
  have h (n : ℕ) := signedCellState_stateAtInt B e flip f a (n : ℤ)
  constructor
  · intro H n hn he
    apply H n hn
    exact (h n).trans (congrArg (signedCellState B e flip) he)
  · intro H n hn he
    apply H n hn
    apply (signedCellState B e flip).injective
    exact (h n).symm.trans he

private theorem signedCellSite_inverse (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (x : Site d) :
    signedCellSite B e.symm (fun i => flip (e i)) (signedCellSite B e flip x) = x := by
  funext i
  cases h : flip (e i) <;> simp [signedCellSite,h]

private theorem signedCellSiteEquiv_inverse_apply (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (x : Site d) :
    signedCellSiteEquiv B e.symm (fun i => flip (e i)) x = (signedCellSiteEquiv B e flip).symm x := by
  obtain ⟨y,rfl⟩ := (signedCellSiteEquiv B e flip).surjective x
  rw [Equiv.symm_apply_apply,signedCellSiteEquiv_apply,signedCellSiteEquiv_apply,signedCellSite_inverse]

private theorem signedLattice_port_inverse_apply (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (v : Port d) :
    (signedLatticeSymmetry e.symm (fun i => flip (e i))).port v =
      (signedLatticeSymmetry e flip).port.symm v := by
  obtain ⟨i,s⟩ := v
  change (e.symm i, if flip (e (e.symm i)) then !s else s) = (e.symm i,if flip i then !s else s)
  rw [Equiv.apply_symm_apply]

private theorem signedMarkedEnvironment_inverse (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) :
    signedMarkedEnvironment B e.symm (fun i => flip (e i)) (signedMarkedEnvironment B e flip f) = f := by
  let g := signedLatticeSymmetry e flip
  let g' := signedLatticeSymmetry e.symm (fun i => flip (e i))
  let E := signedCellSiteEquiv B e flip
  let E' := signedCellSiteEquiv B e.symm (fun i => flip (e i))
  have hE : E' = E.symm := Equiv.ext (signedCellSiteEquiv_inverse_apply e flip)
  have hP : g'.port = g.port.symm := Equiv.ext (signedLattice_port_inverse_apply e flip)
  funext x
  change ((f (E.symm (E'.symm x))).1,g'.matching (g.matching (f (E.symm (E'.symm x))).2)) = f x
  rw [hE,Equiv.symm_symm,Equiv.symm_apply_apply]
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  funext v
  change g'.port (g.port ((f x).2 (g.port.symm (g'.port.symm v)))) = _
  rw [hP,Equiv.symm_symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- The retained base test transports in both directions for any
physical activity predicate carried by the signed affine action. -/
theorem signedMarkedCellGood_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (L M K h : ℝ)
    (old new : State d → Prop)
    (hact : ∀ a, new (signedCellState B e flip a) ↔ old a) :
    MarkedCellGood B L M K h (fun x => (signedMarkedEnvironment B e flip f x).1)
      (markedCellTriple B (gridCellCorner B (signedCellName e flip q)))
      (gridCellCorner B (signedCellName e flip q)) new ↔
    MarkedCellGood B L M K h (fun x => (f x).1) (markedCellTriple B (gridCellCorner B q))
      (gridCellCorner B q) old := by
  refine ⟨fun ht => ?_,signedMarkedCellGood_forward e flip f q L M K h old new hact⟩
  have hinv (a : State d) :
      signedCellState B e.symm (fun i => flip (e i)) a = (signedCellState B e flip).symm a := by
    obtain ⟨x,v⟩ := a
    exact Prod.ext (signedCellSiteEquiv_inverse_apply e flip x) (signedLattice_port_inverse_apply e flip v)
  have hback (a : State d) : old (signedCellState B e.symm (fun i => flip (e i)) a) ↔ new a := by
    rw [hinv,← hact,Equiv.apply_symm_apply]
  have hbase := signedMarkedCellGood_forward (B := B) e.symm (fun i => flip (e i))
    (signedMarkedEnvironment B e flip f) (signedCellName e flip q) L M K h new old hback ht
  rw [signedMarkedEnvironment_inverse] at hbase
  have he : signedCellName e.symm (fun i => flip (e i)) (signedCellName e flip q) = q := by
    funext i
    cases hh : flip (e i) <;> simp [signedCellName,hh]
  exact he ▸ hbase

/-- The entire original uncut retained base predicate is equivariant. -/
theorem zeroCutMarkedGridBase_signed_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (L M K h : ℝ) :
    zeroCutMarkedGridBase (B := B) L M K h (fun x => (signedMarkedEnvironment B e flip f x).1)
        (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellName e flip q) ↔
      zeroCutMarkedGridBase (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2) q := by
  refine ⟨fun ht => ?_,zeroCutMarkedGridBase_signed_forward e flip f q L M K h⟩
  have h := zeroCutMarkedGridBase_signed_forward (B := B) e.symm (fun i => flip (e i))
    (signedMarkedEnvironment B e flip f) (signedCellName e flip q) L M K h ht
  rw [signedMarkedEnvironment_inverse] at h
  have he : signedCellName e.symm (fun i => flip (e i)) (signedCellName e flip q) = q := by
    funext i
    cases hh : flip (e i) <;> simp [signedCellName,hh]
  exact he ▸ h

end LorentzMirror.Homogenization
