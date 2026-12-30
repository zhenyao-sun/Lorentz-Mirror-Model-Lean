import LorentzMirror.Homogenization.SignedCellTrailTests

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d : ℕ} [NeZero B]

theorem signedCellLine_atOffset (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (i : Fin d) (v : AmbientCell d B) :
    signedCellLine e flip (CellLine.atOffset i v) =
      CellLine.atOffset (e i) (signedCellResidue e flip v) := by
  simp only [signedCellLine,CellLine.atOffset]
  congr 1
  funext j
  by_cases hj : j = e i
  · simp [CellLine.atOffset,hj]
  · have h' : e.symm j ≠ i := fun h => hj ((Equiv.symm_apply_eq e).mp h)
    simp [CellLine.atOffset,signedCellResidue,Function.update_of_ne hj,Function.update_of_ne h']

theorem signedCellPlaneLine_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (i j : Fin d) (v : AmbientCell d B) (L : CellLine d B) :
    cellPlaneLine (e i) (e j) (signedCellResidue e flip v) (signedCellLine e flip L) ↔
      cellPlaneLine i j v L := by
  unfold cellPlaneLine
  change (e L.axis = e i ∧ _) ↔ _
  rw [e.injective.eq_iff]
  refine and_congr_right fun h => ?_
  subst i
  constructor
  · intro H k hk hj
    have he := H (e k) (fun h => hk (e.injective h)) (fun h => hj (e.injective h))
    apply (signedAxisOffset (B := B) flip (e k)).injective
    simpa [signedCellLine,CellLine.atOffset,signedCellResidue,Function.update_of_ne
      (fun h : e k = e L.axis => hk (e.injective h))] using he
  · intro H k hk hj
    have he := H (e.symm k) (fun h => hk ((Equiv.symm_apply_eq e).mp h))
      (fun h => hj ((Equiv.symm_apply_eq e).mp h))
    simpa [signedCellLine,CellLine.atOffset,signedCellResidue,Function.update_of_ne hk] using
      congrArg (signedAxisOffset (B := B) flip k) he

/-- The original complete-line and plane tests use the exact same
number of missing lines after any signed coordinate permutation. -/
theorem signedCellPlane_incompleteCount (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (q : Site d) (i j : Fin d) (v : AmbientCell d B) (old new : State d → Prop)
    (hact : ∀ a, new (signedCellState B e flip a) ↔ old a) :
    ((Finset.univ.filter fun L =>
      cellPlaneLine (e i) (e j) (signedCellResidue e flip v) L ∧
        L ∉ completeMarkedLines B (gridCellCorner B (signedCellName e flip q)) new).card) =
    ((Finset.univ.filter fun L =>
      cellPlaneLine i j v L ∧ L ∉ completeMarkedLines B (gridCellCorner B q) old).card) := by
  let E := signedCellLineEquiv (B := B) e flip
  let P (L : CellLine d B) := cellPlaneLine i j v L ∧ L ∉ completeMarkedLines B (gridCellCorner B q) old
  let Q (L : CellLine d B) := cellPlaneLine (e i) (e j) (signedCellResidue e flip v) L ∧
    L ∉ completeMarkedLines B (gridCellCorner B (signedCellName e flip q)) new
  have hf (L : CellLine d B) : Q (E L) ↔ P L :=
    (signedCellPlaneLine_iff e flip i j v L).and
      (not_congr (signedCellLine_complete_iff e flip q L old new hact))
  have he : (Finset.univ.filter Q) = (Finset.univ.filter P).image E := by
    ext x
    obtain ⟨y,rfl⟩ := E.surjective x
    simp [E.injective.eq_iff,hf]
  change (Finset.univ.filter Q).card = (Finset.univ.filter P).card
  rw [he,Finset.card_image_of_injective _ E.injective]

def signedFullContact (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    CellLine.FullContact d B ≃ CellLine.FullContact d B :=
  (e.prodCongr e).prodCongr (signedCellResidue e flip)

theorem signedFullContact_mark (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (c : CellLine.FullContact d B) :
    signedFullContact e flip c ∈ markedCellContacts B (gridCellCorner B (signedCellName e flip q))
      (fun x => (signedMarkedEnvironment B e flip f x).1) ↔
        c ∈ markedCellContacts B (gridCellCorner B q) (fun x => (f x).1) := by
  simp only [markedCellContacts,Finset.mem_filter,Finset.mem_univ,true_and]
  change (signedMarkedEnvironment B e flip f (fun i =>
    gridCellCorner B (signedCellName e flip q) i+(signedCellResidue e flip c.2 i : ℤ))).1 = true ↔ _
  rw [← signedCellSite_gridCellResidue,signedMarkedEnvironment_mark]

/-- The contact graph uses ordered labels. Both axes and the common
physical site of every contact transform by a bijection. -/
theorem signedFullContact_cut_count (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (q : Site d) (U S : Finset (CellLine d B)) :
    (contactsCut (markedCellContacts B (gridCellCorner B (signedCellName e flip q))
        (fun x => (signedMarkedEnvironment B e flip f x).1))
      CellLine.fullContactTail CellLine.fullContactHead
      (U.image (signedCellLineEquiv e flip)) (S.image (signedCellLineEquiv e flip))).card =
    (contactsCut (markedCellContacts B (gridCellCorner B q) (fun x => (f x).1))
      CellLine.fullContactTail CellLine.fullContactHead U S).card := by
  let E := signedFullContact (B := B) e flip
  let A := markedCellContacts B (gridCellCorner B q) (fun x => (f x).1)
  let A' := markedCellContacts B (gridCellCorner B (signedCellName e flip q))
    (fun x => (signedMarkedEnvironment B e flip f x).1)
  let T := CellLine.fullContactTail (d := d) (B := B)
  let H := CellLine.fullContactHead (d := d) (B := B)
  let L := signedCellLineEquiv (B := B) e flip
  have hT (c : CellLine.FullContact d B) : T (E c) = L (T c) :=
    (signedCellLine_atOffset e flip c.1.1 c.2).symm
  have hH (c : CellLine.FullContact d B) : H (E c) = L (H c) :=
    (signedCellLine_atOffset e flip c.1.2 c.2).symm
  have hA (c : CellLine.FullContact d B) : E c ∈ A' ↔ c ∈ A :=
    signedFullContact_mark e flip f q c
  have he : contactsCut A' T H (U.image L) (S.image L) = (contactsCut A T H U S).image E := by
    ext x
    obtain ⟨c,rfl⟩ := E.surjective x
    simp only [Finset.mem_image,E.injective.eq_iff,exists_eq_right,contactsCut,Finset.mem_filter,hT,hH,hA]
    simp [L.injective.eq_iff]
  change (contactsCut A' T H (U.image L) (S.image L)).card = _
  rw [he,Finset.card_image_of_injective _ E.injective]

end LorentzMirror.Homogenization
