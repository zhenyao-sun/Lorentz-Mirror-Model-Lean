import LorentzMirror.Affine.StageTrailCoins

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {s : SearchState d}
variable (m : Fin s.idealSize → Matching d) (edge : StagePort s → StagePort s → Prop)

@[simp] theorem stageTurn_stageTurn (a : StagePort s) : stageTurn m (stageTurn m a) = a :=
  Prod.ext rfl ((m a.1).property.1 a.2)

theorem stageSuccessor_reverse {a b : StagePort s} (h : stageSuccessor m edge a b) :
    stageSuccessor m edge (stageTurn m b) (stageTurn m a) := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [stageTurn_stageTurn]
  exact ⟨a,hc.symm,rfl⟩

theorem stageTraversal_reverse {a b : StagePort s} (h : Relation.ReflTransGen (stageSuccessor m edge) a b) :
    Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m b) (stageTurn m a) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (stageSuccessor_reverse m edge hs)

def StageTrail.reverse (P : StageTrail m edge) : StageTrail m edge :=
  ⟨P.right,P.left,by
    have h := stageTraversal_reverse m edge P.connects
    rwa [stageTurn_stageTurn] at h,
    P.rightDangling,P.leftDangling⟩

/-- Lexicographic order of the existing stage and port labels. It is
fixed by the dimensions of the stage plan before any field is drawn. -/
def stagePortRank (s : SearchState d) : StagePort s ↪ ℕ :=
  ⟨fun a => (2*d) * a.1.val + 2*a.2.1.val + a.2.2.toNat, by
    intro a b h
    have ha : 2*a.2.1.val + a.2.2.toNat < 2*d := by
      have := a.2.1.isLt
      cases a.2.2 <;> simp_all <;> omega
    have hb : 2*b.2.1.val + b.2.2.toNat < 2*d := by
      have := b.2.1.isLt
      cases b.2.2 <;> simp_all <;> omega
    change (2*d) * a.1.val + 2*a.2.1.val + a.2.2.toNat =
      (2*d) * b.1.val + 2*b.2.1.val + b.2.2.toNat at h
    have hc : a.1.val = b.1.val := by
      rcases lt_trichotomy a.1.val b.1.val with hl | he | hr
      · have hle := Nat.mul_le_mul_left (2*d) (show a.1.val+1 ≤ b.1.val by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · exact he
      · have hle := Nat.mul_le_mul_left (2*d) (show b.1.val+1 ≤ a.1.val by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    have hd : 2*a.2.1.val + a.2.2.toNat = 2*b.2.1.val + b.2.2.toNat := by rw [hc] at h; omega
    refine Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext ?_) ?_)
    · have h₁ : a.2.2.toNat ≤ 1 := by cases a.2.2 <;> decide
      have h₂ : b.2.2.toNat ≤ 1 := by cases b.2.2 <;> decide
      omega
    · have h₁ : a.2.2.toNat ≤ 1 := by cases a.2.2 <;> decide
      have h₂ : b.2.2.toNat ≤ 1 := by cases b.2.2 <;> decide
      have he : a.2.2.toNat = b.2.2.toNat := by omega
      cases hba : a.2.2 <;> cases hbb : b.2.2 <;> simp [hba,hbb] at he ⊢⟩

/-- The fixed ambient labels are stage ports. A label is used precisely
when it is the lesser dangling end of a matching-only trail. This choice
reads neither the lattice geometry nor the exterior. -/
def CanonicalTrailPort (rank : StagePort s ↪ ℕ) :=
  {a : StagePort s // ∃ P : StageTrail m edge, P.left = a ∧ rank P.left < rank P.right}

noncomputable instance (rank : StagePort s ↪ ℕ) : Fintype (CanonicalTrailPort m edge rank) := by
  unfold CanonicalTrailPort
  infer_instance

noncomputable def indexedStageTrail (rank : StagePort s ↪ ℕ) (a : CanonicalTrailPort m edge rank) :
    StageTrail m edge := a.property.choose

@[simp] theorem indexedStageTrail_left (rank : StagePort s ↪ ℕ) (a : CanonicalTrailPort m edge rank) :
    (indexedStageTrail m edge rank a).left = a.val := a.property.choose_spec.1

theorem indexedStageTrail_order (rank : StagePort s ↪ ℕ) (a : CanonicalTrailPort m edge rank) :
    rank (indexedStageTrail m edge rank a).left < rank (indexedStageTrail m edge rank a).right :=
  a.property.choose_spec.2

private theorem stageTrail_ext {P Q : StageTrail m edge}
    (hl : P.left = Q.left) (hr : P.right = Q.right) : P = Q := by
  cases P
  cases Q
  cases hl
  cases hr
  rfl

variable {V : CutVolume d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (ω : Environment d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a))
    (hcert : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none)
    (hactive : ∀ a : registeredPorts V core, V.Active ω (.inl a.val))

include hturn hcert hreport hactive in
/-- On the physical success report an ideal dangling departure has a
unique other end. Equality of physical endpoint darts reflects back to
equality of the exact stage-port labels. -/
theorem stageTrail_right_unique {P Q : StageTrail m edge} (he : P.left = Q.left) :
    P.right = Q.right := by
  let A := P.physical E edge ω m hturn hcert hreport hactive
  let B := Q.physical E edge ω m hturn hcert hreport hactive
  have hleft : A.left = B.left := congrArg (stageJump E ω hactive) he
  obtain ⟨t, ht⟩ := A.rightTerminal
  obtain ⟨u, hu⟩ := B.rightTerminal
  have hright := windowTrail_terminal_unique V ω core A.connects (hleft.symm ▸ B.connects) ht hu
  apply E.injective
  apply Subtype.ext
  exact Sum.inl.inj (congrArg (fun j : V.Jump ω core => j.val.val) hright)

include hturn hcert hreport hactive in
theorem stageTrail_endpoints_ne (P : StageTrail m edge) : P.left ≠ P.right := by
  intro he
  let Q := P.physical E edge ω m hturn hcert hreport hactive
  have hq : Q.left = Q.right := congrArg (stageJump E ω hactive) he
  have hp := pathEntry_of_windowTrail V ω core Q.connects
  rw [V.pathEntry_reverseJump, ← hq] at hp
  exact V.reverseJump_ne ω ∅ _ hp

include hturn hcert hreport hactive in
/-- Distinct canonical labels cannot share either dangling incidence.
Comparing the two possible directions is essential for this statement. -/
theorem indexedStageTrail_disjoint (rank : StagePort s ↪ ℕ)
    (a b : CanonicalTrailPort m edge rank) (hab : a ≠ b) (x : StagePort s)
    (ha : x = (indexedStageTrail m edge rank a).left ∨ x = (indexedStageTrail m edge rank a).right) :
    ¬(x = (indexedStageTrail m edge rank b).left ∨ x = (indexedStageTrail m edge rank b).right) := by
  let P := indexedStageTrail m edge rank a
  let Q := indexedStageTrail m edge rank b
  have hP := indexedStageTrail_order m edge rank a
  have hQ := indexedStageTrail_order m edge rank b
  have hu {A B : StageTrail m edge} := stageTrail_right_unique m edge E ω hturn hcert hreport hactive (P := A) (Q := B)
  intro hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · apply hab
    apply Subtype.ext
    simpa only [indexedStageTrail_left] using ha.symm.trans hb
  · have h1 : P.left = (Q.reverse m edge).left := ha.symm.trans hb
    have h2 : P.right = Q.left := hu h1
    change P.left = Q.right at h1
    change rank P.left < rank P.right at hP
    rw [h1,h2] at hP
    exact lt_asymm hP hQ
  · have h1 : (P.reverse m edge).left = Q.left := ha.symm.trans hb
    have h2 : P.left = Q.right := hu h1
    change P.right = Q.left at h1
    change rank Q.left < rank Q.right at hQ
    rw [← h1, ← h2] at hQ
    exact lt_asymm hQ hP
  · have h1 : (P.reverse m edge).left = (Q.reverse m edge).left := ha.symm.trans hb
    have he : P.left = Q.left := hu h1
    exact hab (Subtype.ext ((indexedStageTrail_left m edge rank a).symm.trans
      (he.trans (indexedStageTrail_left m edge rank b))))

include hturn hcert hreport hactive in
/-- The canonical family covers every directed departure, in its listed
orientation or its local matching reversal. -/
theorem indexedStageTrail_covers (rank : StagePort s ↪ ℕ) (a : StagePort s) :
    ∃ i : CanonicalTrailPort m edge rank, ∃ u : StagePort s,
      (u = a ∨ u = stageTurn m a) ∧
      Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m (indexedStageTrail m edge rank i).left) u ∧
      Relation.ReflTransGen (stageSuccessor m edge) u (indexedStageTrail m edge rank i).right := by
  obtain ⟨P, hL, hR⟩ := stageTrail_exists_through E edge ω m hturn hcert hreport hactive a
  have hd := stageTrail_endpoints_ne m edge E ω hturn hcert hreport hactive P
  have hor := lt_or_gt_of_ne (fun h => hd (rank.injective h))
  have huse (Q : StageTrail m edge) (ho : rank Q.left < rank Q.right) (u : StagePort s)
      (hu : u = a ∨ u = stageTurn m a)
      (h1 : Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m Q.left) u)
      (h2 : Relation.ReflTransGen (stageSuccessor m edge) u Q.right) :
      ∃ i : CanonicalTrailPort m edge rank, ∃ u : StagePort s,
        (u = a ∨ u = stageTurn m a) ∧
        Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m (indexedStageTrail m edge rank i).left) u ∧
        Relation.ReflTransGen (stageSuccessor m edge) u (indexedStageTrail m edge rank i).right := by
    let i : CanonicalTrailPort m edge rank := ⟨Q.left, Q,rfl,ho⟩
    have hleft : (indexedStageTrail m edge rank i).left = Q.left := indexedStageTrail_left m edge rank i
    have hright := stageTrail_right_unique m edge E ω hturn hcert hreport hactive hleft
    exact ⟨i,u,hu,by rwa [hleft],by rwa [hright]⟩
  rcases hor with hlo | hhi
  · exact huse P hlo a (Or.inl rfl) hL hR
  · apply huse (P.reverse m edge) hhi (stageTurn m a) (Or.inr rfl)
    · exact stageTraversal_reverse m edge hR
    · change Relation.ReflTransGen (stageSuccessor m edge) (stageTurn m a) P.left
      simpa only [stageTurn_stageTurn] using stageTraversal_reverse m edge hL

open MeasureTheory ProbabilityTheory

/-- Every distinct trail gets exactly one fair coin, with the ambient
stage-port order choosing the same reference in both representations. -/
theorem indexedStageTrail_coin_law (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    let Q (i : CanonicalTrailPort m edge rank) :=
      (indexedStageTrail m edge rank i).physical E edge ω m hturn hcert hreport hactive
    let flip (i : CanonicalTrailPort m edge rank) :=
      decide (¬V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω core (Q i).left).val))
    let index (i : CanonicalTrailPort m edge rank) := embed ((Q i).coinLabel V ω core).val.val.val
    (Measure.infinitePi (fun _ : ℕ => fairCoin)).map
      (fun (z : ℕ → Bool) (i : CanonicalTrailPort m edge rank) => orientCoin (flip i) (z (index i))) =
      localCoinLaw (CanonicalTrailPort m edge rank) :=
  StageTrail.ambient_joint_coin_law E edge ω m hturn hcert hreport hactive _
    (indexedStageTrail_disjoint m edge E ω hturn hcert hreport hactive rank) embed

end LorentzMirror.Affine.Raw
