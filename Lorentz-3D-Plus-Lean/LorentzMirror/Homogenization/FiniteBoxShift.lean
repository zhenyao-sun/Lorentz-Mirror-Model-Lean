import LorentzMirror.Homogenization.SpatialStationarity

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments Function

variable {d : ℕ}

/-- Shift the physical box to a new origin, reading all cut flags in
the original physical coordinates. -/
def rebaseVolume (V : CutVolume d) (x : Site d) : CutVolume d :=
  ⟨rebaseBox V.sites x, V.cut ∘ shiftBond x⟩

def rebasePortEquiv (V : CutVolume d) (x : Site d) : (rebaseVolume V x).PortAt ≃ V.PortAt where
  toFun p := (⟨x + p.1.val,(mem_rebaseBox V.sites x _).mp p.1.property⟩,p.2)
  invFun p := (⟨-x + p.1.val,(mem_rebaseBox V.sites x _).mpr (by
    simpa [← add_assoc] using p.1.property)⟩,p.2)
  left_inv p := Prod.ext (Subtype.ext (by simp [← add_assoc])) rfl
  right_inv p := Prod.ext (Subtype.ext (by simp [← add_assoc])) rfl

@[simp] theorem rebasePortEquiv_state (V : CutVolume d) (x : Site d)
    (p : (rebaseVolume V x).PortAt) :
    (rebasePortEquiv V x p).state = shiftState x p.state := rfl

theorem rebasePortEquiv_terminated (V : CutVolume d) (x : Site d)
    (p : (rebaseVolume V x).PortAt) :
    V.IsTerminated (rebasePortEquiv V x p) ↔ (rebaseVolume V x).IsTerminated p := by
  have hn : (rebasePortEquiv V x p).neighbor = x + p.neighbor := by simp [rebasePortEquiv,
    CutVolume.PortAt.neighbor,add_assoc]
  unfold CutVolume.IsTerminated
  rw [hn,← mem_rebaseBox V.sites x p.neighbor,rebasePortEquiv_state,physicalBond_shiftState]
  rfl

def rebaseTerminalEquiv (V : CutVolume d) (x : Site d) :
    (rebaseVolume V x).Terminal ≃ V.Terminal :=
  Equiv.subtypeEquiv (rebasePortEquiv V x) (fun p => (rebasePortEquiv_terminated V x p).symm)

def rebaseDartEquiv (V : CutVolume d) (x : Site d) :
    (rebaseVolume V x).Dart ≃ V.Dart :=
  Equiv.sumCongr (rebasePortEquiv V x) (rebaseTerminalEquiv V x)

theorem rebaseDartEquiv_cross (V : CutVolume d) (x : Site d) :
    Semiconj (rebaseDartEquiv V x) (rebaseVolume V x).cross V.cross := by
  intro a
  cases a with
  | inr t => rfl
  | inl p =>
    have ht := rebasePortEquiv_terminated V x p
    by_cases hp : (rebaseVolume V x).IsTerminated p
    · simp only [CutVolume.cross,dite_eq_left hp,rebaseDartEquiv,Equiv.sumCongr_apply,
        Sum.map_inl,Sum.map_inr,dite_eq_left (ht.mpr hp)]
      rfl
    · simp only [CutVolume.cross,dite_eq_right hp,rebaseDartEquiv,Equiv.sumCongr_apply,
        Sum.map_inl,dite_eq_right (fun h => hp (ht.mp h)),Sum.inl.injEq]
      apply Prod.ext
      · apply Subtype.ext
        simp [rebasePortEquiv,CutVolume.PortAt.neighbor,add_assoc]
      · rfl

theorem rebaseDartEquiv_scatter (V : CutVolume d) (x : Site d) (ω : Environment d) :
    Semiconj (rebaseDartEquiv V x) ((rebaseVolume V x).scatter (translate x ω)) (V.scatter ω) := by
  intro a
  cases a <;> rfl

theorem rebaseDartEquiv_joined (V : CutVolume d) (x : Site d) (ω : Environment d)
    (a b : (rebaseVolume V x).Dart) :
    V.Joined ω (rebaseDartEquiv V x a) (rebaseDartEquiv V x b) ↔
      (rebaseVolume V x).Joined (translate x ω) a b := by
  unfold CutVolume.Joined
  rw [← rebaseDartEquiv_cross V x a,← rebaseDartEquiv_scatter V x ω a]
  simp only [Equiv.apply_eq_iff_eq]

theorem rebaseDartEquiv_active (V : CutVolume d) (x : Site d) (ω : Environment d)
    (a : (rebaseVolume V x).Dart) :
    V.Active ω (rebaseDartEquiv V x a) ↔ (rebaseVolume V x).Active (translate x ω) a := by
  constructor
  · rintro ⟨t,h⟩
    have hh := h.lift (rebaseDartEquiv V x).symm (fun a b hab => by
      apply (rebaseDartEquiv_joined V x ω _ _).mp
      simpa only [Equiv.apply_symm_apply] using hab)
    refine ⟨(rebaseTerminalEquiv V x).symm t,?_⟩
    change Relation.ReflTransGen ((rebaseVolume V x).Joined (translate x ω))
      ((rebaseDartEquiv V x).symm ((rebaseDartEquiv V x) a))
      ((rebaseDartEquiv V x).symm (.inr t)) at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  · rintro ⟨t,h⟩
    exact ⟨rebaseTerminalEquiv V x t,h.lift (rebaseDartEquiv V x)
      (fun a b hab => (rebaseDartEquiv_joined V x ω a b).mpr hab)⟩

def rebaseActiveDartEquiv (V : CutVolume d) (x : Site d) (ω : Environment d) :
    (rebaseVolume V x).ActiveDart (translate x ω) ≃ V.ActiveDart ω :=
  Equiv.subtypeEquiv (rebaseDartEquiv V x) (fun a => (rebaseDartEquiv_active V x ω a).symm)

theorem rebaseDartEquiv_turn (V : CutVolume d) (x : Site d) (ω : Environment d)
    (K : Finset (Site d)) :
    Semiconj (rebaseDartEquiv V x) ((rebaseVolume V x).exposedTurn (translate x ω) (rebaseBox K x))
      (V.exposedTurn ω K) := by
  intro a
  cases a with
  | inr t => rfl
  | inl p =>
    have he : (rebasePortEquiv V x p).1.val ∈ K ↔ p.1.val ∈ rebaseBox K x :=
      (mem_rebaseBox K x p.1.val).symm
    by_cases hp : p.1.val ∈ rebaseBox K x
    · simp [CutVolume.exposedTurn,hp,he.mpr hp,rebaseDartEquiv]
    · have hn : (rebasePortEquiv V x p).1.val ∉ K := fun h => hp (he.mp h)
      simp only [CutVolume.exposedTurn,ite_eq_right hp,rebaseDartEquiv,Equiv.sumCongr_apply,
        Sum.map_inl,ite_eq_right hn]
      rfl

private theorem rebaseActiveDartEquiv_turn (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) :
    Semiconj (rebaseActiveDartEquiv V x ω)
      (((rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)).turn)
      ((V.alternating ω K).turn) := fun a =>
  Subtype.ext (rebaseDartEquiv_turn V x ω K a.val)

theorem rebaseActiveDartEquiv_step (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) :
    Semiconj (rebaseActiveDartEquiv V x ω)
      ((rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)).step
      (V.alternating ω K).step := by
  intro a
  apply Subtype.ext
  exact (rebaseDartEquiv_turn V x ω K ((rebaseVolume V x).cross a.val)).trans
    (congrArg (V.exposedTurn ω K) (rebaseDartEquiv_cross V x a.val))

/-- Recentring bijects all physical stopped jumps, preserving their
oriented initial dart. -/
noncomputable def rebaseJumpEquiv (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) :
    (rebaseVolume V x).Jump (translate x ω) (rebaseBox K x) ≃ V.Jump ω K :=
  Equiv.subtypeEquiv (rebaseActiveDartEquiv V x ω) (fun a => by
    rw [← rebaseActiveDartEquiv_turn V x ω K a]
    exact (Equiv.apply_eq_iff_eq _).symm)

theorem rebaseJumpEquiv_length (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (a : (rebaseVolume V x).Jump (translate x ω) (rebaseBox K x)) :
    (V.alternating ω K).length (rebaseJumpEquiv V x ω K a) =
      ((rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)).length a := by
  let A := (rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)
  let D := V.alternating ω K
  let J := rebaseJumpEquiv V x ω K
  let E := rebaseActiveDartEquiv V x ω
  have hAt (n : ℕ) : D.turn (D.step^[n] (J a).val) = D.step^[n] (J a).val ↔
      A.turn (A.step^[n] a.val) = A.step^[n] a.val := by
    have hi := (rebaseActiveDartEquiv_step V x ω K).iterate_right n a.val
    change E (A.step^[n] a.val) = D.step^[n] (J a).val at hi
    rw [← hi, ← rebaseActiveDartEquiv_turn V x ω K]
    exact Equiv.apply_eq_iff_eq E
  change D.length (J a) = A.length a
  exact le_antisymm (D.length_le_of_hit _ (A.length_pos _) ((hAt _).mpr (A.opposite a).property))
    (A.length_le_of_hit _ (D.length_pos _) ((hAt _).mp (D.opposite (J a)).property))

theorem rebaseJumpEquiv_reverse (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) :
    Semiconj (rebaseJumpEquiv V x ω K) ((rebaseVolume V x).reverseJump (translate x ω) (rebaseBox K x))
      (V.reverseJump ω K) := by
  intro a
  apply Subtype.ext
  have h := (rebaseActiveDartEquiv_step V x ω K).iterate_right
    (((rebaseVolume V x).alternating (translate x ω) (rebaseBox K x)).length a) a.val
  change _ = ((V.alternating ω K).step^[((V.alternating ω K).length (rebaseJumpEquiv V x ω K a))])
    (rebaseJumpEquiv V x ω K a).val
  rw [rebaseJumpEquiv_length]
  exact h

end LorentzMirror.Homogenization
