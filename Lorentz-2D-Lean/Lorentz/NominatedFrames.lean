module

public import Lorentz.NominatedSwitchLaw

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Function Surgery

/-- The site coordinates of a support frame are centred at the anchor
of the first tile, with a quarter-turn placing the supporting line below. -/
def nominatedFrameSite (anchor : Vertex) (n : ℕ) : Vertex ≃ Vertex :=
  (Equiv.addRight (-anchor)).trans ((rotateVertex : Equiv.Perm Vertex) ^ n)

def nominatedFramePairing (n : ℕ) : Pairing ≃ Pairing :=
  (Pairing.swapTurns : Equiv.Perm Pairing) ^ n

def nominatedFrameField (anchor : Vertex) (n : ℕ) : Config ≃ Config where
  toFun ω x := nominatedFramePairing n (ω ((nominatedFrameSite anchor n).symm x))
  invFun ω x := (nominatedFramePairing n).symm (ω (nominatedFrameSite anchor n x))
  left_inv ω := by funext x; simp
  right_inv ω := by funext x; simp

def nominatedFrameDart (anchor : Vertex) (n : ℕ) (d : Dart) : Dart :=
  (Dart.rotate^[n]) (d.translate (-anchor))

theorem nominatedFrameSite_apply (anchor : Vertex) (n : ℕ) (x : Vertex) :
    nominatedFrameSite anchor n x = (rotateVertex^[n]) (x - anchor) := by
  simp [nominatedFrameSite, Equiv.Perm.coe_pow, sub_eq_add_neg]

theorem nominatedFrameField_apply (anchor : Vertex) (n : ℕ) (ω : Config) (x : Vertex) :
    nominatedFrameField anchor n ω (nominatedFrameSite anchor n x) =
      nominatedFramePairing n (ω x) := by
  exact congrArg (fun y ↦ nominatedFramePairing n (ω y))
    ((nominatedFrameSite anchor n).symm_apply_apply x)

theorem nominatedFrameField_eq (anchor : Vertex) (n : ℕ) (ω : Config) :
    nominatedFrameField anchor n ω = (rotateConfig^[n]) (translateConfig anchor ω) := by
  have he (u : Vertex) : ((rotateConfig^[n]) (translateConfig anchor ω))
      ((rotateVertex^[n]) u) = (Pairing.swapTurns^[n]) ((translateConfig anchor ω) u) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
      change Pairing.swapTurns ((rotateConfig^[k]) (translateConfig anchor ω)
        (rotateVertex.symm (rotateVertex ((rotateVertex^[k]) u)))) = _
      rw [Equiv.symm_apply_apply, ih]
  funext y
  obtain ⟨x,rfl⟩ := (nominatedFrameSite anchor n).surjective y
  rw [nominatedFrameField_apply, nominatedFrameSite_apply, he]
  simp [nominatedFramePairing, Equiv.Perm.coe_pow, translateConfig, sub_add_cancel]

theorem nominatedFrameDart_tail (anchor : Vertex) (n : ℕ) (d : Dart) :
    (nominatedFrameDart anchor n d).tail = nominatedFrameSite anchor n d.tail := by
  rw [nominatedFrameSite_apply]
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold nominatedFrameDart at *
    rw [iterate_succ_apply', iterate_succ_apply']
    change rotateVertex ((Dart.rotate^[k]) (d.translate (-anchor))).tail = _
    rw [ih]

private theorem nominated_rotate_head (d : Dart) : d.rotate.head = rotateVertex d.head := by
  rcases d with ⟨⟨x,y⟩,a⟩
  cases a <;> simp [Dart.rotate, Dart.head, rotateVertex, Direction.quarterTurn, Direction.step, add_comm]

theorem nominatedFrameDart_head (anchor : Vertex) (n : ℕ) (d : Dart) :
    (nominatedFrameDart anchor n d).head = nominatedFrameSite anchor n d.head := by
  rw [nominatedFrameSite_apply]
  induction n with
  | zero => simp [nominatedFrameDart, Dart.head, Dart.translate, sub_eq_add_neg, add_right_comm]
  | succ k ih =>
    unfold nominatedFrameDart at *
    rw [iterate_succ_apply', iterate_succ_apply', nominated_rotate_head, ih]

theorem nominatedFrame_successor (anchor : Vertex) (n : ℕ) (ω : Config) :
    Semiconj (nominatedFrameDart anchor n) (successor ω)
      (successor (nominatedFrameField anchor n ω)) := by
  rw [nominatedFrameField_eq]
  have hTranslate : translateConfig (-anchor) (translateConfig anchor ω) = ω := by
    funext x
    simp [translateConfig]
  have ht := translate_successor (-anchor) (translateConfig anchor ω)
  rw [hTranslate] at ht
  induction n with
  | zero => exact ht
  | succ k ih =>
    intro d
    simp only [nominatedFrameDart, iterate_succ_apply']
    exact (congrArg Dart.rotate (ih d)).trans
      ((rotate_successor ((rotateConfig^[k]) (translateConfig anchor ω))) (nominatedFrameDart anchor k d))

/-- In a support frame the switch is the same physical change of pairing,
with the location and pairing names transported by the frame. -/
theorem nominatedFrame_switch (anchor : Vertex) (n : ℕ) (ω : Config) (x : Vertex) (p : Pairing) :
    nominatedFrameField anchor n (switch ω x p) =
      switch (nominatedFrameField anchor n ω) (nominatedFrameSite anchor n x)
        (nominatedFramePairing n p) := by
  funext z
  obtain ⟨y,rfl⟩ := (nominatedFrameSite anchor n).surjective z
  rw [nominatedFrameField_apply]
  by_cases h : y = x
  · subst y
    simp
  · have hh : nominatedFrameSite anchor n y ≠ nominatedFrameSite anchor n x :=
      fun h' ↦ h ((nominatedFrameSite anchor n).injective h')
    rw [switch_eq_of_ne _ _ _ _ hh, switch_eq_of_ne _ _ _ _ h, nominatedFrameField_apply]

/-- Pull back the candidate fields to physical coordinates without
increasing the inverse cardinality. -/
noncomputable def nominatedFrameCandidates (anchor : Vertex) (n : ℕ)
    (decode : Config → Vertex → Vertex → Finset Config)
    (out : Config) (x y : Vertex) : Finset Config := by
  classical
  exact (decode (nominatedFrameField anchor n out) (nominatedFrameSite anchor n x)
    (nominatedFrameSite anchor n y)).image (nominatedFrameField anchor n).symm

theorem nominatedFrameCandidates_card_le (anchor : Vertex) (n : ℕ)
    (decode : Config → Vertex → Vertex → Finset Config) (out : Config) (x y : Vertex)
    (cap : ℕ) (hdecode : ∀ ω a b, (decode ω a b).card ≤ cap) :
    (nominatedFrameCandidates anchor n decode out x y).card ≤ cap := by
  classical
  exact Finset.card_image_le.trans (hdecode _ _ _)

theorem nominatedFrameCandidates_of_switch (anchor : Vertex) (n : ℕ)
    (decode : Config → Vertex → Vertex → Finset Config) (old : Config)
    (x y z : Vertex) (p : Pairing)
    (h : nominatedFrameField anchor n old ∈ decode
      (switch (nominatedFrameField anchor n old) (nominatedFrameSite anchor n z)
        (nominatedFramePairing n p)) (nominatedFrameSite anchor n x) (nominatedFrameSite anchor n y)) :
    old ∈ nominatedFrameCandidates anchor n decode (switch old z p) x y := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨nominatedFrameField anchor n old, nominatedFrame_switch anchor n old z p ▸ h,
    (nominatedFrameField anchor n).symm_apply_apply old⟩

theorem nominatedFrame_mem_square_iff (a x y : Vertex) (n r : ℕ) :
    nominatedFrameSite a n y ∈ square (nominatedFrameSite a n x) r ↔ y ∈ square x r := by
  simp only [nominatedFrameSite_apply]
  induction n with
  | zero =>
    simp only [iterate_zero_apply, mem_square, Prod.fst_sub, Prod.snd_sub]
    omega
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simp only [mem_square, rotateVertex, Equiv.coe_fn_mk]
    omega

theorem nominatedFrame_square_zero_iff (a x : Vertex) (n r : ℕ) :
    nominatedFrameSite a n x ∈ square 0 r ↔ x ∈ square a r := by
  have he : nominatedFrameSite a n a = 0 := by
    rw [nominatedFrameSite_apply, sub_self]
    induction n with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih]; rfl
  rw [← he, nominatedFrame_mem_square_iff]

/-- Translating the physical field and the nominated site does not change
the blank return event or the first radius at which it occurs. -/
theorem blankReturn_translate_iff (a x : Vertex) (ω : Config) (v : ℕ) :
    blankReturn (translateConfig a ω) (x - a) v ↔ blankReturn ω x v := by
  have hF : nominatedFrameField a 0 ω = translateConfig a ω := nominatedFrameField_eq a 0 ω
  have hIter (d : Direction) (j : ℕ) :
      ((successor (translateConfig a ω))^[j] (⟨x - a, d⟩ : Dart)).head =
        (((successor ω)^[j] (⟨x,d⟩ : Dart)).head - a) := by
    have h := congrArg Dart.head
      ((nominatedFrame_successor a 0 ω).iterate_right j (⟨x,d⟩ : Dart))
    rw [nominatedFrameDart_head, nominatedFrameSite_apply, hF] at h
    change _ = _ at h
    exact h.symm
  have hMem (y : Vertex) : y - a ∈ square (x - a) (2 ^ v) ↔ y ∈ square x (2 ^ v) :=
    nominatedFrame_mem_square_iff a x y 0 (2 ^ v)
  constructor
  · rintro ⟨d,j,hj,hi,_⟩
    refine ⟨d,j,?_,?_,trivial⟩
    · simpa only [hIter, sub_left_inj] using hj
    · intro k hk
      obtain ⟨hm,hn⟩ := hi k hk
      rw [hIter d k] at hm hn
      exact ⟨hMem _ |>.mp hm, fun h ↦ hn (congrArg (· - a) h)⟩
  · rintro ⟨d,j,hj,hi,_⟩
    refine ⟨d,j,(hIter d j).trans (congrArg (· - a) hj),?_,trivial⟩
    intro k hk
    obtain ⟨hm,hn⟩ := hi k hk
    rw [hIter d k]
    exact ⟨(hMem _).mpr hm, fun h ↦ hn (sub_left_inj.mp h)⟩

end Lorentz.ArmCollisionSums
