import LorentzMirror.Homogenization.FiniteBoxReturn

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

private theorem namedCross_twice (c : PhysicalBond d → Bool) (a : PhysicalDart d)
    (ha : ∀ t, a = .inr t → c (physicalBond t) = true) :
    namedCross c (namedCross c a) = a := by
  cases a with
  | inl t =>
    cases h : c (physicalBond t) with
    | false => simp [namedCross, h, physicalBond_reverseState]
    | true => simp [namedCross, h]
  | inr t => simp [namedCross, ha t rfl]

private theorem namedTurn_twice (ω : Environment d) (K : Set (Site d))
    (a : PhysicalDart d) :
    namedTurn ω K (namedTurn ω K a) = a := by
  cases a with
  | inl t =>
    rcases t with ⟨x,p⟩
    by_cases hx : x ∈ K <;> simp [namedTurn, hx, Matching.apply_apply]
  | inr t => rfl

private def ValidNamed (c : PhysicalBond d → Bool) (a : PhysicalDart d) : Prop :=
  ∀ t, a = .inr t → c (physicalBond t) = true

private theorem namedCross_valid (c : PhysicalBond d → Bool) {a : PhysicalDart d}
    (_ : ValidNamed c a) : ValidNamed c (namedCross c a) := by
  intro t ht
  cases a with
  | inl p =>
    by_cases hp : c (physicalBond p) = true
    · have h := Sum.inr.inj (by simpa only [namedCross, hp, ite_true] using ht)
      exact h ▸ hp
    · simp [namedCross, hp] at ht
  | inr p => simp [namedCross] at ht

private theorem namedTurn_valid (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) {a : PhysicalDart d} (ha : ValidNamed c a) :
    ValidNamed c (namedTurn ω K a) := by
  intro t ht
  cases a with
  | inl p => by_cases hp : p.1 ∈ K <;> simp [namedTurn,hp] at ht
  | inr p => exact ha t ht

private noncomputable def namedAlternating (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) : Alternating {a : PhysicalDart d // ValidNamed c a} where
  cross a := ⟨namedCross c a.val, namedCross_valid c a.property⟩
  turn a := ⟨namedTurn ω K a.val, namedTurn_valid ω c K a.property⟩
  cross_involutive a := Subtype.ext (namedCross_twice c a.val a.property)
  turn_involutive a := Subtype.ext (namedTurn_twice ω K a.val)

/-- The chronological return route reverses with the original length
and exactly the original outward label. This requires only its
finite witness, including on the zero-cut infinite network. -/
theorem namedReturn_reverse (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) (a b : PhysicalDart d) (m : ℕ)
    (ha : ∀ t, a = .inr t → c (physicalBond t) = true)
    (hstart : namedTurn ω K a = a)
    (hreturn : namedReturn ω c K a = some (m,b)) :
    namedReturn ω c K b = some (m,a) := by
  let A := namedAlternating ω c K
  let x : {a : PhysicalDart d // ValidNamed c a} := ⟨a,ha⟩
  have hA : Function.Semiconj Subtype.val A.step (namedStep ω c K) := fun _ => rfl
  have hs : A.turn x = x := Subtype.ext hstart
  have h : ∃ n, 0 < n ∧ namedTurn ω K ((namedStep ω c K)^[n] a) =
      (namedStep ω c K)^[n] a := by
    by_contra hn
    simp [namedReturn, hn] at hreturn
  have hfind := namedReturn_eq_of_witness ω c K a (Nat.find h)
    (Nat.find_spec h).1 (Nat.find_spec h).2
    (fun n hp hn hs => Nat.not_lt_of_ge (Nat.find_min' h ⟨hp,hs⟩) hn)
  obtain rfl : m = Nat.find h := congrArg Prod.fst (Option.some.inj (hreturn.symm.trans hfind))
  have hb : b = (namedStep ω c K)^[Nat.find h] a :=
    congrArg Prod.snd (Option.some.inj (hreturn.symm.trans hfind))
  let y := A.step^[Nat.find h] x
  have hy : y.val = b := by rw [hb]; exact (hA.iterate_right _ x)
  have ht : A.turn y = y := by
    apply Subtype.ext
    change namedTurn ω K y.val = y.val
    rw [hy, hb]
    exact (Nat.find_spec h).2
  have hx : A.step^[Nat.find h] y = x := by
    have he := A.reversed_iterate (Nat.find h) x
    change A.step^[Nat.find h] (A.turn y) = A.turn x at he
    simpa only [ht, hs] using he
  have hprev (k : ℕ) (hk : 0 < k) (hkm : k < Nat.find h) :
      A.turn (A.step^[k] y) ≠ A.step^[k] y := by
    intro he
    let j := Nat.find h - k
    have hj : j + k = Nat.find h := by dsimp [j]; omega
    have hj' : k + j = Nat.find h := (Nat.add_comm ..).trans hj
    have hxy : A.step^[j] x = A.step^[k] y := by
      apply (A.step_injective.iterate k)
      rw [← Function.iterate_add_apply, hj']
      change y = A.step^[k] (A.step^[k] y)
      have he' := A.reversed_iterate k y
      rw [he, ht] at he'
      exact he'.symm
    have hjpos : 0 < j := by dsimp [j]; omega
    have hjlt : j < Nat.find h := by dsimp [j]; omega
    have hjstop : namedTurn ω K ((namedStep ω c K)^[j] a) =
        (namedStep ω c K)^[j] a := by
      have he' := congrArg Subtype.val (show A.turn (A.step^[j] x) = A.step^[j] x by
        rw [hxy]; exact he)
      change namedTurn ω K (A.step^[j] x).val = (A.step^[j] x).val at he'
      rw [hA.iterate_right] at he'
      exact he'
    exact (Nat.not_lt_of_ge (Nat.find_min' h ⟨hjpos,hjstop⟩)) hjlt
  have hbx : (namedStep ω c K)^[Nat.find h] b = a := by
    rw [← hy, ← hA.iterate_right]
    exact congrArg Subtype.val hx
  rw [namedReturn_eq_of_witness ω c K b _ (Nat.find_spec h).1
    (by rw [hbx]; exact hstart) ?_, hbx]
  intro k hk hkm he
  apply hprev k hk hkm
  apply Subtype.ext
  change namedTurn ω K (A.step^[k] y).val = (A.step^[k] y).val
  rwa [hA.iterate_right, hy]

end LorentzMirror.Homogenization
