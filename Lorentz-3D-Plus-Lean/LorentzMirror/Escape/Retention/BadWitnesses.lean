import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

namespace LorentzMirror.Retention

/-- Selecting two distinct bad children at each level gives distinct bad leaf
witnesses indexed by binary words. Distinct parents cannot share a child. -/
theorem exists_binary_bad_descendants {L : ℕ → Type*}
    (parent : ∀ j, L (j + 1) → L j) (bad : ∀ j, L j → Prop)
    (hbranch : ∀ j p, bad j p → ∃ child : Bool ↪ L (j + 1),
      ∀ b, parent j (child b) = p ∧ bad (j + 1) (child b))
    (root : L 0) (hroot : bad 0 root) (j : ℕ) :
    ∃ f : (Fin j → Bool) ↪ L j, ∀ w, bad j (f w) := by
  classical
  induction j with
  | zero => exact ⟨⟨fun _ => root, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => hroot⟩
  | succ j ih =>
    obtain ⟨f, hf⟩ := ih
    let child (t : Fin j → Bool) := (hbranch j (f t) (hf t)).choose
    have hchild (t : Fin j → Bool) := (hbranch j (f t) (hf t)).choose_spec
    let tail (w : Fin (j + 1) → Bool) : Fin j → Bool := fun k => w k.succ
    let embed (w : Fin (j + 1) → Bool) : L (j + 1) := child (tail w) (w 0)
    refine ⟨⟨embed, ?_⟩, fun w => (hchild (tail w) (w 0)).2⟩
    intro u v h
    have hparent := congrArg (parent j) h
    change parent j (child (tail u) (u 0)) = parent j (child (tail v) (v 0)) at hparent
    rw [(hchild (tail u) (u 0)).1, (hchild (tail v) (v 0)).1] at hparent
    have ht := f.injective hparent
    have hzero : u 0 = v 0 := by
      apply (child (tail u)).injective
      simpa only [embed, ← ht] using h
    funext k
    exact Fin.cases hzero (fun i => congrFun ht i) k

open scoped Classical in
/-- The bad-witness multiplicity is at least `2^j` when each bad vertex has
two distinct bad children. -/
theorem card_bad_descendants_ge_pow {L : ℕ → Type*} [∀ j, Fintype (L j)]
    (parent : ∀ j, L (j + 1) → L j) (bad : ∀ j, L j → Prop)
    (hbranch : ∀ j p, bad j p → ∃ child : Bool ↪ L (j + 1),
      ∀ b, parent j (child b) = p ∧ bad (j + 1) (child b))
    (root : L 0) (hroot : bad 0 root) (j : ℕ) : 2^j ≤ Fintype.card {u : L j // bad j u} := by
  classical
  obtain ⟨f, hf⟩ := exists_binary_bad_descendants parent bad hbranch root hroot j
  let g : (Fin j → Bool) → {u : L j // bad j u} := fun w => ⟨f w, hf w⟩
  have h := Fintype.card_le_of_injective g (fun _ _ heq => f.injective (congrArg Subtype.val heq))
  simpa [Fintype.card_pi_const] using h

end LorentzMirror.Retention
