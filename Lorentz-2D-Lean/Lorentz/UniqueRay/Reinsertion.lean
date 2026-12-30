module

public import Lorentz.UniqueRay.SparseStack

@[expose] public section

namespace Lorentz.UniqueRay

/-- The arrivals for one retained visit, optionally followed by a circuit
traversal ending at the same vertex. -/
structure ReinsertionBlock where
  anchor : Visit
  detour : Option (List Visit × Visit)

def ReinsertionBlock.arrivals (block : ReinsertionBlock) : List Visit :=
  block.anchor :: (block.detour.map fun (interior, close) ↦ interior ++ [close]).getD []

/-- The strict prefix contains no flagged contact of the inserted circuit.
The input indices distinguish visits with unflagged keys. -/
def ReinsertionBlock.Valid (flags : Finset Vertex) (older : List Visit)
    (block : ReinsertionBlock) : Prop :=
  flagKey flags block.anchor ∉ older.map (flagKey flags) ∧
  ∀ interior close, block.detour = some (interior, close) →
    block.anchor.2 ∈ flags ∧ close.2 = block.anchor.2 ∧
    (∀ a ∈ interior, ∀ b ∈ block.anchor :: older, a.1 ≠ b.1) ∧
    (∀ a ∈ interior, ∀ b ∈ block.anchor :: older, a.2 ∈ flags → a.2 ≠ b.2)

theorem ReinsertionBlock.eraseFrom (flags : Finset Vertex) (older : List Visit)
    (block : ReinsertionBlock) (h : block.Valid flags older) :
    Surgery.eraseFrom (flagKey flags) older block.arrivals = block.anchor :: older := by
  rw [ReinsertionBlock.arrivals, Surgery.eraseFrom_cons, Surgery.eraseStep_of_fresh _ _ _ h.1]
  cases hd : block.detour with
  | none => rfl
  | some detour =>
    obtain ⟨interior, close⟩ := detour
    obtain ⟨hflag, hclose, hindex, havoid⟩ := h.2 interior close hd
    exact sparseEraseFrom_closed_excursion flags older interior block.anchor close
      hflag hclose hindex havoid

def ValidReinsertions (flags : Finset Vertex) : List Visit → List ReinsertionBlock → Prop
  | _, [] => True
  | older, block :: rest =>
    block.Valid flags older ∧ ValidReinsertions flags (block.anchor :: older) rest

/-- Erasing a sequence of valid insertions recovers its retained skeleton.
This includes arbitrarily many visits shared by different detours away
from their flagged contacts with the strict retained prefix. -/
theorem eraseFrom_reinsertions (flags : Finset Vertex) (older : List Visit)
    (blocks : List ReinsertionBlock) (h : ValidReinsertions flags older blocks) :
    Surgery.eraseFrom (flagKey flags) older (blocks.flatMap ReinsertionBlock.arrivals) =
      (blocks.map ReinsertionBlock.anchor).reverse ++ older := by
  induction blocks generalizing older with
  | nil => rfl
  | cons block rest ih =>
    rcases h with ⟨hblock, hrest⟩
    rw [List.flatMap_cons, Surgery.eraseFrom_append, block.eraseFrom flags older hblock,
      ih (block.anchor :: older) hrest]
    simp [List.append_assoc]

theorem sparseErase_reinsertions (flags : Finset Vertex) (blocks : List ReinsertionBlock)
    (h : ValidReinsertions flags [] blocks) :
    sparseErase flags (blocks.flatMap ReinsertionBlock.arrivals) =
      blocks.map ReinsertionBlock.anchor := by
  simp [sparseErase, Surgery.erase, eraseFrom_reinsertions flags [] blocks h]


/-- Removing a whole independently erased circuit from its anchored
visit leaves the completed erasure unchanged. This deletion can be
applied in reverse order to a sequence of insertions. -/
theorem sparseErase_delete_erased_block (flags : Finset Vertex)
    (earlier later interior : List Visit) (anchor close : Visit)
    (hanchor : anchor.2 ∈ flags) (hclose : close.2 = anchor.2)
    (hfresh : flagKey flags anchor ∉
      (Surgery.eraseFrom (flagKey flags) [] earlier).map (flagKey flags))
    (hindex : ∀ a ∈ interior,
      ∀ b ∈ anchor :: Surgery.eraseFrom (flagKey flags) [] earlier, a.1 ≠ b.1)
    (havoid : ∀ a ∈ interior,
      ∀ b ∈ anchor :: Surgery.eraseFrom (flagKey flags) [] earlier, a.2 ∈ flags → a.2 ≠ b.2) :
    sparseErase flags (earlier ++ anchor :: (interior ++ close :: later)) =
      sparseErase flags (earlier ++ anchor :: later) := by
  simp only [sparseErase, Surgery.erase, Surgery.eraseFrom_append, Surgery.eraseFrom_cons,
    Surgery.eraseStep_of_fresh _ _ _ hfresh]
  congr 1
  have hblock := sparseEraseFrom_closed_excursion flags _ interior anchor close
    hanchor hclose hindex havoid
  rw [Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil] at hblock
  exact congrArg (fun stack ↦ Surgery.eraseFrom (flagKey flags) stack later) hblock

/-- Turning on a test flag at the only original visit to its site leaves
the retained list unchanged. Once a circuit is inserted at an eligible
anchor of the enlarged flag set, the same chronological scan removes
that circuit. The test site and insertion base can differ. -/
theorem sparseErase_flag_insert_at_contact (flags : Finset Vertex) (test : Vertex)
    (earlier later interior : List Visit) (anchor close : Visit)
    (hindices : ∀ a ∈ earlier ++ anchor :: later, ∀ b ∈ earlier ++ anchor :: later,
      a.1 = b.1 → a = b)
    (htest : ∀ a ∈ earlier ++ anchor :: later, ∀ b ∈ earlier ++ anchor :: later,
      a.2 = test → b.2 = test → a = b)
    (hanchor : anchor.2 ∈ insert test flags) (hclose : close.2 = anchor.2)
    (hfresh : flagKey (insert test flags) anchor ∉
      (Surgery.eraseFrom (flagKey (insert test flags)) [] earlier).map
        (flagKey (insert test flags)))
    (hindex : ∀ a ∈ interior,
      ∀ b ∈ anchor :: Surgery.eraseFrom (flagKey (insert test flags)) [] earlier,
        a.1 ≠ b.1)
    (havoid : ∀ a ∈ interior,
      ∀ b ∈ anchor :: Surgery.eraseFrom (flagKey (insert test flags)) [] earlier,
        a.2 ∈ insert test flags → a.2 ≠ b.2) :
    sparseErase (insert test flags) (earlier ++ anchor :: (interior ++ close :: later)) =
      sparseErase flags (earlier ++ anchor :: later) := by
  rw [sparseErase_delete_erased_block _ _ _ _ _ _ hanchor hclose hfresh hindex havoid]
  apply sparseErase_congr_on_repeated _ _ _ hindices
  intro a ha b hb hne heq
  have hat : a.2 ≠ test := fun h ↦ hne (htest a ha b hb h (heq.symm.trans h))
  simp [hat]

/-- Replay at the earliest eligible contact, phrased in terms of the
original retained prefix and a uniquely visited insertion anchor.
A flag may be turned on at another uniquely visited test site. -/
theorem sparseErase_flag_insert_at_earliest_contact (flags : Finset Vertex) (test : Vertex)
    (earlier later interior : List Visit) (anchor close : Visit)
    (hindices : ∀ a ∈ earlier ++ anchor :: later, ∀ b ∈ earlier ++ anchor :: later,
      a.1 = b.1 → a = b)
    (htest : ∀ a ∈ earlier ++ anchor :: later, ∀ b ∈ earlier ++ anchor :: later,
      a.2 = test → b.2 = test → a = b)
    (hanchor : anchor.2 ∈ insert test flags) (hclose : close.2 = anchor.2)
    (hsole : ∀ a ∈ earlier, a.2 ≠ anchor.2)
    (hindex : ∀ a ∈ interior, ∀ b ∈ anchor :: earlier, a.1 ≠ b.1)
    (hcircuit : ∀ a ∈ interior, a.2 ≠ anchor.2)
    (hearliest : ∀ a ∈ interior, ∀ b ∈ sparseErase flags earlier,
      a.2 ∈ insert test flags → a.2 ≠ b.2) :
    sparseErase (insert test flags) (earlier ++ anchor :: (interior ++ close :: later)) =
      sparseErase flags (earlier ++ anchor :: later) := by
  have hp (a : Visit) (ha : a ∈ earlier) : a ∈ earlier ++ anchor :: later :=
    List.mem_append_left _ ha
  have heq : sparseErase flags earlier = sparseErase (insert test flags) earlier := by
    apply sparseErase_congr_on_repeated _ _ _
      (fun a ha b hb ↦ hindices a (hp a ha) b (hp b hb))
    intro a ha b hb hne he
    have hat : a.2 ≠ test := fun h ↦ hne (htest a (hp a ha) b (hp b hb) h (he.symm.trans h))
    simp [hat]
  have hpast {b : Visit}
      (hb : b ∈ Surgery.eraseFrom (flagKey (insert test flags)) [] earlier) :
      b ∈ sparseErase flags earlier := by
    rw [heq]
    simpa only [sparseErase, Surgery.erase, List.mem_reverse] using hb
  have hsub {b : Visit}
      (hb : b ∈ Surgery.eraseFrom (flagKey (insert test flags)) [] earlier) :
      b ∈ earlier := (Surgery.erase_sublist (flagKey flags) earlier).subset (hpast hb)
  apply sparseErase_flag_insert_at_contact _ _ _ _ _ _ _ hindices htest hanchor hclose
  · intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have hba : b.2 = anchor.2 := by
      by_cases hf : b.2 ∈ insert test flags
      · exact Sum.inl.inj (by simpa only [flagKey, hf, hanchor, ite_true] using he)
      · simp only [flagKey, hf, hanchor, ite_true, ite_false, reduceCtorEq] at he
    exact hsole b (hsub hb) hba
  · intro a ha b hb
    apply hindex a ha b
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub hb)
  · intro a ha b hb hf
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hcircuit a ha
    · exact hearliest a ha b (hpast hb) hf

end Lorentz.UniqueRay
