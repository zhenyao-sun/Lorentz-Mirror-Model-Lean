import LorentzMirror.Escape.Retention.DirectedAssignment
import LorentzMirror.Escape.Retention.ForestRecords
import Mathlib.Data.Fintype.Sum

namespace LorentzMirror.Retention

open ArrowGraph
open scoped Classical

variable {V : Type*} {B : Type*} {A : V → Type*}

/-- Boundary source arrows and labelled interior exits of a directed network. -/
abbrev NetworkArrow (B : Type*) (A : V → Type*) := B ⊕ (Σ v, A v)

def recordGraph (sourceHead : B → Option V) (target : ∀ v, A v → Option V) :
    ArrowGraph V (NetworkArrow B A) where
  tail := Sum.elim (fun _ => none) (fun a => some a.1)
  head := Sum.elim sourceHead (fun a => target a.1 a.2)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (A v)]

/-- The ranked positions specified by a fixed order at sources and one local
departure record at every interior vertex. -/
noncomputable def recordRank {target : ∀ v, A v → Option V} (sourceRank : B → ℕ)
    (rec : ForestRecords target) : NetworkArrow B A → ℕ
  | .inl b => sourceRank b
  | .inr ⟨v, a⟩ =>
      if h : a = rec.1.val v then Fintype.card (A v) - 1
      else ((rec.2 v).symm ⟨a, h⟩).val

@[simp] theorem recordRank_last {target : ∀ v, A v → Option V}
    (r : B → ℕ) (R : ForestRecords target) (v : V) :
    recordRank r R (.inr ⟨v, R.1.val v⟩) = Fintype.card (A v) - 1 := by
  simp [recordRank]

theorem recordRank_of_ne_last {target : ∀ v, A v → Option V}
    (r : B → ℕ) (R : ForestRecords target) (v : V) {a : A v} (ha : a ≠ R.1.val v) :
    recordRank r R (.inr ⟨v, a⟩) = ((R.2 v).symm ⟨a, ha⟩).val := by
  simp [recordRank, ha]

private theorem recordRank_exit_le {target : ∀ v, A v → Option V} (sourceRank : B → ℕ)
    (rec : ForestRecords target) (v : V) (a : A v) :
    recordRank sourceRank rec (.inr ⟨v, a⟩) ≤ recordRank sourceRank rec (.inr ⟨v, rec.1.val v⟩) := by
  simp only [recordRank, dite_eq_left rfl]
  split
  · exact le_rfl
  · exact Fin.isLt _ |>.le

private theorem recordRank_injective_on_tail (sourceHead : B → Option V)
    {target : ∀ v, A v → Option V} (sourceRank : B → ℕ) (hs : Function.Injective sourceRank)
    (rec : ForestRecords target) :
    ∀ a b : NetworkArrow B A, (recordGraph sourceHead target).tail a =
      (recordGraph sourceHead target).tail b →
      recordRank sourceRank rec a = recordRank sourceRank rec b → a = b := by
  rintro (a | ⟨u,a⟩) (b | ⟨v,b⟩) ht hr
  · exact congrArg Sum.inl (hs hr)
  · contradiction
  · contradiction
  · have huv : u = v := Option.some.inj ht
    subst v
    apply congrArg (fun x : A u => (Sum.inr ⟨u, x⟩ : NetworkArrow B A))
    simp only [recordRank] at hr
    split at hr <;> split at hr
    · rename_i ha hb
      exact ha.trans hb.symm
    · exact (Fin.isLt _ |>.ne hr.symm).elim
    · exact (Fin.isLt _ |>.ne hr).elim
    · exact congrArg Subtype.val ((rec.2 u).symm.injective (Fin.ext hr))

variable [Fintype B]

/-- Reconstruct a complete ordered traversal from the actual forest record.
The trace starts from the first boundary source, resumes at the next source
after each sink, and respects every local departure order. -/
theorem record_complete_walk (sourceHead : B → Option V) {target : ∀ v, A v → Option V}
    (sourceRank : B → ℕ) (hs : Function.Injective sourceRank)
    (rec : ForestRecords target)
    (hb : ∀ v, ((recordGraph sourceHead target).outgoing Finset.univ v).card =
      ((recordGraph sourceHead target).incoming Finset.univ v).card) :
    ∃ T : (recordGraph sourceHead target).CompleteWalk,
      T.arrows.Pairwise (fun a b => (recordGraph sourceHead target).tail a =
        (recordGraph sourceHead target).tail b →
        recordRank sourceRank rec a < recordRank sourceRank rec b) := by
  let G := recordGraph sourceHead target
  let last (v : V) : NetworkArrow B A := .inr ⟨v, rec.1.val v⟩
  have hrank := recordRank_injective_on_tail sourceHead sourceRank hs rec
  have hl (v : V) (a : NetworkArrow B A) (h : G.tail a = some v) :
      recordRank sourceRank rec a ≤ recordRank sourceRank rec (last v) := by
    rcases a with b | ⟨u,a⟩
    · contradiction
    · have he : u = v := Option.some.inj h
      subst u
      exact recordRank_exit_le sourceRank rec v a
  obtain ⟨trace, h⟩ := G.exists_complete_greedyRun hb hrank (fun _ => rfl) hl rec.1.property
  refine ⟨⟨trace.reverse, h.walk G, List.nodup_reverse.mpr (h.nodup G), ?_⟩, h.ordered G hrank⟩
  intro a
  exact List.mem_reverse.mpr ((h.mem_iff_not_remaining G a).mpr (by simp))

/-- The actual reconstruction ends in a bijection of interior arrivals to
departures, with every paired traversal ending at a sink. -/
theorem record_reconstructs_assignment (sourceHead : B → Option V) {target : ∀ v, A v → Option V}
    (sourceRank : B → ℕ) (hs : Function.Injective sourceRank)
    (rec : ForestRecords target)
    (hb : ∀ v, ((recordGraph sourceHead target).outgoing Finset.univ v).card =
      ((recordGraph sourceHead target).incoming Finset.univ v).card) :
    ∃ P : (recordGraph sourceHead target).DirectedAssignment, P.Acyclic (recordGraph sourceHead target) := by
  obtain ⟨T, _⟩ := record_complete_walk sourceHead sourceRank hs rec hb
  exact ⟨T.assignment, T.assignment_acyclic⟩

end LorentzMirror.Retention
