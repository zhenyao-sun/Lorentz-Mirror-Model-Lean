import LorentzMirror.Escape.Retention.CompressedPrefix
import LorentzMirror.Escape.Retention.CompressedPhysicalExitLaw
import LorentzMirror.Homogenization.CompressedPrediction

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

variable (s : (B.physicalCompression flags known hW).graph.Arrival)
  (e : (B.physicalCompression flags known hW).graph.Departure)
  (hs : (B.physicalCompression flags known hW).graph.tail s.val = none)
  (he : (B.physicalCompression flags known hW).graph.tail e.val =
    (B.physicalCompression flags known hW).graph.head s.val)

/-- Restore a compressed departure query inside the actual fair profile.
The inactive matching factor remains independent of the residual label. -/
noncomputable def fairResidualProfile :
    (B.CompressedResidual flags known hW s e × B.InactiveCompletions flags known) ↪
      FairProfile region cuts :=
  let G := (B.physicalCompression flags known hW).graph
  let restore : B.CompressedResidual flags known hW s e ↪ G.AcyclicAssignments :=
    ((G.advanceAcyclicEquiv s e hs he).symm.toEmbedding).trans
      ⟨fun P => ⟨P.val, P.property.2⟩, fun _ _ h => Subtype.ext
        (congrArg (fun Q : G.AcyclicAssignments => Q.val) h)⟩
  (restore.prodMap (Function.Embedding.refl _)).trans (B.compressedFairProfile flags known hW)

theorem mem_fairResidualProfile_iff (w : FairProfile region cuts) :
    w ∈ Finset.univ.map (fairResidualProfile B flags known hW s e hs he) ↔
      ∃ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
          B.InactiveCompletions flags known,
        P.1.val.pair s = e ∧ B.compressedFairProfile flags known hW P = w := by
  let G := (B.physicalCompression flags known hW).graph
  let restore := (G.advanceAcyclicEquiv s e hs he).symm
  constructor
  · intro hw
    obtain ⟨⟨Q,I⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨(⟨(restore Q).val, (restore Q).property.2⟩, I), (restore Q).property.1, rfl⟩
  · rintro ⟨⟨P,I⟩, hp, rfl⟩
    let Q := (G.advanceAcyclicEquiv s e hs he) ⟨P.val, hp, P.property⟩
    refine Finset.mem_map.mpr ⟨(Q, I), Finset.mem_univ _, ?_⟩
    have h := (G.advanceAcyclicEquiv s e hs he).symm_apply_apply ⟨P.val, hp, P.property⟩
    change B.compressedFairProfile flags known hW (⟨(restore Q).val, _⟩, I) = _
    have hval : (restore Q).val = P.val := congrArg Subtype.val h
    exact congrArg (B.compressedFairProfile flags known hW) (Prod.ext (Subtype.ext hval) rfl)

/-- On the actual decorated finite posterior, revealing the next departure
keeps the assignment uniform on the complete residual support. -/
theorem fairResidualProfile_cond (p : ℝ)
    (D : Finset (B.CompressedResidual flags known hW s e))
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairResidualProfile B flags known hW s e hs he)) ≠ 0) :
    (fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairResidualProfile B flags known hW s e hs he)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (fairResidualProfile B flags known hW s e hs he)) :
        Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) / (Fintype.card (B.CompressedResidual flags known hW s e) : ℝ≥0∞) := by
  let I := B.InactiveCompletions flags known
  let F := fairResidualProfile B flags known hW s e hs he
  have hI : (Fintype.card I : ℝ≥0∞) ≠ 0 := by
    intro hz
    have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hz)
    have hU : (Finset.univ : Finset (B.CompressedResidual flags known hW s e × I)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x _ => hEmpty.false x.2
    exact hpos (by simp only [hU, Finset.map_empty, Finset.coe_empty, measure_empty])
  change (fairProfileLaw region cuts p)[↑((D ×ˢ (Finset.univ : Finset I)).map F) |
      ↑(Finset.univ.map F)] = _
  rw [fairProfileLaw_cond_of_flags region cuts p _ _
    (Finset.map_subset_map.mpr (Finset.subset_univ _)) (flags := flags) _ hpos,
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_product, Fintype.card_prod,
    Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
  · exact ENNReal.mul_div_mul_right _ _ hI (ENNReal.natCast_ne_top _)
  · intro w hw
    obtain ⟨P, _, rfl⟩ := (mem_fairResidualProfile_iff B flags known hW s e hs he w).mp hw
    exact ((B.mem_compressedFairProfile_iff flags known hW _).mp
      (Finset.mem_map.mpr ⟨P, Finset.mem_univ _, rfl⟩)).1.1

/-- Exact conditional Green function on the physical fair posterior after
one source query. The queried source is advanced in the actual residual
graph. Other surviving source labels are allowed as the tested source. -/
theorem fairResidualExit_toReal (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (fairResidualProfile B flags known hW s e hs he)) ≠ 0) :
    let G := (B.physicalCompression flags known hW).graph.advanceGraph s.val e.val
    ∀ (a b : {a : (B.physicalCompression flags known hW).Label // a ≠ s.val})
      (ha : G.tail a = none) (hb : G.head b = none)
      (x y : G.OccupiedSite) (hx : G.head a = some x.val) (hy : G.tail b = some y.val),
    let D : Finset (B.CompressedResidual flags known hW s e) := Finset.univ.filter
      fun P => EndsAt (P.val.next G) a b
    let H := G.supportGraph
    ((fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairResidualProfile B flags known hW s e hs he)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (fairResidualProfile B flags known hW s e hs he)) :
        Set (FairProfile region cuts))]).toReal =
      ((exitLaplacian (fun v (c : H.ExitArrow v) => H.head c.val)).map (Int.castRingHom ℝ))⁻¹ x y := by
  let C := B.physicalCompression flags known hW
  letI := Fintype.ofFinite C.Label
  let G := C.graph.advanceGraph s.val e.val
  dsimp only
  intro a b ha hb x y hx hy
  let D : Finset (B.CompressedResidual flags known hW s e) := Finset.univ.filter
    fun P => EndsAt (P.val.next G) a b
  change ((fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (fairResidualProfile B flags known hW s e hs he)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (fairResidualProfile B flags known hW s e hs he)) :
        Set (FairProfile region cuts))]).toReal = _
  rw [fairResidualProfile_cond B flags known hW s e hs he p D hpos,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hnon : Nonempty (B.CompressedResidual flags known hW s e) := by
    by_contra h
    letI : IsEmpty (B.CompressedResidual flags known hW s e) := not_nonempty_iff.mp h
    have hempty : (Finset.univ : Finset (B.CompressedResidual flags known hW s e ×
        B.InactiveCompletions flags known)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z _ => isEmptyElim z.1
    exact hpos (by simp only [hempty, Finset.map_empty, Finset.coe_empty, measure_empty])
  let P := Classical.choice hnon
  let E := {Q : G.DirectedAssignment // Q.Acyclic G ∧ EndsAt (Q.next G) a b}
  let eq : {Q : G.AcyclicAssignments // EndsAt (Q.val.next G) a b} ≃ E :=
    ⟨fun Q => ⟨Q.val.val, Q.val.property, Q.property⟩,
      fun Q => ⟨⟨Q.val, Q.property.1⟩, Q.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hD : D.card = Nat.card E := by
    rw [← Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD, ← Nat.card_eq_fintype_card]
  exact G.terminal_connection_ratio_support P.val P.property ha hb hx hy

end LorentzMirror.Homogenization
