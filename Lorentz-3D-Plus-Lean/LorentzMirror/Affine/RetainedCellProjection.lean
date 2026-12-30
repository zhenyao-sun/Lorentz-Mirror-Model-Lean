import LorentzMirror.Moments.ActualCellVariance

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments

section CellVariance

variable {I E Q : Type*} [Fintype I] [Fintype E] [Fintype Q]
  (cell : I → Q) (tail head : E → I) (sameCell : ∀ e, cell (tail e) = cell (head e))

abbrev CellVertex (q : Q) := {i // cell i = q}
abbrev CellContact (q : Q) := {e // cell (tail e) = q}

def cellContactTail (q : Q) (e : CellContact cell tail q) : CellVertex cell q :=
  ⟨tail e.val,e.property⟩

def cellContactHead (q : Q) (e : CellContact cell tail q) : CellVertex cell q :=
  ⟨head e.val,(sameCell e.val).symm.trans e.property⟩

noncomputable def fibreMean (u : I → ℝ) (q : Q) : ℝ :=
  (∑ i : CellVertex cell q, u i.val) / Fintype.card (CellVertex cell q)

/-- Apply the cell coarea bound on each contact fibre and charge the
within-cell contact energy only once, independently of the cell count. -/
theorem cellVariance_sum (u : I → ℝ) {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    (expand : ∀ (q : Q) (S : Finset (CellVertex cell q)),
      2 * S.card ≤ Fintype.card (CellVertex cell q) →
      h * (S.card : ℝ) ≤ (contactBoundary (cellContactTail cell tail q)
        (cellContactHead cell tail head sameCell q) S).card)
    (degree : ∀ i : I, (∑ e, ((if tail e = i then (1 : ℝ) else 0) +
      (if head e = i then (1 : ℝ) else 0))) ≤ D) :
    h^2 * ∑ i, (u i - fibreMean cell u (cell i))^2 ≤
      2 * D * ∑ e, (u (head e) - u (tail e))^2 := by
  classical
  have hv : (∑ i, (u i - fibreMean cell u (cell i))^2) =
      ∑ q, ∑ i : CellVertex cell q, (u i.val - fibreMean cell u q)^2 := by
    rw [← Fintype.sum_fiberwise cell]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by rw [i.property]
  have he : (∑ e, (u (head e) - u (tail e))^2) =
      ∑ q, ∑ e : CellContact cell tail q, (u (head e.val) - u (tail e.val))^2 :=
    (Fintype.sum_fiberwise (cell ∘ tail) _).symm
  rw [hv,he,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  apply contact_mean_variance (cellContactTail cell tail q) (cellContactHead cell tail head sameCell q)
    hh hD (fun i => u i.val) (expand q)
  intro i
  letI : DecidableEq (CellVertex cell q) := Classical.decEq _
  let w (e : E) := (if tail e = i.val then (1 : ℝ) else 0) +
    (if head e = i.val then (1 : ℝ) else 0)
  have hw (e : CellContact cell tail q) :
      ((if cellContactTail cell tail q e = i then (1 : ℝ) else 0) +
        (if cellContactHead cell tail head sameCell q e = i then (1 : ℝ) else 0)) = w e.val := by
    simp only [w, Subtype.ext_iff, cellContactTail, cellContactHead]
  calc
    _ = ∑ e : CellContact cell tail q, w e.val := Finset.sum_congr rfl (fun e _ => hw e)
    _ = ∑ e ∈ Finset.univ.filter (fun e => cell (tail e) = q), w e := by
      symm
      exact Finset.sum_subtype _ (by intro e; simp) _
    _ ≤ ∑ e, w e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => by dsimp [w]; positivity)
    _ ≤ D := degree i.val

end CellVariance

namespace Retained

open Moments.CutVolume

/-- Complete marked lines used for the base-cell test, with a common
cap and one representative occurrence of each retained core vertex. -/
structure LineFamily {d B : ℕ} (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites) (F : Type*) where
  corner : F → ↥corners
  line : F → CellLine d B
  unique : Function.Injective (fun i => (corner i, line i))
  complete : ∀ i, V.CompleteLine ω (hcell (corner i).val (corner i).property) (line i)
  m : F → ℕ
  card_marks : ∀ i, (lineMarks (c := (corner i).val) (line i) mark).card = m i + 1
  coverage : ∀ x : V.Interior ω (V.retainedCore ω mark corners hcell),
    ∃ a : MarkOccurrence m, V.markedLineVertex ω mark corners hcell (corner a.1).property
      (line a.1) (complete a.1) ((lineMarks (c := (corner a.1).val) (line a.1) mark).orderEmbOfFin
        (card_marks a.1) a.2) (lineMarks_isMarked (line a.1) mark (card_marks a.1) a.2) = x

namespace LineFamily

variable {d B : ℕ} {V : CutVolume d} {ω : Environment d}
  {mark : Site d → Bool} {corners : Finset (Site d)}
  {hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites} {F : Type*} [Fintype F]
  (L : LineFamily V ω mark corners hcell F)

local notation "Interior" => V.Interior ω (V.retainedCore ω mark corners hcell)

noncomputable def point (i : F) : Fin (L.m i + 1) ↪o Fin B :=
  (lineMarks (c := (L.corner i).val) (L.line i) mark).orderEmbOfFin (L.card_marks i)

noncomputable def vertex (a : MarkOccurrence L.m) : Interior :=
  V.markedLineVertex ω mark corners hcell (L.corner a.1).property (L.line a.1)
    (L.complete a.1) (L.point a.1 a.2) (lineMarks_isMarked (L.line a.1) mark (L.card_marks a.1) a.2)

noncomputable def lineMean (u : Interior → ℝ) (i : F) : ℝ :=
  (∑ j, u (L.vertex ⟨i,j⟩)) / (L.m i + 1 : ℝ)

noncomputable def representative (x : Interior) : MarkOccurrence L.m := (L.coverage x).choose

theorem vertex_representative (x : Interior) : L.vertex (L.representative x) = x :=
  (L.coverage x).choose_spec

noncomputable def coreCell (x : Interior) : ↥corners := L.corner (L.representative x).1

noncomputable def cellMean (u : Interior → ℝ) (q : ↥corners) : ℝ :=
  fibreMean L.corner (L.lineMean u) q

/-- The test is the mean of the line means of the corresponding cell.
Its choice is fixed by retained geometry, independent of the path signs. -/
noncomputable def testProjection : (Interior → ℝ) →ₗ[ℝ] (Interior → ℝ) where
  toFun u x := L.cellMean u (L.coreCell x)
  map_add' u v := by
    funext x
    simp [cellMean, fibreMean, lineMean, Finset.sum_add_distrib, add_div]
  map_smul' a u := by
    funext x
    simp only [cellMean, fibreMean, lineMean, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum, mul_div_assoc]

abbrev Contact := MarkedContact (fun i => (L.corner i).val) L.line (fun i => L.point i)

def contactTail (e : L.Contact) : F := e.val.1.1

def contactHead (e : L.Contact) : F := e.val.2.1

theorem contactCell (e : L.Contact) : L.corner (L.contactTail e) = L.corner (L.contactHead e) :=
  Subtype.ext e.property.1

/-- This is the expansion of the actual marked complete-line contacts,
on each retained cell separately. -/
def Expands (h : ℝ) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  letI := Fintype.ofFinite L.Contact
  ∀ q (S : Finset (CellVertex L.corner q)), 2 * S.card ≤ Nat.card (CellVertex L.corner q) →
    h * (S.card : ℝ) ≤ (contactBoundary (cellContactTail L.corner L.contactTail q)
      (cellContactHead L.corner L.contactTail L.contactHead L.contactCell q) S).card

set_option maxHeartbeats 1200000 in
/-- The global retained residual comparison, with the degree and both
congestion constants evaluated on the actual marked complete lines.
No factor for the number of cells enters the bound. -/
theorem testProjection_residual
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (M : ℕ) (hcap : ∀ i, L.m i ≤ M) {h : ℝ} (hh : 0 < h) (hexpand : L.Expands h)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell)) (u : Interior → ℝ) :
    ∑ x, (u x - L.testProjection u x)^2 ≤
      (8 * (M : ℝ) * (M + 1) + 128 * (d : ℝ)^2 * M * (M + 1)^3 / h^2) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  letI := Fintype.ofFinite L.Contact
  let G := V.directed ω (V.retainedCore ω mark corners hcell) O
  have hu : Function.Injective (fun i => ((L.corner i).val,L.line i)) := by
    intro a b h
    have h₁ : (L.corner a).val = (L.corner b).val :=
      congrArg (fun z : Site d × CellLine d B => z.1) h
    have h₂ : L.line a = L.line b := congrArg (fun z : Site d × CellLine d B => z.2) h
    exact L.unique (Prod.ext (Subtype.ext h₁) h₂)
  have hline := V.actualLineMeans_comparison_sum ω mark corners hcell
    (fun i => (L.corner i).val) (fun i => (L.corner i).property) disjoint L.line hu
    L.complete blank L.m L.card_marks M hcap O u
  have hc := V.actualLineContact_energy_le ω mark corners hcell
    (fun i => (L.corner i).val) (fun i => (L.corner i).property) disjoint L.line hu
    L.complete blank L.m L.card_marks M hcap O u
  let dev (a : MarkOccurrence L.m) := (u (L.vertex a) - L.lineMean u a.1)^2
  have hl : ∑ a, dev a ≤ 4 * (M : ℝ) * (M + 1) * G.energy u := by
    rw [Fintype.sum_sigma]
    exact hline
  have hd (i : F) :
      ∑ e : L.Contact, ((if L.contactTail e = i then (1 : ℝ) else 0) +
        (if L.contactHead e = i then (1 : ℝ) else 0)) ≤ 2 * d * (M + 1 : ℝ) := by
    refine (markedContact_degree (fun i => (L.corner i).val) L.line hu
      (fun i => L.point i) (fun i => (L.point i).injective) i).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (hcap i) 1) (by positivity)
  have hv := cellVariance_sum L.corner L.contactTail L.contactHead L.contactCell
    (L.lineMean u) hh.le (by positivity : 0 ≤ 2 * (d : ℝ) * (M + 1))
    (by
      intro q S hs
      have hq := @Nat.card_eq_fintype_card (CellVertex L.corner q)
        (@Subtype.fintype F (fun i => L.corner i = q) (fun _ => Classical.propDecidable _) _)
      exact hexpand q S (hq.symm ▸ hs)) hd
  have hcontact :
      (∑ e : L.Contact, (L.lineMean u (L.contactHead e) - L.lineMean u (L.contactTail e))^2) ≤
        16 * (d : ℝ) * M * (M + 1) * G.energy u := by
    calc
      _ = ∑ e : L.Contact, (L.lineMean u (L.contactTail e) - L.lineMean u (L.contactHead e))^2 :=
        Finset.sum_congr rfl (fun _ _ => sub_sq_comm _ _)
      _ = ∑ a : MarkOccurrence L.m, ∑ b : MarkOccurrence L.m,
          if IsMarkedContact (fun i => (L.corner i).val) L.line (fun i => L.point i) a b
            then (L.lineMean u a.1 - L.lineMean u b.1)^2 else 0 := by
        rw [← Fintype.sum_prod_type (fun e : MarkOccurrence L.m × MarkOccurrence L.m =>
          if IsMarkedContact (fun i => (L.corner i).val) L.line (fun i => L.point i) e.1 e.2
            then (L.lineMean u e.1.1 - L.lineMean u e.2.1)^2 else 0)]
        rw [← Finset.sum_filter]
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun e : MarkOccurrence L.m × MarkOccurrence L.m =>
          IsMarkedContact (fun i => (L.corner i).val) L.line (fun i => L.point i) e.1 e.2))
          (by intro e; simp) (fun e => (L.lineMean u e.1.1 - L.lineMean u e.2.1)^2)
      _ ≤ _ := by
        refine le_trans (le_of_eq ?_) hc
        dsimp only
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : IsMarkedContact (fun i => (L.corner i).val) L.line (fun i => L.point i) a b
        · simp [hab, IsMarkedContact, lineMean, vertex, point] at *
        · simp [hab, IsMarkedContact, lineMean, vertex, point] at *
  let delta (i : F) := (L.lineMean u i - L.cellMean u (L.corner i))^2
  have hdelta : ∑ i, delta i ≤
      (64 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) * G.energy u := by
    rw [← mul_div_right_comm, le_div_iff₀ (sq_pos_of_pos hh)]
    have hvar := hv.trans (mul_le_mul_of_nonneg_left hcontact (by positivity))
    change h^2 * (∑ i, delta i) ≤ _ at hvar
    rw [mul_comm (∑ i, delta i)]
    exact hvar.trans_eq (by ring)
  have hcard (i : F) : (L.m i : ℝ) + 1 ≤ (M : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (hcap i) 1
  have hocc : ∑ a : MarkOccurrence L.m, delta a.1 ≤ (M + 1 : ℝ) * ∑ i, delta i := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (hcard i) (sq_nonneg _)
  have hinj : Function.Injective L.representative := fun x y h =>
    (L.vertex_representative x).symm.trans ((congrArg L.vertex h).trans (L.vertex_representative y))
  let c (a : MarkOccurrence L.m) := (u (L.vertex a) - L.cellMean u (L.corner a.1))^2
  have hcut : ∑ x, (u x - L.testProjection u x)^2 ≤ ∑ a, c a := by
    calc
      _ = ∑ a ∈ Finset.univ.image L.representative, c a := by
        rw [Finset.sum_image (fun _ _ _ _ he => hinj he)]
        exact Finset.sum_congr rfl fun x _ => by
          change _ = (u (L.vertex (L.representative x)) - L.cellMean u (L.coreCell x))^2
          rw [L.vertex_representative]
          rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ a, c a := hcut
    _ ≤ ∑ a, (2 * dev a + 2 * delta a.1) := Finset.sum_le_sum fun a _ => by
      dsimp only [c,dev,delta]
      nlinarith [sq_nonneg (u (L.vertex a) - 2 * L.lineMean u a.1 + L.cellMean u (L.corner a.1))]
    _ = 2 * (∑ a, dev a) + 2 * ∑ a : MarkOccurrence L.m, delta a.1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (4 * (M : ℝ) * (M + 1) * G.energy u) +
        2 * ((M + 1 : ℝ) * ((64 * (d : ℝ)^2 * M * (M + 1)^2 / h^2) * G.energy u)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
        (mul_le_mul_of_nonneg_left (hocc.trans (mul_le_mul_of_nonneg_left hdelta (by positivity))) (by norm_num))
    _ = _ := by ring

end LineFamily

end Retained

end LorentzMirror.Affine
