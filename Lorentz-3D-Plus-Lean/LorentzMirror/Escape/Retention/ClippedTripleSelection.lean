import LorentzMirror.Moments.RetainedCell

namespace LorentzMirror.Retention

open LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators

variable {d : ℕ}

/-- The source cell's concentric side-three triple in physical
coordinates, intersected with the actual ambient volume. -/
noncomputable def clippedTripleCell (ambient : Finset (Site d)) (origin : Site d)
    (B : ℕ) (cell : Site d) : Finset (Site d) :=
  (cellSites (fun i => origin i + (B:ℤ)*(cell i-1)) (3*B)) ∩ ambient

/-- Residue coloring of the elementary-cell index lattice. -/
def tripleCellColor (cell : Site d) : Fin d → Fin 3 :=
  fun i => ⟨(cell i % 3).toNat,by
    have h₀ : 0 ≤ cell i % 3 := Int.emod_nonneg _ (by decide)
    have h₁ : cell i % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

private theorem tripleCell_coordinate_window {ambient : Finset (Site d)} {origin x c : Site d}
    {B : ℕ} (hx : x ∈ clippedTripleCell ambient origin B c) (i : Fin d) :
    origin i+(B:ℤ)*(c i-1) ≤ x i ∧ x i < origin i+(B:ℤ)*(c i+2) := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
  have hv0 : 0 ≤ ((v i).val:ℤ) := by positivity
  have hv1 : ((v i).val:ℤ) < 3*(B:ℤ) := by exact_mod_cast (v i).isLt
  change origin i+↑B*(c i-1) ≤ origin i+↑B*(c i-1)+↑(v i).val ∧
    origin i+↑B*(c i-1)+↑(v i).val < origin i+↑B*(c i+2)
  constructor <;> nlinarith only [hv0,hv1]

/-- Distinct elementary cells of the same residue class have disjoint
physical clipped triples. This includes clipped triples at outer faces. -/
theorem clippedTripleCell_disjoint_of_color_eq (ambient : Finset (Site d))
    (origin : Site d) {B : ℕ} (hB : 0 < B) {a b : Site d}
    (hne : a ≠ b) (hcolor : tripleCellColor a = tripleCellColor b) :
    Disjoint (clippedTripleCell ambient origin B a) (clippedTripleCell ambient origin B b) := by
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  apply hne
  funext i
  have ha := tripleCell_coordinate_window hxa i
  have hb := tripleCell_coordinate_window hxb i
  have hBp : (0:ℤ) < B := by exact_mod_cast hB
  have hlt₁ : a i-1 < b i+2 := by
    exact lt_of_mul_lt_mul_left (by linarith only [ha.1,hb.2]) hBp.le
  have hlt₂ : b i-1 < a i+2 := by
    exact lt_of_mul_lt_mul_left (by linarith only [hb.1,ha.2]) hBp.le
  have hr := congrArg (fun f : Fin d → Fin 3 => (f i).val) hcolor
  change (a i % 3).toNat = (b i % 3).toNat at hr
  omega

/-- From any finite witness set take one residue class containing at
least the 1/3^d share. There is no dependence on physical matchings or
on the exterior of any selected triple. -/
theorem exists_disjoint_clippedTripleCells (ambient : Finset (Site d)) (origin : Site d)
    {B : ℕ} (hB : 0 < B) (witness : Finset (Site d)) :
    ∃ selected ⊆ witness, witness.card ≤ 3^d*selected.card ∧
      Set.Pairwise (selected : Set (Site d)) fun a b =>
        Disjoint (clippedTripleCell ambient origin B a) (clippedTripleCell ambient origin B b) := by
  let fiber (k : Fin d → Fin 3) := witness.filter fun a => tripleCellColor a = k
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d → Fin 3))
    (fun k => (fiber k).card) Finset.univ_nonempty
  refine ⟨fiber k,Finset.filter_subset _ _,?_,?_⟩
  · calc
      witness.card = ∑ k, (fiber k).card := by
        simpa [fiber] using
          (Finset.sum_card_fiberwise_eq_card_filter
          witness (Finset.univ : Finset (Fin d → Fin 3)) tripleCellColor).symm
      _ ≤ ∑ _ : Fin d → Fin 3, (fiber k).card :=
        Finset.sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp
  · intro a ha b hb hne
    exact clippedTripleCell_disjoint_of_color_eq ambient origin hB hne
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)


/-- A witness cover by finitely many failure types yields one failure
type on a fixed fraction of disjoint physical clipped triples. Four
types suffice for the three local exceptions and the plane defect. -/
theorem exists_disjoint_clippedTripleCells_of_same_type
    {types : ℕ} (htypes : 0 < types) (ambient : Finset (Site d)) (origin : Site d)
    {B : ℕ} (hB : 0 < B) (witness : Finset (Site d))
    (fails : Fin types → Site d → Prop)
    (cover : ∀ x ∈ witness, ∃ i, fails i x) :
    ∃ i : Fin types, ∃ selected ⊆ witness,
      witness.card ≤ (types*3^d)*selected.card ∧
      (∀ x ∈ selected, fails i x) ∧
      Set.Pairwise (selected : Set (Site d)) fun a b =>
        Disjoint (clippedTripleCell ambient origin B a) (clippedTripleCell ambient origin B b) := by
  classical
  let label (x : Site d) : Fin types :=
    if hx : x ∈ witness then (cover x hx).choose else ⟨0,htypes⟩
  let group (i : Fin types) := witness.filter fun x => label x = i
  haveI : Nonempty (Fin types) := ⟨⟨0,htypes⟩⟩
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin types))
    (fun i => (group i).card) Finset.univ_nonempty
  have htype : witness.card ≤ types*(group i).card := by
    calc
      _ = ∑ j, (group j).card := by
        simpa [group] using
          (Finset.sum_card_fiberwise_eq_card_filter witness Finset.univ label).symm
      _ ≤ ∑ _ : Fin types, (group i).card := Finset.sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp
  obtain ⟨S,hS,hcount,hdis⟩ := exists_disjoint_clippedTripleCells ambient origin hB (group i)
  refine ⟨i,S,hS.trans (Finset.filter_subset _ _),?_,?_,hdis⟩
  · simpa [mul_assoc] using htype.trans (Nat.mul_le_mul_left types hcount)
  · intro x hx
    obtain ⟨hxw,hxi⟩ := Finset.mem_filter.mp (hS hx)
    have hh : fails (label x) x := by
      simpa only [label,dite_eq_left hxw] using (cover x hxw).choose_spec
    exact hxi ▸ hh


/-- Select one failure type on disjoint *original* triples. This
also keeps the physical exterior endpoints used by spacing tests
disjoint, even when the original observation box clips the triples. -/
theorem exists_disjoint_originalTripleCells_of_same_type
    {types : ℕ} (htypes : 0 < types) (origin : Site d)
    {B : ℕ} (hB : 0 < B) (witness : Finset (Site d))
    (fails : Fin types → Site d → Prop)
    (cover : ∀ x ∈ witness, ∃ i, fails i x) :
    ∃ i : Fin types, ∃ selected ⊆ witness,
      witness.card ≤ (types*3^d)*selected.card ∧
      (∀ x ∈ selected, fails i x) ∧
      Set.Pairwise (selected : Set (Site d)) fun a b =>
        Disjoint (cellSites (fun i => origin i+(B:ℤ)*(a i-1)) (3*B))
          (cellSites (fun i => origin i+(B:ℤ)*(b i-1)) (3*B)) := by
  let triple (a : Site d) := cellSites (fun i => origin i+(B:ℤ)*(a i-1)) (3*B)
  let ambient := witness.biUnion triple
  obtain ⟨i,S,hS,hcard,hfail,hdis⟩ :=
    exists_disjoint_clippedTripleCells_of_same_type htypes ambient origin hB witness fails cover
  refine ⟨i,S,hS,hcard,hfail,?_⟩
  intro a ha b hb hne
  have he (j : Site d) (hj : j ∈ S) : clippedTripleCell ambient origin B j = triple j := by
    change triple j ∩ ambient = triple j
    exact Finset.inter_eq_left.mpr fun x hx => Finset.mem_biUnion.mpr ⟨j,hS hj,hx⟩
  simpa only [he a ha,he b hb] using hdis ha hb hne


end LorentzMirror.Retention
