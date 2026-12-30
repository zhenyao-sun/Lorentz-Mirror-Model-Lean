module

public import Lorentz.NominationRouteMarginal
public import Lorentz.NomineeSupportGeometry
public import Lorentz.SupportProbability

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery Lorentz.Exposure MeasureTheory
open scoped ENNReal

/-- The eight directed names of bonds incident to a nominated vertex. -/
def nomineePort (x : Vertex) (p : Direction × Bool) : Dart :=
  if p.2 then (⟨x,p.1⟩ : Dart).reverse else ⟨x,p.1⟩

theorem exists_nomineePort (x : Vertex) (d : Dart) (h : d.tail = x ∨ d.head = x) :
    ∃ p, d = nomineePort x p := by
  rcases h with h | h
  · exact ⟨(d.direction,false),Dart.ext h rfl⟩
  · refine ⟨(d.reverse.direction,true),?_⟩
    have he : d.reverse = ⟨x,d.reverse.direction⟩ := Dart.ext h rfl
    exact (Dart.reverse_reverse d).symm.trans (congrArg Dart.reverse he)

noncomputable def nomineeAtLineCandidates (inside : Finset Vertex)
    (out : Config) (x y : Vertex) : Finset Config := by
  classical
  exact Finset.univ.biUnion fun p : (Direction × Bool) × (Direction × Bool) ↦
    taggedArcCandidatesAtLine inside out (nomineePort x p.1) (nomineePort y p.2) ∪
      circuitCandidatesAtLine inside out (nomineePort x p.1)

theorem nomineeAtLineCandidates_card_le (inside : Finset Vertex)
    (out : Config) (x y : Vertex) : (nomineeAtLineCandidates inside out x y).card ≤ 768 := by
  classical
  unfold nomineeAtLineCandidates
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p : (Direction × Bool) × (Direction × Bool), 12 := by
      apply Finset.sum_le_sum
      intro p _
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (taggedArcCandidatesAtLine_card_le _ _ _ _) (circuitCandidatesAtLine_card_le _ _ _))
    _ = _ := by norm_num [Fintype.card_prod,show Fintype.card Direction = 4 by decide]

theorem mem_nomineeAtLineCandidates {inside : Finset Vertex} {old out : Config}
    {x y : Vertex} {a b : Dart} (ha : a.tail = x ∨ a.head = x) (hb : b.tail = y ∨ b.head = y)
    (h : old ∈ taggedArcCandidatesAtLine inside out a b ∨
      old ∈ circuitCandidatesAtLine inside out a) :
    old ∈ nomineeAtLineCandidates inside out x y := by
  classical
  obtain ⟨p,hp⟩ := exists_nomineePort x a ha
  obtain ⟨r,hr⟩ := exists_nomineePort y b hb
  exact Finset.mem_biUnion.mpr ⟨(p,r),Finset.mem_univ _,Finset.mem_union.mpr (hp ▸ hr ▸ h)⟩

/-- The catalog can include all rotations and both orders of the recorded
marks. Its inverse count depends on the sizes of the catalog and the port
sets. The nominated location ranges over all tile sites at no extra cost. -/
noncomputable def nomineeCatalogCandidates {Line : Type*}
    (lines : Finset Line) (inside : Line → Finset Vertex)
    (orient undo : Line → Config → Config) (marks : Line → Vertex → Vertex → Vertex × Vertex)
    (out : Config) (x y : Vertex) : Finset Config := by
  classical
  exact lines.biUnion fun L ↦
    let p := marks L x y
    (nomineeAtLineCandidates (inside L) (orient L out) p.1 p.2).image (undo L)

theorem nomineeCatalogCandidates_card_le {Line : Type*}
    (lines : Finset Line) (inside : Line → Finset Vertex)
    (orient undo : Line → Config → Config) (marks : Line → Vertex → Vertex → Vertex × Vertex)
    (out : Config) (x y : Vertex) :
    (nomineeCatalogCandidates lines inside orient undo marks out x y).card ≤ 768 * lines.card := by
  classical
  unfold nomineeCatalogCandidates
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _L ∈ lines, 768 := Finset.sum_le_sum fun L _ ↦
      Finset.card_image_le.trans (nomineeAtLineCandidates_card_le _ _ _ _)
    _ = _ := by simp [mul_comm]

/-- Count all marked-route changes in the exact marginal nomination law.
A different switch vertex would change a different coordinate of the
same old filling, so the inverse fields also recover the change sites. -/
theorem nominated_catalog_route_weight {ι Line : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior f) y) ≤ 1)
    (observed : Finset ι) (E F : Finset ((sites → Pairing) × (observed → Option Vertex)))
    (loc₁ loc₂ : (observed → Option Vertex) → Vertex)
    (lines : Finset Line) (inside : Line → Finset Vertex)
    (orient undo : Line → Config → Config) (marks : Line → Vertex → Vertex → Vertex × Vertex)
    (changes : E → Finset sites)
    (output : (a : E) → changes a → (sites → Pairing) × (observed → Option Vertex))
    (m : ℕ) (hCount : ∀ a, m ≤ (changes a).card)
    (hOut : ∀ a z, output a z ∈ F)
    (hRec : ∀ a z, a.val.2 = (output a z).2)
    (hAvoid : ∀ (a : E) (z : changes a) (i : observed), z.val.val ∉ (tile i.val).sites)
    (hAgree : ∀ a z v, v ≠ z.val.val → fill sites exterior a.val.1 v =
      fill sites exterior (output a z).1 v)
    (hDiff : ∀ a z, fill sites exterior a.val.1 z.val.val ≠ fill sites exterior (output a z).1 z.val.val)
    (hInverse : ∀ a z, fill sites exterior a.val.1 ∈
      nomineeCatalogCandidates lines inside orient undo marks (fill sites exterior (output a z).1)
         (loc₁ (output a z).2) (loc₂ (output a z).2)) :
    (m : ℝ≥0∞) * finiteExposureLaw sites exterior tile q hq c hcap
      {w | (w.1,fun i : observed ↦ w.2.1 i.val) ∈ E} ≤
        ((768 * lines.card : ℕ) : ℝ≥0∞) * finiteEnergy q := by
  classical
  refine finiteExposureLaw_route_count sites exterior tile q hq c hcap observed E F changes output
    m _ hCount hOut hRec hAvoid hAgree ?_
  intro o ho
  let pairs := E.attach.sigma changes
  let fiber := pairs.attach.filter fun a ↦ ∃ h, output a.val.1 ⟨a.val.2,h⟩ = o
  let C := nomineeCatalogCandidates lines inside orient undo marks
    (fill sites exterior o.1) (loc₁ o.2) (loc₂ o.2)
  have hmap (a : pairs) (ha : a ∈ fiber) : fill sites exterior a.val.1.val.1 ∈ C := by
    obtain ⟨_,h,he⟩ := Finset.mem_filter.mp ha
    simpa only [C,he] using hInverse a.val.1 ⟨a.val.2,h⟩
  have hinj : Set.InjOn (fun a : pairs ↦ fill sites exterior a.val.1.val.1) fiber := by
    intro a ha b hb he
    obtain ⟨_,haM,haO⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hbM,hbO⟩ := Finset.mem_filter.mp hb
    let za : changes a.val.1 := ⟨a.val.2,haM⟩
    let zb : changes b.val.1 := ⟨b.val.2,hbM⟩
    have hfill : a.val.1.val.1 = b.val.1.val.1 := by
      funext s
      simpa [fill,s.property] using congrFun he s.val
    have hrec : a.val.1.val.2 = b.val.1.val.2 := by
      calc
        _ = (output a.val.1 za).2 := hRec _ _
        _ = o.2 := congrArg Prod.snd haO
        _ = (output b.val.1 zb).2 := (congrArg Prod.snd hbO).symm
        _ = _ := (hRec _ _).symm
    have hvertex : a.val.2 = b.val.2 := by
      by_contra! hn
      have hne : za.val.val ≠ zb.val.val := fun hz ↦ hn (Subtype.ext hz)
      have haD := hDiff a.val.1 za
      have hbA := hAgree b.val.1 zb za.val.val hne
      rw [haO] at haD
      rw [hbO] at hbA
      exact haD ((congrFun he za.val.val).trans hbA)
    have hinput : a.val.1 = b.val.1 := Subtype.ext (Prod.ext hfill hrec)
    exact Subtype.ext (Sigma.ext hinput (heq_of_eq hvertex))
  exact (Finset.card_le_card_of_injOn _ hmap hinj).trans
    (nomineeCatalogCandidates_card_le lines inside orient undo marks _ _ _)

/-- Apply the marginal count directly to the concrete switch certificates.
The output record keeps the input nominations and only its physical
filling is changed. -/
theorem nominated_catalog_weight_of_switches {ι Line : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior f) y) ≤ 1)
    (observed : Finset ι) (E : Finset ((sites → Pairing) × (observed → Option Vertex)))
    (loc₁ loc₂ : (observed → Option Vertex) → Vertex)
    (lines : Finset Line) (inside : Line → Finset Vertex)
    (orient undo : Line → Config → Config) (marks : Line → Vertex → Vertex → Vertex × Vertex)
    (m : ℕ)
    (hSwitch : ∀ a : E,
      let old := fill sites exterior a.val.1
      ∃ C : Finset sites, m ≤ C.card ∧ ∀ z ∈ C,
        (∀ i : observed, z.val ∉ (tile i.val).sites) ∧
        ∃ p : Pairing, p ≠ old z.val ∧ old ∈ nomineeCatalogCandidates lines inside orient undo marks
          (switch old z.val p) (loc₁ a.val.2) (loc₂ a.val.2)) :
    (m : ℝ≥0∞) * finiteExposureLaw sites exterior tile q hq c hcap
      {w | (w.1,fun i : observed ↦ w.2.1 i.val) ∈ E} ≤
        ((768 * lines.card : ℕ) : ℝ≥0∞) * finiteEnergy q := by
  classical
  choose C hCard hCert using hSwitch
  have hx (a : E) (z : C a) := (hCert a z.val z.property).2
  choose pairing hP hInv using hx
  let old (a : E) := fill sites exterior a.val.1
  let after (a : E) (z : C a) := switch (old a) z.val.val (pairing a z)
  let out (a : E) (z : C a) :=
    ((fun i : sites ↦ after a z i.val),a.val.2)
  let F := (Finset.univ : Finset (sites → Pairing)) ×ˢ E.image Prod.snd
  have hFill (a : E) (z : C a) : fill sites exterior (out a z).1 = after a z := by
    funext v
    by_cases hv : v ∈ sites
    · simp [fill,hv,out]
    · simp only [fill,dite_eq_right hv,after,old]
      have hne : v ≠ z.val.val := fun he ↦ hv (he.symm ▸ z.val.property)
      rw [switch_eq_of_ne _ _ _ _ hne,fill_visible _ _ _ hv]
  refine nominated_catalog_route_weight sites exterior tile q hq c hcap observed E F loc₁ loc₂
    lines inside orient undo marks C out m hCard ?_ (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_
  · intro a z
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change a.val.2 ∈ E.image Prod.snd
    exact Finset.mem_image_of_mem Prod.snd a.property
  · exact fun a z ↦ (hCert a z.val z.property).1
  · intro a z v hv
    rw [hFill]
    exact (switch_eq_of_ne _ _ _ _ hv).symm
  · intro a z
    rw [hFill]
    simpa only [after,old,switch_at] using (hP a z).symm
  · intro a z
    rw [hFill]
    exact hInv a z

end Lorentz.Geometry
