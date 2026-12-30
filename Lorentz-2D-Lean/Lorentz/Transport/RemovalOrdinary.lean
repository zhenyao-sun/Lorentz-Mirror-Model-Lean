module

public import Lorentz.Transport.RemovalSplice
public import Lorentz.Transport.ContactEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

/-- Use trial labels on surviving active vertices and terminal leaves.
The coarse grid labels stay fixed during this trial. -/
noncomputable def removalTrialLabel (x : Active inside active)
    (u : LabelVertex inside active → ℝ) (δ : RemainingVertex x → ℝ) :
    LabelVertex inside (active.erase x.val) → ℝ
  | .inl v => u (.inl (removalVertexEquiv x v).val) + δ (removalVertexEquiv x v)
  | .inr p => u (.inr p)

private theorem ordinaryEnergy_eq_half_end_sum (ω : Config) (u : LabelVertex inside active → ℝ) :
    (∑ e : Wires inside active ω, stepSq ω u e) =
      (∑ a : WireEnd inside active, (u (.inl (endVertex a)) - u (.inl (endVertex (a.other ω))))^2) / 2 := by
  rw [← (endEquiv ω).sum_comp (fun a ↦ (u (.inl (endVertex a)) -
    u (.inl (endVertex (a.other ω)))) ^ 2), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hrev (e : Wires inside active ω) (b : Bool) :
      (endEquiv ω (e,b)).other ω = endEquiv ω (e,!b) := (endEquiv_reverse ω _).symm
  simp only [hrev, Bool.not_true, Bool.not_false]
  change _ = (∑ e : Wires inside active ω, (
    (u (.inl (headVertex ω e)) - u (.inl (tailVertex ω e))) ^ 2 +
      (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))) ^ 2)) / 2
  have hs (e : Wires inside active ω) :
      (u (.inl (headVertex ω e)) - u (.inl (tailVertex ω e))) ^ 2 = stepSq ω u e := by
    unfold stepSq
    ring
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  change _ = ((∑ e : Wires inside active ω, stepSq ω u e) +
    (∑ e : Wires inside active ω, stepSq ω u e)) / 2
  ring

abbrev RemovalSurvivingEnd (inside active : Finset Vertex) (x : Active inside active) :=
  {a : WireEnd inside active // a.dart.tail ≠ x.val}

noncomputable def removalOuterSpoke (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x) :
    Fin 4 ↪ RemovalSurvivingEnd inside active x where
  toFun i := ⟨(activeEnd x (directionIndex i)).other ω,removalSpokeEnd_survives ω x i (hloop i)⟩
  inj' := by
    intro i j h
    have he := congrArg Subtype.val h
    have h' := congrArg (fun a : WireEnd inside active ↦ (a.other ω).dart.direction) he
    simp only [WireEnd.other_other, activeEnd] at h'
    exact directionIndex.injective h'

theorem removalOuterSpoke_range (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x) :
    Finset.univ.map (removalOuterSpoke ω x hloop) =
      Finset.univ.filter (fun a : RemovalSurvivingEnd inside active x ↦ (a.val.other ω).dart.tail = x.val) := by
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    change (((activeEnd x (directionIndex i)).other ω).other ω).dart.tail = x.val
    rw [WireEnd.other_other]
    rfl
  · intro ha
    let i := directionIndex.symm (a.val.other ω).dart.direction
    have hdir : directionIndex i = (a.val.other ω).dart.direction := directionIndex.apply_symm_apply _
    have he : activeEnd x (directionIndex i) = a.val.other ω :=
      WireEnd.dart_injective (Dart.ext ha.symm hdir)
    refine ⟨i,Subtype.ext ?_⟩
    change (activeEnd x (directionIndex i)).other ω = a.val
    rw [he, WireEnd.other_other]

abbrev RemovalCommonEnd (ω : Config) (x : Active inside active) :=
  {a : RemovalSurvivingEnd inside active x // (a.val.other ω).dart.tail ≠ x.val}

noncomputable def remainingIncidenceEquiv (ω : Config) (x : Active inside active) :
    Incidence (RemainingWire ω x) ≃ RemovalCommonEnd ω x :=
  Equiv.ofBijective (fun i ↦ by
    let dart := (i.1.val,i.2)
    have hdepart : (exterior ω).depart dart ≠ .inl x := by
      rcases i with ⟨⟨e,h⟩,b⟩
      cases b
      · exact h.1
      · exact h.2
    have harrive : (exterior ω).arrive dart ≠ .inl x := by
      rcases i with ⟨⟨e,h⟩,b⟩
      cases b
      · exact h.2
      · exact h.1
    have hd : (endEquiv ω dart).dart.tail ≠ x.val := by
      rwa [depart_exterior, ne_eq, endVertex_eq_inl_iff] at hdepart
    have ha : ((endEquiv ω dart).other ω).dart.tail ≠ x.val := by
      rwa [arrive_exterior, ne_eq, endVertex_eq_inl_iff] at harrive
    exact ⟨⟨endEquiv ω dart,hd⟩,ha⟩) (by
      constructor
      · intro i j h
        have he := (endEquiv ω).injective (congrArg (fun a : RemovalCommonEnd ω x ↦ a.val.val) h)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
          (congrArg (Prod.snd : Incidence (Wires inside active ω) → Bool) he)
      · intro a
        obtain ⟨⟨e,b⟩,hd⟩ := (endEquiv ω).surjective a.val.val
        have ht : (exterior ω).depart (e,b) ≠ .inl x := by
          rw [depart_exterior, hd, ne_eq, endVertex_eq_inl_iff]
          exact a.val.property
        have hh : (exterior ω).arrive (e,b) ≠ .inl x := by
          rw [arrive_exterior, hd, ne_eq, endVertex_eq_inl_iff]
          exact a.property
        have h : (exterior ω).tail e ≠ .inl x ∧ (exterior ω).head e ≠ .inl x := by
          cases b
          · exact ⟨ht,hh⟩
          · exact ⟨hh,ht⟩
        exact ⟨⟨⟨e,h⟩,b⟩, Subtype.ext (Subtype.ext hd)⟩)

private theorem removalWire_end_other_of_agree (ω : Config) (x : Active inside active)
    (p : Fin 3) (a : WireEnd inside active) :
    a.other (switch ω x.val (pairingColor p)) = a.other ω := by
  apply other_agree_inactive
  intro y hy
  have hne : y ≠ x.val := by
    intro he
    exact (Finset.mem_sdiff.mp hy).2 (he.symm ▸ (Finset.mem_inter.mp x.property).2)
  exact switch_eq_of_ne ω x.val y _ hne

set_option maxHeartbeats 450000 in
/-- The ordinary energy of the actual nonloop removal trial is the
full surviving ordinary network plus the two new paired edges. -/
theorem removalTrial_ordinary_eq (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (p : Fin 3) (u : LabelVertex inside active → ℝ) (δ : RemainingVertex x → ℝ) :
    let η := switch ω x.val (pairingColor p)
    let v := removalTrialLabel x u δ
    let w (z : RemainingVertex x) := u (.inl z.val) + δ z
    let root (i : Fin 4) : RemainingVertex x := ⟨(exterior ω).arrive (spoke ω x i),hloop i⟩
    (∑ e : Wires inside (active.erase x.val) η, stepSq η v e) =
      (∑ e : RemainingWire ω x, (removedExterior ω x).wireSq w e) +
        pairedEnergy (w ∘ root) p := by
  intro η v w root
  let A := RemovalSurvivingEnd inside active x
  let back := (removalWireEndEquiv x).symm
  let term (a : A) := ((v (.inl (endVertex (back a))) - v (.inl (endVertex ((back a).other η))))^2)
  rw [ordinaryEnergy_eq_half_end_sum η v, ← back.sum_comp]
  change (∑ a : A, term a) / 2 = _
  let C : Finset A := Finset.univ.filter (fun a : A ↦ (a.val.other ω).dart.tail ≠ x.val)
  let B : Finset A := Finset.univ.filter (fun a : A ↦ (a.val.other ω).dart.tail = x.val)
  have hpartition : C.disjUnion B (by simp [C,B,Finset.disjoint_filter]) = Finset.univ := by
    ext a
    simp only [C,B,Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjUnion, iff_true]
    exact em' _
  rw [← hpartition, Finset.sum_disjUnion]
  have hcommon : (∑ a ∈ C, term a) = 2 * ∑ e : RemainingWire ω x, (removedExterior ω x).wireSq w e := by
    simp only [C, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rw [← (remainingIncidenceEquiv ω x).sum_comp (fun a ↦ term a.val)]
    rw [Fintype.sum_prod_type]
    have hh (i : Incidence (RemainingWire ω x)) :
        term (remainingIncidenceEquiv ω x i).val =
          (w ((removedExterior ω x).depart i) - w ((removedExterior ω x).arrive i))^2 := by
      let a := (remainingIncidenceEquiv ω x i).val
      have h₁ : (removalVertexEquiv x (endVertex (back a))).val = (exterior ω).depart (i.1.val,i.2) := by
        rw [depart_exterior]
        exact removalVertexEquiv_endVertex x a.val a.property
      have h₂ : (removalVertexEquiv x (endVertex ((back a).other η))).val =
          (exterior ω).arrive (i.1.val,i.2) := by
        have hs : (a.val.lastDart η).head ≠ x.val := by
          change (a.val.other η).dart.tail ≠ x.val
          rw [removalWire_end_other_of_agree ω x p]
          exact (remainingIncidenceEquiv ω x i).property
        rw [arrive_exterior]
        change (removalVertexEquiv x
          (endVertex ((survivingWireEnd x.val a.val a.property).other η))).val = _
        rw [survivingWireEnd_other_eq η _ (Finset.mem_inter.mp x.property).1 a.val a.property hs]
        exact (removalVertexEquiv_endVertex x (a.val.other η) hs).trans
          (congrArg endVertex (removalWire_end_other_of_agree ω x p a.val))
      have hh₁ : removalVertexEquiv x (endVertex (back a)) = (removedExterior ω x).depart i :=
        Subtype.ext (by rcases i with ⟨e,b⟩; cases b <;> exact h₁)
      have hh₂ : removalVertexEquiv x (endVertex ((back a).other η)) = (removedExterior ω x).arrive i :=
        Subtype.ext (by rcases i with ⟨e,b⟩; cases b <;> exact h₂)
      change (_ + _ - (_ + _)) ^ 2 = _
      rw [hh₁, hh₂]
    simp only [Fintype.sum_bool, hh]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change (w ((removedExterior ω x).head e) - w ((removedExterior ω x).tail e))^2 +
      (w ((removedExterior ω x).tail e) - w ((removedExterior ω x).head e))^2 = _
    unfold Exterior.wireSq
    ring
  have hpaired : (∑ a ∈ B, term a) = 2 * pairedEnergy (w ∘ root) p := by
    rw [show B = Finset.univ.map (removalOuterSpoke ω x hloop) from
      (removalOuterSpoke_range ω x hloop).symm, Finset.sum_map, pairedEnergy]
    have hterm (i : Fin 4) :
        term (removalOuterSpoke ω x hloop i) = (w (root i) - w (root (partner p i))) ^ 2 := by
      have hxroot (j : Fin 4) :
          removalVertexEquiv x (endVertex (back (removalOuterSpoke ω x hloop j))) = root j := by
        apply Subtype.ext
        rw [show (root j).val = (exterior ω).arrive (spoke ω x j) from rfl,
          arrive_exterior, spoke, Equiv.apply_symm_apply]
        exact removalVertexEquiv_endVertex x (removalOuterSpoke ω x hloop j).val
          (removalOuterSpoke ω x hloop j).property
      have hs : (back (removalOuterSpoke ω x hloop i)).other η =
          back (removalOuterSpoke ω x hloop (partner p i)) :=
        removalSpoke_other_pair ω x hloop p i
      unfold term
      rw [hs]
      change (_ + _ - (_ + _)) ^ 2 = _
      rw [hxroot i,hxroot (partner p i)]
    simp only [hterm, Function.comp_apply]
    ring
  rw [hcommon,hpaired]
  ring

theorem exists_spoke_of_depart (ω : Config) (x : Active inside active)
    (d : Incidence (Wires inside active ω)) (hd : (exterior ω).depart d = .inl x) :
    ∃ i : Fin 4, spoke ω x i = d := by
  let a := endEquiv ω d
  let i := directionIndex.symm a.dart.direction
  refine ⟨i, (endEquiv ω).injective ?_⟩
  have ht : a.dart.tail = x.val := by
    rwa [depart_exterior, endVertex_eq_inl_iff] at hd
  rw [spoke, Equiv.apply_symm_apply]
  exact WireEnd.dart_injective (Dart.ext ht.symm (directionIndex.apply_symm_apply _))

/-- Before a nonloop removal, each deleted wire contributes exactly
one port square. Wires away from the removed vertex keep both names. -/
theorem removalOriginal_ordinary_eq (ω : Config) (x : Active inside active)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (u : LabelVertex inside active → ℝ) :
    (∑ e : Wires inside active ω, stepSq ω u e) =
      (∑ e : RemainingWire ω x, (removedExterior ω x).wireSq (fun v ↦ u (.inl v.val)) e) +
      ∑ i : Fin 4, (u (.inl ((exterior ω).arrive (spoke ω x i))) - u (.inl (.inl x))) ^ 2 := by
  let A : Finset (Wires inside active ω) := Finset.univ.filter (fun e ↦
    (exterior ω).tail e ≠ .inl x ∧ (exterior ω).head e ≠ .inl x)
  let B := Finset.univ.map ⟨fun i ↦ (spoke ω x i).1, spoke_wire_injective ω x hloop⟩
  have hB (e : Wires inside active ω) : e ∈ B ↔
      (exterior ω).tail e = .inl x ∨ (exterior ω).head e = .inl x := by
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i,rfl⟩
      have h := depart_spoke ω x i
      cases hside : (spoke ω x i).2
      · exact Or.inl (by simpa only [Exterior.depart, hside, ite_false, Bool.false_eq_true] using h)
      · exact Or.inr (by simpa only [Exterior.depart, hside, ite_true] using h)
    · rintro (h | h)
      · obtain ⟨i,hi⟩ := exists_spoke_of_depart ω x (e,false) h
        exact ⟨i,congrArg Prod.fst hi⟩
      · obtain ⟨i,hi⟩ := exists_spoke_of_depart ω x (e,true) h
        exact ⟨i,congrArg Prod.fst hi⟩
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hbe
    exact (hB e).mp hbe |>.elim (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2
  have huniv : A.disjUnion B hAB = Finset.univ := by
    ext e
    simp only [Finset.mem_disjUnion, A, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hB]
    tauto
  rw [← huniv, Finset.sum_disjUnion]
  congr 1
  · simp only [A, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rfl
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have h : stepSq ω u (spoke ω x i).1 =
        (u (.inl ((exterior ω).arrive (spoke ω x i))) -
          u (.inl ((exterior ω).depart (spoke ω x i)))) ^ 2 := by
      rcases spoke ω x i with ⟨e,b⟩
      cases b
      · change (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))) ^ 2 =
          (u (.inl (headVertex ω e)) - u (.inl (tailVertex ω e))) ^ 2
        ring
      · rfl
    rw [depart_spoke] at h
    exact h

private theorem activeStar_eq_sum_at_old_ends (ω : Config) (u : LabelVertex inside active → ℝ)
    (x : Active inside active) :
    activeStar ω u x = ∑ a ∈ (Finset.univ : Finset (WireEnd inside active)).filter
      (fun a ↦ a.dart.tail = x.val),
        (u (.inl (endVertex a)) - u (.inl (endVertex (a.other ω)))) ^ 2 := by
  classical
  rw [Finset.sum_filter, ← (endEquiv ω).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← endEquiv_reverse]
  unfold activeStar
  apply Finset.sum_congr rfl
  intro e _
  have ht : (endEquiv ω (e,false)).dart.tail = x.val ↔ tailVertex ω e = .inl x :=
    (endVertex_eq_inl_iff _ _).symm
  have hh : (endEquiv ω (e,true)).dart.tail = x.val ↔ headVertex ω e = .inl x :=
    (endVertex_eq_inl_iff _ _).symm
  by_cases a : tailVertex ω e = .inl x <;>
    by_cases b : headVertex ω e = .inl x <;>
    simp only [ht,hh,a,b,ite_true,ite_false,Exterior.reverseDart,Bool.not_true,Bool.not_false,
      show endVertex (endEquiv ω (e,false)) = tailVertex ω e from rfl,
      show endVertex (endEquiv ω (e,true)) = headVertex ω e from rfl, stepSq] <;> ring

set_option maxHeartbeats 600000 in
/-- Keeping all surviving labels fixed costs at most the removed star,
even when the sampled switch traverses a self-loop. Only the ends of
changed stopped wires enter the comparison. -/
theorem removalTrial_ordinary_shiftZero_le (ω : Config) (x : Active inside active) (p : Fin 3)
    (u : LabelVertex inside active → ℝ) :
    let η := switch ω x.val (pairingColor p)
    let trial := removalTrialLabel x u (fun _ ↦ 0)
    (∑ e : Wires inside (active.erase x.val) η, stepSq η trial e) -
      (∑ e : Wires inside active ω, stepSq ω u e) ≤ activeStar ω u x := by
  classical
  intro η trial
  let A := RemovalSurvivingEnd inside active x
  let E := removalWireEndEquiv x
  let old (z : WireEnd inside active) := u (.inl (endVertex z))
  let q (z : WireEnd inside active) := (old z - old (z.other ω))^2
  let B : Finset A := Finset.univ.filter fun a ↦ (a.val.other ω).dart.tail = x.val
  let C : Finset A := Finset.univ.filter fun a ↦ (a.val.other ω).dart.tail ≠ x.val
  let next (a : A) : A := E ((E.symm a).other η)
  have hn (a : A) : next (next a) = a := by
    simp only [next,Equiv.symm_apply_apply, WireEnd.other_other,Equiv.apply_symm_apply]
  have hnextC (a : A) (ha : a ∈ C) : (next a).val = a.val.other ω := by
    have hah := (Finset.mem_filter.mp ha).2
    have hread := removalWire_end_other_of_agree ω x p a.val
    change a.val.other η = a.val.other ω at hread
    have hn' : (a.val.lastDart η).head ≠ x.val := by
      change (a.val.other η).dart.tail ≠ x.val
      simpa only [hread] using hah
    have horig : (E.symm a).other η = survivingWireEnd x.val (a.val.other η) hn' :=
      survivingWireEnd_other_eq η _ (Finset.mem_inter.mp x.property).1 a.val a.property hn'
    unfold next
    rw [horig]
    change a.val.other η = a.val.other ω
    exact hread
  have hnextB (a : A) (ha : a ∈ B) : next a ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra he
    have hc : next a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    have hb := hnextC (next a) hc
    rw [hn] at hb
    have he := congrArg (fun z : WireEnd inside active ↦ z.other ω) hb
    rw [WireEnd.other_other] at he
    exact (next a).property (he ▸ (Finset.mem_filter.mp ha).2)
  let trialQ (a : A) := (old a.val - old (next a).val)^2
  have htrialLabel (a : A) : trial (.inl (endVertex (E.symm a))) = old a.val := by
    change u (.inl (removalVertexEquiv x (endVertex (survivingWireEnd x.val a.val a.property))).val) + 0 = _
    rw [removalVertexEquiv_endVertex x a.val a.property,add_zero]
  have htrial :
      (∑ e : Wires inside (active.erase x.val) η, stepSq η trial e) =
        ((∑ a ∈ C, q a.val) + ∑ a ∈ B, trialQ a) / 2 := by
    rw [ordinaryEnergy_eq_half_end_sum η trial, ← E.symm.sum_comp]
    have hQ (a : A) :
        (trial (.inl (endVertex (E.symm a))) - trial (.inl (endVertex ((E.symm a).other η))))^2 =
          trialQ a := by
      have hh := htrialLabel (next a)
      simp only [next,Equiv.symm_apply_apply] at hh
      rw [htrialLabel a,hh]
    simp only [hQ]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset A))
      (p := fun a ↦ (a.val.other ω).dart.tail ≠ x.val) (f := trialQ)]
    simp only [not_not]
    congr 2
    apply Finset.sum_congr rfl
    intro a ha
    unfold trialQ q
    rw [hnextC a ha]
  let embed : A ↪ WireEnd inside active := Function.Embedding.subtype _
  let other : A ↪ WireEnd inside active :=
    embed.trans ⟨fun z ↦ z.other ω, fun a b h ↦ by
      have he := congrArg (fun z : WireEnd inside active ↦ z.other ω) h
      simpa only [WireEnd.other_other] using he⟩
  let U := (Finset.univ : Finset A).map embed
  let V := B.map other
  have hV (z : WireEnd inside active) (hz : z ∈ V) : z.dart.tail = x.val := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact (Finset.mem_filter.mp ha).2
  have hUV : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun z hu hv ↦ ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hu
    exact a.property (hV _ hv)
  have hotherQ (a : A) : q (other a) = q a.val := by
    change (old (a.val.other ω) - old ((a.val.other ω).other ω))^2 = q a.val
    rw [WireEnd.other_other]
    unfold q
    ring
  have hold :
      (∑ a ∈ C, q a.val) + 2*(∑ a ∈ B, q a.val) ≤ ∑ a : WireEnd inside active, q a := by
    have hcover := Finset.sum_le_sum_of_subset_of_nonneg (f := q)
      (Finset.subset_univ (U.disjUnion V hUV)) (fun z _ _ ↦ sq_nonneg _)
    rw [Finset.sum_disjUnion,Finset.sum_map,Finset.sum_map] at hcover
    simp only [hotherQ] at hcover
    change (∑ a : A, q a.val) + ∑ a ∈ B, q a.val ≤ _ at hcover
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset A))
      (p := fun a ↦ (a.val.other ω).dart.tail ≠ x.val) (f := fun a ↦ q a.val)] at hcover
    simp only [not_not] at hcover
    change (∑ a ∈ C, q a.val) + (∑ a ∈ B, q a.val) + (∑ a ∈ B, q a.val) ≤ _ at hcover
    linarith only [hcover]
  have hStar : (∑ a ∈ B, q a.val) ≤ activeStar ω u x := by
    rw [activeStar_eq_sum_at_old_ends]
    have hsub : V ⊆ (Finset.univ : Finset (WireEnd inside active)).filter
        (fun a ↦ a.dart.tail = x.val) :=
      fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV z hz⟩
    have he := Finset.sum_le_sum_of_subset_of_nonneg (f := q) hsub (fun z _ _ ↦ sq_nonneg _)
    simpa only [V,Finset.sum_map,hotherQ] using he
  let t := u (.inl (.inl x))
  have hqB (a : A) (ha : a ∈ B) : q a.val = (old a.val - t)^2 := by
    have he : endVertex (a.val.other ω) = .inl x := (endVertex_eq_inl_iff _ _).mpr (Finset.mem_filter.mp ha).2
    unfold q old t
    rw [he]
  have hquad (a : A) (ha : a ∈ B) : trialQ a ≤ 2*(q a.val + q (next a).val) := by
    rw [hqB a ha,hqB _ (hnextB a ha)]
    unfold trialQ
    nlinarith only [sq_nonneg (old a.val + old (next a).val - 2*t)]
  have hperm : (∑ a ∈ B, q (next a).val) = ∑ a ∈ B, q a.val := by
    apply Finset.sum_bij (fun a _ ↦ next a) hnextB
    · intro a _ b _ h
      exact (hn a).symm.trans ((congrArg next h).trans (hn b))
    · intro a ha
      exact ⟨next a,hnextB a ha,hn a⟩
    · intro _ _
      rfl
  have hnew : (∑ a ∈ B, trialQ a) ≤ 4 * ∑ a ∈ B, q a.val := by
    calc
      _ ≤ ∑ a ∈ B, 2*(q a.val + q (next a).val) := Finset.sum_le_sum hquad
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,hperm]; ring
  rw [htrial,ordinaryEnergy_eq_half_end_sum]
  change ((∑ a ∈ C, q a.val) + ∑ a ∈ B, trialQ a)/2 -
      (∑ a : WireEnd inside active, q a)/2 ≤ _
  linarith only [hnew,hold,hStar]

end Lorentz.Transport
