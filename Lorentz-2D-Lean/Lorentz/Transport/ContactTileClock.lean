module

public import Lorentz.Transport.ContactRoute
public import Lorentz.Transport.SelectedContacts
public import Lorentz.Transport.ChosenRemovalLayout

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Surgery
open scoped Classical ENNReal

/-- The owner of a real contact is optional. Contacts outside all
nomination tiles read no startup lifetime. -/
noncomputable def contactTileOwner {ι : Type*} (tile : ι → NominationTile) (x : Vertex) : Option ι :=
  if h : ∃ i, x ∈ (tile i).sites then some (Classical.choose h) else none

theorem contactTileOwner_eq_some {ι : Type*} {tile : ι → NominationTile}
    (hd : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (x : Vertex) (i : ι) : contactTileOwner tile x = some i ↔ x ∈ (tile i).sites := by
  unfold contactTileOwner
  split
  · rename_i h
    simp only [Option.some.injEq]
    refine ⟨fun he ↦ he ▸ Classical.choose_spec h,fun hi ↦ ?_⟩
    by_contra! hn
    exact Finset.disjoint_left.mp (hd hn) (Classical.choose_spec h) hi
  · rename_i h
    exact ⟨fun hf ↦ by simp at hf,fun hx ↦ (h ⟨i,hx⟩).elim⟩

/-- Keep the actual protection test for contacts with a real tile and
automatically keep a contact that belongs to no nomination tile. -/
noncomputable def contactTilePotential {ι : Type*} (S : ℝ) (v : ι ⊕ ι → ℝ) (owner : Option ι) : Prop :=
  ∃ i, owner = some i ∧ S < v (.inl i)

theorem contactTilePotential_iff {ι : Type*} {tile : ι → NominationTile}
    (hd : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (S : ℝ) (v : ι ⊕ ι → ℝ) (x : Vertex) :
    contactTilePotential S v (contactTileOwner tile x) ↔ ∃ i, x ∈ (tile i).sites ∧ S < v (.inl i) := by
  simp_rw [contactTilePotential,contactTileOwner_eq_some hd]

/-- The simultaneous startup loss bound for optional contact owners.
No dummy coordinate is sampled for a contact outside the tiles. -/
theorem potentialOptionalContacts_all_units_tail
    {ι U I : Type*} [Fintype ι] [Fintype U] (fallback : ι)
    (contacts : U → Finset I) (owner : U → I → Option ι)
    (hne : ∀ u, (contacts u).Nonempty)
    (hdis : Pairwise fun u v ↦ Disjoint
      (((contacts u).filter fun i ↦ (owner u i).isSome).image (fun i ↦ (owner u i).getD fallback))
      (((contacts v).filter fun i ↦ (owner v i).isSome).image (fun i ↦ (owner v i).getD fallback)))
    {S : ℝ} (hS : 0 ≤ S) :
    clockLaw ι {v | ∀ u, (contacts u).card ≤
      2 * ((contacts u).filter fun i ↦ contactTilePotential S v (owner u i)).card} ≤
        (2 * ENNReal.ofReal (Real.exp (-S))) ^ Fintype.card U := by
  classical
  let C (u : U) := (contacts u).filter fun i ↦ (owner u i).isSome
  let O (u : U) (i : I) := (owner u i).getD fallback
  have he (u : U) (v : ι ⊕ ι → ℝ) :
      ((contacts u).filter fun i ↦ contactTilePotential S v (owner u i)).card =
        potentialContacts (C u) (O u) S v := by
    congr 1
    ext i
    simp only [C,O,Finset.mem_filter]
    cases owner u i <;> simp [contactTilePotential]
  by_cases hC : ∀ u, (C u).Nonempty
  · apply le_trans (measure_mono ?_) (potentialContacts_all_units_tail C O hC hdis hS)
    intro v hv u
    exact (Finset.card_filter_le _ _).trans ((he u v) ▸ hv u)
  · push Not at hC
    obtain ⟨u,hu⟩ := hC
    have hset : {v : ι ⊕ ι → ℝ | ∀ u, (contacts u).card ≤
        2 * ((contacts u).filter fun i ↦ contactTilePotential S v (owner u i)).card} = ∅ := by
      ext v
      refine ⟨fun hv ↦ ?_,fun h ↦ h.elim⟩
      have hh := hv u
      rw [he,hu,potentialContacts] at hh
      simp at hh
      exact ((hne u).ne_empty hh).elim
    rw [hset,measure_empty]
    exact bot_le

/-- The erased first contact is a vertex actually visited by its return.
It also lies on the inserted circuit before any clock is examined. -/
theorem transportFirstContact_mem {cut : Finset Vertex} {ω : Config} {tag : Dart}
    (stub : CutStub cut) (base : Arrival)
    (hbase : contactWith ((circuitTrace ω tag).map Dart.head).toFinset
      (indexedArrivals (stub.trace ω).dropLast) = some base) :
    base.dart ∈ (stub.trace ω).dropLast ∧ base.site ∈ ((circuitTrace ω tag).map Dart.head).toFinset := by
  have hkeep : base ∈ eraseCutTrace stub ω := List.mem_of_find?_eq_some hbase
  have hmem := (eraseCutTrace_sublist stub ω).subset hkeep
  have hsite := List.find?_some
    (p := fun x : Arrival ↦ decide (x.site ∈ ((circuitTrace ω tag).map Dart.head).toFinset)) hbase
  exact ⟨arrivals_mem_dart hmem,of_decide_eq_true hsite⟩

private theorem pointRadius_eq_dist (x y : Point) : pointRadius x y = dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  unfold pointRadius
  rw [abs_sub_comm y.1,abs_sub_comm y.2]

/-- The same physical nomination tile cannot own two erased contacts
from distinct supporting units. -/
theorem transportContact_owners_separated {ι : Type*} {tile : ι → NominationTile}
    (hdis : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (center : ι → Vertex) {d : ℝ}
    (htile : ∀ i x, x ∈ (tile i).sites → dist (center i).toPoint x.toPoint ≤ d)
    {v : ℕ} (hv : 530 ≤ v) {near : Vertex} {i k : Fin 256} (hik : i < k)
    (hwide : 2*d < (transportRouteUnit v i : ℝ))
    {p q : Dart}
    (hp : supportTube (transportRouteUnit v i : ℝ)
      (p.point (1/2) - lowerSupportOrigin near (transportRouteUnit v i)))
    (hq : supportTube (transportRouteUnit v k : ℝ)
      (q.point (1/2) - lowerSupportOrigin near (transportRouteUnit v k))) :
    ∀ j, contactTileOwner tile p.head = some j → contactTileOwner tile q.head ≠ some j := by
  intro j hj hk
  have hP := htile j _ ((contactTileOwner_eq_some hdis _ _).mp hj)
  have hQ := htile j _ ((contactTileOwner_eq_some hdis _ _).mp hk)
  have hsep := roundedReturn_separated (show 0 < transportRouteUnit v i by
    unfold transportRouteUnit; positivity) (transportRouteUnit_fourfold v i k hv hik) hp hq
      (Or.inr rfl : p.head = p.tail ∨ p.head = p.head)
      (Or.inr rfl : q.head = q.tail ∨ q.head = q.head)
  rw [pointRadius_eq_dist] at hsep
  have ht := dist_triangle p.head.toPoint (center j).toPoint q.head.toPoint
  rw [dist_comm (center j).toPoint p.head.toPoint] at hP
  linarith only [hP,hQ,hsep,ht,hwide]


/-- The clock coordinate read at the actual erased contact in one
terminal trace. A failed contact test and an untiled site both read none. -/
noncomputable def transportFirstContactTile {ι : Type*} {cut : Finset Vertex}
    (tile : ι → NominationTile) (ω : Config) (tag : Dart) (stub : CutStub cut) : Option ι :=
  (contactWith ((circuitTrace ω tag).map Dart.head).toFinset
    (indexedArrivals (stub.trace ω).dropLast)).bind (fun base ↦ contactTileOwner tile base.site)

/-- The actual first-contact owner, if any, is taken from the bonds of
the selected return. This uses the erasure replay before seeing clocks. -/
theorem transportFirstContactTile_exists_on_trace {ι : Type*} {cut : Finset Vertex}
    (tile : ι → NominationTile) (ω : Config) (tag : Dart) (stub : CutStub cut) (i : ι)
    (h : transportFirstContactTile tile ω tag stub = some i) :
    ∃ e ∈ stub.trace ω, contactTileOwner tile e.head = some i := by
  unfold transportFirstContactTile at h
  obtain ⟨base,hbase,hown⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨base.dart,List.mem_of_mem_dropLast (transportFirstContact_mem stub base hbase).1,hown⟩

/-- Actual rounded returns at a fixed supporting extremum have
independent startup failures across the 256 units, when the tile radius
is smaller than their separation. Within each unit, contacts in the
same tile can be arbitrarily dependent. -/
theorem transportFirstContacts_all_units_clock_tail {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (fallback : ι)
    (hdis : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    (center : ι → Vertex) {d : ℝ}
    (htile : ∀ i x, x ∈ (tile i).sites → dist (center i).toPoint x.toPoint ≤ d)
    {v : ℕ} (hv : 530 ≤ v) {near : Vertex} {ω : Config} (tag : Dart)
    (cut : Fin 256 → Finset Vertex)
    (R : ∀ k, LowerGridReturns (cut k) ω near (transportRouteUnit v k))
    (hne : ∀ k, (R k).returns.Nonempty)
    (hwide : ∀ k : Fin 256, 2*d < (transportRouteUnit v k : ℝ))
    {S : ℝ} (hS : 0 ≤ S) :
    clockLaw ι {z | ∀ k : Fin 256, (R k).returns.card ≤
      2 * ((R k).returns.filter fun a ↦
        contactTilePotential S z (transportFirstContactTile tile ω tag a)).card} ≤
      (2 * ENNReal.ofReal (Real.exp (-S))) ^ 256 := by
  classical
  let tagUnit (k : Fin 256) : CutStub (cut k) ↪ Σ k : Fin 256, CutStub (cut k) :=
    ⟨fun a ↦ ⟨k,a⟩,fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).2.eq⟩
  let C (k : Fin 256) := (R k).returns.map (tagUnit k)
  let O (a : Σ k : Fin 256, CutStub (cut k)) := transportFirstContactTile tile ω tag a.2
  have hC (k : Fin 256) : (C k).Nonempty := (hne k).map
  have hsep : Pairwise fun k l ↦ Disjoint
      (((C k).filter fun a ↦ (O a).isSome).image (fun a ↦ (O a).getD fallback))
      (((C l).filter fun a ↦ (O a).isSome).image (fun a ↦ (O a).getD fallback)) := by
    intro k l hkl
    apply Finset.disjoint_left.mpr
    intro i hk hl
    obtain ⟨a,ha,hai⟩ := Finset.mem_image.mp hk
    obtain ⟨b,hb,hbi⟩ := Finset.mem_image.mp hl
    obtain ⟨haC,haO⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbC,hbO⟩ := Finset.mem_filter.mp hb
    have hsome {a : (Σ k : Fin 256, CutStub (cut k))} (ha : (O a).isSome)
        (hi : (O a).getD fallback = i) : O a = some i := by
      cases he : O a with
      | none => simp [he] at ha
      | some c => simpa [he] using hi
    have haO' := hsome haO hai
    have hbO' := hsome hbO hbi
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp haC
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hbC
    obtain ⟨p,hp,hpi⟩ := transportFirstContactTile_exists_on_trace tile ω tag a' i haO'
    obtain ⟨q,hq,hqi⟩ := transportFirstContactTile_exists_on_trace tile ω tag b' i hbO'
    have hp' := (R k).tube ⟨a',ha'⟩ p hp
    have hq' := (R l).tube ⟨b',hb'⟩ q hq
    obtain h | h := lt_or_gt_of_ne hkl
    · exact transportContact_owners_separated hdis center htile hv h (hwide k) hp' hq' i hpi hqi
    · exact transportContact_owners_separated hdis center htile hv h (hwide l) hq' hp' i hqi hpi
  have he (k : Fin 256) (z : ι ⊕ ι → ℝ) :
      ((C k).filter fun a ↦ contactTilePotential S z (O a)).card =
        ((R k).returns.filter fun a ↦ contactTilePotential S z (transportFirstContactTile tile ω tag a)).card := by
    simp only [C, Finset.filter_map, Finset.card_map]
    rfl
  have hset : {z | ∀ k : Fin 256, (R k).returns.card ≤
      2 * ((R k).returns.filter fun a ↦ contactTilePotential S z
        (transportFirstContactTile tile ω tag a)).card} =
      {z | ∀ k : Fin 256, (C k).card ≤ 2 * ((C k).filter fun a ↦ contactTilePotential S z (O a)).card} := by
    ext z
    apply forall_congr'
    intro k
    rw [he]
    simp [C]
  rw [hset]
  simpa only [Fintype.card_fin] using potentialOptionalContacts_all_units_tail fallback C
    (fun _ a ↦ O a) hC hsep hS


/-- On a successful unit the actual cleared startup test leaves at least
one quarter of the certified return supply, after excluding every
other passage through an active vertex of the inserted circuit. -/
theorem transportFirstContacts_retained_of_success {ι : Type*} {cut active : Finset Vertex}
    (tile : ι → NominationTile) (hdis : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites)
    {ω : Config} {near : Vertex} {s : ℕ} (R : LowerGridReturns cut ω near s) (hs : 0 < s)
    (tag : Dart) (hp : Periodic ω tag)
    (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ cut ∧ d.tail ∈ cut)
    (S : ℝ) (z : ι ⊕ ι → ℝ) {mass : ℝ} (hmass : mass ≤ (R.returns.card : ℝ))
    (hclock : 2 * ((R.returns).filter fun a ↦
      contactTilePotential S z (transportFirstContactTile tile ω tag a)).card < R.returns.card)
    (hcap : ((circuitActiveHeads active (circuitTrace ω tag)).length : ℝ) ≤ mass/4) :
    mass/4 ≤ ((Finset.univ : Finset R.returns).filter fun ret ↦
      (∀ base, contactWith ((circuitTrace ω tag).map Dart.head).toFinset
        (indexedArrivals (ret.val.trace ω).dropLast) = some base →
        ∀ i, S < z (.inl i) → base.site ∉ (tile i).sites) ∧
      ¬ ∃ x ∈ active ∩ ((circuitTrace ω tag).map Dart.head).toFinset,
        x ∈ ((ret.val.trace ω).map Dart.head).toFinset).card := by
  classical
  let sampled (a : R.returns) := contactTilePotential S z (transportFirstContactTile tile ω tag a.val)
  have hsamp : 2 * ((Finset.univ : Finset R.returns).filter sampled).card < R.returns.card := by
    have he : ((Finset.univ : Finset R.returns).filter sampled).card =
        (R.returns.filter (fun a ↦ contactTilePotential S z (transportFirstContactTile tile ω tag a))).card := by
      rw [← Finset.attach_eq_univ]
      unfold sampled
      have he := Finset.filter_attach (fun a ↦ contactTilePotential S z
        (transportFirstContactTile tile ω tag a)) R.returns
      exact (congrArg Finset.card he).trans (by rw [Finset.card_map,Finset.card_attach])
    rwa [he]
  have hn := transportReturn_retained_count_of_mask R hs tag hp hconfined sampled hmass hsamp hcap
  refine hn.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro ret hret
  obtain ⟨hm,h⟩ := Finset.mem_filter.mp hret
  refine Finset.mem_filter.mpr ⟨hm,?_,h.2⟩
  intro base hbase i hi
  intro ht
  apply h.1
  exact ⟨i,by
    unfold transportFirstContactTile
    rw [hbase,Option.bind_some]
    exact (contactTileOwner_eq_some hdis _ _).mpr ht,hi⟩

end Lorentz.Transport
