import LorentzMirror.Escape.Retention.PhysicalSiblingCurrent

namespace LorentzMirror.Retention

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

/-- Transport a finite mass allocation along specified connected
pairs. Other components of the graph do not enter the certificate. -/
theorem exists_transport_of_reachable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Type*} [Fintype I] (source target : I → V) (mass : I → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hreach : ∀ i, G.Reachable (source i) (target i)) :
    ∃ J : G.edgeSet → ℝ,
      (∀ v, currentDivergence (edgeTail G) (edgeHead G) J v =
        (∑ i, if source i = v then mass i else 0) -
          ∑ i, if target i = v then mass i else 0) ∧
      ∑ e, (J e)^2 ≤ (Fintype.card V : ℝ) * (∑ i, mass i)^2 := by
  classical
  have H (i : I) : Nonempty (G.Walk (source i) (target i)) := hreach i
  let walks (i : I) := (Classical.choice (H i)).toPath
  let route (i : I) := ofWalk G (walks i).val
  have hsimple (i : I) : (route i).edges.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [ofWalk_edges]
    exact (walks i).property.isTrail.edges_nodup
  have hlen (i : I) : (route i).edges.length ≤ Fintype.card V := by
    unfold route
    rw [ofWalk_length]
    exact (walks i).property.length_lt.le
  exact ⟨CurrentRoute.routedCurrent route mass,CurrentRoute.routedCurrent_divergence route mass,
    CurrentRoute.routedCurrent_energy_mass route mass _ hm hsimple hlen⟩

/-- A physical path whose initial point and every following point
lie in a finite set lifts to its induced tile graph. -/
private theorem finiteTile_reachable_of_path {d : ℕ} (s : Finset (Site d)) {x y : Site d}
    (hx : x ∈ s) (h : Relation.ReflTransGen (fun a b => (tileGrid d).Adj a b ∧ b ∈ s) x y) :
    ∃ hy : y ∈ s, (finiteTileGrid s).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | refl => exact ⟨hx,.rfl⟩
  | @tail z y hz hzy ih =>
    obtain ⟨hs,hh⟩ := ih
    have he : (finiteTileGrid s).Adj ⟨z,hs⟩ ⟨y,hzy.2⟩ := hzy.1
    exact ⟨hzy.2,hh.trans he.reachable⟩

private theorem finiteTile_reachable_mono {d : ℕ} {s t : Finset (Site d)} (hsub : s ⊆ t)
    {x y : ↥s} (h : (finiteTileGrid s).Reachable x y) :
    (finiteTileGrid t).Reachable ⟨x.val,hsub x.property⟩ ⟨y.val,hsub y.property⟩ := by
  let e : finiteTileGrid s →g finiteTileGrid t := {
    toFun := fun x => ⟨x.val,hsub x.property⟩
    map_rel' := fun {_ _} h => h }
  exact h.map e

set_option maxHeartbeats 1200000 in
/-- A child witness can send one unit from its good endpoint to the
uniform good-child distribution of its good parent. This uses the
actual good-component path from the witness to the parent's child,
then the connected good sibling graph. Every edge lies in the
two-parent rectangle, so disjoint parent pairs have disjoint support. -/
theorem physicalWitnessPair_current (b n : ℕ) (hb : 3 ≤ b)
    (badParent goodParent root : Site (n+3)) (good : Site (n+3) → Prop)
    (w : PhysicalWitnessPair b badParent goodParent root good)
    (hroot : root ∈ goodChildren b goodParent good)
    (hhole : ((physicalChildren b goodParent).filter fun x => ¬good x).card ≤ 1) :
    let sites := goodChildren b badParent good ∪ goodChildren b goodParent good
    let G := finiteTileGrid sites
    letI : Fintype G.edgeSet := G.fintypeEdgeSet
    ∃ J : G.edgeSet → ℝ,
      (∀ x, @currentDivergence _ _ G.fintypeEdgeSet (edgeTail G) (edgeHead G) J x =
        (if x.val = w.live then 1 else 0) -
          uniformOn ((goodChildren b goodParent good).attach.image
            (fun y => (⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩ : ↥sites))) x) ∧
      (∑ e ∈ @Finset.univ _ G.fintypeEdgeSet, (J e)^2) ≤ ((2*b^(n+3) : ℕ) : ℝ) := by
  classical
  intro sites G
  have hb' : 0 < b := by omega
  have hin (x : Site (n+3)) (hg : good x)
      (hp : tileParent b x = badParent ∨ tileParent b x = goodParent) : x ∈ sites := by
    have H (q : Site (n+3)) (h : tileParent b x = q) : x ∈ goodChildren b q good :=
      Finset.mem_filter.mpr ⟨(mem_physicalChildren hb' q x).mpr h,hg⟩
    exact Finset.mem_union.mpr (hp.imp (H _) (H _))
  have hroot' : root ∈ sites := Finset.mem_union.mpr (Or.inr hroot)
  let V := ↥(goodChildren b goodParent good)
  let target (x : V) : ↥sites := ⟨x.val,Finset.mem_union.mpr (Or.inr x.property)⟩
  let live : ↥sites := ⟨w.live,hin _ w.liveGood w.liveParent⟩
  have hp : Relation.ReflTransGen (fun x y => (tileGrid (n+3)).Adj x y ∧ y ∈ sites) root w.live := by
    have H : (fun x y => (tileGrid (n+3)).Adj x y ∧ good y ∧
        (tileParent b y = badParent ∨ tileParent b y = goodParent)) ≤
        (fun x y => (tileGrid (n+3)).Adj x y ∧ y ∈ sites) :=
      fun {_ y} hy => ⟨hy.1,hin y hy.2.1 hy.2.2⟩
    exact Relation.ReflTransGen.mono H _ _ w.livePath
  obtain ⟨hl,hr⟩ := finiteTile_reachable_of_path sites hroot' hp
  have hlive (x : V) : G.Reachable live (target x) := by
    have h1 := physicalGoodChildren_reachable b n hb goodParent good hhole ⟨root,hroot⟩ x
    have h2 := finiteTile_reachable_mono
      (s := goodChildren b goodParent good) (t := sites) (fun _ hx => Finset.mem_union.mpr (Or.inr hx)) h1
    exact hr.symm.trans h2
  let S := (goodChildren b goodParent good).attach.image target
  have htarget : Function.Injective target := fun _ _ h => Subtype.ext (congrArg (fun z : ↥sites => z.val) h)
  have hS : S.card = Fintype.card V := by simp [S,Finset.card_image_of_injective _ htarget,V]
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by
    dsimp [N,V]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(⟨root,hroot⟩ : V)⟩ : 0 < Fintype.card V)
  have htotal : (∑ _ : V, 1/N) = 1 := by simp [N,nsmul_eq_mul,hN.ne']
  obtain ⟨J,hJ,hE⟩ := exists_transport_of_reachable G (fun _ : V => live) target
    (fun _ => 1/N) (fun _ => by positivity) (fun x => hlive x)
  refine ⟨J,?_,?_⟩
  · intro x
    have h := hJ x
    have he : live = x ↔ x.val = w.live := ⟨fun h => (congrArg Subtype.val h).symm,
      fun h => Subtype.ext h.symm⟩
    have hsum : (∑ z : V, @ite ℝ (target z = x) (Classical.propDecidable _) ((1:ℝ)/N) 0) = uniformOn S x := by
      unfold uniformOn
      rw [hS]
      by_cases hx : x ∈ S
      · obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hx
        subst x
        rw [ite_eq_left hx]
        rw [Finset.sum_eq_single y]
        · simp [N]
        · intro z _ hzy
          exact ite_eq_right (fun h => hzy (htarget h))
        · simp
      · have hn (y : V) : target y ≠ x := fun h => hx (Finset.mem_image.mpr ⟨y,Finset.mem_attach _ _,h⟩)
        simp [hx,hn]
    have ht := hsum
    change _ = (if x.val = w.live then 1 else 0) - uniformOn S x
    by_cases he' : live = x
    · have hval : x.val = w.live := he.mp he'
      simp only [he',ite_true,htotal] at h
      simp only [hval,ite_true]
      exact h.trans (congrArg (fun v => 1-v) ht)
    · have hn : ¬x.val = w.live := fun hh => he' (he.mpr hh)
      simp only [he',ite_false,Finset.sum_const_zero] at h
      simp only [hn,ite_false]
      exact h.trans (congrArg (fun v => 0-v) ht)
  · have hc : Fintype.card (↥sites) ≤ 2*b^(n+3) := by
      rw [Fintype.card_coe]
      have hu := Finset.card_union_le (goodChildren b badParent good) (goodChildren b goodParent good)
      have hs (q : Site (n+3)) : (goodChildren b q good).card ≤ b^(n+3) := by
        rw [← physicalChildren_card q]
        exact Finset.card_filter_le _ _
      calc
        sites.card ≤ (goodChildren b badParent good).card + (goodChildren b goodParent good).card := hu
        _ ≤ b^(n+3)+b^(n+3) := Nat.add_le_add (hs _) (hs _)
        _ = _ := by omega
    have he : (Fintype.card (↥sites) : ℝ) ≤ ((2*b^(n+3) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [htotal,one_pow,mul_one] at hE
    exact hE.trans he

end LorentzMirror.Retention
