import LorentzMirror.Escape.Retention.PhysicalWitnessTree

namespace LorentzMirror.Retention

open SimpleGraph SimpleGraphCurrent
open scoped Classical BigOperators

/-- The induced graph on the actual good siblings. A good parent
removes at most one vertex from its rectangular child block. -/
noncomputable def goodChildren {d : ℕ} (b : ℕ) (q : Site d)
    (good : Site d → Prop) : Finset (Site d) :=
  (physicalChildren b q).filter good

theorem physicalGoodChildren_reachable (b n : ℕ) (hb : 3 ≤ b) (q : Site (n+3))
    (good : Site (n+3) → Prop)
    (hhole : ((physicalChildren b q).filter fun x => ¬good x).card ≤ 1)
    (u v : ↥(goodChildren b q good)) :
    (finiteTileGrid (goodChildren b q good)).Reachable u v := by
  classical
  have hb' : 0 < b := by omega
  let frame : Fin (n+3) ≃ Fin (n+3) := Equiv.refl _
  let t : Site (n+3) := q + Port.displacement (0,true)
  have hstep : axisStep q t (frame 0) := by
    refine ⟨by simp [t,frame,Port.displacement],?_⟩
    intro i hi
    change i ≠ 0 at hi
    simpa [t,frame,Port.displacement] using
      (show (if i = (0 : Fin (n+3)) then (1 : ℤ) else 0) = 0 by simp [hi])
  let place := physicalTileChart b n q frame
  have hf := physicalTileChart_injective b n q frame
  let missing := Finset.univ.filter (fun x : Child b n => tileParent b (place x) = q ∧ ¬good (place x))
  have hmiss (x : Child b n) : x ∈ missing ↔ tileParent b (place x) = q ∧ ¬good (place x) := by
    simp [missing]
  have hcount : missing.card ≤ 2 := by
    have hm (x : Child b n) (hx : x ∈ missing) :
        place x ∈ (physicalChildren b q).filter (fun y => ¬good y) :=
      Finset.mem_filter.mpr ⟨(mem_physicalChildren hb' _ _).mpr ((hmiss _).mp hx).1,
        ((hmiss _).mp hx).2⟩
    have hc := Finset.card_le_card_of_injOn place hm hf.injOn
    omega
  have hside (x : {x // x ∉ missing}) :
      x ∈ survivingSide b n missing true ↔ tileParent b (place x.val) = q :=
    (survivingSide_true_iff x).trans (physicalTileChart_side b n hb' q t frame hstep x.val).1.symm
  let lift (x : ↥(survivingSide b n missing true)) : ↥(goodChildren b q good) :=
    ⟨place x.val.val,Finset.mem_filter.mpr
      ⟨(mem_physicalChildren hb' _ _).mpr ((hside _).mp x.property),
        Classical.not_not.mp (fun h => x.val.property ((hmiss _).mpr ⟨(hside _).mp x.property,h⟩))⟩⟩
  have hsurj (x : ↥(goodChildren b q good)) : ∃ y, lift y = x := by
    have hx := Finset.mem_filter.mp x.property
    have hp := (mem_physicalChildren hb' _ _).mp hx.1
    obtain ⟨y,hy⟩ := physicalTileChart_cover b n hb' q t x.val frame hstep (Or.inl hp)
    change place y = x.val at hy
    have hn : y ∉ missing := fun hm => (hmiss y).mp hm |>.2 (hy.symm ▸ hx.2)
    have hpy : tileParent b (place y) = q := hy.symm ▸ hp
    exact ⟨⟨⟨y,hn⟩,(hside _).mpr hpy⟩,Subtype.ext hy⟩
  obtain ⟨a,ha⟩ := hsurj u
  obtain ⟨b',hb'⟩ := hsurj v
  rw [← ha,← hb']
  have hr := survivingSide_reachable b n missing true hb hcount a b'
  rw [SimpleGraph.reachable_eq_reflTransGen]
  exact hr.lift (p := (finiteTileGrid (goodChildren b q good)).Adj) lift
    (fun {_ _} h => physicalTileChart_adj b n q frame h)

/-- Send unit mass from any good sibling to the uniform distribution
on all good siblings, with counting-current energy at most `b^d`. -/
theorem physicalGoodChildren_current (b n : ℕ) (hb : 3 ≤ b) (q : Site (n+3))
    (good : Site (n+3) → Prop)
    (hhole : ((physicalChildren b q).filter fun x => ¬good x).card ≤ 1)
    (u : ↥(goodChildren b q good)) :
    let G := finiteTileGrid (goodChildren b q good)
    letI : Fintype G.edgeSet := G.fintypeEdgeSet
    ∃ J : G.edgeSet → ℝ,
      (∀ x, currentDivergence (edgeTail G) (edgeHead G) J x =
        (if u = x then 1 else 0) - 1/(Fintype.card (↥(goodChildren b q good)) : ℝ)) ∧
      (∑ e, (J e)^2) ≤ ((b^(n+3) : ℕ) : ℝ) := by
  classical
  intro G
  let V := ↥(goodChildren b q good)
  have hc : Fintype.card V ≤ b^(n+3) := by
    rw [Fintype.card_coe,← physicalChildren_card q]
    exact Finset.card_filter_le _ _
  have hW : HasWalkBound G (b^(n+3)) := by
    intro a z
    obtain ⟨w⟩ := physicalGoodChildren_reachable b n hb q good hhole a z
    exact ⟨w.toPath.val,w.toPath.property.length_lt.le.trans hc⟩
  let W : ℝ := Fintype.card V
  have hWpos : 0 < W := by dsimp [W]; exact_mod_cast (Fintype.card_pos_iff.mpr ⟨u⟩ : 0 < Fintype.card V)
  have hmass : (∑ _ : V, 1/W) = 1 := by simp [W,nsmul_eq_mul,hWpos.ne']
  obtain ⟨J,hJ,hE⟩ := exists_transport_of_walkBound G hW (fun _ : V => u) id
    (fun _ => 1/W) (fun _ => by positivity)
  refine ⟨J,?_,?_⟩
  · intro x
    have h := hJ x
    simp only [id_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    by_cases he : u = x
    · simpa only [he,ite_true,hmass] using h
    · simpa only [he,ite_false,Finset.sum_const_zero] using h
  · simpa only [hmass,one_pow,mul_one] using hE

end LorentzMirror.Retention
