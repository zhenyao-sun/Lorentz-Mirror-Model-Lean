import LorentzMirror.Escape.Retention.PhysicalTileHierarchy
import LorentzMirror.Escape.Retention.BadChildPairs

namespace LorentzMirror.Retention

open SimpleGraph
open scoped Classical

/-- A bad child and adjacent good child in a physical witness pair.
The good endpoint remains connected to the selected good parent
component through good physical children of the two parents. -/
structure PhysicalWitnessPair {d : ℕ} (b : ℕ) (s t root : Site d)
    (good : Site d → Prop) where
  live : Site d
  dead : Site d
  edge : (tileGrid d).Adj live dead
  liveGood : good live
  deadBad : ¬good dead
  deadParent : tileParent b dead = s
  liveParent : tileParent b live = s ∨ tileParent b live = t
  livePath : Relation.ReflTransGen
    (fun x y => (tileGrid d).Adj x y ∧ good y ∧ (tileParent b y = s ∨ tileParent b y = t))
    root live

/-- Two disjoint physical bad-good child pairs in a bad and an adjacent
good parent. The good parent may be either side of the normal axis. -/
theorem physicalTile_two_child_witnesses (b n : ℕ) (hb : 3 ≤ b)
    (base next : Site (n+3)) (frame : Fin (n+3) ≃ Fin (n+3))
    (hstep : axisStep base next (frame 0)) (left : Bool)
    (good : Site (n+3) → Prop)
    (root second bad₁ bad₂ : Site (n+3))
    (hr : tileParent b root = if left then base else next)
    (hs : tileParent b second = if left then base else next)
    (hrg : good root) (hsg : good second) (hne : root ≠ second)
    (h₁ : tileParent b bad₁ = if left then next else base)
    (h₂ : tileParent b bad₂ = if left then next else base)
    (hb₁ : ¬good bad₁) (hb₂ : ¬good bad₂) (hbne : bad₁ ≠ bad₂)
    (hhole : ((physicalChildren b (if left then base else next)).filter fun x => ¬good x).card ≤ 1) :
    ∃ u v : PhysicalWitnessPair b (if left then next else base) (if left then base else next) root good,
      u.live ≠ v.live ∧ u.dead ≠ v.dead := by
  let place := physicalTileChart b n base frame
  let a := if left then next else base
  let g := if left then base else next
  have hb' : 0 < b := by omega
  have hf := physicalTileChart_injective b n base frame
  have hnd : a ≠ g := by
    have hne' : base ≠ next := by
      intro he
      have ht := hstep.1
      rw [← he] at ht
      omega
    cases left <;> simp [a,g,hne',hne'.symm]
  let missing := Finset.univ.filter (fun x : Child b n => tileParent b (place x) = g ∧ ¬good (place x))
  have hmiss (x : Child b n) : x ∈ missing ↔ tileParent b (place x) = g ∧ ¬good (place x) := by
    simp [missing]
  have hcount : missing.card ≤ 1 :=
    (Finset.card_le_card_of_injOn place (fun _ hx =>
      Finset.mem_filter.mpr ⟨(mem_physicalChildren hb' _ _).mpr ((hmiss _).mp hx).1,
        ((hmiss _).mp hx).2⟩) hf.injOn).trans hhole
  have hside (x : Child b n) := physicalTileChart_side b n hb' base next frame hstep x
  have hcover (x : Site (n+3)) (hx : tileParent b x = a ∨ tileParent b x = g) :
      ∃ z, place z = x := by
    apply physicalTileChart_cover b n hb' base next x frame hstep
    cases left <;> simpa [a,g,or_comm] using hx
  have hAll (x : {x // x ∉ missing}) : tileParent b (place x.val) = a ∨ tileParent b (place x.val) = g := by
    have h : tileParent b (place x.val) = base ∨ tileParent b (place x.val) = next := by
      rcases lt_or_ge x.val.1.val b with h | h
      · exact Or.inl ((hside _).1.mpr h)
      · exact Or.inr ((hside _).2.mpr h)
    cases left <;> simpa [a,g,or_comm] using h
  have hsides (x : {x // x ∉ missing}) :
      x ∈ survivingSide b n missing left ↔ tileParent b (place x.val) = g := by
    cases left
    · exact (survivingSide_false_iff x).trans (hside x.val).2.symm
    · exact (survivingSide_true_iff x).trans (hside x.val).1.symm
  have hGood (x) (hx : x ∈ survivingSide b n missing left) : good (place x.val) :=
    Classical.not_not.mp (fun h => x.property ((hmiss _).mpr ⟨(hsides x).mp hx,h⟩))
  have liftGood (x : Site (n+3)) (hx : tileParent b x = g) (hgood : good x) :
      ∃ z : ↥(survivingSide b n missing left), place z.val.val = x := by
    obtain ⟨z,hz⟩ := hcover x (Or.inr hx)
    have hn : z ∉ missing := fun hh => ((hmiss _).mp hh).2 (hz.symm ▸ hgood)
    exact ⟨⟨⟨z,hn⟩,(hsides _).mpr (hz.symm ▸ hx)⟩,hz⟩
  have liftBad (x : Site (n+3)) (hx : tileParent b x = a) :
      ∃ z : {x // x ∉ missing}, place z.val = x := by
    obtain ⟨z,hz⟩ := hcover x (Or.inl hx)
    have hn : z ∉ missing := fun hh => hnd (hx.symm.trans (hz ▸ ((hmiss _).mp hh).1))
    exact ⟨⟨z,hn⟩,hz⟩
  obtain ⟨r,hre⟩ := liftGood root hr hrg
  obtain ⟨s,hse⟩ := liftGood second hs hsg
  obtain ⟨u,hue⟩ := liftBad bad₁ h₁
  obtain ⟨v,hve⟩ := liftBad bad₂ h₂
  have hrs : r ≠ s := fun he => hne (hre.symm.trans (he ▸ hse))
  have huv : u ≠ v := fun he => hbne (hue.symm.trans (he ▸ hve))
  have hu : ¬good (place u.val) := hue.symm ▸ hb₁
  have hv : ¬good (place v.val) := hve.symm ▸ hb₂
  obtain ⟨x₁,y₁,x₂,y₂,hp₁,hg₁,hd₁,he₁,hp₂,hg₂,hd₂,he₂,hx,hy⟩ :=
    joinedChildGrid_bad_good_pairs b n hb missing hcount left
      (fun z => good (place z.val)) hGood r s hrs u v huv hu hv
  have deadParent (y : {x // x ∉ missing}) (hy : ¬ good (place y.val)) :
      tileParent b (place y.val) = a :=
    (hAll y).resolve_right (fun h => y.property ((hmiss _).mpr ⟨h,hy⟩))
  have hp (x : {x // x ∉ missing}) (hx : Relation.ReflTransGen
      (fun v w => (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj v.val w.val ∧ good (place w.val))
      r.val x) :
      Relation.ReflTransGen
        (fun v w => (tileGrid (n+3)).Adj v w ∧ good w ∧ (tileParent b w = a ∨ tileParent b w = g))
        root (place x.val) := by
    rw [← hre]
    have hi (v w : {z // z ∉ missing})
        (hh : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj v.val w.val ∧ good (place w.val)) :
        (tileGrid (n+3)).Adj (place v.val) (place w.val) ∧ good (place w.val) ∧
          (tileParent b (place w.val) = a ∨ tileParent b (place w.val) = g) :=
      ⟨physicalTileChart_adj b n base frame hh.1,hh.2,hAll w⟩
    exact hx.lift (p := fun v w => (tileGrid (n+3)).Adj v w ∧ good w ∧ (tileParent b w = a ∨ tileParent b w = g))
      (fun w => place w.val) (fun {_ _} hh => hi _ _ hh)
  exact ⟨⟨place x₁.val,place y₁.val,physicalTileChart_adj b n base frame he₁,hg₁,hd₁,
      deadParent _ hd₁,hAll _,hp _ hp₁⟩,
    ⟨place x₂.val,place y₂.val,physicalTileChart_adj b n base frame he₂,hg₂,hd₂,
      deadParent _ hd₂,hAll _,hp _ hp₂⟩,
    fun h => hx (Subtype.ext (hf h)),fun h => hy (Subtype.ext (hf h))⟩

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open scoped Classical

theorem physicalChildren_card {d b : ℕ} (q : Site d) :
    (physicalChildren b q).card = b^d := by
  unfold physicalChildren
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_pi_const]
  · intro r s h
    funext i
    apply Fin.ext
    have hi := congrFun h i
    change q i * (b : ℤ) + (r i).val = q i * (b : ℤ) + (s i).val at hi
    omega

/-- A good parent has two distinct good children whenever its full
block has at least three cells. A bad parent has two bad children. -/
theorem physicalChildren_two_good_bad {d b : ℕ} (q : Site d) (good : Site d → Prop)
    (hsize : 3 ≤ b^d) :
    (((physicalChildren b q).filter (fun x => ¬good x)).card ≤ 1 →
      ∃ x ∈ physicalChildren b q, ∃ y ∈ physicalChildren b q,
        x ≠ y ∧ good x ∧ good y) ∧
    (1 < ((physicalChildren b q).filter (fun x => ¬good x)).card →
      ∃ x ∈ physicalChildren b q, ∃ y ∈ physicalChildren b q,
        x ≠ y ∧ ¬good x ∧ ¬good y) := by
  have hcard := Finset.card_filter_add_card_filter_not (s := physicalChildren b q) (p := good)
  rw [physicalChildren_card] at hcard
  constructor
  · intro hle
    have hc : 1 < ((physicalChildren b q).filter good).card := by omega
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
    exact ⟨x,(Finset.mem_filter.mp hx).1,y,(Finset.mem_filter.mp hy).1,hne,
      (Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩
  · intro h
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp h
    exact ⟨x,(Finset.mem_filter.mp hx).1,y,(Finset.mem_filter.mp hy).1,hne,
      (Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

end LorentzMirror.Retention
