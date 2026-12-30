import LorentzMirror.Homogenization.RareRoot.OriginalRouteSelector
import LorentzMirror.Homogenization.InfiniteWalkChart

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B]

namespace OriginalRouteLetter

def reverse (a : OriginalRouteLetter d) : OriginalRouteLetter d :=
  (a.1,a.2.1,a.2.2.1,!a.2.2.2)

theorem reverse_site (a : OriginalRouteLetter d) (home : Site d) (n : ℕ) :
    a.reverse.site home n = a.site home n := rfl

theorem reverse_entry (a : OriginalRouteLetter d) (home : Site d) :
    a.reverse.entry home = a.exit home := by
  cases h : a.2.2.2 <;> simp [reverse,entry,exit,site,h]

theorem reverse_exit (a : OriginalRouteLetter d) (home : Site d) :
    a.reverse.exit home = a.entry home := by
  cases h : a.2.2.2 <;> simp [reverse,entry,exit,site,h]

theorem valid_reverse (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) (a : OriginalRouteLetter d)
    (ha : originalRouteLetterValid (B := B) L M K h z q R a) :
    originalRouteLetterValid (B := B) L M K h z q R a.reverse := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ha
  exact ⟨h₁,a.reverse_entry _ ▸ h₃,a.reverse_exit _ ▸ h₂,h₄,h₅,h₆,h₇⟩

end OriginalRouteLetter

/-- The physical comparison step relation on the original core,
with actual named axial witnesses inside the specified cell window. -/
def originalNamedRouteStep (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) (x y : Site d) : Prop :=
  ∃ a : OriginalRouteLetter d, a.entry (gridCellCorner B q) = x ∧
    a.exit (gridCellCorner B q) = y ∧ originalRouteLetterValid (B := B) L M K h z q R a

theorem originalNamedRouteStep_symm (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) {x y : Site d}
    (hxy : originalNamedRouteStep (B := B) L M K h z q R x y) :
    originalNamedRouteStep (B := B) L M K h z q R y x := by
  obtain ⟨a,ha,hb,hg⟩ := hxy
  exact ⟨a.reverse,(a.reverse_entry _).trans hb,(a.reverse_exit _).trans ha,a.valid_reverse L M K h z q R hg⟩

/-- Connectivity in the original named axial graph produces a
simple, translation-relative route word. -/
theorem originalRouteEligible_exists (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (q : Site d) (R : ℕ) {x y : Site d}
    (hxy : Relation.ReflTransGen (originalNamedRouteStep (B := B) L M K h z q R) x y) :
    ∃ w, originalRouteEligible (B := B) L M K h z q R x y w := by
  let home := gridCellCorner B q
  let G : SimpleGraph (Site d) := {
    Adj := fun a b => a ≠ b ∧ originalNamedRouteStep (B := B) L M K h z q R a b
    symm := ⟨fun a b ⟨hne,he⟩ => ⟨hne.symm, originalNamedRouteStep_symm L M K h z q R he⟩⟩
    loopless := ⟨fun a h => h.1 rfl⟩
  }
  have hr : G.Reachable x y := by
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hab ih =>
      by_cases h : a = b
      · exact h ▸ ih
      · exact ih.trans (show G.Adj a b from ⟨h,hab⟩).reachable
  obtain ⟨p⟩ := hr
  let p' := p.toPath
  let letter (a : G.Dart) := a.adj.2.choose
  have hletter (a : G.Dart) :
      (letter a).entry home = a.fst ∧ (letter a).exit home = a.snd ∧
        originalRouteLetterValid (B := B) L M K h z q R (letter a) := a.adj.2.choose_spec
  have hjoin {a c : Site d} (p : G.Walk a c) :
      originalRouteJoins home a (p.darts.map letter) c := by
    induction p with
    | nil => rfl
    | @cons a b c hbc p ih =>
      let e : G.Dart := ⟨(a,b),hbc⟩
      change (letter e).entry home = a ∧ originalRouteJoins home ((letter e).exit home) (p.darts.map letter) c
      exact ⟨(hletter e).1,(hletter e).2.1.symm ▸ ih⟩
  refine ⟨p'.val.darts.map letter,hjoin p'.val,?_,?_⟩
  · rw [List.map_map]
    change (p'.val.darts.map (fun e => (letter e).entry home) ++ [y]).Nodup
    have hmap : (fun e : G.Dart => (letter e).entry home) = fun e => e.fst :=
      funext fun e => (hletter e).1
    rw [hmap,SimpleGraph.Walk.map_fst_darts]
    simpa using p'.property.support_nodup
  · intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact (hletter e).2.2

/-- The cell radius of an axial interval is bounded by the radii
of its two endpoint cells. -/
theorem OriginalAxialInterval.cellWithin_of_ends {mark : Site d → Bool}
    (I : OriginalAxialInterval mark) {q : Site d} {R : ℕ}
    (h₁ : cellWithin R (gridCellIndex B I.start) q)
    (h₂ : cellWithin R (gridCellIndex B (I.site I.gap)) q) (n : ℕ) (hn : n ≤ I.gap) :
    cellWithin R (gridCellIndex B (I.site n)) q := by
  intro k
  have hb : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  have hL : I.start k ≤ I.site n k := by
    by_cases hk : k = I.axis <;> simp [OriginalAxialInterval.site,Port.displacement,hk]
  have hR : I.site n k ≤ I.site I.gap k := by
    have hle : (n : ℤ) ≤ I.gap := by exact_mod_cast hn
    by_cases hk : k = I.axis <;> simp [OriginalAxialInterval.site,Port.displacement,hk,hle]
  have hL' := Int.ediv_le_ediv hb hL
  have hR' := Int.ediv_le_ediv hb hR
  have h₁' := (abs_le.mp (h₁ k)).1
  have h₂' := (abs_le.mp (h₂ k)).2
  simp only [gridCellIndex] at h₁' h₂' ⊢
  exact abs_le.mpr ⟨h₁'.trans (sub_le_sub_right hL' _),
    (sub_le_sub_right hR' _).trans h₂'⟩

/-- A named finite original axial step supported in original-core
cells turns into an admissible original comparison word letter. -/
theorem originalNamedRouteStep_of_axialCoreStep
    (L M K h : ℝ) (z : AnchorGeometrySample b d) (q : Site d) (R : ℕ)
    (V : CutVolume d) (C : Finset (Site d)) {x y : Site d}
    (hC : ∀ u ∈ C, u ∈ zeroCutMarkedGridCore (B := B) L M K h (fun t => (z.2 t).1)
      (fun t => (z.2 t).2) (anchorGeometryDigits z) ∧
      cellWithin R (gridCellIndex B u) q)
    (hactive : ∀ s : State d, s.1 ∈ C → Active (fun t => (z.2 t).2)
      (keptBonds V.sites V.cuts) s → Nonreturning (fun t => (z.2 t).2) s)
    (hh : axialCoreStep V (fun t => (z.2 t).2) C (fun t => (z.2 t).1) x y) :
    originalNamedRouteStep (B := B) L M K h z q R x y := by
  obtain ⟨I,a,_,he⟩ := hh
  let home := gridCellCorner B q
  let l : OriginalRouteLetter d := (I.start-home,I.axis,I.gap,true)
  have hsite (n : ℕ) : l.site home n = I.site n := by
    simp [l,OriginalRouteLetter.site,OriginalAxialInterval.site,
      show home + (I.start-home) = I.start by abel]
  have hstart : l.entry home = I.start := (hsite 0).trans I.site_zero
  have hend : l.exit home = I.site I.gap := hsite I.gap
  have hf₁ := jump_name_site_facts V _ C a.left I.left a.left_name
  have hf₂ := jump_name_site_facts V _ C a.right I.right a.right_name
  have hl := hC _ hf₁.1
  have hr := hC _ hf₂.1
  have hL : originalRouteLetterValid (B := B) L M K h z q R l := by
    refine ⟨I.gap_pos,?_ ,?_ ,?_ ,?_,?_,?_⟩
    · rw [hstart]
      exact hl.1
    · rw [hend]
      exact hr.1
    · intro n hn
      rw [hsite]
      exact I.cellWithin_of_ends hl.2 hr.2 n hn
    · intro n h₁ h₂
      rw [hsite]
      exact I.inner_blank n h₁ h₂
    · change Nonreturning (fun t => (z.2 t).2) (l.site home 0,I.axis,true)
      rw [hsite,I.site_zero]
      exact hactive I.left hf₁.1 hf₁.2
    · change Nonreturning (fun t => (z.2 t).2) (l.site home I.gap,I.axis,false)
      rw [hsite]
      exact hactive I.right hf₂.1 hf₂.2
  rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨l,hstart.trans hx.symm,hend.trans hy.symm,hL⟩
  · exact originalNamedRouteStep_symm L M K h z q R
      ⟨l,hstart.trans hy.symm,hend.trans hx.symm,hL⟩

/-- The original retained patch supplies a word of the measured
selector in the actual infinite uncut core. Finite exhaustions are
used only to witness the original physical jumps. -/
theorem originalAnchorRouteWordEligible_exists {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (q : Site (n+3)) (i : Fin (n+3))
    (hex : ∀ x, ∀ᶠ k in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3))
    (m₁ m₂ : ℕ) (a₁ a₂ : Site (n+3)) :
    let mark (y : Site (n+3)) := (z.2 y).1
    let ω (y : Site (n+3)) := (z.2 y).2
    let digits := anchorGeometryDigits z
    let anchor := zeroCutAnchor (B := B) L M K h mark ω digits
    anchor q = some (m₁,a₁) → anchor (q + Port.displacement (i,true)) = some (m₂,a₂) →
    ∃ word, originalAnchorRouteWordEligible (B := B) L M K h z q i word := by
  intro mark ω digits anchor ha₁ ha₂
  let r := q + Port.displacement (i,true)
  let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
  let J := max m₁ m₂
  let t := tileOrigin digits 0 J
  let x := physicalAncestor b (q+t) J
  let y := physicalAncestor b (r+t) J
  let P (u : Site (n+3)) := base (u-t)
  let region := physicalTileFrontier b J P {x,y} J
  let corners := region.image (fun u => gridCellCorner B (u-t))
  let patch := corners.biUnion (fun c => cellSites c B)
  have hb' : 0 < b := by omega
  obtain ⟨hq,hq'⟩ := zeroCutAnchor_some_retained (B := B) L M K h mark ω digits q m₁ a₁ ha₁
  obtain ⟨hr,hr'⟩ := zeroCutAnchor_some_retained (B := B) L M K h mark ω digits r m₂ a₂ ha₂
  have hfit : ∀ᶠ k in atTop, patch ⊆ digitRootBox B digits k :=
    (eventually_all_finite patch.finite_toSet).mpr (fun u _ => hex u)
  have hact : ∀ᶠ k in atTop, ∀ u ∈ patch, ∀ p : Port (n+3),
      Active ω (keptBonds (digitRootBox B digits k) (cutSet (fun _ => false))) (u,p) ↔
        Nonreturning ω (u,p) :=
    (eventually_all_finite patch.finite_toSet).mpr (fun u _ =>
      eventually_all.mpr (fun p => eventually_boxActivity_iff_nonreturning ω (u,p)
        (digitRootBox B digits) (fun _ _ => false) hex (fun _ => Eventually.of_forall fun _ => rfl)))
  obtain ⟨k,hK,hA⟩ := (hfit.and hact).exists
  let V : CutVolume (n+3) := ⟨digitRootBox B digits k,fun _ => false⟩
  have hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites :=
    fun c hc u hu => hK (Finset.mem_biUnion.mpr ⟨c,hc,hu⟩)
  let C := V.retainedCore ω mark corners hcell
  have hroute : Relation.ReflTransGen (axialCoreStep V ω C mark) a₁ a₂ := by
    apply zeroCutAnchor_nearby_axialCoreReachable hb L M K h hcap hsize hpos mark ω hstraight
      digits q i m₁ m₂ a₁ a₂ V (fun _ => rfl) corners hcell hq hr hq' hr'
    exact fun u hu => Finset.mem_image_of_mem _ hu
  obtain ⟨hregion,_⟩ := zeroCutAnchor_nearby_cell_path hb L K M h mark ω digits q i m₁ m₂ a₁ a₂
    hq hr hq' hr'
  have hret := zeroCutAnchor_patch_retained hb' (B := B) L M K h mark ω digits q r J
    (fun k hk => hq k ((le_max_left _ _).trans hk)) (fun k hk => hr k ((le_max_right _ _).trans hk))
  have hC (u : Site (n+3)) (hu : u ∈ C) :
      u ∈ zeroCutMarkedGridCore (B := B) L M K h mark ω digits ∧
        cellWithin (2*b^J) (gridCellIndex B u) q := by
    unfold C CutVolume.retainedCore at hu
    simp only [Finset.mem_filter] at hu
    obtain ⟨_,hm,c,hc,line,j,hcomplete,he⟩ := hu
    obtain ⟨w,hw,hcorner⟩ := Finset.mem_image.mp hc
    have huc : u ∈ cellSites c B := he ▸ line.site_mem_cell c j
    have hindex : gridCellIndex B u = w-t := gridCellIndex_of_cellSites_mem (w-t) u
      (hcorner.symm ▸ huc)
    have hline : completeLineAtSite (B := B) c u (Nonreturning ω) := by
      refine ⟨line,j,he,fun l side => ?_⟩
      have hmem : line.site c l ∈ patch := Finset.mem_biUnion.mpr ⟨c,hc,line.site_mem_cell c l⟩
      apply (hA _ hmem (line.axis,side)).mp
      exact (V.active_iff_retention ω (V.lineDart (hcell c hc) line l side)).mp (hcomplete l side)
    refine ⟨⟨hm,?_,?_⟩,?_⟩
    · rw [hindex]
      exact hret w hw
    · rw [hindex,hcorner]
      exact hline
    · rw [hindex]
      exact (hregion w hw).2
  have hactive (s : State (n+3)) (hm : s.1 ∈ C) (ha : Active ω (keptBonds V.sites V.cuts) s) :
      Nonreturning ω s := by
    have hm' := hm
    unfold C CutVolume.retainedCore at hm'
    simp only [Finset.mem_filter] at hm'
    obtain ⟨_,_,c,hc,line,j,_,he⟩ := hm'
    have hp : s.1 ∈ patch := Finset.mem_biUnion.mpr ⟨c,hc,he ▸ line.site_mem_cell c j⟩
    exact (hA _ hp s.2).mp ha
  have hm : axialCoreStep V ω C mark ≤ originalNamedRouteStep (B := B) L M K h z q (2*b^J) :=
    fun _ _ hh => originalNamedRouteStep_of_axialCoreStep L M K h z q (2*b^J) V C hC hactive hh
  obtain ⟨word,hw⟩ := originalRouteEligible_exists L M K h z q (2*b^J)
    (Relation.ReflTransGen.mono hm a₁ a₂ hroute)
  exact ⟨word,m₁,m₂,a₁,a₂,ha₁,ha₂,hw⟩

/-- On the genuine original retained-chain event, the relative-order
selector returns a valid word. -/
theorem selectOriginalAnchorRoute_exists_at_height {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ)
    (hex : ∀ x, ∀ᶠ k in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3))
    (hgood : z ∉ originalAnchorHeightBad (B := B) L M K h q j ∪
      originalAnchorHeightBad (B := B) L M K h (q + Port.displacement (i,true)) j) :
    ∃ word, selectOriginalAnchorRoute (B := B) L M K h z q i = some word := by
  let r := q + Port.displacement (i,true)
  let mark (y : Site (n+3)) := (z.2 y).1
  let ω (y : Site (n+3)) := (z.2 y).2
  let digits := anchorGeometryDigits z
  let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
  let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
  have hb' : 0 < b := by omega
  have hn : 2 ≤ b^(n+3) := by
    rw [pow_add]
    have h₀ : 0 < b^n := Nat.pow_pos hb'
    have h₁ : 2 ≤ b^3 := by
      have he := Nat.pow_le_pow_left hb 3
      norm_num at he
      omega
    exact h₁.trans (by simpa using Nat.mul_le_mul_right (b^3) h₀)
  have hne : (0 : Fin (n+3)) ≠ 1 := by simp
  have H (u : Site (n+3)) (hu : z ∉ originalAnchorHeightBad (B := B) L M K h u j) :
      ∃ m a, zeroCutAnchor (B := B) L M K h mark ω digits u = some (m,a) := by
    have h' : ∀ k ≥ j, good k (alignedAncestor digits u k) := not_not.mp hu
    obtain ⟨m,a,h₁,_,_⟩ := zeroCutAnchor_exists (B := B) L M K h mark ω digits hb' hn
      0 1 hne hsize hpos u ⟨j,h'⟩
    exact ⟨m,a,h₁⟩
  obtain ⟨m₁,a₁,ha₁⟩ := H q (fun hh => hgood (Or.inl hh))
  obtain ⟨m₂,a₂,ha₂⟩ := H r (fun hh => hgood (Or.inr hh))
  obtain ⟨word,hw⟩ := originalAnchorRouteWordEligible_exists hb L M K h hcap hsize hpos
    z q i hex hstraight m₁ m₂ a₁ a₂ ha₁ ha₂
  have he : ∃ m, ∃ word, Encodable.encode word = m ∧
      originalAnchorRouteWordEligible (B := B) L M K h z q i word := ⟨_,word,rfl,hw⟩
  obtain ⟨selected,hs,_⟩ := Nat.find_spec he
  refine ⟨selected,?_⟩
  unfold selectOriginalAnchorRoute
  rw [dif_pos he,← hs,Encodable.encodek]

end LorentzMirror.Homogenization
