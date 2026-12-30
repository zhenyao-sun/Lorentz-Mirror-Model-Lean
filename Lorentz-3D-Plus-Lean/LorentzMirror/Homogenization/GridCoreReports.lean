import LorentzMirror.Homogenization.FiniteObservedGrid

open Filter MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B]

private theorem markedCellGood_marks_mono (lineCap trailCap incompleteCap expansion : ℝ)
    (corner : Site d) (box : Finset (Site d))
    (hc : CutVolume.cellSites corner B ⊆ box)
    (activity : State d → Prop) {m₁ m₂ : Site d → Bool} (hm : ∀ x ∈ box, m₁ x = m₂ x) :
    MarkedCellGood B lineCap trailCap incompleteCap expansion m₁ box corner activity →
      MarkedCellGood B lineCap trailCap incompleteCap expansion m₂ box corner activity := by
  rintro ⟨hl,ht,hp,he⟩
  refine ⟨?_,?_,hp,?_⟩
  · intro L
    have h : ∀ (k : Fin B), m₁ (L.site corner k) = m₂ (L.site corner k) :=
      fun k => hm _ (hc (L.site_mem_cell corner k))
    simpa only [h] using hl L
  · intro n hn w hw
    have h (k : Fin (n+1)) : m₁ (w.site k) = m₂ (w.site k) := hm _ (Finset.mem_inter.mp (hw k)).1
    let w' : MarkedTestTrail m₁ n := ⟨w.site,w.port,w.step,w.distinct,
      fun i hb => w.straight i ((h i.succ).symm.trans hb)⟩
    have ht' := ht n hn w' hw
    change ((Finset.univ.filter fun k : Fin n => m₁ (w.site k.succ) = true).card : ℝ) ≤ trailCap at ht'
    simpa only [h] using ht'
  · have hContacts : markedCellContacts B corner m₁ = markedCellContacts B corner m₂ := by
      ext e
      simp only [markedCellContacts, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hm _ (hc (Finset.mem_image.mpr ⟨e.2,Finset.mem_univ _,rfl⟩))]
    simpa only [hContacts] using he

theorem markedCellGood_agrees (lineCap trailCap incompleteCap expansion : ℝ)
    (corner : Site d) (box : Finset (Site d))
    (hc : CutVolume.cellSites corner B ⊆ box)
    {m₁ m₂ : Site d → Bool} (hm : ∀ x ∈ box, m₁ x = m₂ x)
    {a₁ a₂ : State d → Prop} (ha : ∀ x ∈ box, ∀ p, a₁ (x,p) ↔ a₂ (x,p)) :
    MarkedCellGood B lineCap trailCap incompleteCap expansion m₁ box corner a₁ ↔
      MarkedCellGood B lineCap trailCap incompleteCap expansion m₂ box corner a₂ :=
  Iff.trans ⟨markedCellGood_marks_mono lineCap trailCap incompleteCap expansion corner box hc a₁ hm,
    markedCellGood_marks_mono lineCap trailCap incompleteCap expansion corner box hc a₁
      (fun x hx => (hm x hx).symm)⟩
    (markedCellGood_congr lineCap trailCap incompleteCap expansion m₂ corner rfl
      (fun x hx => ha x (hc hx)))

private theorem physicalTileGood_descendants_congr (hb : 0 < b)
    (P Q : Site d → Prop) (j : ℕ) (q : Site d)
    (h : ∀ z, physicalAncestor b z j = q → (P z ↔ Q z)) :
    physicalTileGood b P j q ↔ physicalTileGood b Q j q := by
  induction j generalizing q with
  | zero => exact h q rfl
  | succ j ih =>
    have H : ∀ c ∈ physicalChildren b q,
        physicalTileGood b P j c ↔ physicalTileGood b Q j c := by
      intro c hc
      apply ih
      intro z hz
      apply h
      rw [physicalAncestor_succ,hz]
      exact (mem_physicalChildren hb q c).mp hc
    have he : ((physicalChildren b q).filter (fun c => ¬ physicalTileGood b P j c)) =
        ((physicalChildren b q).filter (fun c => ¬ physicalTileGood b Q j c)) := by
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right fun hc => not_congr (H c hc)
    change ((physicalChildren b q).filter (fun c => ¬physicalTileGood b P j c)).card ≤ 1 ↔
      ((physicalChildren b q).filter (fun c => ¬physicalTileGood b Q j c)).card ≤ 1
    rw [he]

private theorem physicalAncestor_add (q : Site d) (k j : ℕ) :
    physicalAncestor b q (k+j) = physicalAncestor b (physicalAncestor b q j) k := by
  induction k with
  | zero => simp [physicalAncestor]
  | succ k ih =>
    rw [show k+1+j = (k+j)+1 by omega,physicalAncestor_succ,physicalAncestor_succ,ih]

private theorem physicalAncestor_zero_ambient (hb : 0 < b) (n : ℕ) (q : Site d)
    (hq : physicalAncestor b q n = 0) :
    ∃ c : AmbientCell d (b^n), cellCoords c = q := by
  have hp : (0 : ℤ) < (b : ℤ)^n := pow_pos (by exact_mod_cast hb) _
  have h (j : Fin d) : 0 ≤ q j ∧ q j < (b : ℤ)^n := by
    have he := congrFun hq j
    rw [physicalAncestor_eq_div] at he
    constructor
    · have hx := (Int.le_ediv_iff_mul_le hp).mp (show 0 ≤ q j / (b : ℤ)^n by simp [he])
      simpa using hx
    · have hx := (Int.ediv_lt_iff_lt_mul hp).mp (show q j / (b : ℤ)^n < 1 by simp [he])
      simpa using hx
  refine ⟨fun j => ⟨(q j).toNat,?_⟩,?_⟩
  · have he := Int.toNat_of_nonneg (h j).1
    exact_mod_cast he ▸ (h j).2
  · funext j
    exact Int.toNat_of_nonneg (h j).1

theorem rootedRetainedGridCorners_agree (hb : 0 < b)
    (digits : Fin d → ℕ → Fin b) (n : ℕ) (P Q : Site d → Prop)
    (h : ∀ c : AmbientCell d (b^n), P (cellCoords c) ↔ Q (cellCoords c)) :
    rootedRetainedGridCorners (B := B) digits n P = rootedRetainedGridCorners (B := B) digits n Q := by
  unfold rootedRetainedGridCorners
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ,true_and,
    physicalTileFrontier_mem_ancestors hb _ _ _ _ le_rfl,physicalAncestor_top digits n c,
    Finset.mem_singleton,Nat.sub_self,zero_add]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  apply physicalTileGood_descendants_congr hb
  intro z hz
  have htop : physicalAncestor b z n = 0 := by
    have hn : n = n-j+j := by omega
    rw [hn, physicalAncestor_add, hz, ← physicalAncestor_add, ← hn, physicalAncestor_top digits n c]
  obtain ⟨c',hc⟩ := physicalAncestor_zero_ambient hb n z htop
  rw [← hc]
  exact h c'

private def flagAt (V : CutVolume d) (flags : BoxFlags V) (x : Site d) : Bool :=
  if hx : x ∈ V.sites then flags ⟨x,hx⟩ else false

private def activeAt (V : CutVolume d) (bits : BoxBits V) (a : State d) : Prop :=
  ∃ hx : a.1 ∈ V.sites, bits ⟨a.1,hx⟩ a.2 = true

/-- Retention read only from the finite mark and activity arrays. All
base tests use the clipped triple in the actual rooted finite box. -/
noncomputable def retainedGridReportCore (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (lineCap trailCap incompleteCap expansion : ℝ) (cut : PhysicalBond d → Bool)
    (flags : BoxFlags (CutVolume.mk (digitRootBox B digits n) cut))
    (bits : BoxBits (CutVolume.mk (digitRootBox B digits n) cut)) : Finset (Site d) :=
  let V := CutVolume.mk (digitRootBox B digits n) cut
  let m := flagAt V flags
  let a := activeAt V bits
  let base q := MarkedCellGood B lineCap trailCap incompleteCap expansion m V.sites
    (rootedCorner (B := B) digits n q) a
  let corners := rootedRetainedGridCorners (B := B) digits n base
  V.sites.filter fun x => m x = true ∧
    ∃ c ∈ corners, completeLineAtSite (B := B) c x a


/-- The actual report-defined retained mask selects marked sites only. -/
theorem retainedGridReportCore_marked (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (lineCap trailCap incompleteCap expansion : ℝ) (cut : PhysicalBond d → Bool)
    (flags : BoxFlags (CutVolume.mk (digitRootBox B digits n) cut))
    (bits : BoxBits (CutVolume.mk (digitRootBox B digits n) cut))
    (x : (CutVolume.mk (digitRootBox B digits n) cut).sites)
    (hx : x.val ∈ retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap
      expansion cut flags bits) : flags x = true := by
  have hm := (Finset.mem_filter.mp hx).2.1
  simpa only [flagAt, dif_pos x.property] using hm

/-- The finite retained core from the physical sample is determined by
its finite marked activity observations. This is the mask used in the
enumerated posterior report fibre. -/
theorem retainedGridReportCore_eq (hb : 0 < b) (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (lineCap trailCap incompleteCap expansion : ℝ) (cut : PhysicalBond d → Bool)
    (a : FairProfile (digitRootBox B digits n) (cutSet cut)) :
    let V := CutVolume.mk (digitRootBox B digits n) cut
    let mark := flagAt V (fun x => (a.1 x).1)
    retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
      (fun x => (a.1 x).1) (observedActiveBits V a) =
      finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark
        (profileEnvironment V.sites a.1) digits cut n := by
  intro V mark
  let ω := profileEnvironment V.sites a.1
  let act₁ := activeAt V (observedActiveBits V a)
  let act₂ := Active ω (keptBonds V.sites V.cuts)
  have hAct (x : Site d) (hx : x ∈ V.sites) (p : Port d) : act₁ (x,p) ↔ act₂ (x,p) := by
    constructor
    · rintro ⟨hy,h⟩
      have he : a.2.boxOrientation.active (x,p) :=
        of_decide_eq_true h
      exact he.2
    · intro ha
      exact ⟨hx,decide_eq_true ⟨hx,ha⟩⟩
  let P q := MarkedCellGood B lineCap trailCap incompleteCap expansion mark V.sites
    (rootedCorner (B := B) digits n q) act₁
  let Q := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
  have hc : rootedRetainedGridCorners (B := B) digits n P = rootedRetainedGridCorners (B := B) digits n Q :=
    rootedRetainedGridCorners_agree hb digits n P Q fun c =>
      markedCellGood_agrees lineCap trailCap incompleteCap expansion _ _ (rootedCorner_in_box digits n c)
        (fun _ _ => rfl) hAct
  ext x
  rw [retainedGridReportCore,Finset.mem_filter]
  change x ∈ V.sites ∧ mark x = true ∧
      (∃ c ∈ rootedRetainedGridCorners (B := B) digits n P, completeLineAtSite (B := B) c x act₁) ↔ _
  rw [hc]
  let corners := rootedRetainedGridCorners (B := B) digits n Q
  let contained := rootedRetainedGridCorners_subset (B := B) digits n Q
  change _ ↔ x ∈ V.retainedCore ω mark corners contained
  let corner := gridCellCorner B (gridCellIndex B x)
  have hu := rootedRetainedGridCorners_unique (B := B) digits n Q x
  rw [mem_retainedCore_of_uniqueCell V ω mark corners contained corner x hu]
  constructor
  · rintro ⟨_,hm,c,hc,L,k,hx,hline⟩
    have he : c = corner := hu c hc (hx ▸ L.site_mem_cell c k)
    subst c
    exact ⟨hm,hc,L,k,hx,fun j side =>
      (hAct _ (contained corner hc (L.site_mem_cell corner j)) _).mp (hline j side)⟩
  · rintro ⟨hm,hc,L,k,hx,hline⟩
    exact ⟨contained corner hc (hx ▸ L.site_mem_cell corner k),hm,corner,hc,L,k,hx,
      fun j side => (hAct _ (contained corner hc (L.site_mem_cell corner j)) _).mpr (hline j side)⟩

end LorentzMirror.Homogenization
