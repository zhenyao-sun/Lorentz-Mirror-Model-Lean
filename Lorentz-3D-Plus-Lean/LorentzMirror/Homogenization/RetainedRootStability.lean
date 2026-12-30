import LorentzMirror.Homogenization.ActivityLimit
import LorentzMirror.Escape.Retention.CutRetention
import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Moments.ActivityBridge

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d : ℕ} {L : ℕ → Type*}

/-- A local base-level goodness test uses only a finite physical footprint
and is monotone when more darts are active. -/
structure LocalActivityTest (d : ℕ) (L : Type*) where
  footprint : L → Finset (State d)
  test : L → (State d → Prop) → Prop
  local_agreement : ∀ x {a b : State d → Prop},
    (∀ s ∈ footprint x, a s ↔ b s) → (test x a ↔ test x b)
  monotone : ∀ x {a b : State d → Prop}, (∀ s, a s → b s) → test x a → test x b

/-- The finite test at any prescribed hierarchy level has an eventual
stable value once each base test stabilizes. -/
theorem goodAt_eventually_congr (children : ∀ j, L (j + 1) → Finset (L j))
    {ι : Type*} {l : Filter ι} (baseₙ : ι → L 0 → Prop) (base : L 0 → Prop)
    (hbase : ∀ x, ∀ᶠ n in l, baseₙ n x ↔ base x) :
    ∀ j x, ∀ᶠ n in l, goodAt children (baseₙ n) j x ↔ goodAt children base j x := by
  intro j
  induction j with
  | zero => exact hbase
  | succ j ih =>
    intro x
    have hch : ∀ᶠ n in l, ∀ c ∈ children j x,
        goodAt children (baseₙ n) j c ↔ goodAt children base j c :=
      (eventually_all_finite (children j x).finite_toSet).mpr (fun c _ => ih c)
    filter_upwards [hch] with n hc
    have he : ((children j x).filter fun c => ¬ goodAt children (baseₙ n) j c) =
        (children j x).filter fun c => ¬ goodAt children base j c := by
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right fun hm => not_congr (hc c hm)
    unfold goodAt
    rw [he]

/-- At positive cut rate a preserved nested hierarchy can be exhausted
without a rate estimate on the high levels. A genuinely retained root
passes every finite truncation by activity monotonicity. A nonretained
root has a failed finite ancestor, which eventually appears in every
exhaustion. -/
theorem rooted_retention_eventually_ae (ω : Environment d) (rate : I)
    (hpos : 0 < (rate : ℝ)) (T : LocalActivityTest d (L 0))
    (children : ∀ j, L (j + 1) → Finset (L j)) (ancestor : ∀ j, L j)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (height : ℕ → ℕ) (hheight : Tendsto height atTop atTop) :
    ∀ᵐ cut ∂Moments.latticeCutLaw d rate, ∀ᶠ n in atTop,
      (∀ j ≤ height n, goodAt children
        (fun x => T.test x (Active ω (keptBonds (boxes n) (cutSet cut)))) j (ancestor j)) ↔
      ∀ j, goodAt children (fun x => T.test x (Active ω (infiniteKept cut))) j (ancestor j) := by
  filter_upwards [eventually_boxActivity_iff_ae ω rate hpos boxes hex] with cut hActive
  let baseₙ n (x : L 0) := T.test x (Active ω (keptBonds (boxes n) (cutSet cut)))
  let base (x : L 0) := T.test x (Active ω (infiniteKept cut))
  have hlocal (x : L 0) : ∀ᶠ n in atTop, baseₙ n x ↔ base x := by
    have hx := (eventually_all_finite (T.footprint x).finite_toSet).mpr (fun s _ => hActive s)
    exact hx.mono fun n h => T.local_agreement x h
  have hMono (n : ℕ) (x : L 0) : base x → baseₙ n x :=
    T.monotone x (fun _ => active_of_fewer_kept (boxKept_subset_infinite cut (boxes n)))
  change ∀ᶠ n in atTop,
    (∀ j ≤ height n, goodAt children (baseₙ n) j (ancestor j)) ↔
      ∀ j, goodAt children base j (ancestor j)
  by_cases hret : ∀ j, goodAt children base j (ancestor j)
  · exact Eventually.of_forall fun n => ⟨fun _ => hret,
      fun h j _ => goodAt_mono children (hMono n) j (ancestor j) (h j)⟩
  · push Not at hret
    obtain ⟨j,hj⟩ := hret
    have hSame := goodAt_eventually_congr children baseₙ base hlocal j (ancestor j)
    filter_upwards [hheight.eventually_ge_atTop j, hSame] with n hn hh
    exact ⟨fun h => (hj (hh.mp (h j hn))).elim, fun h => (hj (h j)).elim⟩

open LorentzMirror.Moments

/-- The complete-line predicate at a named site only looks at physical
darts in its own base cell. -/
def completeLineAtSite {B : ℕ} (corner x : Site d) (activity : State d → Prop) : Prop :=
  ∃ (L : CutVolume.CellLine d B) (k : Fin B), L.site corner k = x ∧
    ∀ j : Fin B, ∀ side : Bool, activity (L.site corner j, L.axis, side)

private theorem completeLineAtSite_agreement {B : ℕ} (corner x : Site d)
    {a b : State d → Prop}
    (h : ∀ z ∈ CutVolume.cellSites corner B, ∀ p, a (z,p) ↔ b (z,p)) :
    completeLineAtSite (B := B) corner x a ↔ completeLineAtSite (B := B) corner x b := by
  constructor
  · rintro ⟨L,k,he,hL⟩
    exact ⟨L,k,he,fun j s => (h _ (L.site_mem_cell corner j) _).mp (hL j s)⟩
  · rintro ⟨L,k,he,hL⟩
    exact ⟨L,k,he,fun j s => (h _ (L.site_mem_cell corner j) _).mpr (hL j s)⟩

/-- At a site in its unique ambient tile, the actual finite core event is
the conjunction of marking, retention of that tile, and the post-cut
complete-line test. -/
theorem mem_retainedCore_of_uniqueCell {B : ℕ} (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (corner x : Site d)
    (unique : ∀ c ∈ corners, x ∈ CutVolume.cellSites c B → c = corner) :
    x ∈ V.retainedCore ω mark corners hcell ↔
      mark x = true ∧ corner ∈ corners ∧
      completeLineAtSite (B := B) corner x (Active ω (keptBonds V.sites V.cuts)) := by
  classical
  unfold CutVolume.retainedCore
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,hx,c,hc,L,k,hL,he⟩
    have hc' : c = corner := unique c hc (he ▸ L.site_mem_cell c k)
    subst c
    refine ⟨hx,hc,L,k,he,fun j s => ?_⟩
    exact (V.active_iff_retention ω (V.lineDart (hcell corner hc) L j s)).mp (hL j s)
  · rintro ⟨hx,hc,L,k,he,hL⟩
    refine ⟨hcell corner hc (he ▸ L.site_mem_cell corner k),hx,corner,hc,L,k,fun j s => ?_,he⟩
    exact (V.active_iff_retention ω (V.lineDart (hcell corner hc) L j s)).mpr (hL j s)

/-- The physical complete-line component of the core test stabilizes in
a fixed named base cell. -/
theorem completeLineAtSite_eventually_ae {B : ℕ} (ω : Environment d) (rate : I)
    (hpos : 0 < (rate : ℝ)) (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (corner x : Site d) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      completeLineAtSite (B := B) corner x (Active ω (keptBonds (boxes n) (cutSet cut))) ↔
        completeLineAtSite (B := B) corner x (Active ω (infiniteKept cut)) := by
  filter_upwards [eventually_boxActivity_iff_ae ω rate hpos boxes hex] with cut h
  have hs : ∀ᶠ n in atTop, ∀ z ∈ CutVolume.cellSites corner B, ∀ p : Port d,
      Active ω (keptBonds (boxes n) (cutSet cut)) (z,p) ↔ Active ω (infiniteKept cut) (z,p) :=
    (eventually_all_finite (CutVolume.cellSites corner B).finite_toSet).mpr fun z _ =>
      eventually_all.mpr fun p => h (z,p)
  exact hs.mono fun _ h => completeLineAtSite_agreement corner x h

/-- In a fixed ambient rooted hierarchy, the actual retained-core event
at a site converges to its marked complete-line test and its infinite
retention chain. The finite corner set is the actual input to
`retainedCore`, with a single containing ambient tile. -/
theorem retainedCore_site_eventually_ae {B : ℕ} (ω : Environment d) (rate : I)
    (hpos : 0 < (rate : ℝ)) (baseTest : LocalActivityTest d (L 0))
    (children : ∀ j, L (j + 1) → Finset (L j)) (ancestor : ∀ j, L j)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (height : ℕ → ℕ) (hheight : Tendsto height atTop atTop)
    (mark : Site d → Bool) (corner x : Site d)
    (corners : (PhysicalBond d → Bool) → ℕ → Finset (Site d))
    (hcell : ∀ cut n c, c ∈ corners cut n → CutVolume.cellSites c B ⊆ boxes n)
    (huniq : ∀ cut n c, c ∈ corners cut n → x ∈ CutVolume.cellSites c B → c = corner)
    (halign : ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop, corner ∈ corners cut n ↔
      ∀ j ≤ height n, goodAt children
        (fun c => baseTest.test c (Active ω (keptBonds (boxes n) (cutSet cut)))) j (ancestor j)) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      x ∈ (CutVolume.mk (boxes n) cut).retainedCore ω mark (corners cut n)
        (hcell cut n) ↔
      mark x = true ∧ (∀ j, goodAt children
        (fun c => baseTest.test c (Active ω (infiniteKept cut))) j (ancestor j)) ∧
      completeLineAtSite (B := B) corner x (Active ω (infiniteKept cut)) := by
  filter_upwards [halign,
    rooted_retention_eventually_ae ω rate hpos baseTest children ancestor boxes hex height hheight,
    completeLineAtSite_eventually_ae (B := B) ω rate hpos boxes hex corner x] with cut hc hr hl
  filter_upwards [hc,hr,hl] with n hn hrn hln
  rw [mem_retainedCore_of_uniqueCell (CutVolume.mk (boxes n) cut) ω mark
    (corners cut n) (hcell cut n) corner x (huniq cut n), hn, hrn]
  exact and_congr_right fun _ => and_congr_right fun _ => hln

end LorentzMirror.Homogenization
