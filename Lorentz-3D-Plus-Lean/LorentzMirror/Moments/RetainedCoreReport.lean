import LorentzMirror.Moments.RetainedFairReport
import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Moments.ActivityBridge

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention LorentzMirror.Homogenization
open scoped Classical

variable {d B : ℕ} (V : CutVolume d)

/-- Reconstruct the actual complete-line core from its finite mark and
activity tables, with the retained cell corners already supplied by the
retention rule. -/
noncomputable def retainedCoreOfTables (flags : V.sites → Bool)
    (act : V.sites → Port d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites) : Finset (Site d) :=
  V.sites.filter fun x => ∃ hx : x ∈ V.sites, flags ⟨x,hx⟩ = true ∧
    ∃ (c : Site d) (hc : c ∈ corners) (L : CellLine d B) (k : Fin B),
      (∀ l side, act ⟨L.site c l, hcell c hc (L.site_mem_cell c l)⟩ (L.axis,side) = true) ∧
      L.site c k = x

theorem retainedCoreOfTables_eq (u : FairProfile V.sites V.cuts)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (mark : Site d → Bool) (hmark : ∀ i : V.sites, mark i.val = (u.1 i).1) :
    V.retainedCoreOfTables ((fun i => (u.1 i).1)) (observedActiveBits V u) corners hcell =
      V.retainedCore (profileEnvironment V.sites u.1) mark corners hcell := by
  ext x
  simp only [retainedCoreOfTables, retainedCore, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hx', hflag, c,hc,L,k,hcomplete,he⟩
    refine ⟨hx, by simpa only [hmark ⟨x,hx'⟩] using hflag, c,hc,L,k,?_,he⟩
    intro l side
    have h := of_decide_eq_true (hcomplete l side)
    exact (V.active_iff_retention (profileEnvironment V.sites u.1) (V.lineDart (hcell c hc) L l side)).2 h.2
  · rintro ⟨hx,hflag,c,hc,L,k,hcomplete,he⟩
    refine ⟨hx,hx,by simpa only [hmark ⟨x,hx⟩] using hflag,c,hc,L,k,?_,he⟩
    intro l side
    exact decide_eq_true ⟨hcell c hc (L.site_mem_cell c l),
      (V.active_iff_retention (profileEnvironment V.sites u.1)
        (V.lineDart (hcell c hc) L l side)).1 (hcomplete l side)⟩

/-- Any cell rule based on the recorded marks and activity gives the
physical retained-cell report used by the conditional exit law. -/
noncomputable def retainedCellRule
    (corners : (V.sites → Bool) → (V.sites → Port d → Bool) → Finset (Site d))
    (hcell : ∀ f a c, c ∈ corners f a → cellSites c B ⊆ V.sites) : BoxFlags V → BoxBits V → Finset (Site d) :=
  fun f a => V.retainedCoreOfTables f a (corners f a) (hcell f a)

theorem retainedCellRule_isMarked
    (corners : (V.sites → Bool) → (V.sites → Port d → Bool) → Finset (Site d))
    (hcell : ∀ f a c, c ∈ corners f a → cellSites c B ⊆ V.sites)
    (f : V.sites → Bool) (a : V.sites → Port d → Bool) (x : V.sites)
    (hx : x.val ∈ V.retainedCellRule corners hcell f a) : f x = true := by
  obtain ⟨_,hx,hmark,_⟩ := Finset.mem_filter.mp hx
  exact hmark

end LorentzMirror.Moments.CutVolume
