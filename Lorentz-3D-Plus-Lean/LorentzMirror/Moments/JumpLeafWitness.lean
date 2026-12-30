import LorentzMirror.Moments.RecursiveJumpWitness

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d)
variable (mark : Site d → Bool) (corners : Finset (Site d))
variable (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

local notation "core" => V.retainedCore ω mark corners hcell

/-- Assemble the actual qualifying visits from spatially disjoint
leaves. At most (2d) visits can be charged to a site, and every
qualifying strict-interior site of the jump is blank. -/
theorem markedJump_leaf_sites (e : V.Jump ω core) {F : Type*} [Fintype F]
    (leaf : F → V.RouteSection ω core e)
    (separated : Pairwise (fun a b => (leaf a).SiteDisjoint (leaf b)))
    (visits : F → Finset (Fin ((V.alternating ω core).length e)))
    (within : ∀ a (j : visits a),
      (leaf a).start ≤ j.val.val ∧ j.val.val ≤ (leaf a).start + (leaf a).length)
    (strict : ∀ a (j : visits a), 0 < j.val.val)
    (port : ∀ a, visits a → V.PortAt)
    (hport : ∀ a (j : visits a), V.route ω core e j.val = .inl (port a j))
    (good : ∀ a (j : visits a), ∃ (c : Site d) (hc : c ∈ corners)
      (L : CellLine d B) (k : Fin B), V.CompleteLine ω (hcell c hc) L ∧
        (port a j).1.val = L.site c k)
    (N : ℕ) (enough : ∀ a, N ≤ (visits a).card) :
    ∃ sites : Finset (Site d), sites ⊆ V.sites ∧
      N * Fintype.card F ≤ 2 * d * sites.card ∧ ∀ x ∈ sites, mark x = false := by
  classical
  let points (a : F) := Finset.univ.image (fun j : visits a => (port a j).1.val)
  let sites := Finset.univ.biUnion points
  have hsite (a : F) (j : visits a) : ∃ i ≤ (leaf a).length, (leaf a).site i = (port a j).1.val := by
    obtain ⟨hl, hr⟩ := within a j
    refine ⟨j.val.val - (leaf a).start, by omega, ?_⟩
    unfold RouteSection.site
    rw [show (leaf a).start + (j.val.val - (leaf a).start) = j.val.val by omega]
    exact congrArg V.dartSite (hport a j)
  have hd : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint points := by
    intro a _ b _ hab
    change Disjoint (points a) (points b)
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    obtain ⟨s, hs, hsi⟩ := hsite a i
    obtain ⟨t, ht, htj⟩ := hsite b j
    exact separated hab s hs t ht (hsi.trans (hi.trans (hj.symm.trans htj.symm)))
  refine ⟨sites, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxa
    exact (port a j).1.property
  · rw [show sites.card = ∑ a, (points a).card from Finset.card_biUnion hd, Finset.mul_sum]
    calc
      _ = ∑ _ : F, N := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        (enough a).trans (V.route_selected_sites_card ω core e (visits a) (port a) (hport a))
  · intro x hx
    obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨c, hc, L, k, hL, he⟩ := good a j
    rw [he]
    exact V.route_interior_completeLine_blank ω mark corners hcell c hc L k hL
      e j.val (strict a j) (port a j) (hport a j) he

end LorentzMirror.Moments.CutVolume
