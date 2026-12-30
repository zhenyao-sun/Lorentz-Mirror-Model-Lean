import LorentzMirror.Moments.PathChronology
import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Moments.DirectedCutGraph
import Mathlib.Data.Fintype.Sigma

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

noncomputable section

/-- Two different indices of a labelled compressed route cannot have
the same physical dart prior to the first stop. -/
theorem route_injective (e : V.Jump ω core) : Function.Injective (V.route ω core e) := by
  intro i j h
  apply Fin.ext
  apply (V.alternating ω core).route_index_unique e i.isLt j.isLt
  exact Subtype.ext h

/-- A dart belongs to at most one oriented route. Along that route its
elementary crossing index is also unique. -/
theorem route_all_injective :
    Function.Injective (fun z : Σ e : V.Jump ω core, Fin ((V.alternating ω core).length e) =>
      V.route ω core z.1 z.2) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hef := (V.alternating ω core).route_departure_unique i.isLt j.isLt (Subtype.ext h)
  subst f
  exact congrArg (Sigma.mk e) (V.route_injective ω core e h)

/-- The two orientations of all compressed routes together use at most
four times the dimension in elementary darts per site. The same bound
holds for any chosen orientation, regardless of the cuts and the marks. -/
theorem route_total_length_le :
    (∑ e : V.Jump ω core, (V.alternating ω core).length e) ≤ 4 * d * V.sites.card := by
  classical
  have hterm : Fintype.card V.Terminal ≤ Fintype.card V.PortAt :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hport : Fintype.card V.PortAt = V.sites.card * (d * 2) := by
    simp [Port]
  have h := Fintype.card_le_of_injective _ (V.route_all_injective ω core)
  rw [Fintype.card_sigma, Fintype.card_sum] at h
  simp only [Fintype.card_fin] at h
  rw [hport] at hterm h
  calc
    _ ≤ V.sites.card * (d * 2) + V.sites.card * (d * 2) :=
      h.trans (Nat.add_le_add_left hterm _)
    _ = _ := by ring

/-- Uniform linear bound for the first aggregate sampled duration moment
on the actual graph. Every selected arrow has a nonempty physical route. -/
theorem arrow_count_le (O : V.Orientation ω core) :
    Fintype.card (V.Arrow ω core O) ≤ 4 * d * V.sites.card := by
  classical
  have h := Fintype.card_le_of_injective
    (fun e : V.Arrow ω core O => (⟨e.val, ⟨0, (V.alternating ω core).length_pos e.val⟩⟩ :
      Σ e : V.Jump ω core, Fin ((V.alternating ω core).length e)))
    (fun e f hef => Subtype.ext (congrArg Sigma.fst hef))
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  exact h.trans (V.route_total_length_le ω core)

/-- At most (2d) selected interior visits of a physical route can lie
at a single lattice site. This applies to any selection of indices,
including the sites on qualifying transverse complete lines. -/
theorem route_selected_sites_card (e : V.Jump ω core)
    (J : Finset (Fin ((V.alternating ω core).length e)))
    (port : J → V.PortAt) (hport : ∀ j : J, V.route ω core e j.val = .inl (port j)) :
    J.card ≤ 2 * d *
      (Finset.univ.image (fun j : J => (port j).1.val)).card := by
  classical
  let S := Finset.univ.image (fun j : J => (port j).1.val)
  let tag (j : J) : S × Port d := (⟨(port j).1.val, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩,
    (port j).2)
  have hi : Function.Injective tag := by
    intro j k h
    have hsite : (port j).1.val = (port k).1.val :=
      congrArg (fun q : S × Port d => q.1.val) h
    have hport' : (port j).2 = (port k).2 := congrArg (fun q : S × Port d => q.2) h
    have he : port j = port k := Prod.ext (Subtype.ext hsite) hport'
    apply Subtype.ext
    exact V.route_injective ω core e ((hport j).trans (by rw [he, hport k]))
  have h := Fintype.card_le_of_injective tag hi
  have hc : Fintype.card (Port d) = 2 * d := by
    change Fintype.card (Fin d × Bool) = 2 * d
    simp [mul_comm]
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hc, mul_comm S.card] at h
  exact h

/-- A strict interior index in a compressed jump cannot lie at an
unexposed core site. -/
theorem route_interior_not_core (e : V.Jump ω core)
    (i : Fin ((V.alternating ω core).length e)) (hi : 0 < i.val)
    (a : V.PortAt) (ha : V.route ω core e i = .inl a) : a.1.val ∉ core := by
  classical
  intro hcore
  apply (V.alternating ω core).not_stop_of_lt_length e hi i.isLt
  apply Subtype.ext
  change V.exposedTurn ω core (V.route ω core e i) = V.route ω core e i
  rw [ha]
  simp [exposedTurn, hcore]

/-- A route visit on a complete line in a retained cell forces a blank
mark if the visit is strictly between the two stops of the jump. -/
theorem route_interior_completeLine_blank {B : ℕ} (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (c : Site d) (hc : c ∈ corners) (L : CellLine d B) (k : Fin B)
    (hL : V.CompleteLine ω (hcell c hc) L)
    (e : V.Jump ω (V.retainedCore ω mark corners hcell))
    (i : Fin ((V.alternating ω (V.retainedCore ω mark corners hcell)).length e)) (hi : 0 < i.val)
    (a : V.PortAt) (ha : V.route ω (V.retainedCore ω mark corners hcell) e i = .inl a)
    (he : a.1.val = L.site c k) : mark (L.site c k) = false := by
  have hn := V.route_interior_not_core ω (V.retainedCore ω mark corners hcell) e i hi a ha
  cases hm : mark (L.site c k) with
  | false => rfl
  | true =>
    apply (hn ?_).elim
    rw [he]
    exact V.line_mark_mem_retainedCore ω mark corners hcell hc L k hL hm

end

end LorentzMirror.Moments.CutVolume
