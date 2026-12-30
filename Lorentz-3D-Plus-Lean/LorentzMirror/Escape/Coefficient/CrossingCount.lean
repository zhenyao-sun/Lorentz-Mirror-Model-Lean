import LorentzMirror.Escape.Coefficient.RunCrossings
import LorentzMirror.Escape.Coefficient.AlternatingSchedule

open Finset

namespace LorentzMirror.Escape.Coefficient.RunSchedule

variable {d : ℕ} (r : RunSchedule d)

noncomputable def crossingSites : Finset (Site d) := by
  classical
  exact ((range r.period).image r.arrival).filter
    (fun x => ∃ t < r.period, ∃ u < r.period, t ≠ u ∧ r.arrival t = x ∧ r.arrival u = x)

def axisRuns (i : Fin d) : Finset ℕ :=
  (range r.count).filter fun j => (r.port j).1 = i

private theorem crossing_has_axis_pair {i k : Fin d} (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) {x : Site d} (hx : x ∈ r.crossingSites) :
    ∃ a ∈ r.axisRuns i, ∃ b ∈ r.axisRuns k,
      (∀ q ≠ i, x q = r.corner a q) ∧ (∀ q ≠ k, x q = r.corner b q) := by
  classical
  obtain ⟨t,ht,u,hu,hne,htx,hux⟩ := (mem_filter.mp hx).2
  obtain ⟨a,ha,hat,hat'⟩ := r.exists_run ht
  obtain ⟨b,hb,hbu,hbu'⟩ := r.exists_run hu
  have hn : (r.port a).1 ≠ (r.port b).1 := by
    intro h
    apply hne
    apply r.arrival_inj_on_axis hlines ht hu _ (htx.trans hux.symm)
    rwa [r.velocity_on_run ha hat hat',r.velocity_on_run hb hbu hbu']
  have hcoord (t j : ℕ) (hj : j < r.count) (hlo : r.time j ≤ t) (hhi : t < r.time (j+1))
      (he : r.arrival t = x) (q : Fin d) (hq : q ≠ (r.port j).1) :
      x q = r.corner j q := he ▸ r.arrival_off hj hlo hhi hq
  rcases halt.1 a ha with hai | hak <;> rcases halt.1 b hb with hbi | hbk
  · exact (hn (hai.trans hbi.symm)).elim
  · exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,hai⟩,b,mem_filter.mpr ⟨mem_range.mpr hb,hbk⟩,
      fun q hq => hcoord t a ha hat hat' htx q (hai ▸ hq),
      fun q hq => hcoord u b hb hbu hbu' hux q (hbk ▸ hq)⟩
  · exact ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,hbi⟩,a,mem_filter.mpr ⟨mem_range.mpr ha,hak⟩,
      fun q hq => hcoord u b hb hbu hbu' hux q (hbi ▸ hq),
      fun q hq => hcoord t a ha hat hat' htx q (hak ▸ hq)⟩
  · exact (hn (hak.trans hbk.symm)).elim

/-- A crossing determines the two runs that cross there. A pair of
transverse coordinate lines can meet at at most one point. -/
theorem crossingSites_card_le {i k : Fin d} (hik : i ≠ k) (hlines : r.DistinctLines)
    (halt : r.RunsAlternate i k) :
    r.crossingSites.card ≤ (r.axisRuns i).card * (r.axisRuns k).card := by
  classical
  let f (x : Site d) : ℕ × ℕ :=
    if hx : x ∈ r.crossingSites then
      let h := r.crossing_has_axis_pair hlines halt hx
      (Classical.choose h,Classical.choose (Classical.choose_spec h).2)
    else (0,0)
  have hf (x : Site d) (hx : x ∈ r.crossingSites) :
      f x ∈ (r.axisRuns i).product (r.axisRuns k) ∧
      (∀ q ≠ i, x q = r.corner (f x).1 q) ∧
      (∀ q ≠ k, x q = r.corner (f x).2 q) := by
    have h := r.crossing_has_axis_pair hlines halt hx
    have ha := Classical.choose_spec h
    have hb := Classical.choose_spec ha.2
    simp only [f,dite_eq_left hx,mem_product]
    exact ⟨Finset.mem_product.mpr ⟨ha.1,hb.1⟩,hb.2⟩
  have hi : Set.InjOn f (r.crossingSites : Set (Site d)) := by
    intro x hx y hy he
    ext q
    by_cases hq : q = i
    · have hk : q ≠ k := hq ▸ hik
      rw [(hf x hx).2.2 q hk,(hf y hy).2.2 q hk,he]
    · rw [(hf x hx).2.1 q hq,(hf y hy).2.1 q hq,he]
  rw [← card_image_of_injOn hi,← card_product]
  exact card_le_card (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hf x hx).1)

end LorentzMirror.Escape.Coefficient.RunSchedule
