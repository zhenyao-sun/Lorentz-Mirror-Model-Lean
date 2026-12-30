import LorentzMirror.Moments.Balance
import LorentzMirror.Moments.Dirichlet

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

def DirectedAdj (x y : I ⊕ T) : Prop := ∃ e, G.tail e = x ∧ G.head e = y

def ReachesSink : Prop :=
  ∀ x : I, ∃ t : T, Relation.ReflTransGen G.DirectedAdj (.inl x) (.inr t)

/-- In a finite balanced network, every vertex with an undirected route to
ground has a directed route to some terminal. The proof tests the indicator
of the directed reachable set in the grounded energy. -/
theorem reachesSink_of_balanced (hb : G.Balanced) (hg : G.ReachesGround) : G.ReachesSink := by
  classical
  intro x
  by_contra h
  let R : I ⊕ T → Prop := Relation.ReflTransGen G.DirectedAdj (.inl x)
  have hr (t : T) : ¬ R (.inr t) := fun ht => h ⟨t, ht⟩
  let u : I → ℝ := fun y => if R (.inl y) then 1 else 0
  have hu (y : I ⊕ T) : zeroExtend u y = if R y then 1 else 0 := by
    cases y with
    | inl => rfl
    | inr t => simp [hr t]
  have hg_nn (e : E) : 0 ≤ G.gradient (zeroExtend u) e := by
    rw [gradient, hu, hu, sub_nonneg]
    by_cases ht : R (G.tail e)
    · have hh : R (G.head e) := ht.tail ⟨e, rfl, rfl⟩
      simp [ht, hh]
    · by_cases hh : R (G.head e) <;> simp [ht, hh]
  have hsum : (∑ e, G.gradient (zeroExtend u) e) = 0 := by
    have heq :
        (∑ y, u y * G.outDegree y) = ∑ y, u y * G.inDegree y :=
      Finset.sum_congr rfl fun y _ => by rw [hb y]
    simp only [outDegree, inDegree, G.sum_mul_outFlux, G.sum_mul_inFlux, mul_one] at heq
    simp only [gradient, Finset.sum_sub_distrib, heq, sub_self]
  have hgrad (e : E) : G.gradient (zeroExtend u) e = 0 := by
    have he := Finset.single_le_sum (fun e _ => hg_nn e) (Finset.mem_univ e)
    rw [hsum] at he
    exact le_antisymm he (hg_nn e)
  have he : G.energy u = 0 := by simp [energy, energyPair, hgrad]
  have hzero := congrFun (G.eq_zero_of_energy_eq_zero hg he) x
  have hx : R (.inl x) := .refl
  have hux : u x = 1 := by simp [u, hx]
  rw [hux] at hzero
  exact one_ne_zero hzero

omit [Fintype I] in
theorem positive_outDegree (hg : G.ReachesSink) (x : I) : 0 < G.outDegree x := by
  classical
  obtain ⟨t, ht⟩ := hg x
  have hfirst := ht.cases_head
  rcases hfirst with h | ⟨v, ⟨e, he, _⟩, _⟩
  · cases h
  · unfold outDegree outFlux
    have hmem : e ∈ (Finset.univ : Finset E) := Finset.mem_univ e
    have hs := Finset.single_le_sum
      (f := fun a => if G.tail a = .inl x then (1 : ℝ) else 0)
      (fun a _ => by split <;> norm_num) hmem
    simp only [he, ite_true] at hs
    exact zero_lt_one.trans_le hs

end LorentzMirror.Moments.DirectedNetwork

namespace LorentzMirror.Moments.CutVolume

theorem physicalOrientation_reachesSink {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) :
    (V.directed ω core (V.orientationFromSigns ω core s)).ReachesSink :=
  (V.directed ω core (V.orientationFromSigns ω core s)).reachesSink_of_balanced
    (V.orientationFromSigns_balanced ω core s) (V.reachesGround ω core _)

end LorentzMirror.Moments.CutVolume
