import LorentzMirror.Homogenization.PhysicalCurrentIncidence
import LorentzMirror.Moments.ActualJumpMoments

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

section Network

variable {I T E : Type*} [Fintype I] [Fintype E]
  (G : DirectedNetwork I T E)

noncomputable def currentStar (x : I) : Finset E :=
  Finset.univ.filter fun e => G.tail e = .inl x ∨ G.head e = .inl x

noncomputable def windowEnds (e : E) : Finset I :=
  Finset.univ.filter fun x => e ∈ currentStar G x

theorem card_windowEnds_le (e : E) : (windowEnds G e).card ≤ 2 := by
  unfold windowEnds
  cases ht : G.tail e <;> cases hh : G.head e
  · rename_i x y
    have h : (Finset.univ.filter fun z => e ∈ currentStar G z) ⊆ {x, y} := by
      intro z hz
      simpa [currentStar, ht, hh, eq_comm] using hz
    exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · rename_i x y
    have h : (Finset.univ.filter fun z => e ∈ currentStar G z) ⊆ {x} := by
      intro z hz
      simpa [currentStar, ht, hh, eq_comm] using hz
    exact (Finset.card_le_card h).trans (by simp)
  · rename_i x y
    have h : (Finset.univ.filter fun z => e ∈ currentStar G z) ⊆ {y} := by
      intro z hz
      simpa [currentStar, ht, hh, eq_comm] using hz
    exact (Finset.card_le_card h).trans (by simp)
  · simp [currentStar, ht, hh]

/-- An edge window can advance through an interior endpoint only.
The stationary step lets the same window include shorter paths. -/
noncomputable def windowNeighbors (e : E) : Finset E :=
  insert e ((windowEnds G e).biUnion (currentStar G))

theorem mem_windowNeighbors_symm {e f : E} (h : f ∈ windowNeighbors G e) :
    e ∈ windowNeighbors G f := by
  rcases Finset.mem_insert.mp h with he | hf
  · subst f
    exact Finset.mem_insert_self _ _
  · obtain ⟨x,hx,hfx⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfx⟩,
        (Finset.mem_filter.mp hx).2⟩)

theorem card_windowNeighbors_le (D : ℕ) (hD : ∀ x, (currentStar G x).card ≤ D) (e : E) :
    (windowNeighbors G e).card ≤ 2 * D + 1 := by
  unfold windowNeighbors
  calc
    _ ≤ ((windowEnds G e).biUnion (currentStar G)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ x ∈ windowEnds G e, (currentStar G x).card) + 1 :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (windowEnds G e).card * D + 1 := by
      gcongr
      calc
        _ ≤ ∑ _x ∈ windowEnds G e, D := Finset.sum_le_sum fun x _ => hD x
        _ = _ := by simp
    _ ≤ 2 * D + 1 := by gcongr; exact card_windowEnds_le G e

/-- All slots that can read a discarded route within the indicated
number of successive interior incidences. -/
noncomputable def currentWindowSpoiled : ℕ → Finset E → Finset E
  | 0, bad => bad
  | k + 1, bad => (currentWindowSpoiled k bad).biUnion (windowNeighbors G)

theorem currentWindowSpoiled_subset_succ (k : ℕ) (bad : Finset E) :
    currentWindowSpoiled G k bad ⊆ currentWindowSpoiled G (k + 1) bad :=
  fun e he => Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩

theorem currentWindowSpoiled_mono_radius (bad : Finset E) :
    Monotone fun k => currentWindowSpoiled G k bad :=
  monotone_nat_of_le_succ fun k => currentWindowSpoiled_subset_succ G k bad

omit [Fintype I] [Fintype E] in
private theorem currentBall_prepend {x y z : I} (k : ℕ)
    (hxy : currentStep G x y) (hyz : currentBall G y k z) : currentBall G x (k + 1) z := by
  induction k generalizing z with
  | zero =>
    change y = z at hyz
    subst z
    exact ⟨x, rfl, hxy⟩
  | succ k ih =>
    obtain ⟨u, hu, huz⟩ := hyz
    exact ⟨u, ih hu, huz⟩

private theorem currentBall_symm {x y : I} (k : ℕ) (h : currentBall G x k y) :
    currentBall G y k x := by
  induction k generalizing y with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨z, hz, hzy⟩ := h
    have hyz : currentStep G y z := by
      rcases hzy with h | ⟨e,h | h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨e, Or.inr ⟨h.2, h.1⟩⟩
      · exact Or.inr ⟨e, Or.inl ⟨h.2, h.1⟩⟩
    exact currentBall_prepend G k hyz (ih hz)

private theorem currentWindowSpoiled_of_shared_star {f e : E} {x : I} (k : ℕ)
    (bad : Finset E) (hf : f ∈ currentWindowSpoiled G k bad)
    (hf' : f ∈ currentStar G x) (he : e ∈ currentStar G x) :
    e ∈ currentWindowSpoiled G (k + 1) bad :=
  Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩, he⟩)⟩

private theorem exists_spoiled_at_ball (bad : Finset E) {y x : I} (k : ℕ)
    (hball : currentBall G y k x) {f : E} (hbad : f ∈ bad) (hf : f ∈ currentStar G y) :
    ∃ e ∈ currentWindowSpoiled G k bad, e ∈ currentStar G x := by
  induction k generalizing x with
  | zero => exact ⟨f, hbad, hball ▸ hf⟩
  | succ k ih =>
    obtain ⟨u, hu, hux⟩ := hball
    obtain ⟨e, he, heu⟩ := ih hu
    rcases hux with h | ⟨a, ha | ha⟩
    · exact ⟨e, currentWindowSpoiled_subset_succ G k bad he, h ▸ heu⟩
    · have hau : a ∈ currentStar G u := by simp [currentStar,ha.1]
      have hax : a ∈ currentStar G x := by simp [currentStar,ha.2]
      exact ⟨a, currentWindowSpoiled_of_shared_star G k bad he heu hau, hax⟩
    · have hau : a ∈ currentStar G u := by simp [currentStar,ha.1]
      have hax : a ∈ currentStar G x := by simp [currentStar,ha.2]
      exact ⟨a, currentWindowSpoiled_of_shared_star G k bad he heu hau, hax⟩

/-- If an edge slot is kept, every star read by its heat polynomial's
vertex balls, including the stars that supply the coordinate force,
contains only short physical routes. -/
theorem short_currentStar_of_not_spoiled (bad : Finset E) (N : ℕ) {e f : E} {x y : I}
    (he : e ∉ currentWindowSpoiled G N bad) (hx : e ∈ currentStar G x)
    (k : ℕ) (hk : k < N) (hxy : currentBall G x k y) (hf : f ∈ currentStar G y) :
    f ∉ bad := by
  intro hb
  obtain ⟨g, hg, hgx⟩ := exists_spoiled_at_ball G bad k (currentBall_symm G k hxy) hb hf
  exact he ((currentWindowSpoiled_mono_radius G bad) (Nat.succ_le_of_lt hk)
    (currentWindowSpoiled_of_shared_star G k bad hg hgx hx))

theorem card_currentWindowSpoiled_le (D : ℕ) (hD : ∀ x, (currentStar G x).card ≤ D)
    (k : ℕ) (bad : Finset E) :
    (currentWindowSpoiled G k bad).card ≤ bad.card * (2 * D + 1)^k := by
  induction k with
  | zero => simp [currentWindowSpoiled]
  | succ k ih =>
    rw [currentWindowSpoiled, pow_succ, ← mul_assoc]
    exact Finset.card_biUnion_le.trans <| calc
      _ ≤ ∑ _e ∈ currentWindowSpoiled G k bad, (2 * D + 1) :=
        Finset.sum_le_sum fun e _ => card_windowNeighbors_le G D hD e
      _ = (currentWindowSpoiled G k bad).card * (2 * D + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right (2 * D + 1) ih

noncomputable def currentWindowDiscard (k : ℕ) (bad : Finset E) (J : E → ℝ) (e : E) : ℝ :=
  if e ∈ currentWindowSpoiled G k bad then 0 else J e

/-- Exact counting estimate for the square error of setting spoiled
slots of a bounded current to zero. -/
theorem currentWindowDiscard_sq_le (D k : ℕ) (hD : ∀ x, (currentStar G x).card ≤ D)
    (bad : Finset E) (J : E → ℝ) (M : ℝ) (hM : ∀ e, (J e)^2 ≤ M^2) :
    (∑ e : E, (J e - currentWindowDiscard G k bad J e)^2) ≤
      (bad.card : ℝ) * (2 * (D : ℝ) + 1)^k * M^2 := by
  let S := currentWindowSpoiled G k bad
  have hsum : (∑ e : E, (J e - if e ∈ S then 0 else J e)^2) =
      ∑ e ∈ S, (J e)^2 := by
    rw [show S = Finset.univ.filter (· ∈ S) by ext; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ S <;> simp [he]
  change (∑ e : E, (J e - if e ∈ S then 0 else J e)^2) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ _e ∈ S, M^2 := Finset.sum_le_sum fun e _ => hM e
    _ = (S.card : ℝ) * M^2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
      exact_mod_cast card_currentWindowSpoiled_le G D hD k bad

end Network

section Physical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

/-- The window count uses the actual physical core degree, including
parallel arrows and loops. -/
theorem physical_currentStar_card_le (x : V.Interior ω K) :
    (currentStar G x).card ≤ 2 * d := by
  let out := Finset.univ.filter fun e => (G).tail e = .inl x
  let inn := Finset.univ.filter fun e => (G).head e = .inl x
  have hs : currentStar G x = out ∪ inn := by
    ext e
    simp [currentStar, out, inn]
  have hout : (out.card : ℝ) = (G).outDegree x := by
    let p := fun e => (G).tail e = .inl x
    have hsum := Finset.sum_filter (s := Finset.univ) (p := p) (f := fun _ => (1 : ℝ))
    unfold DirectedNetwork.outDegree DirectedNetwork.outFlux
    calc
      _ = ∑ _e ∈ out, (1 : ℝ) := by simp
      _ = _ := hsum.trans (Finset.sum_congr rfl fun e _ => by
        by_cases he : p e <;> simp only [p] at he <;> simp [p, he])
  have hinn : (inn.card : ℝ) = (G).inDegree x := by
    let p := fun e => (G).head e = .inl x
    have hsum := Finset.sum_filter (s := Finset.univ) (p := p) (f := fun _ => (1 : ℝ))
    unfold DirectedNetwork.inDegree DirectedNetwork.inFlux
    calc
      _ = ∑ _e ∈ inn, (1 : ℝ) := by simp
      _ = _ := hsum.trans (Finset.sum_congr rfl fun e _ => by
        by_cases he : p e <;> simp only [p] at he <;> simp [p, he])
  have hb := V.orientationFromSigns_balanced ω K s x
  change (G).outDegree x = (G).inDegree x at hb
  have hd := V.orientationFromSigns_outDegree_le ω K s x
  change (G).outDegree x ≤ (d : ℝ) at hd
  have htotal : (out.card : ℝ) + (inn.card : ℝ) ≤ 2 * (d : ℝ) := by
    rw [hout, hinn, ← hb]
    linarith
  rw [hs]
  exact Finset.card_union_le _ _ |>.trans (by exact_mod_cast htotal)

/-- The routes discarded in the physical graph are selected by the
diameter of the actual frozen trace, including terminal routes. -/
noncomputable def physicalWindowLongArrows (R : ℕ) : Finset (V.Arrow ω K O) :=
  Finset.univ.filter fun e => R ≤ V.jumpSiteDiameter ω K e.val

/-- Quantitative cost of discarding all slots whose radius-k edge
window can read a long physical route. -/
theorem physical_currentWindowDiscard_sq_le (k R : ℕ) (J : V.Arrow ω K O → ℝ)
    (M : ℝ) (hM : ∀ e, (J e)^2 ≤ M^2) :
    (∑ e, (J e - currentWindowDiscard G k (physicalWindowLongArrows V ω K s R) J e)^2) ≤
      ((physicalWindowLongArrows V ω K s R).card : ℝ) * (2 * ((2 * d : ℕ) : ℝ) + 1)^k * M^2 :=
  currentWindowDiscard_sq_le G (2 * d) k (physical_currentStar_card_le V ω K s)
    (physicalWindowLongArrows V ω K s R) J M hM

/-- All discarded long arrows can be charged to the same
cut-independent physical labels used by the actual jump moments. -/
theorem physicalWindowLongArrows_card_mul_le (R r : ℕ) :
    ((physicalWindowLongArrows V ω K s R).card : ℝ) * (R : ℝ)^r ≤
      ∑ a : V.PortAt × Bool, ((V.dartJumpDiameter ω K (V.sampleDartLabel a) + 1 : ℕ) : ℝ)^r := by
  let bad := physicalWindowLongArrows V ω K s R
  let load (e : V.Arrow ω K O) := ((V.jumpSiteDiameter ω K e.val + 1 : ℕ) : ℝ)^r
  calc
    _ = ∑ _e ∈ bad, (R : ℝ)^r := by simp [bad]
    _ ≤ ∑ e ∈ bad, load e := by
      apply Finset.sum_le_sum
      intro e he
      have h : R ≤ V.jumpSiteDiameter ω K e.val := (Finset.mem_filter.mp he).2
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast h.trans (Nat.le_succ _)
    _ ≤ ∑ e, load e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro e _ _
      exact pow_nonneg (by positivity) _)
    _ ≤ _ := V.sum_jumpSiteDiameter_pow_le ω K O r

/-- The physical truncation cost with any available order of the actual
dart jump moments. Dividing both sums by the number of sites preserves
the bound, with the same constants for every box and cut field. -/
theorem physical_currentWindowDiscard_sq_le_dartMoments (k R r : ℕ) (hR : 0 < R)
    (J : V.Arrow ω K O → ℝ) (M : ℝ) (hM : ∀ e, (J e)^2 ≤ M^2) :
    (∑ e, (J e - currentWindowDiscard G k (physicalWindowLongArrows V ω K s R) J e)^2) ≤
      ((∑ a : V.PortAt × Bool, ((V.dartJumpDiameter ω K (V.sampleDartLabel a) + 1 : ℕ) : ℝ)^r) /
        (R : ℝ)^r) * (2 * ((2 * d : ℕ) : ℝ) + 1)^k * M^2 := by
  have hpos : 0 < (R : ℝ)^r := pow_pos (by exact_mod_cast hR) _
  exact (physical_currentWindowDiscard_sq_le V ω K s k R J M hM).trans <| by
    gcongr
    exact (le_div_iff₀ hpos).mpr (physicalWindowLongArrows_card_mul_le V ω K s R r)

end Physical

end LorentzMirror.Homogenization
