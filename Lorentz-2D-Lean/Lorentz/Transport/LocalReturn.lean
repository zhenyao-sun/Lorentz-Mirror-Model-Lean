module

public import Lorentz.Transport

@[expose] public section

namespace Lorentz.Transport

open Exposure Function

/-- A physical ray from a specified port meets the target while still in the
inspection region and before revisiting the switch site. -/
def rayReachesBeforeSwitch (ω : Config) (w x : Vertex) (inside : Set Vertex) (d : Direction) : Prop :=
  ∃ k : ℕ, ((successor ω)^[k] (⟨w, d⟩ : Dart)).head = x ∧
    ∀ i < k, ((successor ω)^[i] (⟨w, d⟩ : Dart)).head ∈ inside ∧
      ((successor ω)^[i] (⟨w, d⟩ : Dart)).head ≠ w

private theorem iterate_switch_eq_of_no_head {ω : Config} {w : Vertex} {p : Pairing}
    {a : Dart} {k : ℕ}
    (h : ∀ i < k, ((successor (Surgery.switch ω w p))^[i] a).head ≠ w) :
    ∀ i ≤ k, (successor (Surgery.switch ω w p))^[i] a = (successor ω)^[i] a := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply', iterate_succ_apply',
      Surgery.successor_switch_eq_of_ne _ _ _ _ (h i (by omega)), ih (by omega)]

private theorem rayReachesBeforeSwitch_of_switched {ω : Config} {w x : Vertex}
    {inside : Set Vertex} {p : Pairing} {d : Direction}
    (hray : rayReachesBeforeSwitch (Surgery.switch ω w p) w x inside d) :
    rayReachesBeforeSwitch ω w x inside d := by
  obtain ⟨k, hlast, hbefore⟩ := hray
  have he := iterate_switch_eq_of_no_head (fun i hi => (hbefore i hi).2)
  exact ⟨k, by rwa [← he k le_rfl], fun i hi ↦ by rw [← he i hi.le]; exact hbefore i hi⟩

private theorem head_distance_le_of_prefix_diameter {ω : Config} {e : Dart} {k j : ℕ} {r : ℝ}
    (hj : j ≤ k) (hdiam : diameterAtMost r (dartPrefix ω e k)) :
    dist e.tail.toPoint ((successor ω)^[j] e).head.toPoint ≤ r := by
  have h₀ : e ∈ dartPrefix ω e k := List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
  have h₁ : (successor ω)^[j] e ∈ dartPrefix ω e k := List.mem_ofFn.mpr ⟨⟨j, by omega⟩, rfl⟩
  have h := hdiam e h₀ ((successor ω)^[j] e) h₁ 0 (by simp) 1 (by simp)
  have hdist (a b : Point) : dist a b ≤ euclideanDistance a b := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, euclideanDistance]
    exact max_le
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  exact (hdist _ _).trans (by simpa [Dart.point] using h)

private theorem clipped_prefix_diameter {ω : Config} {e : Dart} {m k n : ℕ} {r : ℝ}
    (hkn : m + k ≤ n) (hdiam : diameterAtMost r (dartPrefix ω e n)) :
    diameterAtMost r (dartPrefix ω ((successor ω)^[m] e) k) := by
  have hsub : ∀ a ∈ dartPrefix ω ((successor ω)^[m] e) k, a ∈ dartPrefix ω e n := by
    intro a ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
    refine List.mem_ofFn.mpr ⟨⟨l.val + m, by omega⟩, ?_⟩
    exact iterate_add_apply _ _ _ _
  exact fun a ha b hb u hu v hv => hdiam a (hsub a ha) b (hsub b hb) u hu v hv

/-- If a single cross-switch creates a short return at a different blank
site, either the old field already has a short return at the switch site,
or the two new paired ports both reach the blank within its inspection
ball. The rays in the second alternative are read in the original field. -/
theorem new_shortReturn_switch_cases (ω : Config) (p : Pairing) (inside : Set Vertex)
    (w x : Vertex) (r : ℝ)
    (hout : ReturnWithin (Surgery.switch ω w p) x inside (diameterAtMost r))
    (hnew : ¬ ReturnWithin ω x inside (diameterAtMost r)) :
    ReturnWithin ω w inside (diameterAtMost r) ∨
      ∃ d, let ball := inside ∩ {y : Vertex | dist x.toPoint y.toPoint ≤ r}
        rayReachesBeforeSwitch ω w x ball d ∧ rayReachesBeforeSwitch ω w x ball (p.mate d) := by
  classical
  let η := Surgery.switch ω w p
  obtain ⟨dir, n, hlast, hbefore, hdiam⟩ := hout
  let e : Dart := ⟨x, dir⟩
  let a (k : ℕ) := (successor η)^[k] e
  have hex : ∃ k, k < n ∧ (a k).head = w := by
    by_contra hn
    have he := iterate_switch_eq_of_no_head (ω := ω) (w := w) (p := p) (a := e) (k := n)
      (fun i hi hhead => hn ⟨i, hi, hhead⟩)
    apply hnew
    refine ⟨dir, n, by rwa [← he n le_rfl], fun i hi => ?_, ?_⟩
    · rw [← he i hi.le]
      exact hbefore i hi
    · have htrace : dartPrefix ω e n = dartPrefix η e n := by
        unfold dartPrefix
        congr 1
        funext l
        exact (he l.val (by omega)).symm
      change diameterAtMost r (dartPrefix ω e n)
      rwa [htrace]
  let k := Nat.find hex
  obtain ⟨hkn, hk⟩ := Nat.find_spec hex
  have hfirst (i : ℕ) (hi : i < k) : (a i).head ≠ w :=
    fun he => (not_le_of_gt hi) (Nat.find_min' hex ⟨hi.trans hkn, he⟩)
  by_cases hmore : ∃ l, k < l ∧ l < n ∧ (a l).head = w
  · left
    let l := Nat.find hmore
    obtain ⟨hkl, hln, hl⟩ := Nat.find_spec hmore
    let f := a (k + 1)
    have hf : f.tail = w := by
      dsimp only [f, a]
      rw [iterate_succ_apply', successor_tail]
      exact hk
    have hmid (i : ℕ) (hi : i < l - (k + 1)) : (a (i + (k + 1))).head ≠ w :=
      fun hh => (not_le_of_gt (show i + (k + 1) < l by omega))
        (Nat.find_min' hmore ⟨by omega, by omega, hh⟩)
    have hiter (i : ℕ) : (successor η)^[i] f = a (i + (k + 1)) :=
      (iterate_add_apply _ _ _ _).symm
    have he := iterate_switch_eq_of_no_head (ω := ω) (w := w) (p := p) (a := f) (k := l - (k + 1))
      (fun i hi => by rw [hiter]; exact hmid i hi)
    have hfd : (⟨w, f.direction⟩ : Dart) = f := Dart.ext hf.symm rfl
    refine ⟨f.direction, l - (k + 1), ?_⟩
    rw [hfd]
    refine ⟨?_, fun i hi ↦ ?_, ?_⟩
    · rw [← he _ le_rfl, hiter, Nat.sub_add_cancel (by omega : k + 1 ≤ l)]
      exact hl
    · rw [← he i hi.le, hiter]
      exact ⟨(hbefore _ (by omega)).1, hmid i hi⟩
    · have htrace : dartPrefix ω f (l - (k + 1)) = dartPrefix η f (l - (k + 1)) := by
        unfold dartPrefix
        congr 1
        funext t
        exact (he t.val (by omega)).symm
      rw [htrace]
      exact clipped_prefix_diameter (by omega) hdiam
  · right
    let back := (a k).reverse
    let f := a (k + 1)
    have hback : back.tail = w := hk
    have hf : f.tail = w := by
      dsimp only [f, a]
      rw [iterate_succ_apply', successor_tail]
      exact hk
    have hd : f.direction = p.mate back.direction := by
      dsimp only [f, a]
      rw [iterate_succ_apply']
      change (η (a k).head).mate (a k).reverse.direction = _
      rw [hk, show η w = p from Surgery.switch_at _ _ _]
    have hbdir : (⟨w, back.direction⟩ : Dart) = back := Dart.ext hback.symm rfl
    have hfdir : (⟨w, p.mate back.direction⟩ : Dart) = f := Dart.ext hf.symm hd.symm
    have hclose (i : ℕ) (hi : i ≤ n) : dist x.toPoint (a i).head.toPoint ≤ r :=
      head_distance_le_of_prefix_diameter hi hdiam
    refine ⟨back.direction, rayReachesBeforeSwitch_of_switched (p := p) ?_, rayReachesBeforeSwitch_of_switched (p := p) ?_⟩
    · refine ⟨k, ?_, fun i hi ↦ ?_⟩
      · rw [hbdir, show back = (a k).reverse from rfl, reverse_iterate_suffix η e k k le_rfl,
          Nat.sub_self, iterate_zero_apply, Dart.head_reverse]
      · rw [hbdir, show back = (a k).reverse from rfl, reverse_iterate_suffix η e k i hi.le,
          Dart.head_reverse, show k - i = (k - i - 1) + 1 by omega, iterate_succ_apply', successor_tail]
        exact ⟨⟨(hbefore _ (by omega)).1, hclose _ (by omega)⟩, hfirst _ (by omega)⟩
    · refine ⟨n - (k + 1), ?_, fun i hi ↦ ?_⟩
      · rw [hfdir, show f = (successor η)^[k+1] e from rfl, ← iterate_add_apply,
          Nat.sub_add_cancel (by omega : k + 1 ≤ n)]
        exact hlast
      · rw [hfdir, show f = (successor η)^[k+1] e from rfl, ← iterate_add_apply]
        exact ⟨⟨(hbefore _ (by omega)).1, hclose _ (by omega)⟩,
          fun hh => hmore ⟨i + (k + 1), by omega, by omega, hh⟩⟩

/-- The outgoing physical ray leaves the distance bound before any
positive-time return to the contact. -/
def portExitsBeforeSwitch (ω : Config) (w : Vertex) (r : ℝ) (d : Direction) : Prop :=
  ∃ k : ℕ, r < dist w.toPoint ((successor ω)^[k] (⟨w, d⟩ : Dart)).head.toPoint ∧
    ∀ i < k, ((successor ω)^[i] (⟨w, d⟩ : Dart)).head ≠ w

private theorem not_shortReturn_of_portExit (ω : Config) (w : Vertex) (inside : Set Vertex) (r : ℝ)
    (hexit : ∀ d, portExitsBeforeSwitch ω w r d) : ¬ ReturnWithin ω w inside (diameterAtMost r) := by
  rintro ⟨d, n, hn, _, hdiam⟩
  obtain ⟨k, hk, hbefore⟩ := hexit d
  have hle : k ≤ n := le_of_not_gt (fun h ↦ hbefore n h hn)
  exact hk.not_ge (head_distance_le_of_prefix_diameter hle hdiam)

/-- A protected nominee reached by an old port ray lies strictly before
any given outside head along that same fixed physical trace. -/
theorem rayReachesBeforeSwitch_index_lt_of_exit {ω : Config} {w x : Vertex}
    {inside : Set Vertex} {d : Direction} {k : ℕ} (hx : x ∈ inside)
    (hk : ((successor ω)^[k] (⟨w, d⟩ : Dart)).head ∉ inside)
    (h : rayReachesBeforeSwitch ω w x inside d) :
    ∃ j < k, ((successor ω)^[j] (⟨w, d⟩ : Dart)).head = x := by
  obtain ⟨j, hj, hbefore⟩ := h
  refine ⟨j, lt_of_not_ge fun hge ↦ hk ?_, hj⟩
  rcases eq_or_lt_of_le hge with heq | hlt
  · rwa [heq, hj]
  · exact (hbefore k hlt).1

/-- Long old port rays and the absence of a shared protected nominee across
the two old passages suffice for either genuine output pairing. -/
theorem not_shortReturn_after_insertion (ω : Config) (p : Pairing) (inside : Set Vertex)
    (w x : Vertex) (r : ℝ) (hp : p ≠ ω w)
    (hno : ¬ ReturnWithin ω x inside (diameterAtMost r))
    (hexit : ∀ d, portExitsBeforeSwitch ω w r d)
    (hseparate : ∀ d d', let ball := inside ∩ {y : Vertex | dist x.toPoint y.toPoint ≤ r}
      rayReachesBeforeSwitch ω w x ball d → rayReachesBeforeSwitch ω w x ball d' →
      d' = d ∨ d' = (ω w).mate d) :
    ¬ ReturnWithin (Surgery.switch ω w p) x inside (diameterAtMost r) := by
  intro hret
  rcases new_shortReturn_switch_cases ω p inside w x r hret hno with hloop | ⟨d, hl, hr⟩
  · exact not_shortReturn_of_portExit ω w inside r hexit hloop
  · rcases hseparate d (p.mate d) hl hr with hsame | hmate
    · exact p.mate_ne d hsame
    · exact hp (Surgery.pairing_eq_of_mate_eq hmate)

/-- Clearing only rejected nominees and certifying the old rays at all
retained active sites preserves the full activity mask for both genuine
output pairings. Rejected retained nominees use their unchanged local
test away from the contact. -/
theorem largeInsertion_active_iff {ι : Type*} [DecidableEq ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (w : Vertex) (p : Pairing) (cleared : Finset ι)
    (hp : p ≠ D.field w)
    (hcleared : ∀ i ∈ cleared, ¬ D.active lifetime mark i)
    (hprotected : ∀ i x, D.active lifetime mark i → D.nomination i = some x →
      let r := D.alpha * (D.threshold D.time * Real.exp (-mark i))
      let ball := D.inside ∩ {y : Vertex | dist x.toPoint y.toPoint ≤ r}
      (∀ d, portExitsBeforeSwitch D.field w r d) ∧
        (∀ d d', rayReachesBeforeSwitch D.field w x ball d →
          rayReachesBeforeSwitch D.field w x ball d' → d' = d ∨ d' = (D.field w).mate d))
    (hfar : ∀ i x, i ∉ cleared → ¬ D.active lifetime mark i → D.nomination i = some x →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) < dist x.toPoint w.toPoint)
    (i : ι) :
    ({D with
      field := Surgery.switch D.field w p
      nomination := fun j ↦ if j ∈ cleared then none else D.nomination j} : ClockTest ι).active
      lifetime mark i ↔ D.active lifetime mark i := by
  let D' : ClockTest ι := {D with field := Surgery.switch D.field w p}
  let Dc : ClockTest ι := {D' with nomination := fun j ↦ if j ∈ cleared then none else D.nomination j}
  change Dc.active lifetime mark i ↔ D.active lifetime mark i
  by_cases hc : i ∈ cleared
  · have he : ¬ Dc.active lifetime mark i := by
      rintro ⟨_, x, _, hx, _⟩
      simp [Dc, hc] at hx
    exact iff_of_false he (hcleared i hc)
  have hd : Dc.active lifetime mark i ↔ D'.active lifetime mark i := by
    unfold ClockTest.active SampledActive
    simp only [Dc, D', ite_eq_right hc]
  rw [hd]
  by_cases ha : D.active lifetime mark i
  · refine iff_of_true ?_ ha
    obtain ⟨helig, x, hx, hnom, hno⟩ := ha
    have hp' := hprotected i x ⟨helig, x, hx, hnom, hno⟩ hnom
    exact ⟨helig, x, hx, hnom, not_shortReturn_after_insertion D.field p D.inside w x _ hp hno
      hp'.1 hp'.2⟩
  · refine iff_of_false (fun hnew ↦ ha ?_) ha
    have hdata := hnew
    obtain ⟨_, x, _, hnom, _⟩ := hdata
    exact (active_switch_iff_outside_return_ball D lifetime mark i x w p hnom
      (hfar i x hc ha hnom)).mp hnew

end Lorentz.Transport
