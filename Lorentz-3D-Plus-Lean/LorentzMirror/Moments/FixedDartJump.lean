import LorentzMirror.Moments.JumpScale

namespace LorentzMirror.Moments.CutVolume

open RouteSection
open scoped Classical

variable {d : ℕ} {V : CutVolume d} {ω : Environment d}
variable {core : Finset (Site d)} {e : V.Jump ω core}

/-- The fully paired path starting at a specified active outward dart.
For a cut, each physical half-bond has its own outward dart. -/
noncomputable def frozenDartSuffix (a : V.ActiveDart ω) :
    V.RouteSection ω ∅ (V.pathEntry ω a) :=
  ⟨V.pathPhase ω a, (V.alternating ω ∅).length (V.pathEntry ω a) - 1 - V.pathPhase ω a, by
    have h := (V.pathPhase_spec ω a).1
    omega⟩

private theorem phase_of_occurrence (p : V.Jump ω (∅ : Finset (Site d)))
    (a : V.ActiveDart ω) (j : ℕ) (hj : j < (V.alternating ω ∅).length p)
    (he : (V.alternating ω ∅).step^[j] p.val = a) :
    V.pathEntry ω a = p ∧ V.pathPhase ω a = j := by
  have hs := V.pathPhase_spec ω a
  have h := (V.alternating ω ∅).route_departure_unique hs.1 hj (hs.2.trans he.symm)
  refine ⟨h, ?_⟩
  exact (V.alternating ω ∅).route_index_unique p (h ▸ hs.1) hj (by simpa only [h] using hs.2.trans he.symm)

/-- Starting at a specified elementary crossing fixes the entire
forward site sequence until the exposed jump's first stop. -/
theorem RouteSection.fixedDart_site (p : V.RouteSection ω core e) {a : V.ActiveDart ω}
    (ha : (V.alternating ω core).step^[p.start] e.val = a) :
    p.length ≤ (frozenDartSuffix a).length ∧
      ∀ j ≤ p.length, (frozenDartSuffix a).site j = p.site j := by
  have h0 := V.fullTrace_index_of_jump ω core e
    (lt_of_le_of_lt (Nat.le_add_right p.start p.length) p.within)
  have he := phase_of_occurrence (V.pathEntry ω e.val) a _ h0.1 (h0.2.trans ha)
  obtain ⟨hstart, hphase⟩ := he
  refine ⟨?_, fun j hj => ?_⟩
  · have hw := p.fullSection.within
    change p.start + V.pathPhase ω e.val + p.length <
      (V.alternating ω ∅).length (V.pathEntry ω e.val) at hw
    simp only [frozenDartSuffix, hstart, hphase]
    omega
  · have hp := p.fullSection_site hj
    simpa only [RouteSection.site, RouteSection.fullSection, frozenDartSuffix,
      hstart, hphase] using hp

/-- A prefix has reached a diameter when a pair of its lattice
coordinates differs by at least the prescribed threshold. -/
def RouteSection.ReachesDiameter (p : V.RouteSection ω core e) (s : ℤ) (k : ℕ) : Prop :=
  ∃ a ≤ k, ∃ b ≤ k, ∃ i : Fin d, s ≤ p.site b i - p.site a i

/-- The first diameter hit is determined by the physical prefix. -/
noncomputable def RouteSection.firstDiameterSection (p : V.RouteSection ω core e) (s : ℤ)
    (h : p.ReachesDiameter s p.length) : V.RouteSection ω core e := by
  let n := Nat.find (show ∃ k, p.ReachesDiameter s k from ⟨p.length, h⟩)
  exact ⟨p.start, n, (Nat.add_le_add_left (Nat.find_min' _ h) _).trans_lt p.within⟩

theorem RouteSection.firstDiameterSection_subsection (p : V.RouteSection ω core e) (s : ℤ)
    (h : p.ReachesDiameter s p.length) : (p.firstDiameterSection s h).Subsection p :=
  ⟨le_rfl, Nat.add_le_add_left (Nat.find_min' _ h) _⟩

theorem RouteSection.firstDiameterSection_diameter (p : V.RouteSection ω core e) {s : ℤ}
    (hs : 0 < s) (h : p.ReachesDiameter s p.length) :
    (p.firstDiameterSection s h).HasDiameter s := by
  let r := p.firstDiameterSection s h
  have hex : ∃ k, p.ReachesDiameter s k := ⟨p.length, h⟩
  have hr : r.length = Nat.find hex := rfl
  have hh : p.ReachesDiameter s r.length := by rw [hr]; exact Nat.find_spec hex
  obtain ⟨j, hj, hb, hw⟩ := V.jump_first_diameter_prefix ω core e p.start r.length hs hh
  have hreach : p.ReachesDiameter s j := by
    obtain ⟨a, ha, i, hi | hi⟩ := hw
    · exact ⟨a, ha.le, j, le_rfl, i, hi.ge⟩
    · exact ⟨j, le_rfl, a, ha.le, i, hi.ge⟩
  have hmin : r.length ≤ j := by rw [hr]; exact Nat.find_min' hex hreach
  have hlen : j = r.length := le_antisymm hj hmin
  subst j
  exact ⟨hb, hw⟩


/-- Equal physical prefixes reach the prescribed diameter at the same
index, even if the frozen path extends beyond the exposed stop. -/
theorem RouteSection.firstDiameterLength_eq {core' : Finset (Site d)}
    {e' : V.Jump ω core'} (p : V.RouteSection ω core e) (q : V.RouteSection ω core' e')
    (hpq : p.length ≤ q.length) (hsite : ∀ j ≤ p.length, p.site j = q.site j)
    (s : ℤ) (hp : p.ReachesDiameter s p.length) :
    ∃ hq : q.ReachesDiameter s q.length,
      (p.firstDiameterSection s hp).length = (q.firstDiameterSection s hq).length := by
  have eq_reach (j : ℕ) (hj : j ≤ p.length) : p.ReachesDiameter s j ↔ q.ReachesDiameter s j := by
    constructor <;> rintro ⟨a, ha, b, hb, i, hi⟩
    · refine ⟨a, ha, b, hb, i, ?_⟩
      rwa [← hsite a (ha.trans hj), ← hsite b (hb.trans hj)]
    · refine ⟨a, ha, b, hb, i, ?_⟩
      rwa [hsite a (ha.trans hj), hsite b (hb.trans hj)]
  have hq : q.ReachesDiameter s q.length := by
    obtain ⟨a, ha, b, hb, i, hi⟩ := (eq_reach p.length le_rfl).mp hp
    exact ⟨a, ha.trans hpq, b, hb.trans hpq, i, hi⟩
  let h₁ : ∃ k, p.ReachesDiameter s k := ⟨p.length, hp⟩
  let h₂ : ∃ k, q.ReachesDiameter s k := ⟨q.length, hq⟩
  have h₁le : Nat.find h₁ ≤ p.length := Nat.find_min' h₁ hp
  have h₂le : Nat.find h₂ ≤ Nat.find h₁ := Nat.find_min' h₂
    ((eq_reach _ h₁le).mp (Nat.find_spec h₁))
  exact ⟨hq, le_antisymm
    (Nat.find_min' h₁ ((eq_reach _ (h₂le.trans h₁le)).mpr (Nat.find_spec h₂))) h₂le⟩

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.CutVolume

open RouteSection
open scoped Classical

variable {d : ℕ} {V : CutVolume d} {ω : Environment d}
variable {core : Finset (Site d)} {e : V.Jump ω core}

/-- Closing the physical suffix at the last outward dart still allows
a mark-independent first hit through any prescribed crossing. -/
theorem RouteSection.fixedDart_first_hit (p : V.RouteSection ω core e) {a : V.ActiveDart ω}
    (ha : (V.alternating ω core).step^[p.start] e.val = a) (s : ℤ)
    (h : p.ReachesDiameter s p.length) :
    ∃ hf : (frozenDartSuffix a).ReachesDiameter s (frozenDartSuffix a).length,
      (p.firstDiameterSection s h).length = ((frozenDartSuffix a).firstDiameterSection s hf).length ∧
      ∀ j ≤ (p.firstDiameterSection s h).length,
        (p.firstDiameterSection s h).site j = ((frozenDartSuffix a).firstDiameterSection s hf).site j := by
  obtain ⟨hbound, hsites⟩ := p.fixedDart_site ha
  obtain ⟨hf, hlen⟩ := p.firstDiameterLength_eq (frozenDartSuffix a) hbound
    (fun j hj => (hsites j hj).symm) s h
  refine ⟨hf, hlen, fun j hj => ?_⟩
  exact (hsites j (hj.trans (by
    have hh := (p.firstDiameterSection_subsection s h).2
    change p.start + (p.firstDiameterSection s h).length ≤ p.start + p.length at hh
    omega))).symm

/-- The physical first hit is exactly the same section in the fully
paired route. Both the path label and its index are determined by the
specified active dart; the first hit uses only this frozen suffix. -/
theorem RouteSection.fixedDart_firstSection (p : V.RouteSection ω core e)
    {a : V.ActiveDart ω} (ha : (V.alternating ω core).step^[p.start] e.val = a)
    (s : ℤ) (h : p.ReachesDiameter s p.length) :
    ∃ hf : (frozenDartSuffix a).ReachesDiameter s (frozenDartSuffix a).length,
      ∃ entry : V.pathEntry ω a = V.pathEntry ω e.val,
        entry ▸ (frozenDartSuffix a).firstDiameterSection s hf = (p.firstDiameterSection s h).fullSection := by
  obtain ⟨hf, hlen, _⟩ := p.fixedDart_first_hit ha s h
  have hindex := V.fullTrace_index_of_jump ω core e
    (lt_of_le_of_lt (Nat.le_add_right p.start p.length) p.within)
  obtain ⟨he, hphase⟩ := phase_of_occurrence (V.pathEntry ω e.val) a _ hindex.1 (hindex.2.trans ha)
  refine ⟨hf, he, ?_⟩
  have eq_section {e₀ : V.Jump ω ∅} (r t : V.RouteSection ω ∅ e₀)
      (hs : r.start = t.start) (hl : r.length = t.length) : r = t := by
    cases r
    cases t
    simp_all
  have eq_start {e₀ e₁ : V.Jump ω ∅} (h : e₀ = e₁) (q : V.RouteSection ω ∅ e₀) :
      (h ▸ q : V.RouteSection ω ∅ e₁).start = q.start := by subst e₁; rfl
  have eq_length {e₀ e₁ : V.Jump ω ∅} (h : e₀ = e₁) (q : V.RouteSection ω ∅ e₀) :
      (h ▸ q : V.RouteSection ω ∅ e₁).length = q.length := by subst e₁; rfl
  apply eq_section
  · rw [eq_start]
    exact hphase
  · rw [eq_length]
    exact hlen.symm

/-- Reversal starts at the other outward dart of the specified
elementary crossing, including terminal half-bonds. -/
theorem reverse_at_crossing (e : V.Jump ω core) (i : ℕ)
    (hi : i < (V.alternating ω core).length e) :
    (V.alternating ω core).step^[(V.alternating ω core).length e - (i + 1)]
        (V.reverseJump ω core e).val =
      (V.alternating ω core).cross ((V.alternating ω core).step^[i] e.val) :=
  ((V.alternating ω core).cross_on_route e (show
    i + 1 + ((V.alternating ω core).length e - (i + 1)) =
      (V.alternating ω core).length e by omega)).symm

/-- The site clock of the reversed jump reads the original lattice
visits in reverse order, even when the exposed pairing changes ports. -/
theorem reverse_site_at (e : V.Jump ω core) (i : ℕ)
    (hi : i ≤ (V.alternating ω core).length e) :
    V.dartSite (((V.alternating ω core).step^[(V.alternating ω core).length e - i])
      (V.reverseJump ω core e).val).val =
    V.dartSite (((V.alternating ω core).step^[i]) e.val).val := by
  have he := (V.alternating ω core).turn_on_route e
    (show i + ((V.alternating ω core).length e - i) = (V.alternating ω core).length e by omega)
  change (V.alternating ω core).turn _ =
    (V.alternating ω core).step^[((V.alternating ω core).length e - i)]
      (V.reverseJump ω core e).val at he
  rw [← he]
  exact V.dartSite_exposedTurn ω core _

/-- If the jump through a specified crossing has a large site diameter,
one of its two outward directions attains the prescribed trim diameter
before stopping. Two units allow for reversing the crossing and for
omitting the final stop index. -/
theorem fixedCrossing_reachesDiameter (e : V.Jump ω core) (i : ℕ)
    (hi : i < (V.alternating ω core).length e) (s : ℤ)
    (hlong : ∃ a < (V.alternating ω core).length e,
      ∃ b < (V.alternating ω core).length e, ∃ k : Fin d,
        2 * (s + 2) ≤
          V.dartSite (((V.alternating ω core).step^[b]) e.val).val k -
          V.dartSite (((V.alternating ω core).step^[a]) e.val).val k) :
    (∃ p : V.RouteSection ω core e, p.start = i ∧ p.ReachesDiameter s p.length) ∨
    ∃ p : V.RouteSection ω core (V.reverseJump ω core e),
      p.start = (V.alternating ω core).length e - (i + 1) ∧ p.ReachesDiameter s p.length := by
  let A := V.alternating ω core
  let l := A.length e
  let x (j : ℕ) := V.dartSite ((A.step^[j] e.val).val)
  obtain ⟨a, ha, b, hb, k, hd⟩ := hlong
  change a < l at ha
  change b < l at hb
  change i < l at hi
  change 2 * (s + 2) ≤ x b k - x a k at hd
  have hfar : ∃ j < l, s + 2 ≤ x j k - x i k ∨ s + 2 ≤ x i k - x j k := by
    by_cases h : s + 2 ≤ x i k - x a k
    · exact ⟨a, ha, Or.inr h⟩
    · exact ⟨b, hb, Or.inl (by omega)⟩
  obtain ⟨j, hj, hf⟩ := hfar
  by_cases hji : i ≤ j
  · left
    let p : V.RouteSection ω core e := ⟨i, j - i, show i + (j - i) < l by omega⟩
    have hp₀ : p.site 0 = x i := by simp [p, RouteSection.site, x, A]
    have hp₁ : p.site (j - i) = x j := by
      simp only [RouteSection.site, p, x, A, show i + (j - i) = j by omega]
    refine ⟨p, rfl, ?_⟩
    rcases hf with h | h
    · exact ⟨0, Nat.zero_le _, j - i, le_rfl, k, by rw [hp₀, hp₁]; omega⟩
    · exact ⟨j - i, le_rfl, 0, Nat.zero_le _, k, by rw [hp₀, hp₁]; omega⟩
  · right
    let j' := max 1 j
    have hj' : j ≤ j' ∧ j' ≤ j + 1 ∧ 0 < j' ∧ j' ≤ i + 1 := by dsimp [j']; omega
    have hrlen : A.length (V.reverseJump ω core e) = l := A.length_opposite e
    let p : V.RouteSection ω core (V.reverseJump ω core e) :=
      ⟨l - (i + 1), i + 1 - j', by rw [hrlen]; omega⟩
    have hp₀ : p.site 0 = x (i + 1) := by
      simpa only [RouteSection.site, p, Nat.add_zero] using reverse_site_at e (i + 1) (show i + 1 ≤ l by omega)
    have hp₁ : p.site (i + 1 - j') = x j' := by
      have he : l - (i + 1) + (i + 1 - j') = l - j' := by omega
      simpa only [RouteSection.site, p, he] using reverse_site_at e j' (show j' ≤ l by omega)
    have hstep (t : ℕ) : x t k - 1 ≤ x (t + 1) k ∧ x (t + 1) k ≤ x t k + 1 :=
      V.jumpSite_step_bounds ω core e k t
    have hclose : x j k - 1 ≤ x j' k ∧ x j' k ≤ x j k + 1 := by
      rcases eq_or_lt_of_le hj'.1 with h | h
      · rw [← h]; omega
      · rw [show j' = j + 1 by omega]; exact hstep j
    have hs := hstep i
    refine ⟨p, rfl, ?_⟩
    rcases hf with h | h
    · exact ⟨0, Nat.zero_le _, i + 1 - j', le_rfl, k, by rw [hp₀, hp₁]; omega⟩
    · exact ⟨i + 1 - j', le_rfl, 0, Nat.zero_le _, k, by rw [hp₀, hp₁]; omega⟩

/-- Select the jump-tail scale for a labelled crossing in the actual
box. A box too small for the requested diameter cannot satisfy the
premise. Each branch begins at an outward dart of the given crossing. -/
theorem fixedCrossing_scale (e : V.Jump ω core) (i B b top : ℕ)
    (hi : i < (V.alternating ω core).length e) (hB : 6 ≤ B) (hb : 1 < b)
    (u : ℝ) (hu : 4 ≤ u) (corner : Site d)
    (hbox : ∀ x ∈ V.sites, ∀ k, corner k ≤ x k ∧ x k < corner k + ((B * b ^ top : ℕ) : ℤ))
    (hlong : ∃ a < (V.alternating ω core).length e,
      ∃ c < (V.alternating ω core).length e, ∃ k : Fin d,
        u * B ≤ ((V.dartSite (((V.alternating ω core).step^[c] e.val).val)) k : ℝ) -
          ((V.dartSite (((V.alternating ω core).step^[a] e.val).val)) k : ℝ)) :
    let j := jumpScale B b top u
    let s := jumpTrimDiameter B b j
    j < top ∧ (u / (2 * b)) ^ (Real.log 2 / Real.log b) ≤ (2 : ℝ)^j ∧
      ((∃ p : V.RouteSection ω core e, p.start = i ∧ p.ReachesDiameter s p.length) ∨
        ∃ p : V.RouteSection ω core (V.reverseJump ω core e),
          p.start = (V.alternating ω core).length e - (i + 1) ∧ p.ReachesDiameter s p.length) := by
  intro j s
  let x (k : ℕ) := V.dartSite (((V.alternating ω core).step^[k]) e.val).val
  have hsite (k : ℕ) : x k ∈ V.sites := by
    unfold x
    cases (((V.alternating ω core).step^[k]) e.val).val with
    | inl a => exact a.1.property
    | inr t => exact t.val.1.property
  obtain ⟨a, ha, c, hc, k, hd⟩ := hlong
  have hd' : u * B ≤ ((x c k - x a k : ℤ) : ℝ) := by push_cast; exact hd
  have hdiff : x c k - x a k < ((B * b ^ top : ℕ) : ℤ) := by
    have h₁ := (hbox (x a) (hsite a) k).1
    have h₂ := (hbox (x c) (hsite c) k).2
    omega
  have hdiff' : ((x c k - x a k : ℤ) : ℝ) < ((B * b ^ top : ℕ) : ℝ) := by exact_mod_cast hdiff
  have hBpos : 0 < B := by omega
  have hB' : (6 : ℝ) ≤ B := by exact_mod_cast hB
  have hsize : 0 < u * B := by positivity
  have htop : u * B / 2 < ((B * b ^ top : ℕ) : ℝ) := by linarith only [hd', hdiff', hsize]
  have hs := jumpScale_bounds B b top hBpos u hu htop
  refine ⟨hs.1, jumpScale_power B b top hBpos hb u hu htop, ?_⟩
  apply fixedCrossing_reachesDiameter e i hi s
  refine ⟨a, ha, c, hc, k, ?_⟩
  have hs' : (s : ℝ) ≤ u * B / 4 := hs.2.1
  have hlarge : (24 : ℝ) ≤ u * B := by nlinarith only [mul_le_mul hu hB' (by norm_num) (by positivity)]
  exact_mod_cast (show 2 * ((s : ℝ) + 2) ≤ ((x c k - x a k : ℤ) : ℝ) from by linarith)

end LorentzMirror.Moments.CutVolume
