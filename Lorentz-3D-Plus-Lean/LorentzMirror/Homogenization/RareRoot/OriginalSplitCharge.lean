import LorentzMirror.Homogenization.RareRoot.OriginalRouteWindowEnergy
import LorentzMirror.Homogenization.RareRoot.RootedPathReachability
import LorentzMirror.Homogenization.WithinCellAnchorRoutes

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention
open Filter
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B]

private theorem originalRouteLetter_site_succ (home : Site d) (a : OriginalRouteLetter d) (j : ℕ) :
    a.site home (j+1) = a.site home j + Port.displacement (a.2.1,true) := by
  simp [OriginalRouteLetter.site, add_mul, add_assoc]

/-- An original axial interval in a chosen route is exactly a named
uncut jump in the actual infinite core, with both physical ports. -/
theorem originalRouteLetter_uncut_namedReturn
    (L M K h : ℝ) {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ}
    {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (hstraight : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d) :
    let ω : Environment d := fun x => (z.2 x).2
    let K₀ := zeroCutMarkedGridCore (B := B) L M K h (fun x => (z.2 x).1) ω
      (anchorGeometryDigits z)
    let home := gridCellCorner B q
    namedReturn ω (fun _ => false) K₀ (.inl (a.firstPort home)) =
      some (a.2.2.1, .inl (a.lastPort home)) := by
  intro ω K₀ home
  let gap := a.2.2.1
  let axis := a.2.1
  let departure (k : ℕ) : State d := (a.site home k, axis, true)
  let arrival (k : ℕ) : State d := (a.site home k, axis, false)
  have hend : (arrival gap).1 ∈ K₀ := by
    cases hdir : a.2.2.2
    · simpa [OriginalRouteLetter.entry, hdir, arrival, gap, home, K₀, ω] using ha.2.1
    · simpa [OriginalRouteLetter.exit, hdir, arrival, gap, home, K₀, ω] using ha.2.2.1
  have hblank (k : ℕ) (hk : 0 < k) (hk' : k < gap) :
      (z.2 (a.site home k)).1 = false := ha.2.2.2.2.1 k hk hk'
  have hcross (k : ℕ) :
      namedCross (fun _ => false) (.inl (departure k)) = .inl (arrival (k+1)) := by
    simp [namedCross, reverseState, departure, arrival, axis, Port.opposite,
      originalRouteLetter_site_succ]
  have hiter (k : ℕ) (hk : k < gap) :
      (namedStep ω (fun _ => false) ∅)^[k] (.inl (departure 0)) = .inl (departure k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold namedStep
      rw [Function.comp_apply, hcross]
      simp [namedTurn, arrival, departure, axis, ω, hstraight _ (hblank (k+1) (by omega) hk),
        Matching.straight, Port.opposite]
  let p : State d := ((arrival gap).1, ω (arrival gap).1 (arrival gap).2)
  have hstop : (namedStep ω (fun _ => false) ∅)^[gap] (.inl (departure 0)) = .inl p := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.1.ne'
    rw [show gap = k+1 from hk, Function.iterate_succ_apply', hiter k (by omega)]
    unfold namedStep
    rw [Function.comp_apply, hcross]
    simp [namedTurn, p, show gap = k+1 from hk]
  have hret := namedReturn_of_full_segment_to_core ω (fun _ => false) K₀
    (.inl (departure 0)) gap ha.1 p hstop hend (fun k hk hkg => by
      refine ⟨departure k, hiter k hkg, ?_⟩
      intro hcore
      have hm : (z.2 (a.site home k)).1 = true := hcore.1
      simp [hblank k hk hkg] at hm)
  simpa [departure, arrival, p, namedTurn, (ω (a.site home gap)).property.1,
    OriginalRouteLetter.firstPort, OriginalRouteLetter.lastPort, gap, axis] using hret

/-- An occupied physical slot has one finite index per site of its
home cell. This represents exactly the second collection of (27). -/
def retainedSlotSite (B : ℕ) (q : Site d) (t : Fin d → Fin B) : Site d :=
  fun i => gridCellCorner B q i + (t i : ℤ)

theorem retainedSlotSite_mem (q : Site d) (t : Fin d → Fin B) :
    retainedSlotSite B q t ∈ cellSites (gridCellCorner B q) B :=
  Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- A labelled return among active ports in the original uncut core.
Finite returning circuits are excluded from the physical star. -/
def OriginalActiveReturn (ω : Environment d) (K : Set (Site d)) (e : State d × State d) : Prop :=
  e.1.1 ∈ K ∧ Nonreturning ω e.1 ∧ ∃ m,
    namedReturn ω (fun _ => false) K (.inl e.1) = some (m,.inl e.2)

/-- A bound on every finite collection of physical increasing named
returns. This formulation works with finite energy without selecting
any enumeration of the infinite labelled graph. -/
def OriginalAxialEnergyBound (ω : Environment d) (K₀ : Set (Site d))
    (u : Site d → ℂ) (E : ℝ) : Prop :=
  ∀ S : Finset (State d × State d), (∀ e ∈ S, OriginalActiveReturn ω K₀ e) →
    (∑ e ∈ S, ‖u e.1.1 - u e.2.1‖^2) ≤ E

/-- Charges for any finite family of actual original routes are
controlled by the physical named-return energy. The factor two
accounts exactly for the two possible traversal bits. -/
theorem originalRoute_label_energy_le {I : Type*}
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × I)) (R : ℕ) (x y : Site d × I → Site d)
    (words : Site d × I → OriginalRouteWord d) (u : Site d → ℂ) (E : ℝ)
    (hw : ∀ e ∈ links, originalRouteEligible (B := B) L M K h z e.1 R (x e) (y e) (words e))
    (hstraight : ∀ a, (z.2 a).1 = false → (z.2 a).2 = Matching.straight d)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E) :
    let route e := ((words e).map (originalComparisonLabel (gridCellCorner B e.1))).toFinset
    (∑ l ∈ links.biUnion route, ‖u l.1.1 - u l.2.1.1‖^2) ≤ 2*E := by
  intro route
  let labels := links.biUnion route
  refine (originalComparisonLabel_charge_le labels u).trans
    (mul_le_mul_of_nonneg_left (henergy _ ?_) (by positivity))
  intro e he
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, hj, hl⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  have hvalid := (hw j hj).2.2 a ha
  refine ⟨?_, hvalid.2.2.2.2.2.1, _, originalRouteLetter_uncut_namedReturn L M K h hvalid hstraight⟩
  cases hb : a.2.2.2
  · simpa [originalComparisonLabel, OriginalRouteLetter.firstPort, OriginalRouteLetter.exit, hb] using hvalid.2.2.1
  · simpa [originalComparisonLabel, OriginalRouteLetter.firstPort, OriginalRouteLetter.entry, hb] using hvalid.2.1

/-- Physical route version of (27) for a finite family with at most (I)
slots per cell. It applies to both the neighboring and core-slot
collections, with their own window sizes. -/
theorem originalRoute_square_le_named_energy {I : Type*} [Fintype I]
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × I)) (R : ℕ) (x y : Site d × I → Site d)
    (words : Site d × I → OriginalRouteWord d) (u : Site d → ℂ) (E : ℝ)
    (hw : ∀ e ∈ links, originalRouteEligible (B := B) L M K h z e.1 R (x e) (y e) (words e))
    (hstraight : ∀ a, (z.2 a).1 = false → (z.2 a).2 = Matching.straight d)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E) :
    (∑ e ∈ links, ‖u (x e) - u (y e)‖^2) ≤
      ((B * (2*R+1) : ℕ) : ℝ)^d * ((Fintype.card I : ℝ) * ((2*R+1 : ℕ) : ℝ)^d) * (2*E) :=
  (originalRoute_square_le L M K h z links R x y words u hw).trans
    (mul_le_mul_of_nonneg_left
      (originalRoute_label_energy_le L M K h z links R x y words u E hw hstraight henergy)
      (by positivity))
/-- The physically selected within-cell words control the total
core-to-anchor square error, with a fixed deterministic window
size even as the ambient observation window grows. -/
theorem originalWithinCell_square_le_named_energy {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (slots : Finset (Site (n+3) × (Fin (n+3) → Fin B)))
    (hex : ∀ y, ∀ᶠ j in atTop, y ∈ digitRootBox B (anchorGeometryDigits z) j)
    (hstraight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3))
    (hcore : ∀ e ∈ slots, retainedSlotSite B e.1 e.2 ∈
      zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (anchorGeometryDigits z))
    (u : Site (n+3) → ℂ) (E : ℝ)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E) :
    let anchor q := ((zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (anchorGeometryDigits z) q).map Prod.snd).getD (gridCellCorner B q)
    let word (e : Site (n+3) × (Fin (n+3) → Fin B)) :=
      (selectWithinCellRoute (B := B) L M K h e.1 (retainedSlotSite B e.1 e.2) z).getD []
    (∑ e ∈ slots, ‖u (retainedSlotSite B e.1 e.2) - u (anchor e.1)‖^2) ≤
      ((3*B : ℕ) : ℝ)^(n+3) * ((B : ℝ)^(n+3) * (3 : ℝ)^(n+3)) *
      (2*E) := by
  intro anchor word
  have hw (e : Site (n+3) × (Fin (n+3) → Fin B)) (he : e ∈ slots) :
      originalRouteEligible (B := B) L M K h z e.1 1
        (retainedSlotSite B e.1 e.2) (anchor e.1) (word e) := by
    have hm := retainedSlotSite_mem e.1 e.2
    obtain ⟨w, hword⟩ := selectWithinCellRoute_exists_of_occupied hb L M K h hcap hsize hpos
      z e.1 _ (gridCellIndex_of_cellSites_mem _ _ hm) hm hex hstraight (hcore e he)
    obtain ⟨a, ha, hr⟩ := ((selectWithinCellRoute_some_iff L M K h e.1 _ z w).mp hword).1
    simpa [anchor, word, ha, hword] using hr
  simpa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm 3] using
    originalRoute_square_le_named_energy L M K h z slots 1 (fun e => retainedSlotSite B e.1 e.2)
      (fun e => anchor e.1) word u E hw hstraight henergy


/-- The neighboring-anchor sum of (27), with the actual selectors and
the physical named energy, on the original good height event. -/
theorem originalAnchorGrid_square_le_named_energy
    (L M K h : ℝ) (hb : 0 < b) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × Fin d)) (k : ℕ)
    (hselect : ∀ e ∈ links, ∃ word,
      selectOriginalAnchorRoute (B := B) L M K h z e.1 e.2 = some word)
    (hgood : ∀ e ∈ links, z ∉ originalAnchorHeightBad (B := B) L M K h e.1 k ∪
      originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k)
    (hstraight : ∀ a, (z.2 a).1 = false → (z.2 a).2 = Matching.straight d)
    (u : Site d → ℂ) (E : ℝ)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E) :
    let anchor q := ((zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (anchorGeometryDigits z) q).map Prod.snd).getD (gridCellCorner B q)
    let W := 2*(2*b^k)+1
    (∑ e ∈ links, ‖u (anchor (e.1 + Port.displacement (e.2,true))) - u (anchor e.1)‖^2) ≤
      ((B*W : ℕ) : ℝ)^d * ((d : ℝ) * (W : ℝ)^d) * (2*E) := by
  intro anchor W
  let word (e : Site d × Fin d) := (selectOriginalAnchorRoute (B := B) L M K h z e.1 e.2).getD []
  have hw (e : Site d × Fin d) (he : e ∈ links) :
      originalRouteEligible (B := B) L M K h z e.1 (2*b^k) (anchor e.1)
        (anchor (e.1 + Port.displacement (e.2,true))) (word e) := by
    obtain ⟨w, hword⟩ := hselect e he
    obtain ⟨j₁, _, j₂, _, x, y, hx, hy, hr⟩ :=
      selectedOriginalAnchorRoute_eligible_at_good_height L M K h hb z e.1 e.2 k w hword (hgood e he)
    simpa [anchor, word, hx, hy, hword] using hr
  simpa only [W, Fintype.card_fin, norm_sub_rev] using
    originalRoute_square_le_named_energy L M K h z links (2*b^k) (fun e => anchor e.1)
      (fun e => anchor (e.1 + Port.displacement (e.2,true))) word u E hw hstraight henergy

/-- The explicit height envelope for the two physical terms of (27).
The occupied-slot term has a deterministic radius and the neighboring
term uses the simultaneous original good height. -/
theorem originalAnchoredCharge_le_height {n : ℕ} (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3))
    (links : Finset (Site (n+3) × Fin (n+3)))
    (slots : Finset (Site (n+3) × (Fin (n+3) → Fin B))) (k : ℕ)
    (hex : ∀ y, ∀ᶠ j in atTop, y ∈ digitRootBox B (anchorGeometryDigits z) j)
    (hstraight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3))
    (hselect : ∀ e ∈ links, ∃ word,
      selectOriginalAnchorRoute (B := B) L M K h z e.1 e.2 = some word)
    (hgood : ∀ e ∈ links, z ∉ originalAnchorHeightBad (B := B) L M K h e.1 k ∪
      originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) k)
    (hcore : ∀ e ∈ slots, retainedSlotSite B e.1 e.2 ∈
      zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (anchorGeometryDigits z))
    (u : Site (n+3) → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E) :
    let anchor q := ((zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (anchorGeometryDigits z) q).map Prod.snd).getD (gridCellCorner B q)
    (∑ e ∈ links, ‖u (anchor (e.1 + Port.displacement (e.2,true))) - u (anchor e.1)‖^2) +
      (∑ e ∈ slots, ‖u (retainedSlotSite B e.1 e.2) - u (anchor e.1)‖^2) ≤
      2*E * (((25*(B:ℝ))^(n+3) * ((n+3 : ℕ) : ℝ)) + (9*(B:ℝ)^2)^(n+3)) * (b : ℝ)^(2*(n+3)*k) := by
  intro anchor
  have h₁ := originalAnchorGrid_square_le_named_energy L M K h (by omega : 0 < b)
    z links k hselect hgood hstraight u E henergy
  have h₂ := originalWithinCell_square_le_named_energy hb L M K h hcap hsize hpos
    z slots hex hstraight hcore u E henergy
  let d := n+3
  let T : ℝ := (b : ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hwidth : (((2*(2*b^k)+1 : ℕ) : ℝ)) ≤ 5*T := by
    push_cast
    change 2*(2*T)+1 ≤ 5*T
    linarith
  have hcoef₁ : ((B*(2*(2*b^k)+1) : ℕ) : ℝ)^d *
      ((d : ℝ) * (((2*(2*b^k)+1 : ℕ) : ℝ))^d) ≤
        (25*(B:ℝ))^d * (d:ℝ) * T^(2*d) := by
    have hleft := pow_le_pow_left₀ (by positivity : 0 ≤ (B:ℝ) * (((2*(2*b^k)+1 : ℕ) : ℝ)))
      (mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ (B:ℝ))) d
    have hright := pow_le_pow_left₀ (by positivity) hwidth d
    push_cast at *
    calc
      _ ≤ ((B:ℝ)*(5*T))^d * ((d:ℝ)*(5*T)^d) :=
        mul_le_mul hleft (mul_le_mul_of_nonneg_left hright (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        rw [show 2*d = d+d by omega, pow_add, show (25:ℝ) = 5*5 by norm_num]
        simp only [mul_pow]
        ring
  have hcoef₂ : ((3*B : ℕ) : ℝ)^d * ((B : ℝ)^d * (3 : ℝ)^d) ≤
      (9*(B:ℝ)^2)^d * T^(2*d) := by
    have he : ((3*B : ℕ) : ℝ)^d * ((B : ℝ)^d * (3 : ℝ)^d) = (9*(B:ℝ)^2)^d := by
      push_cast
      rw [show (9:ℝ) = 3^2 by norm_num]
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm 2 d]
      rw [show d*2 = d+d by omega, pow_add, pow_add]
      ring
    rw [he]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_right hcoef₁ (by positivity : 0 ≤ 2*E))
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hcoef₂ (by positivity : 0 ≤ 2*E))
  have hpow : T^(2*d) = (b : ℝ)^(2*d*k) := by
    change ((b : ℝ)^k)^(2*d) = _
    rw [← pow_mul, Nat.mul_comm k]
  change _ ≤ 2*E * ((25*(B:ℝ))^d * (d:ℝ) + (9*(B:ℝ)^2)^d) * (b : ℝ)^(2*d*k)
  rw [← hpow]
  calc
    _ ≤ _ := add_le_add h₁' h₂'
    _ = _ := by ring

end LorentzMirror.Homogenization
