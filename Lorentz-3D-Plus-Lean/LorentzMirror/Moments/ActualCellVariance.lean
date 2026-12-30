import LorentzMirror.Moments.CellExpansion
import LorentzMirror.Moments.LineMeanCongestion

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {F : Type*}

abbrev MarkOccurrence (m : F → ℕ) := Σ i : F, Fin (m i + 1)

/-- The ordered contact network has an edge for two line occurrences of
the same physical mark inside one cell, with different axes. -/
def IsMarkedContact (corner : F → Site d) (line : F → CellLine d B)
    {m : F → ℕ} (point : ∀ i, Fin (m i + 1) → Fin B)
    (a b : MarkOccurrence m) : Prop :=
  corner a.1 = corner b.1 ∧
    (line a.1).site (corner a.1) (point a.1 a.2) =
      (line b.1).site (corner b.1) (point b.1 b.2) ∧
    (line a.1).axis ≠ (line b.1).axis

abbrev MarkedContact (corner : F → Site d) (line : F → CellLine d B)
    {m : F → ℕ} (point : ∀ i, Fin (m i + 1) → Fin B) :=
  {e : MarkOccurrence m × MarkOccurrence m // IsMarkedContact corner line point e.1 e.2}

open Classical in
theorem markedContact_degree [Fintype F] (corner : F → Site d) (line : F → CellLine d B)
    (unique : Function.Injective (fun i => (corner i, line i))) {m : F → ℕ}
    (point : ∀ i, Fin (m i + 1) → Fin B) (hpoint : ∀ i, Function.Injective (point i)) (i : F) :
    let _ : Fintype (MarkedContact corner line point) := Fintype.ofFinite _
    (∑ e : MarkedContact corner line point,
      ((if e.val.1.1 = i then (1 : ℝ) else 0) +
      (if e.val.2.1 = i then (1 : ℝ) else 0))) ≤ 2 * d * (m i + 1 : ℝ) := by
  classical
  intro _
  let E := MarkedContact corner line point
  let out := {e : E // e.val.1.1 = i}
  let enter := {e : E // e.val.2.1 = i}
  let _ : Fintype out := Fintype.ofFinite _
  let _ : Fintype enter := Fintype.ofFinite _
  let tag (e : out) : Fin (m i + 1) × Fin d :=
    (Fin.cast (congrArg (fun j => m j + 1) e.property) e.val.val.1.2, (line e.val.val.2.1).axis)
  have htag : Function.Injective tag := by
    rintro ⟨⟨⟨⟨a, j⟩, ⟨b, k⟩⟩, h⟩, ha⟩ ⟨⟨⟨⟨a', j'⟩, ⟨b', k'⟩⟩, h'⟩, ha'⟩ ht
    change a = i at ha
    change a' = i at ha'
    subst a
    subst a'
    have hj : j = j' := congrArg Prod.fst ht
    subst j'
    have haxis : (line b).axis = (line b').axis := congrArg Prod.snd ht
    have hc : corner b = corner b' := h.1.symm.trans h'.1
    have hs := h.2.1.symm.trans h'.2.1
    have hl : line b = line b' := CellLine.eq_of_site_eq_of_axis_eq
      (by simpa only [hc] using hs) haxis
    have hb : b = b' := unique (Prod.ext hc hl)
    subst b'
    have hk : k = k' := hpoint b ((line b).site_injective (corner b) hs)
    subst k'
    rfl
  let flip (e : enter) : out :=
    ⟨⟨(e.val.val.2, e.val.val.1), e.val.property.1.symm,
      e.val.property.2.1.symm, e.val.property.2.2.symm⟩, e.property⟩
  have hflip : Function.Injective flip := by
    intro e f h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun z : out => z.val.val.2) h)
      (congrArg (fun z : out => z.val.val.1) h)
  have h₁ := Fintype.card_le_of_injective tag htag
  have h₂ := Fintype.card_le_of_injective flip hflip
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₁
  have heq (g : E → F) : (∑ e : E, if g e = i then (1 : ℝ) else 0) =
      (Nat.card {e : E // g e = i} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_subtype _).symm
  rw [Finset.sum_add_distrib]
  have hout : (∑ e : E, if e.val.1.1 = i then (1 : ℝ) else 0) = (Fintype.card out : ℝ) := by
    simpa only [Nat.card_eq_fintype_card] using heq (fun e => e.val.1.1)
  have hin : (∑ e : E, if e.val.2.1 = i then (1 : ℝ) else 0) = (Fintype.card enter : ℝ) := by
    simpa only [Nat.card_eq_fintype_card] using heq (fun e => e.val.2.1)
  rw [hout, hin]
  have hd : Fintype.card out + Fintype.card enter ≤ 2 * d * (m i + 1) := by
    calc
      _ ≤ (m i + 1) * d + (m i + 1) * d := Nat.add_le_add h₁ (h₂.trans h₁)
      _ = _ := by ring
  exact_mod_cast hd

open Classical in
/-- For the actual ordered marked contacts, good-cell expansion bounds
the variance of line means around their cell mean. The contact energy
and the degree both use the physical marks of this realization. -/
theorem actualCellMean_variance [Fintype F] (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (corner : Site d) (corners : Finset (Site d))
    (hc : corner ∈ corners) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective line)
    (complete : ∀ i, V.CompleteLine ω (hcell corner hc) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let point := fun i => (lineMarks (c := corner) (line i) mark).orderEmbOfFin (hcard i)
    let E := MarkedContact (fun _ => corner) line (fun i => point i)
    let _ : Fintype E := Fintype.ofFinite _
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell hc (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    let mean := fun i => (∑ k, value i k) / (m i + 1 : ℝ)
    (∀ S : Finset F, 2 * S.card ≤ Fintype.card F →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E => e.val.1.1) (fun e : E => e.val.2.1) S).card) →
    h ^ 2 * (∑ i, (mean i - (∑ j, mean j) / Fintype.card F) ^ 2) ≤
      64 * (d : ℝ) ^ 2 * M * (M + 1 : ℝ) ^ 2 *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  classical
  intro point E inst value mean expand
  let _ : Fintype E := inst
  have hd (i : F) : (∑ e : E, ((if e.val.1.1 = i then (1 : ℝ) else 0) +
      (if e.val.2.1 = i then (1 : ℝ) else 0))) ≤ 2 * d * (M + 1 : ℝ) := by
    have hu : Function.Injective (fun i => (corner, line i)) :=
      fun _ _ h => unique (congrArg Prod.snd h)
    refine (markedContact_degree (fun _ => corner) line hu (fun i => point i)
      (fun i => (point i).injective) i).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (hm i) 1) (by positivity)
  have hv := contact_mean_variance (fun e : E => e.val.1.1) (fun e : E => e.val.2.1)
    hh (show 0 ≤ 2 * (d : ℝ) * (M + 1) by positivity) mean expand hd
  have hb := V.actualLineContact_energy_le ω mark corners hcell (fun _ => corner) (fun _ => hc)
    disjoint line (fun _ _ h => unique (congrArg Prod.snd h))
    complete blank m hcard M hm O u
  let Occ := MarkOccurrence m
  have he : (∑ e : E, (mean e.val.2.1 - mean e.val.1.1) ^ 2) =
      ∑ a : Occ, ∑ b : Occ, if IsMarkedContact (fun _ => corner) line (fun i => point i) a b
        then (mean a.1 - mean b.1) ^ 2 else 0 := by
    trans ∑ e : E, (mean e.val.1.1 - mean e.val.2.1) ^ 2
    · exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    · rw [← Fintype.sum_prod_type (fun e : Occ × Occ =>
        if IsMarkedContact (fun _ => corner) line (fun i => point i) e.1 e.2
          then (mean e.1.1 - mean e.2.1) ^ 2 else 0)]
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_subtype _ (by intro e; simp)
        (fun e : Occ × Occ => (mean e.1.1 - mean e.2.1) ^ 2)
  rw [he] at hv
  have hb' : (∑ a : Occ, ∑ b : Occ, if IsMarkedContact (fun _ => corner) line (fun i => point i) a b
        then (mean a.1 - mean b.1) ^ 2 else 0) ≤
      16 * (d : ℝ) * M * (M + 1 : ℝ) *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
    simpa only [IsMarkedContact] using hb
  exact hv.trans (by
    have hc := mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ 2 * (2 * (d : ℝ) * (M + 1)) by positivity)
    convert hc using 1 <;> ring)

open Classical in
/-- Sum the marked-contact variance over disjoint physical cells while
charging the common jump graph only once. -/
theorem actualCellMeans_variance_charge {C : Type*} [Fintype C] {L : C → Type*}
    [∀ i, Fintype (L i)] (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (c : C → Site d) (inj : Function.Injective c) (corners : Finset (Site d))
    (mem : ∀ i, c i ∈ corners) (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M)
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {C₀ : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C₀) {h : ℝ} (hh : 0 ≤ h) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    h ^ 2 * (∑ i, ∑ j, (mean i j - (∑ k, mean i k) / Fintype.card (L i)) ^ 2) ≤
      64 * (d : ℝ) ^ 2 * M * (M + 1 : ℝ) ^ 2 *
        C₀ := by
  classical
  intro point E inst value mean expand
  let _ : ∀ i, Fintype (E i) := inst
  let D := 2 * (d : ℝ) * (M + 1)
  let cost (i : C) (a b : MarkOccurrence (m i)) :=
    if IsMarkedContact (fun _ => c i) (line i) (fun j => point i j) a b
      then (mean i a.1 - mean i b.1)^2 else 0
  have hd (i : C) (j : L i) : (∑ e : E i, ((if e.val.1.1 = j then (1 : ℝ) else 0) +
      (if e.val.2.1 = j then (1 : ℝ) else 0))) ≤ D := by
    have hi : Function.Injective (fun j => (c i, line i j)) :=
      fun _ _ he => unique i (congrArg Prod.snd he)
    refine (markedContact_degree (fun _ => c i) (line i) hi (fun j => point i j)
      (fun j => (point i j).injective) j).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right (hm i j) 1) (by positivity)
  have hl (i : C) : h ^ 2 * (∑ j, (mean i j - (∑ k, mean i k) / Fintype.card (L i)) ^ 2) ≤
      2 * D * ∑ a, ∑ b, cost i a b := by
    have hv := contact_mean_variance (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1)
      hh (show 0 ≤ D by dsimp [D]; positivity) (mean i) (expand i) (hd i)
    have he : (∑ e : E i, (mean i e.val.2.1 - mean i e.val.1.1)^2) =
        ∑ a, ∑ b, cost i a b := by
      trans ∑ e : E i, (mean i e.val.1.1 - mean i e.val.2.1)^2
      · exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
      · rw [← Fintype.sum_prod_type (fun ab => cost i ab.1 ab.2)]
        dsimp only [cost]
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by intro e; simp)
          (fun ab : MarkOccurrence (m i) × MarkOccurrence (m i) =>
            (mean i ab.1.1 - mean i ab.2.1)^2)).symm
    simpa only [he] using hv
  let S := Σ i, L i
  let cm (a : S) := m a.1 a.2
  let wrap (i) (a : MarkOccurrence (m i)) : MarkOccurrence cm := ⟨⟨i,a.1⟩, a.2⟩
  let eqv : (Σ i, MarkOccurrence (m i)) ≃ MarkOccurrence cm :=
    ⟨fun a => wrap a.1 a.2, fun a => ⟨a.1.1, ⟨a.1.2,a.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have hu : Function.Injective (fun a : S => (c a.1, line a.1 a.2)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hh' : i = i' := inj (congrArg Prod.fst he)
    subst i'
    exact congrArg (Sigma.mk i) (unique i (congrArg Prod.snd he))
  have hb := V.actualLineContact_charge ω mark corners hcell (fun a : S => c a.1)
    (fun a => mem a.1) disjoint (fun a => line a.1 a.2) hu
    (fun a => complete a.1 a.2) blank cm (fun a => hcard a.1 a.2) M (fun a => hm a.1 a.2) u budget
  let gcost (a b : MarkOccurrence cm) :=
    if c a.1.1 = c b.1.1 ∧
        (line a.1.1 a.1.2).site (c a.1.1) (point a.1.1 a.1.2 a.2) =
          (line b.1.1 b.1.2).site (c b.1.1) (point b.1.1 b.1.2 b.2) ∧
        (line a.1.1 a.1.2).axis ≠ (line b.1.1 b.1.2).axis
      then (mean a.1.1 a.1.2 - mean b.1.1 b.1.2)^2 else 0
  dsimp only at hb
  change (∑ a, ∑ b, gcost a b) ≤ _ at hb
  have heq : (∑ a, ∑ b, gcost a b) = ∑ i, ∑ a, ∑ b, cost i a b := by
    have hwrap (j) (a : MarkOccurrence (m j)) : eqv ⟨j,a⟩ = wrap j a := rfl
    rw [← eqv.sum_comp]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [← eqv.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro b _
      simp [gcost, hwrap, wrap, cost, IsMarkedContact]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      have hne : c i ≠ c j := fun he => hj (inj he).symm
      simp [gcost, hwrap, wrap, hne]
    · simp
  rw [heq] at hb
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, 2 * D * ∑ a, ∑ b, cost i a b := Finset.sum_le_sum fun i _ => hl i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * D by dsimp [D]; positivity)
      convert h' using 1 <;> dsimp [D] <;> ring

/-- The same bound with the full physical jump energy. -/
theorem actualCellMeans_variance_sum {C : Type*} [Fintype C] {L : C → Type*}
    [∀ i, Fintype (L i)] (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (c : C → Site d) (inj : Function.Injective c) (corners : Finset (Site d))
    (mem : ∀ i, c i ∈ corners) (hcell : ∀ x ∈ corners, cellSites x B ⊆ V.sites)
    (disjoint : ∀ x ∈ corners, ∀ y ∈ corners, x ≠ y →
      Disjoint (cellSites x B) (cellSites y B))
    (line : ∀ i, L i → CellLine d B) (unique : ∀ i, Function.Injective (line i))
    (complete : ∀ i j, V.CompleteLine ω (hcell (c i) (mem i)) (line i j))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : ∀ i, L i → ℕ) (hcard : ∀ i j, (lineMarks (c := c i) (line i j) mark).card = m i j + 1)
    (M : ℕ) (hm : ∀ i j, m i j ≤ M)
    (O : V.Orientation ω (V.retainedCore ω mark corners hcell))
    (u : V.Interior ω (V.retainedCore ω mark corners hcell) → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let point := fun i j => (lineMarks (c := c i) (line i j) mark).orderEmbOfFin (hcard i j)
    let E := fun i => MarkedContact (fun _ => c i) (line i) (fun j => point i j)
    let _ : ∀ i, Fintype (E i) := fun _ => Fintype.ofFinite _
    let value := fun i j k => u (V.markedLineVertex ω mark corners hcell (mem i) (line i j)
      (complete i j) (point i j k) (lineMarks_isMarked (line i j) mark (hcard i j) k))
    let mean := fun i j => (∑ k, value i j k) / (m i j + 1 : ℝ)
    (∀ i (S : Finset (L i)), 2 * S.card ≤ Fintype.card (L i) →
      h * (S.card : ℝ) ≤ (contactBoundary (fun e : E i => e.val.1.1) (fun e : E i => e.val.2.1) S).card) →
    h ^ 2 * (∑ i, ∑ j, (mean i j - (∑ k, mean i k) / Fintype.card (L i)) ^ 2) ≤
      64 * (d : ℝ) ^ 2 * M * (M + 1 : ℝ) ^ 2 *
        (V.directed ω (V.retainedCore ω mark corners hcell) O).energy u := by
  exact actualCellMeans_variance_charge V ω mark c inj corners mem hcell disjoint line unique complete blank m hcard M hm u
    (V.totalLineJumpBudget ω mark corners hcell O u) hh

/-- For a fixed cell, every ordered pair of axes contributes at most
one crossing label at each physical witness site. Thus a contact boundary
of size (K) entails at least (K/d^2) distinct sites. The same count
applies to the full contact graph before any marks are sampled. -/
theorem markedContact_boundary_sites [Fintype F] (corner : Site d) (line : F → CellLine d B)
    (unique : Function.Injective line) {m : F → ℕ}
    (point : ∀ i, Fin (m i + 1) → Fin B) (hpoint : ∀ i, Function.Injective (point i)) (S : Finset F) :
    let E := MarkedContact (fun _ => corner) line point
    let _ : Fintype E := Fintype.ofFinite _
    let cut := contactBoundary (fun e : E => e.val.1.1) (fun e : E => e.val.2.1) S
    let site := fun e : E => (line e.val.1.1).site corner (point e.val.1.1 e.val.1.2)
    cut.card ≤ (cut.image site).card * (d * d) := by
  classical
  intro E inst cut site
  let _ : Fintype E := inst
  let tags (e : cut) : cut.image site × (Fin d × Fin d) :=
    (⟨site e.val, Finset.mem_image_of_mem _ e.property⟩,
      ((line e.val.val.1.1).axis, (line e.val.val.2.1).axis))
  have hone (a b : MarkOccurrence m)
      (hs : (line a.1).site corner (point a.1 a.2) =
        (line b.1).site corner (point b.1 b.2))
      (ha : (line a.1).axis = (line b.1).axis) : a = b := by
    obtain ⟨i, j⟩ := a
    obtain ⟨k, l⟩ := b
    have hik : i = k := unique (CellLine.eq_of_site_eq_of_axis_eq hs ha)
    subst k
    exact congrArg (Sigma.mk i) (hpoint i ((line i).site_injective corner hs))
  have htags : Function.Injective tags := by
    intro e f ht
    have hsite : site e.val = site f.val :=
      congrArg (fun x : cut.image site × (Fin d × Fin d) => x.1.val) ht
    have ha := congrArg (fun x : cut.image site × (Fin d × Fin d) => x.2.1) ht
    have hb := congrArg (fun x : cut.image site × (Fin d × Fin d) => x.2.2) ht
    have htail : e.val.val.1 = f.val.val.1 := hone _ _ hsite ha
    have hhead : e.val.val.2 = f.val.val.2 :=
      hone _ _ (e.val.property.2.1.symm.trans (hsite.trans f.val.property.2.1)) hb
    exact Subtype.ext (Subtype.ext (Prod.ext htail hhead))
  simpa using Fintype.card_le_of_injective tags htags

end LorentzMirror.Moments.CutVolume
