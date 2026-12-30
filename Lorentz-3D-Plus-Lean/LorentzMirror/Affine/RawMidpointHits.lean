import LorentzMirror.Affine.RawHitCertificates
import LorentzMirror.Affine.MidpointCentralEdge

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

def RayTask.SameRay (q t : RayTask d) : Prop :=
  q.anchor = t.anchor ∧ q.direction = t.direction ∧ q.depth = t.depth

theorem RayTask.sameRay_refl (t : RayTask d) : t.SameRay t := ⟨rfl, rfl, rfl⟩

theorem RayTask.sameRay_trans {a b c : RayTask d} (hab : a.SameRay b) (hbc : b.SameRay c) :
    a.SameRay c := ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

theorem recordFlag_failed_sticky (cutoff : ℕ) (s : SearchState d) (b : Bool) (h : s.failed = true) :
    (recordFlag cutoff s b).failed = true := by
  cases hp : s.pending with
  | nil => simpa [recordFlag, hp] using h
  | cons t ts =>
    cases b
    · by_cases he : t.distance + 1 ≥ cutoff <;> simp [recordFlag, hp, he, h]
    · by_cases he : conflicts t s <;> simp [recordFlag, hp, he, h]

theorem replay_failed_sticky (cutoff : ℕ) (s : SearchState d) (h : List Bool)
    (hs : s.failed = true) : (replay cutoff s h).failed = true := by
  induction h generalizing s with
  | nil => exact hs
  | cons b h ih => exact ih _ (recordFlag_failed_sticky cutoff s b hs)

theorem acceptedRay_prepend (cutoff : ℕ) (s : SearchState d) (b : Bool) (flags : List Bool)
    (t : RayTask d) (h : AcceptedRay cutoff (recordFlag cutoff s b) flags t) :
    AcceptedRay cutoff s (b :: flags) t := by
  obtain ⟨pre, tail, rest, hflags, hp, hc⟩ := h
  exact ⟨b :: pre, tail, rest, congrArg (List.cons b) hflags, hp, hc⟩

/-- On a successfully completed scheduler replay every original pending
ray has reached an accepted hit. Advancing the head preserves its anchor,
direction and depth, and enqueuing children does not discard older tasks. -/
theorem pending_ray_accepted (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (q : RayTask d) (hq : q ∈ s.pending) (hstop : (replay cutoff s flags).pending = [])
    (hsucc : (replay cutoff s flags).failed = false) :
    ∃ t, q.SameRay t ∧ AcceptedRay cutoff s flags t := by
  induction flags generalizing s q with
  | nil => rw [show s.pending = [] from hstop] at hq; simp at hq
  | cons b flags ih =>
    let u := recordFlag cutoff s b
    have hfail : u.failed = false := by
      by_contra hn
      exact Bool.noConfusion (hsucc.symm.trans (replay_failed_sticky cutoff u flags (by simpa using hn)))
    have hlift (q' : RayTask d) (hq' : q' ∈ u.pending) (hqq' : q.SameRay q') :
        ∃ t, q.SameRay t ∧ AcceptedRay cutoff s (b :: flags) t := by
      obtain ⟨t, hq't, ht⟩ := ih u q' hq' hstop hsucc
      exact ⟨t, RayTask.sameRay_trans hqq' hq't, acceptedRay_prepend cutoff s b flags t ht⟩
    cases hp : s.pending with
    | nil => simp [hp] at hq
    | cons t ts =>
      rw [hp] at hq
      cases b
      · have hf : ¬ t.distance + 1 ≥ cutoff := by
          intro hc
          simp [u, recordFlag, hp, hc] at hfail
        have hu : u.pending = t.advance :: ts := by simp [u, recordFlag, hp, hf]
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact hlift q.advance (by rw [hu]; exact List.mem_cons_self) ⟨rfl, rfl, rfl⟩
        · exact hlift q (by rw [hu]; exact List.mem_cons_of_mem _ hqt) q.sameRay_refl
      · have hf : ¬ conflicts t s := by
          intro hc
          simp [u, recordFlag, hp, hc] at hfail
        have hu : u.pending = ts ++ t.children := by simp [u, recordFlag, hp, hf]
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact ⟨q, q.sameRay_refl, [], flags, ts, rfl, hp, hf⟩
        · exact hlift q (by rw [hu]; exact List.mem_append_left _ hqt) q.sameRay_refl

theorem midpointTask_mem_initial (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (lo : Site d) (hlo : lo = lo₁ ∨ lo = lo₂) (upper : Bool) :
    midpointTask lo normal upper K ∈ (initial lo₁ lo₂ normal K).pending := by
  rcases hlo with rfl | rfl <;> cases upper <;> simp [initial, midpointTask]

theorem RayTask.eq_of_same_of_distance {a b : RayTask d} (h : a.SameRay b)
    (hd : a.distance = b.distance) : a = b := by
  obtain ⟨ha, hv, hk⟩ := h
  cases a
  cases b
  simp_all

theorem footprint_at_blank_offset {cutoff : ℕ} {s : SearchState d} {flags pre tail : List Bool}
    {n i : ℕ} (h : flags = pre ++ List.replicate n false ++ [true] ++ tail) (hi : i ≤ n) :
    query cutoff s (pre ++ List.replicate i false) ∈ transcriptFootprint cutoff s flags := by
  have hrep : List.replicate n false = List.replicate i false ++ List.replicate (n - i) false := by
    rw [← List.replicate_add, Nat.add_sub_of_le hi]
  have hh : flags = (pre ++ List.replicate i false) ++
      (List.replicate (n - i) false ++ [true] ++ tail) := by simp only [h, hrep, List.append_assoc]
  cases htail : List.replicate (n - i) false ++ [true] ++ tail with
  | nil => simp at htail
  | cons b tl =>
    rw [htail] at hh
    exact footprint_query_of_split hh

theorem flag_at_blank_offset {cutoff : ℕ} {s : SearchState d} {flags pre tail : List Bool}
    {field : Site d → Bool} {n i : ℕ}
    (h : flags = pre ++ List.replicate n false ++ [true] ++ tail) (hi : i < n)
    (hr : PhysicalReport (query cutoff s) field flags) :
    field (query cutoff s (pre ++ List.replicate i false)) = false := by
  let j := pre.length + i
  have hj : j < (pre ++ List.replicate n false).length := by simp [j]; omega
  have hlt : j < flags.length := by rw [h]; simp [j]; omega
  have htake : flags.take j = pre ++ List.replicate i false := by
    rw [h, List.take_append_of_le_length (by simp [j]; omega),
      List.take_append_of_le_length hj.le, List.take_append]
    simp [j, List.take_replicate, Nat.min_eq_left hi.le]
  have he := hr j hlt
  rw [htake] at he
  have hget : flags[j] = false := by
    conv_lhs => rw [List.getElem_of_eq h]
    rw [List.getElem_append_left (by simp [j]; omega), List.getElem_append_left hj,
      List.getElem_append_right (by simp [j])]
    simp
  exact he.trans hget

/-- Exact footprint and blank prefixes for each of the four actual,
successfully completed midpoint half-searches. -/
theorem successful_midpoint_hit (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (field : Site d → Bool)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) field flags)
    (hstop : (replay cutoff (initial lo₁ lo₂ normal K) flags).pending = [])
    (hsucc : (replay cutoff (initial lo₁ lo₂ normal K) flags).failed = false)
    (lo : Site d) (hlo : lo = lo₁ ∨ lo = lo₂) (upper : Bool) :
    let s := initial lo₁ lo₂ normal K
    ∃ n < cutoff, midpointRay lo normal upper n ∈ transcriptRoots cutoff s K flags ∧
      (∀ j ≤ n, midpointRay lo normal upper j ∈ transcriptFootprint cutoff s flags) ∧
      (∀ j < n, field (midpointRay lo normal upper j) = false) ∧
      ∃ t, AcceptedRay cutoff s flags t ∧ (midpointTask lo normal upper K).SameRay t ∧
        t.site = midpointRay lo normal upper n := by
  let s := initial lo₁ lo₂ normal K
  let q := midpointTask lo normal upper K
  obtain ⟨t, hqt, ht⟩ := pending_ray_accepted cutoff s flags q
    (midpointTask_mem_initial lo₁ lo₂ normal K lo hlo upper) hstop hsucc
  have htk : t.depth = K := hqt.2.2.symm
  have ht' := ht
  obtain ⟨pref, tail, rest, hsplit, hp, hconf⟩ := ht'
  obtain ⟨base, n, born, rs, hpref, hbase, hb, htime⟩ :=
    active_scan_birth cutoff lo₁ lo₂ normal K hc pref (by rw [hp]; simp)
  have hp' : replay cutoff s pref = {replay cutoff s base with pending := born.advanceBy n :: rs} := by
    rw [hpref, replay_append]
    exact replay_blanks cutoff _ born rs hbase n htime
  have ht' : born.advanceBy n = t := by
    have h := congrArg SearchState.pending hp'
    rw [hp] at h
    exact (List.cons.inj h).1.symm
  have hbr : born.SameRay t := ht' ▸ ⟨rfl, rfl, rfl⟩
  have hbK := hbr.2.2.trans htk
  have hbd : born.distance = 0 := by
    rcases hb with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact (initial_task_data lo₁ lo₂ normal K h).2
    · omega
  have hbq : born = q := RayTask.eq_of_same_of_distance (RayTask.sameRay_trans hbr
    ⟨hqt.1.symm, hqt.2.1.symm, hqt.2.2.symm⟩) hbd
  have hdist (i : ℕ) : (born.advanceBy i).site = midpointRay lo normal upper i := by
    rw [hbq]
    cases upper <;> simp [q, midpointTask, RayTask.advanceBy, RayTask.site, midpointRay]
  have hf : flags = base ++ List.replicate n false ++ [true] ++ tail := by rw [hsplit, hpref]
  have hquery (j : ℕ) (hj : j ≤ n) :
      query cutoff s (base ++ List.replicate j false) = midpointRay lo normal upper j := by
    unfold query
    rw [replay_append, replay_blanks cutoff _ born rs hbase j (by omega)]
    exact hdist j
  exact ⟨n, by omega, ⟨t, ht, htk, by rw [← ht', hdist]⟩,
    fun j hj => hquery j hj ▸ footprint_at_blank_offset hf hj,
    fun j hj => hquery j hj.le ▸ flag_at_blank_offset hf hj hreport,
    t, ht, hqt, by rw [← ht', hdist]⟩

theorem transcript_root_mem_erased {cutoff : ℕ} {s : SearchState d} {K : ℕ} {flags : List Bool}
    {x : Site d} (h : x ∈ transcriptRoots cutoff s K flags) :
    x ∈ transcriptErased cutoff s flags := by
  obtain ⟨t, ht, _, rfl⟩ := h
  exact ht.site_mem_erased

/-- The inward-facing port at an accepted midpoint hit, determined by the
geometric transcript before the matching at either root is read. -/
def transcriptMidpointPort (cutoff : ℕ) (s : SearchState d) (K : ℕ) (flags : List Bool)
    (lo : Site d) (normal : Fin d) (upper : Bool) {V : CutVolume d} (x : V.PortAt) : Prop :=
  ∃ t, AcceptedRay cutoff s flags t ∧ (midpointTask lo normal upper K).SameRay t ∧
    x.1.val = t.site ∧ x.2 = t.direction.opposite

/-- First marked endpoint of a specified midpoint half-line, independent
of the other sampled window. -/
def MidpointFirst (field : Site d → Bool) (lo : Site d) (normal : Fin d)
    (upper : Bool) (x : Site d) : Prop :=
  ∃ n, x = midpointRay lo normal upper n ∧ field x = true ∧
    ∀ j < n, field (midpointRay lo normal upper j) = false

theorem MidpointFirst.unique {field : Site d → Bool} {lo : Site d} {normal : Fin d}
    {upper : Bool} {x y : Site d} (hx : MidpointFirst field lo normal upper x)
    (hy : MidpointFirst field lo normal upper y) : x = y := by
  obtain ⟨i, rfl, ht, hi⟩ := hx
  obtain ⟨j, rfl, ht', hj⟩ := hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact False.elim (Bool.noConfusion (ht.symm.trans (hj i h)))
  · rfl
  · exact False.elim (Bool.noConfusion (ht'.symm.trans (hi j h)))

theorem initial_task_midpoint (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) {t : RayTask d}
    (h : t ∈ (initial lo₁ lo₂ normal K).pending) :
    ∃ lo, (lo = lo₁ ∨ lo = lo₂) ∧ ∃ b, t = midpointTask lo normal b K := by
  simp [initial] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨lo₁, Or.inl rfl, false, rfl⟩
  · exact ⟨lo₁, Or.inl rfl, true, rfl⟩
  · exact ⟨lo₂, Or.inr rfl, false, rfl⟩
  · exact ⟨lo₂, Or.inr rfl, true, rfl⟩

theorem transcriptRoot_first (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (field : Site d → Bool)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) field flags)
    (x : Site d) (hx : x ∈ transcriptRoots cutoff (initial lo₁ lo₂ normal K) K flags) :
    ∃ lo, (lo = lo₁ ∨ lo = lo₂) ∧ ∃ b, MidpointFirst field lo normal b x := by
  let s := initial lo₁ lo₂ normal K
  have hmark := physical_report_discoveries_marked cutoff s field flags (by simp [s, initial])
    hreport x (List.mem_toFinset.mp (transcript_root_mem_erased hx))
  obtain ⟨t, ht, hK, rfl⟩ := hx
  obtain ⟨pref, tail, rest, hsplit, hp, _⟩ := ht
  obtain ⟨base, n, born, rs, hpref, hbase, hb, htime⟩ :=
    active_scan_birth cutoff lo₁ lo₂ normal K hc pref (by rw [hp]; simp)
  have hp' : replay cutoff s pref = {replay cutoff s base with pending := born.advanceBy n :: rs} := by
    rw [hpref, replay_append]
    exact replay_blanks cutoff _ born rs hbase n htime
  have hbt : born.advanceBy n = t := by
    have h := congrArg SearchState.pending hp'
    rw [hp] at h
    exact (List.cons.inj h).1.symm
  have hbd : born.depth = K := (congrArg RayTask.depth hbt).trans hK
  have hinit : born ∈ s.pending := by
    rcases hb with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact h
    · omega
  obtain ⟨lo, hlo, b, hborn⟩ := initial_task_midpoint lo₁ lo₂ normal K hinit
  have hdist (j : ℕ) : (born.advanceBy j).site = midpointRay lo normal b j := by
    rw [hborn]
    cases b <;> simp [midpointTask, RayTask.advanceBy, RayTask.site, midpointRay]
  have hf : flags = base ++ List.replicate n false ++ [true] ++ tail := by rw [hsplit, hpref]
  have hquery (j : ℕ) (hj : j ≤ n) :
      query cutoff s (base ++ List.replicate j false) = midpointRay lo normal b j := by
    unfold query
    rw [replay_append, replay_blanks cutoff _ born rs hbase j (by omega)]
    exact hdist j
  exact ⟨lo, hlo, b, n, by rw [← hbt, hdist], hmark,
    fun j hj => hquery j hj.le ▸ flag_at_blank_offset hf hj hreport⟩

/-- Both first hits of a completed midpoint exploration are joined by
the physical central erased edge. The root data records the actual face
bond and the two inward ports. -/
theorem physical_midpoint_root (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (hstop : (replay cutoff (initial lo₁ lo₂ normal K) flags).pending = [])
    (hsucc : (replay cutoff (initial lo₁ lo₂ normal K) flags).failed = false)
    (lo : Site d) (hlo : lo = lo₁ ∨ lo = lo₂) :
    let s := initial lo₁ lo₂ normal K
    ∃ r : FaceRoot V normal (lo normal),
      r.bond = lo ∧ MidpointFirst (fun x => (η x).1) lo normal false r.endpoint₁.1.val ∧
      MidpointFirst (fun x => (η x).1) lo normal true r.endpoint₂.1.val ∧
      r.endpoint₁.1.val ∈ transcriptRoots cutoff s K flags ∧
      r.endpoint₂.1.val ∈ transcriptRoots cutoff s K flags ∧
      transcriptMidpointPort cutoff s K flags lo normal false r.endpoint₁ ∧
      transcriptMidpointPort cutoff s K flags lo normal true r.endpoint₂ ∧
      ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff s flags) r.endpoint₁ r.endpoint₂ := by
  let s := initial lo₁ lo₂ normal K
  let E := transcriptErased cutoff s flags
  let F := transcriptFootprint cutoff s flags
  obtain ⟨l, _, hl, hlf, hlb, t₁, ht₁, hrt₁, hst₁⟩ :=
    successful_midpoint_hit cutoff lo₁ lo₂ normal K hc flags _ hreport hstop hsucc lo hlo false
  obtain ⟨r, _, hr, hrf, hrb, t₂, ht₂, hrt₂, hst₂⟩ :=
    successful_midpoint_hit cutoff lo₁ lo₂ normal K hc flags _ hreport hstop hsucc lo hlo true
  have hfoot (j : ℕ) (hj : j ≤ l + 1 + r) :
      raySite (midpointRay lo normal false l) (normal, true) j ∈ F := by
    rw [midpoint_segment_position]
    split
    · exact hlf _ (by omega)
    · exact hrf _ (by omega)
  have hv (j : ℕ) (hj : j ≤ l + 1 + r) :
      raySite (midpointRay lo normal false l) (normal, true) j ∈ V.sites :=
    (hintact _ (hfoot j hj)).choose
  have hcut (j : ℕ) (hj : j < l + 1 + r) :
      ¬V.IsTerminated (⟨raySite (midpointRay lo normal false l) (normal, true) j, hv j hj.le⟩,
        (normal, true)) := (hintact _ (hfoot j hj.le)).choose_spec _
  have hm := erased_marks_of_physical (by simp [s, initial]) hreport
  have hblank (x : Site d) (hx : (η x).1 = false) : x ∉ E ∧ (η x).2 = Matching.straight d :=
    ⟨fun h => Bool.noConfusion (hx.symm.trans (hm _ h)), hfield x hx⟩
  obtain ⟨a, b, ha, hb, hda, hdb, hab⟩ :=
    midpoint_central_erased_route V (fun x => (η x).2) E lo normal l r hv hcut
      (transcript_root_mem_erased hl) (transcript_root_mem_erased hr)
      (fun j hj => hblank _ (hlb j hj)) (fun j hj => hblank _ (hrb j hj))
  refine ⟨⟨lo, rfl, a, b, ?_, ?_⟩, rfl, ⟨l, ha, hm _ (ha.symm ▸ transcript_root_mem_erased hl), hlb⟩,
    ⟨r, hb, hm _ (hb.symm ▸ transcript_root_mem_erased hr), hrb⟩,
    ha.symm ▸ hl, hb.symm ▸ hr,
    ⟨t₁, ht₁, hrt₁, ha.trans hst₁.symm, ?_⟩,
    ⟨t₂, ht₂, hrt₂, hb.trans hst₂.symm, ?_⟩, hab⟩
  · intro j hj
    rw [ha, midpointRay_tangent lo normal j hj false l]
  · intro j hj
    rw [hb, midpointRay_tangent lo normal j hj true r]
  · rw [← hrt₁.2.1, hda]
    rfl
  · rw [← hrt₂.2.1, hdb]
    rfl

end LorentzMirror.Affine.Raw
