import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoad
import LorentzMirror.Homogenization.InfiniteWalkChart

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B]

/-- A selected original letter determines the exact increasing
interval code, independently of the new cut configuration. -/
noncomputable def originalRouteLetterInterval (L M K h : ℝ) {z : AnchorGeometrySample b d}
    {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a) :
    OriginalAxialInterval (fun y => (z.2 y).1) := by
  let home := gridCellCorner B q
  obtain ⟨hp,hstart,hend,hwin,hblank,hleft,hright⟩ := ha
  have hmark₁ : (z.2 (a.site home 0)).1 = true := by
    cases hb : a.2.2.2
    · exact (show _ = true from hend.1 : (z.2 (a.exit home)).1 = true) |> fun h => by
        simpa [OriginalRouteLetter.exit,hb] using h
    · exact (show _ = true from hstart.1 : (z.2 (a.entry home)).1 = true) |> fun h => by
        simpa [OriginalRouteLetter.entry,hb] using h
  have hmark₂ : (z.2 (a.site home a.2.2.1)).1 = true := by
    cases hb : a.2.2.2
    · exact (show _ = true from hstart.1 : (z.2 (a.entry home)).1 = true) |> fun h => by
        simpa [OriginalRouteLetter.entry,hb] using h
    · exact (show _ = true from hend.1 : (z.2 (a.exit home)).1 = true) |> fun h => by
        simpa [OriginalRouteLetter.exit,hb] using h
  exact {
    start := home + a.1
    axis := a.2.1
    gap := a.2.2.1
    gap_pos := hp
    first_mark := by simpa [OriginalRouteLetter.site] using hmark₁
    last_mark := hmark₂
    inner_blank := hblank
  }

theorem originalRouteLetterInterval_site (L M K h : ℝ) {z : AnchorGeometrySample b d}
    {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a) (n : ℕ) :
    (originalRouteLetterInterval L M K h ha).site n = a.site (gridCellCorner B q) n := by
  unfold originalRouteLetterInterval
  obtain ⟨_,_,_,_,_,_,_⟩ := ha
  rfl

/-- Replay a valid original interval on a real cut volume. The
actual retained endpoint labels survive every cut configuration
because both ports were nonreturning in the frozen matching. -/
theorem originalRouteLetter_cutCertificate (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (V : CutVolume d) (C : Finset (Site d)) :
    let home := gridCellCorner B q
    (∀ n ≤ a.2.2.1, a.site home n ∈ V.sites) →
    a.entry home ∈ C → a.exit home ∈ C →
    Nonempty (AxialIntervalInVolume V (fun y => (z.2 y).2) C (originalRouteLetterInterval L M K h ha)) := by
  intro home hsites h₁ h₂
  let I := originalRouteLetterInterval L M K h ha
  let ω (y : Site d) := (z.2 y).2
  have hleft : I.left = a.firstPort home := by
    have he := originalRouteLetterInterval_site L M K h ha 0
    rw [I.site_zero] at he
    exact Prod.ext he rfl
  have hright : I.right = a.lastPort home :=
    Prod.ext (originalRouteLetterInterval_site L M K h ha _) rfl
  have ha₁ : (a.firstPort home).1 ∈ C := by
    cases hb : a.2.2.2
    · simpa [OriginalRouteLetter.firstPort,OriginalRouteLetter.exit,hb] using h₂
    · simpa [OriginalRouteLetter.firstPort,OriginalRouteLetter.entry,hb] using h₁
  have ha₂ : (a.lastPort home).1 ∈ C := by
    cases hb : a.2.2.2
    · simpa [OriginalRouteLetter.lastPort,OriginalRouteLetter.entry,hb] using h₁
    · simpa [OriginalRouteLetter.lastPort,OriginalRouteLetter.exit,hb] using h₂
  have hp₁ := active_of_nonreturning ω (keptBonds_finite V.sites V.cuts) ha.2.2.2.2.2.1
  have hp₂ := active_of_nonreturning ω (keptBonds_finite V.sites V.cuts) ha.2.2.2.2.2.2
  obtain ⟨e,he⟩ := active_siteJump_name V ω C (a.firstPort home) (hsites 0 (Nat.zero_le _)) ha₁ hp₁
  obtain ⟨f,hf⟩ := active_siteJump_name V ω C (a.lastPort home) (hsites _ le_rfl) ha₂ hp₂
  refine ⟨⟨e,f,he.trans (congrArg Sum.inl hleft.symm),hf.trans (congrArg Sum.inl hright.symm),?_⟩⟩
  intro n hn
  rw [originalRouteLetterInterval_site L M K h ha]
  exact hsites n hn

theorem originalRouteLetterInterval_left (L M K h : ℝ) {z : AnchorGeometrySample b d}
    {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a) :
    (originalRouteLetterInterval L M K h ha).left = a.firstPort (gridCellCorner B q) := by
  let I := originalRouteLetterInterval L M K h ha
  have he := originalRouteLetterInterval_site L M K h ha 0
  rw [I.site_zero] at he
  exact Prod.ext he rfl

private theorem OriginalRouteLetter.entry_mem_ends (a : OriginalRouteLetter d) (home : Site d) :
    a.entry home = (a.firstPort home).1 ∨ a.entry home = (a.lastPort home).1 := by
  cases hb : a.2.2.2 <;> simp [entry,firstPort,lastPort,hb]

private theorem OriginalRouteLetter.same_end_sites_of_first_eq (a c : OriginalRouteLetter d)
    (L M K h : ℝ) {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (hc : originalRouteLetterValid (B := B) L M K h z q R c)
    (he : a.firstPort (gridCellCorner B q) = c.firstPort (gridCellCorner B q)) :
    a.entry (gridCellCorner B q) = c.entry (gridCellCorner B q) ∨
      a.entry (gridCellCorner B q) = c.exit (gridCellCorner B q) := by
  have hI := OriginalAxialInterval.eq_of_mem_ends
    (I := originalRouteLetterInterval L M K h ha)
    (J := originalRouteLetterInterval L M K h hc)
    (a := (originalRouteLetterInterval L M K h ha).left)
    (by simp [OriginalAxialInterval.ends])
    (by rw [originalRouteLetterInterval_left L M K h ha,he,
        ← originalRouteLetterInterval_left L M K h hc]; simp [OriginalAxialInterval.ends])
  have hr : (a.lastPort (gridCellCorner B q)).1 = (c.lastPort (gridCellCorner B q)).1 := by
    exact (originalRouteLetterInterval_site L M K h ha a.2.2.1).symm.trans
      ((congrArg (fun I => I.site I.gap) hI).trans
        (originalRouteLetterInterval_site L M K h hc c.2.2.1))
  have hl := congrArg Prod.fst he
  rcases a.entry_mem_ends (gridCellCorner B q) with hf | hf
  · cases hb : c.2.2.2
    · right
      simpa [exit,hb,firstPort] using hf.trans hl
    · left
      simpa [entry,hb,firstPort] using hf.trans hl
  · cases hb : c.2.2.2
    · left
      simpa [entry,hb,lastPort] using hf.trans hr
    · right
      simpa [exit,hb,lastPort] using hf.trans hr

private theorem originalRouteJoins_start_mem (home x y : Site d) (w : OriginalRouteWord d)
    (hj : originalRouteJoins home x w y) :
    x ∈ w.map (OriginalRouteLetter.entry home) ++ [y] := by
  cases w with
  | nil => simpa [originalRouteJoins] using hj
  | cons a w =>
    exact List.mem_cons.mpr (Or.inl (show a.entry home = x from hj.1).symm)

private theorem originalRouteJoins_exit_mem (home x y : Site d) (w : OriginalRouteWord d)
    (hj : originalRouteJoins home x w y) {c : OriginalRouteLetter d} (hc : c ∈ w) :
    c.exit home ∈ w.map (OriginalRouteLetter.entry home) ++ [y] := by
  induction w generalizing x with
  | nil => simp at hc
  | cons a w ih =>
    obtain ⟨he,ht⟩ := hj
    rcases List.mem_cons.mp hc with rfl | hm
    · exact List.mem_cons_of_mem _ (originalRouteJoins_start_mem home (c.exit home) y w ht)
    · exact List.mem_cons_of_mem _ (ih (a.exit home) ht hm)

/-- A selected simple route counts any physical increasing interval
at most once, even when traversed in the opposite direction. -/
theorem originalRouteEligible_firstPorts_nodup (L M K h : ℝ) {z : AnchorGeometrySample b d}
    {q : Site d} {R : ℕ} {x y : Site d} {w : OriginalRouteWord d}
    (hw : originalRouteEligible (B := B) L M K h z q R x y w) :
    (w.map (OriginalRouteLetter.firstPort (gridCellCorner B q))).Nodup := by
  let home := gridCellCorner B q
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨⟨_,hjoin⟩,hn,hvalid⟩ := hw
    change (a.entry home :: (w.map (OriginalRouteLetter.entry home) ++ [y])).Nodup at hn
    obtain ⟨havoid,htail⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ⟨hjoin,htail,fun c hc => hvalid c (List.mem_cons_of_mem _ hc)⟩⟩
    intro hm
    obtain ⟨c,hcw,he⟩ := List.mem_map.mp hm
    rcases a.same_end_sites_of_first_eq c L M K h
      (hvalid a List.mem_cons_self) (hvalid c (List.mem_cons_of_mem _ hcw)) he.symm with he | he
    · apply havoid
      rw [he]
      exact List.mem_append_left _ (List.mem_map_of_mem hcw)
    · exact havoid (he.symm ▸ originalRouteJoins_exit_mem home (a.exit home) y w hjoin hcw)

end LorentzMirror.Homogenization
