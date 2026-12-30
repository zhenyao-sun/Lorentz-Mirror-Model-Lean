import LorentzMirror.Homogenization.SplitMaximum

open scoped Classical

namespace LorentzMirror.Homogenization

/-- Local incidence of the physically named half-jumps. Each arrow is
identified by its forward half-jump, so parallel arrows remain distinct. -/
noncomputable def namedDartIncidence {V A : Type*}
    (owner : A → V) (slots : V → Finset A) (mate : Equiv.Perm A)
    (hinv : Function.Involutive mate) (forward : A → Bool)
    (hslots : ∀ a v, a ∈ slots v ↔ owner a = v) :
    LocallyFiniteArrows V {a : A // forward a = true} where
  tail a := owner a.val
  head a := owner (mate a.val)
  outArrows v := (slots v).subtype (fun a => forward a = true)
  inArrows v := ((slots v).map mate.toEmbedding).subtype (fun a => forward a = true)
  mem_outArrows a v := by simp [hslots]
  mem_inArrows a v := by
    rw [Finset.mem_subtype]
    constructor
    · rintro ha
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp ha
      change mate b = a.val at he
      have hm := congrArg mate he
      rw [hinv b] at hm
      exact hm ▸ (hslots b v).mp hb
    · intro ha
      exact Finset.mem_map.mpr ⟨mate a.val,(hslots _ _).mpr ha,hinv _⟩

theorem namedDartIncidence_out_card {V A : Type*}
    (owner : A → V) (slots : V → Finset A) (mate : Equiv.Perm A)
    (hinv : Function.Involutive mate) (forward : A → Bool)
    (hslots : ∀ a v, a ∈ slots v ↔ owner a = v) (v : V) :
    ((namedDartIncidence owner slots mate hinv forward hslots).outArrows v).card =
      ((slots v).filter (fun a => forward a = true)).card := by
  simp [namedDartIncidence, Finset.card_subtype]

theorem namedDartIncidence_in_card {V A : Type*}
    (owner : A → V) (slots : V → Finset A) (mate : Equiv.Perm A)
    (hinv : Function.Involutive mate) (forward : A → Bool)
    (hslots : ∀ a v, a ∈ slots v ↔ owner a = v)
    (hflip : ∀ a, forward (mate a) = !forward a) (v : V) :
    ((namedDartIncidence owner slots mate hinv forward hslots).inArrows v).card =
      ((slots v).filter (fun a => forward a = false)).card := by
  rw [namedDartIncidence, Finset.card_subtype]
  symm
  apply Finset.card_bij' (fun a _ => mate a) (fun a _ => mate a)
  · intro a ha
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a,hm,rfl⟩, by simp [hflip,hf]⟩
  · intro a ha
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp ha
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hm
    change mate b = a at he
    subst a
    rw [hinv b]
    exact Finset.mem_filter.mpr ⟨hb, by simpa [hflip] using hf⟩
  · intro a _
    exact hinv a
  · intro a _
    exact hinv a

/-- Opposite signs in a local matching pair give equal degrees at
that core vertex. This counts actual labels, not endpoint positions. -/
theorem namedDartIncidence_balanced_at_pairing {V A : Type*}
    (owner : A → V) (slots : V → Finset A) (mate : Equiv.Perm A)
    (hinv : Function.Involutive mate) (forward : A → Bool)
    (hslots : ∀ a v, a ∈ slots v ↔ owner a = v)
    (hflip : ∀ a, forward (mate a) = !forward a)
    (v : V) (turn : A → A) (hturn : ∀ a ∈ slots v, turn (turn a) = a)
    (hstay : ∀ a ∈ slots v, turn a ∈ slots v)
    (hsign : ∀ a ∈ slots v, forward (turn a) = !forward a) :
    let G := namedDartIncidence owner slots mate hinv forward hslots
    (G.outArrows v).card = (G.inArrows v).card := by
  intro G
  rw [namedDartIncidence_out_card,namedDartIncidence_in_card _ _ _ _ _ _ hflip]
  apply Finset.card_bij' (fun a _ => turn a) (fun a _ => turn a)
  · intro a ha
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hstay a hm,by simp [hsign a hm,hf]⟩
  · intro a ha
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hstay a hm,by simp [hsign a hm,hf]⟩
  · intro a ha
    exact hturn a (Finset.mem_filter.mp ha).1
  · intro a ha
    exact hturn a (Finset.mem_filter.mp ha).1

theorem namedDartIncidence_source_at_singleton {V A : Type*}
    (owner : A → V) (slots : V → Finset A) (mate : Equiv.Perm A)
    (hinv : Function.Involutive mate) (forward : A → Bool)
    (hslots : ∀ a v, a ∈ slots v ↔ owner a = v)
    (hflip : ∀ a, forward (mate a) = !forward a) (v : V) (a : A)
    (ha : slots v = {a}) (hf : forward a = true) :
    let G := namedDartIncidence owner slots mate hinv forward hslots
    (G.outArrows v).card = 1 ∧ (G.inArrows v).card = 0 := by
  intro G
  rw [namedDartIncidence_out_card,namedDartIncidence_in_card _ _ _ _ _ _ hflip,ha]
  simp [Finset.filter_singleton,hf]

end LorentzMirror.Homogenization
