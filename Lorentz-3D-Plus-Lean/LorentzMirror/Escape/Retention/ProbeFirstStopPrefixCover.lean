import LorentzMirror.Escape.Retention.ProbeFirstUnsafe

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

/-- Original mass of a prescribed chronological continuation.
A zero-mass departure makes the whole continuation zero. -/
noncomputable def probePrefixMass (K : List A → A → ℝ) : List A → List A → ℝ
  | _, [] => 1
  | h, a::w => K h a * probePrefixMass K (a::h) w

theorem probePrefixMass_nonneg (K : List A → A → ℝ) (hK : ∀ h a, 0 ≤ K h a)
    (h w : List A) : 0 ≤ probePrefixMass K h w := by
  induction w generalizing h with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (hK h a) (ih _)

private noncomputable def probeContinuation (S : Finset (List A)) (a : A) : Finset (List A) :=
  (S.filter fun w => w.head? = some a).image List.tail

private theorem mem_probeContinuation {S : Finset (List A)} {a : A} {w : List A} :
    w ∈ probeContinuation S a ↔ a::w ∈ S := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
    cases v with
    | nil => simp at he
    | cons b v =>
        have hab : b = a := Option.some.inj he
        subst b
        exact hm
  · intro h
    exact Finset.mem_image.mpr ⟨a::w,by simp [h],rfl⟩

private theorem probePrefixMass_split (K : List A → A → ℝ) (h : List A)
    (S : Finset (List A)) :
    (∑ a : A, K h a * ∑ w ∈ probeContinuation S a, probePrefixMass K (a::h) w) =
      ∑ w ∈ S, if w = [] then 0 else probePrefixMass K h w := by
  classical
  calc
    _ = ∑ a : A, ∑ w ∈ S.filter (fun w => w.head? = some a), probePrefixMass K h w := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      have himage : (probeContinuation S a).image (List.cons a) =
          S.filter (fun w => w.head? = some a) := by
        ext w
        cases w with
        | nil => simp
        | cons b w =>
            simp only [Finset.mem_image,Finset.mem_filter,List.head?_cons,Option.some.injEq,
              List.cons.injEq,mem_probeContinuation]
            constructor
            · rintro ⟨v,hv,rfl,rfl⟩
              exact ⟨hv,rfl⟩
            · rintro ⟨hw,rfl⟩
              exact ⟨w,hw,rfl,rfl⟩
      rw [← himage,Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      rfl
    _ = _ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      cases w with
      | nil => simp
      | cons a w =>
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb
            simp [Ne.symm hb]
          · simp

/-- The actual first-stop mass is bounded by the sum of the original
masses of a family of chronological prefixes covering every possible
first stop. Once a prefix is paid, all of its later extensions are
covered by that single payment. -/
theorem probeFirstStop_le_prefixCover (K : List A → A → ℝ) (stop : List A → Prop)
    (hK : ∀ h a, 0 ≤ K h a) (hm : ∀ h, ∑ a, K h a ≤ 1)
    (n : ℕ) (h : List A) (S : Finset (List A))
    (hcover : ∀ w, w.length < n → 0 < probePrefixMass K h w →
      stop (w.reverse++h) → ∃ u ∈ S, u <+: w) :
    probeUntilUnsafe K stop (fun _ => 0) n h ≤ ∑ w ∈ S, probePrefixMass K h w := by
  induction n generalizing h S with
  | zero =>
      exact Finset.sum_nonneg fun w _ => probePrefixMass_nonneg K hK h w
  | succ n ih =>
      by_cases hnil : ([] : List A) ∈ S
      · have hone : 1 ≤ ∑ w ∈ S, probePrefixMass K h w := by
          exact Finset.single_le_sum (fun w _ => probePrefixMass_nonneg K hK h w) hnil
        exact (probeUntilUnsafe_bounds K stop (fun _ => 0) hK hm
          (fun _ => ⟨le_rfl,zero_le_one⟩) (n+1) h).2.trans hone
      · have hsafe : ¬stop h := by
          intro hs
          obtain ⟨u,hu,he⟩ := hcover [] (by simp) (by simp [probePrefixMass]) (by simpa using hs)
          exact hnil (List.prefix_nil.mp he ▸ hu)
        rw [probeUntilUnsafe,ite_eq_right hsafe]
        calc
          _ ≤ ∑ a : A, K h a * ∑ w ∈ probeContinuation S a, probePrefixMass K (a::h) w := by
            apply Finset.sum_le_sum
            intro a _
            by_cases hk : 0 < K h a
            · refine mul_le_mul_of_nonneg_left (ih (a::h) (probeContinuation S a) ?_) hk.le
              intro w hw hpos hs
              have hpos' : 0 < probePrefixMass K h (a::w) := mul_pos hk hpos
              obtain ⟨u,hu,hpre⟩ := hcover (a::w) (by simp; omega) hpos'
                (by simpa [List.append_assoc] using hs)
              cases u with
              | nil => exact (hnil hu).elim
              | cons b u =>
                  obtain ⟨v,hv⟩ := hpre
                  simp only [List.cons_append,List.cons.injEq] at hv
                  obtain ⟨rfl,he⟩ := hv
                  exact ⟨u,mem_probeContinuation.mpr hu,⟨v,he⟩⟩
            · have he := le_antisymm (le_of_not_gt hk) (hK h a)
              simp [he]
          _ = _ := probePrefixMass_split K h S
          _ = _ := Finset.sum_congr rfl fun w hw => by
            have hne : w ≠ [] := by intro h; exact hnil (h ▸ hw)
            rw [ite_eq_right hne]


/-- A single class of first stops can be covered using only the
histories that reach it under all earlier gates. The covering
prefixes are still charged using their original fresh masses. -/
theorem probeFirstStopClass_le_prefixCover {A : Type*} [Fintype A] (P : List A → A → ℝ)
    (stop bad : List A → Prop) (hP : ∀ h a, 0 ≤ P h a) (hm : ∀ h, ∑ a, P h a ≤ 1)
    (hbad : ∀ h, bad h → stop h) (n : ℕ) (h : List A) (S : Finset (List A)) :
    let K := probeSafeKernel P stop
    (∀ w, w.length < n → 0 < probePrefixMass K h w →
      bad (w.reverse++h) → ∃ u ∈ S, u <+: w) →
    probeCharge K (fun h => @ite ℝ (bad h) (Classical.propDecidable _) 1 0) n h ≤
      ∑ w ∈ S, probePrefixMass P h w := by
  intro K hcover
  have hsafe (h : List A) (a : A) : 0 ≤ K h a := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact hP h a
  have hcharge (n : ℕ) (h : List A) : probeCharge K
      (fun h => @ite ℝ (bad h) (Classical.propDecidable _) 1 0) n h ≤ 1 := by
    induction n generalizing h with
    | zero => exact zero_le_one
    | succ n ih =>
        by_cases hs : stop h
        · by_cases hb : bad h <;> simp [probeCharge,K,probeSafeKernel,hs,hb]
        · have hb : ¬bad h := fun hh => hs (hbad _ hh)
          simp only [probeCharge,hb,ite_false,zero_add,K,probeSafeKernel,hs] at *
          exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hP h a)).trans
            (by simpa only [mul_one] using hm h)
  induction n generalizing h S with
  | zero => exact Finset.sum_nonneg fun w _ => probePrefixMass_nonneg P hP h w
  | succ n ih =>
      by_cases hnil : ([] : List A) ∈ S
      · exact (hcharge (n+1) h).trans
          (Finset.single_le_sum (fun w _ => probePrefixMass_nonneg P hP h w) hnil)
      · have hnb : ¬bad h := by
          intro hs
          obtain ⟨u,hu,he⟩ := hcover [] (by simp) (by simp [probePrefixMass]) (by simpa using hs)
          exact hnil (List.prefix_nil.mp he ▸ hu)
        by_cases hstop : stop h
        · simp only [probeCharge,hnb,ite_false,K,probeSafeKernel,hstop,ite_true,zero_mul,
            Finset.sum_const_zero,add_zero]
          exact Finset.sum_nonneg fun w _ => probePrefixMass_nonneg P hP h w
        · rw [probeCharge,ite_eq_right hnb,zero_add]
          calc
            _ ≤ ∑ a : A, P h a * ∑ w ∈ probeContinuation S a, probePrefixMass P (a::h) w := by
              apply Finset.sum_le_sum
              intro a _
              have hk : K h a = P h a := by simp [K,probeSafeKernel,hstop]
              rw [hk]
              by_cases ha : 0 < P h a
              · refine mul_le_mul_of_nonneg_left (ih (a::h) (probeContinuation S a) ?_) ha.le
                intro w hw hpos hb
                have hpos' : 0 < probePrefixMass K h (a::w) := by
                  rw [probePrefixMass,hk]
                  exact mul_pos ha hpos
                obtain ⟨u,hu,hpre⟩ := hcover (a::w) (by simp; omega) hpos'
                  (by simpa [List.append_assoc] using hb)
                cases u with
                | nil => exact (hnil hu).elim
                | cons b u =>
                    obtain ⟨v,hv⟩ := hpre
                    simp only [List.cons_append,List.cons.injEq] at hv
                    obtain ⟨rfl,he⟩ := hv
                    exact ⟨u,mem_probeContinuation.mpr hu,⟨v,he⟩⟩
              · have he := le_antisymm (le_of_not_gt ha) (hP h a)
                simp [he]
            _ = _ := probePrefixMass_split P h S
            _ = _ := Finset.sum_congr rfl fun w hw => by
              have hne : w ≠ [] := by intro he; exact hnil (he ▸ hw)
              rw [ite_eq_right hne]

end LorentzMirror.Retention
