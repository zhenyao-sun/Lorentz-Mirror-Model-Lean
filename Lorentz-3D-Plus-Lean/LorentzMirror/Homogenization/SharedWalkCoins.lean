import LorentzMirror.Homogenization.StoppedPhysicalRoute
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

open Function Filter
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- One common finite coin works at every possible nonzero port degree.
Its size is independent of the graph and of the finite volume. -/
abbrev PortCoin (d : ℕ) := Fin ((2 * d).factorial)

def coinIndex {D k : ℕ} (hk : 0 < k) (u : Fin D.factorial) : Fin k :=
  ⟨u.val % k, Nat.mod_lt _ hk⟩

theorem coinIndex_fiber_card {D k : ℕ} (hk : 0 < k) (hD : k ≤ D) (i : Fin k) :
    Nat.card {u : Fin D.factorial // coinIndex hk u = i} = D.factorial / k := by
  have hm : D.factorial / k * k = D.factorial := Nat.div_mul_cancel (Nat.dvd_factorial hk hD)
  let map := (finProdFinEquiv : Fin (D.factorial / k) × Fin k ≃ Fin (D.factorial / k * k)).trans
    (finCongr hm)
  have hIndex (j : Fin (D.factorial / k)) (i : Fin k) : coinIndex hk (map (j,i)) = i := by
    apply Fin.ext
    change (i.val + k * j.val) % k = i.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  let e : Fin (D.factorial / k) ≃ {u : Fin D.factorial // coinIndex hk u = i} :=
    { toFun := fun j => ⟨map (j,i), hIndex j i⟩
      invFun := fun u => (map.symm u.val).1
      left_inv := fun j => by simp
      right_inv := fun u => by
        apply Subtype.ext
        change map ((map.symm u.val).1, i) = u.val
        have hi : (map.symm u.val).2 = i := by
          have h := hIndex (map.symm u.val).1 (map.symm u.val).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply, u.property] at h
          exact h.symm
        calc
          _ = map ((map.symm u.val).1, (map.symm u.val).2) :=
            congrArg (fun k => map ((map.symm u.val).1, k)) hi.symm
          _ = _ := map.apply_symm_apply u.val }
  rw [← Nat.card_congr e, Nat.card_fin]

/-- A uniform common coin gives probability exactly `1/k` to each
outgoing index of a degree-`k` vertex. -/
theorem coinIndex_probability {D k : ℕ} (hk : 0 < k) (hD : k ≤ D) (i : Fin k) :
    (Nat.card {u : Fin D.factorial // coinIndex hk u = i} : ℝ) /
      (D.factorial : ℝ) = (k : ℝ)⁻¹ := by
  rw [coinIndex_fiber_card hk hD i]
  have hD0 : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos D).ne'
  have hm : ((D.factorial / k : ℕ) : ℝ) * (k : ℝ) = (D.factorial : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial hk hD)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [inv_eq_one_div, div_eq_div_iff hD0 hk0, one_mul]
  exact hm

/-- Finite outgoing choices are ordered by a fixed rank of physical
ports, independent of the finite box and of the retained cell index. -/
noncomputable def orderedPhysicalPorts (S : Finset (Port d)) : List (Port d) :=
  let e := Fintype.equivFin (Port d)
  ((S.map e.toEmbedding).sort).map e.symm

@[simp] theorem orderedPhysicalPorts_length (S : Finset (Port d)) :
    (orderedPhysicalPorts S).length = S.card := by simp [orderedPhysicalPorts]

theorem orderedPhysicalPorts_nodup (S : Finset (Port d)) :
    (orderedPhysicalPorts S).Nodup := by
  unfold orderedPhysicalPorts
  exact (Finset.sort_nodup _ _).map (Fintype.equivFin (Port d)).symm.injective

@[simp] theorem mem_orderedPhysicalPorts (S : Finset (Port d)) (p : Port d) :
    p ∈ orderedPhysicalPorts S ↔ p ∈ S := by
  simp only [orderedPhysicalPorts, List.mem_map, Finset.mem_sort, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨rank, ⟨q,hq,rfl⟩, he⟩
    have hqp : q = p := ((Fintype.equivFin (Port d)).symm_apply_apply q).symm.trans he
    exact hqp ▸ hq
  · intro hp
    exact ⟨_, ⟨p,hp,rfl⟩, (Fintype.equivFin (Port d)).symm_apply_apply p⟩

/-- The common coin chooses the same physical port whenever the outgoing
port sets coincide. An empty star gives no choice. -/
noncomputable def selectPhysicalPort (S : Finset (Port d)) (u : PortCoin d) : Option (Port d) :=
  if h : 0 < S.card then some ((orderedPhysicalPorts S).get
    ⟨(coinIndex h u).val, by rw [orderedPhysicalPorts_length]; exact (coinIndex h u).isLt⟩)
  else none

/-- Exactly the uniform outgoing-port probability is realized by one
fixed-size coin, including when different roots have different degrees. -/
theorem selectPhysicalPort_probability (S : Finset (Port d)) (a : Port d) (ha : a ∈ S) :
    (Nat.card {u : PortCoin d // selectPhysicalPort S u = some a} : ℝ) /
      ((2 * d).factorial : ℝ) = (S.card : ℝ)⁻¹ := by
  have hk : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hD : S.card ≤ 2 * d := by
    simpa [Port, Fintype.card_prod, mul_comm] using (Finset.card_le_univ S)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_orderedPhysicalPorts S a).mpr ha)
  let j : Fin S.card := ⟨i.val, by rw [← orderedPhysicalPorts_length S]; exact i.isLt⟩
  have hEq (u : PortCoin d) : selectPhysicalPort S u = some a ↔ coinIndex hk u = j := by
    have hinj := (orderedPhysicalPorts_nodup S).injective_get
    rw [selectPhysicalPort, dite_eq_left hk, Option.some.injEq, ← hi, hinj.eq_iff]
    constructor
    · intro h
      exact Fin.ext (congrArg (fun x : Fin (orderedPhysicalPorts S).length => x.val) h)
    · intro h
      exact Fin.ext (congrArg (fun x : Fin S.card => x.val) h)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hEq)]
  exact coinIndex_probability hk hD j

/-- The stopped skeleton uses physical port names for the chosen edge and
keeps the final labelled terminal as an observation. A terminal head has
no next outgoing choice. -/
structure PortWalkChart (d : ℕ) where
  outgoing : Site d → Finset (Port d)
  jumpEnd : State d → PhysicalDart d

noncomputable def PortWalkChart.nextHead (A : PortWalkChart d) (x : PhysicalDart d) (u : PortCoin d) :
    PhysicalDart d :=
  match x with
  | .inr t => .inr t
  | .inl a =>
    match selectPhysicalPort (A.outgoing a.1) u with
    | none => x
    | some p => A.jumpEnd (a.1, p)

/-- The first `N` stops of an outgoing coin walk, including its initial
head. The terminal is then repeated without any further step. -/
noncomputable def PortWalkChart.headAt (A : PortWalkChart d) (start : PhysicalDart d)
    (coins : ℕ → PortCoin d) : ℕ → PhysicalDart d
  | 0 => start
  | n + 1 => A.nextHead (A.headAt start coins n) (coins n)

/-- One named chart step is unchanged when its outgoing labels and their
return endpoints are identical at the currently sampled site. -/
theorem PortWalkChart.nextHead_eq (A B : PortWalkChart d) (a : PhysicalDart d) (u : PortCoin d)
    (h : ∀ x, a = .inl x →
      A.outgoing x.1 = B.outgoing x.1 ∧
        ∀ p ∈ B.outgoing x.1, A.jumpEnd (x.1,p) = B.jumpEnd (x.1,p)) :
    A.nextHead a u = B.nextHead a u := by
  cases a with
  | inr t => rfl
  | inl x =>
    obtain ⟨hout, hend⟩ := h x rfl
    simp only [PortWalkChart.nextHead, hout]
    cases he : selectPhysicalPort (B.outgoing x.1) u with
    | none => rfl
    | some p =>
      apply hend
      unfold selectPhysicalPort at he
      split at he
      · rw [← Option.some.inj he, ← mem_orderedPhysicalPorts]
        exact List.get_mem _ _
      · contradiction

/-- A finite number of outgoing walk coins has the same named stopped
trace once every visited finite star in that trace stabilizes. The
physical jump-length witnesses are independent of the coin values. -/
theorem PortWalkChart.headAt_eventually_eq {ι : Type*} {l : Filter ι} (A : PortWalkChart d)
    (B : ι → PortWalkChart d) (start : PhysicalDart d) (starts : ι → PhysicalDart d)
    (coins : ℕ → PortCoin d) (hstart : ∀ᶠ n in l, starts n = start)
    (hout : ∀ x, ∀ᶠ n in l, (B n).outgoing x = A.outgoing x)
    (hend : ∀ x p, p ∈ A.outgoing x →
      ∀ᶠ n in l, (B n).jumpEnd (x,p) = A.jumpEnd (x,p))
    (N : ℕ) : ∀ᶠ n in l, ∀ j ≤ N, (B n).headAt (starts n) coins j = A.headAt start coins j := by
  have hAt (j : ℕ) : ∀ᶠ n in l, (B n).headAt (starts n) coins j = A.headAt start coins j := by
    induction j with
    | zero => exact hstart
    | succ j ih =>
      cases ha : A.headAt start coins j with
      | inr t =>
        filter_upwards [ih] with n hn
        rw [PortWalkChart.headAt, PortWalkChart.headAt, hn, ha]
        rfl
      | inl x =>
        have hs : ∀ᶠ n in l, ∀ p ∈ A.outgoing x.1,
            (B n).jumpEnd (x.1,p) = A.jumpEnd (x.1,p) :=
          (eventually_all_finite (A.outgoing x.1).finite_toSet).mpr (hend x.1)
        filter_upwards [ih, hout x.1, hs] with n hn ho he
        rw [PortWalkChart.headAt, PortWalkChart.headAt, hn]
        apply PortWalkChart.nextHead_eq
        intro y hy
        obtain rfl := Sum.inl.inj (hy.symm.trans ha)
        exact ⟨ho, he⟩
  filter_upwards [(eventually_all_finite (Finset.range (N + 1)).finite_toSet).mpr (fun j _ => hAt j)]
    with n hn j hj
  exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end LorentzMirror.Homogenization
