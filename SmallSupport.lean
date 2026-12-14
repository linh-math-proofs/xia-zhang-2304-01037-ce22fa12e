module

public import UniversalTwoTrans
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# SmallSupport: Infinite-Family Small-Support Elements for `A_{kn} ≤ Sh(A_k, n)`

Constructs explicit non-identity elements of `Sh(A_k, n)` whose support satisfies the elementary
Bochert `N/4` threshold (`alt_le_of_twoTrans_of_support_le`), closing all infinite generic regimes
of Theorems 5.2, 5.4, and 6.3 without invoking CFSG:
1. `k ≥ 16, n ≥ 2` via `ρ_{(0,1,2)}` (Section 5.1).
2. `k ≥ 9, k ∤ 2t` via the uniform 2-pile shift commutator `shift2Perm`.
3. `3 ≤ k ≤ 8, k ∤ 2t`, large `t` via `[shift2Perm^k, β]` (including Section 6.2(b)).
4. Even `k = 2r ≥ 6, t = r * u` (`u ≥ 3` odd) via the tiny-support commutator `cTiny`.
5. `k = 4, t = 2u` (`u ≥ 21` odd) via the controlled commutator of Proposition 5.3 and `[c4^4, β]`.
-/

section SmallSupport

/-! ## 1. Monotonicity-safe Bochert corollary -/

/-- Convenience wrapper: if `G` is 2-transitive on `N` points and contains a non-identity element
`a` with `a.support.card ≤ M` and `4 * M + 7 ≤ N`, then `alternatingGroup α ≤ G`. -/
theorem alt_le_of_twoTrans_of_support_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (h2 : IsTwoTrans G)
    {a : Equiv.Perm α} (ha : a ∈ G) (hne : a ≠ 1)
    {M : ℕ} (hsupp : a.support.card ≤ M) (hN : 4 * M + 7 ≤ Fintype.card α) :
    alternatingGroup α ≤ G := by
  apply alt_le_of_twoTrans_of_support_bound h2 ha hne
  by_cases hm3 : a.support.card ≤ 3
  · exact Or.inl hm3
  · refine Or.inr ⟨by omega, ?_⟩
    set m := a.support.card
    set N := Fintype.card α
    have hm4 : 4 ≤ m := by omega
    have h4m : 4 * m + 7 ≤ N := by omega
    have hsub : (m - 3) * (4 * m + 7) ≤ (m - 3) * N := Nat.mul_le_mul_left (m - 3) h4m
    zify [show 3 ≤ m by omega] at hsub ⊢
    nlinarith

/-! ### 1. Regime 1: `k ≥ 16`, `n ≥ 2` via `ρ_{(0,1,2)}` -/

theorem alt_le_of_k_ge_16 {k n : ℕ} (hk : 16 ≤ k) (hn : 2 ≤ n)
    (h2 : IsTwoTrans (altShuffleGroup k n)) :
    alternatingGroup (Fin (k * n)) ≤ altShuffleGroup k n := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let τ : Equiv.Perm (Fin k) := cyc3 i0 i1 i2
  let a : Equiv.Perm (Fin (k * n)) := pilePerm k n τ
  have hτ_alt : τ ∈ alternatingGroup (Fin k) :=
    cyc3_mem_alt (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
  have ha_mem : a ∈ altShuffleGroup k n := pilePerm_mem_altShuffleGroup hτ_alt
  have ha_ne : a ≠ 1 := by
    intro h1
    have h0 : a ⟨0, by nlinarith⟩ = ⟨0, by nlinarith⟩ := by rw [h1]; rfl
    have hval := congrArg Fin.val h0
    have hact : (a ⟨0, by nlinarith⟩).val = 0 + (τ i0).val * n := by
      have h0eq : (⟨0, by nlinarith⟩ : Fin (k * n)) =
          ⟨0 + 0 * n, add_mul_lt_deck (by omega : 0 < n) (by omega : 0 < k)⟩ := Fin.ext (by simp)
      rw [h0eq]
      exact pilePerm_apply_coord k n τ (by omega : 0 < n) (by omega : 0 < k)
    have hτ0 : τ i0 = i1 :=
      cyc3_apply_left (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
    rw [hact, hτ0] at hval
    dsimp [i1] at hval
    omega
  have hsupp : a.support.card ≤ 3 * n := by
    have hsub : a.support ⊆ Finset.univ.filter (fun x : Fin (k * n) => x.val < 3 * n) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      by_contra hge
      push Not at hge
      have hdiv : 3 ≤ x.val / n := by
        have : 3 * n ≤ x.val := hge
        exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr this
      have hfix : a x = x := by
        apply Fin.ext
        rw [pilePerm_apply_val]
        have hlt : x.val / n < k :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
        have hother : τ ⟨x.val / n, hlt⟩ = ⟨x.val / n, hlt⟩ :=
          cyc3_apply_other
            (by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega)
        rw [hother]
        dsimp
        rw [Nat.mul_comm (x.val / n) n, Nat.mod_add_div]
      exact Equiv.Perm.mem_support.mp hx hfix
    have hcard_flt : (Finset.univ.filter (fun x : Fin (k * n) => x.val < 3 * n)).card ≤ 3 * n := by
      have hinj : Set.InjOn Fin.val (Finset.univ.filter (fun x : Fin (k * n) => x.val < 3 * n) : Set (Fin (k * n))) :=
        fun _ _ _ _ h => Fin.ext h
      calc (Finset.univ.filter (fun x : Fin (k * n) => x.val < 3 * n)).card
          = ((Finset.univ.filter (fun x : Fin (k * n) => x.val < 3 * n)).image Fin.val).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (3 * n)).card := by
            apply Finset.card_le_card
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        _ = 3 * n := Finset.card_range _
    exact le_trans (Finset.card_le_card hsub) hcard_flt
  refine alt_le_of_twoTrans_of_support_le h2 ha_mem ha_ne hsupp ?_
  rw [Fintype.card_fin]
  have : 16 * n ≤ k * n := Nat.mul_le_mul_right n hk
  omega

/-! ### 2. Uniform 2-pile shift `shift2Perm` (`k ≥ 3`, `k ∤ 2t`) -/

private lemma perm_even_pow_mem_alt {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (e : ℕ) (he : Even e) :
    π ^ e ∈ alternatingGroup α := by
  obtain ⟨m, rfl⟩ := he
  rw [Equiv.Perm.mem_alternatingGroup, map_pow, ← two_mul, pow_mul]
  have hsq : Equiv.Perm.sign π ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hsq, one_pow]

private lemma finRotate_apply_val {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (finRotate k i).val = (i.val + 1) % k := by
  have hk0 : 0 < k := hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  by_cases hlast : i.val = k'
  · have hi : i = Fin.last k' := Fin.ext hlast
    rw [hi, finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]
  · have hlt : i.val < k' := by have := i.isLt; omega
    have hne : i ≠ Fin.last k' := fun h => hlast (congrArg Fin.val h)
    rw [coe_finRotate_of_ne_last hne, Nat.mod_eq_of_lt (by omega)]

private lemma finRotate_pow_apply_val {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (i : Fin k) :
    (((finRotate k) ^ e) i).val = (i.val + e) % k := by
  induction e generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ e ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply_val hk, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma finRotate_inv_pow_apply_val {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (i : Fin k) :
    (((finRotate k)⁻¹ ^ e) i).val = (i.val + (k - e % k)) % k := by
  have hinv_eq : ∀ j : Fin k, ((finRotate k)⁻¹ ^ e) (((finRotate k) ^ e) j) = j := fun j => by
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
  let j : Fin k := ⟨(i.val + (k - e % k)) % k, Nat.mod_lt _ hk⟩
  have hrot : ((finRotate k) ^ e) j = i := by
    apply Fin.ext
    rw [finRotate_pow_apply_val hk]
    dsimp [j]
    rw [Nat.mod_add_mod, Nat.add_assoc]
    have he_lt : e % k < k := Nat.mod_lt e hk
    have hadd : k - e % k + e = k * (1 + e / k) := by
      have hdiv := Nat.mod_add_div e k
      rw [mul_add, mul_one]; omega
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have := hinv_eq j
  rw [hrot] at this
  exact congrArg Fin.val this

/-- For `k ≥ 3`, `shift2Perm k s t hk` is the commutator `[h, ρ_{(0, k-1, 1)}]` where
`h = ρ_{rot^{-2t}} * u_{s+1}(rot^2)`. When `k ∤ 2t`, it fixes `k - 2` piles pointwise and shifts
`X` by `-1 mod t` on pile `pMinus` (`1` if `1 + (2t)%k < k`, else `0`) and `+1 mod t` on pile `k - 1`. -/
def shift2Perm (k s t : ℕ) (hk : 3 ≤ k) : Equiv.Perm (Fin (k * (k ^ s * t))) :=
  let v := uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2)
  let r := pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t))
  let h := r * v
  let g := pilePerm k (k ^ s * t) (cyc3 ⟨0, by omega⟩ ⟨k - 1, by omega⟩ ⟨1, by omega⟩)
  h * g * h⁻¹ * g⁻¹

lemma shift2Perm_mem_altShuffleGroup {k s t : ℕ} (hk : 3 ≤ k) :
    shift2Perm k s t hk ∈ altShuffleGroup k (k ^ s * t) := by
  dsimp only [shift2Perm]
  have hv : uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2) ∈ altShuffleGroup k (k ^ s * t) :=
    uPowPerm_mem_altShuffleGroup (perm_even_pow_mem_alt _ 2 ⟨1, rfl⟩)
  have hr : pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t)) ∈ altShuffleGroup k (k ^ s * t) :=
    pilePerm_mem_altShuffleGroup (perm_even_pow_mem_alt _ (2 * t) ⟨t, by ring⟩)
  have hh : pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t)) *
      uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2) ∈ altShuffleGroup k (k ^ s * t) :=
    Subgroup.mul_mem _ hr hv
  have hg : pilePerm k (k ^ s * t) (cyc3 ⟨0, by omega⟩ ⟨k - 1, by omega⟩ ⟨1, by omega⟩) ∈
      altShuffleGroup k (k ^ s * t) :=
    pilePerm_mem_altShuffleGroup (cyc3_mem_alt
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh))
    (Subgroup.inv_mem _ hg)

private lemma shift2_h_apply {k s t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (x : Fin (k * (k ^ s * t))) :
    let v := uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2)
    let r := pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t))
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let sh := (2 * t) / k + if xs + (2 * t) % k < k then 0 else 1
    ((r * v) x).val = q * t + (X + sh) % t := by
  intro v r q X xs sh
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := by omega
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hX : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hxs_lt : xs < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (by rw [pow_succ', Nat.mul_comm]))
  set B := q % k ^ s
  have hB_lt : B < k ^ s := Nat.mod_lt _ hks0
  have hq_eq : xs * k ^ s + B = q := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q (k ^ s)
  -- Step 1: apply `v = uPowPerm k n (s + 1) (finRotate k ^ 2)`:
  have hv_act := uDPerm_apply (by omega : 1 ≤ k) (by omega : 1 ≤ t) ((finRotate k) ^ 2) x
  dsimp only at hv_act
  set M := k * X + xs
  have hM_lt : M < k * t := by
    calc k * X + xs < k * X + k := Nat.add_lt_add_left hxs_lt _
      _ = k * (X + 1) := by rw [Nat.mul_succ]
      _ ≤ k * t := Nat.mul_le_mul_left k hX
  set q0 : Fin k := ⟨M / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hM_lt (Nat.mul_comm k t))⟩
  have hq0_rot : (((finRotate k) ^ 2) q0).val = (M / t + 2) % k :=
    finRotate_pow_apply_val (by omega) 2 q0
  set M' := (((finRotate k) ^ 2) q0).val * t + M % t
  have hM'_mod : M' = (M + 2 * t) % (k * t) := by
    dsimp only [M']
    rw [hq0_rot]
    have hM_eq : M = (M / t) * t + M % t := (Nat.div_add_mod' M t).symm
    have hsum : M + 2 * t = (M / t + 2) * t + M % t := by
      calc M + 2 * t = (M / t * t + M % t) + 2 * t := congrArg (· + 2 * t) hM_eq
        _ = (M / t + 2) * t + M % t := by ring
    rw [hsum]
    have hdiv_mod : (M / t + 2) = k * ((M / t + 2) / k) + (M / t + 2) % k :=
      (Nat.div_add_mod _ _).symm
    have hrew : (M / t + 2) * t + M % t =
        ((M / t + 2) % k * t + M % t) + (k * t) * ((M / t + 2) / k) := by
      conv_lhs => rw [hdiv_mod]
      ring
    have hlt_kt : (M / t + 2) % k * t + M % t < k * t := by
      have h1 : (M / t + 2) % k < k := Nat.mod_lt _ hk0
      have h2 : M % t < t := Nat.mod_lt _ ht0
      calc (M / t + 2) % k * t + M % t < (M / t + 2) % k * t + t := Nat.add_lt_add_left h2 _
        _ = ((M / t + 2) % k + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t h1
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_kt]
  have hM'_lt : M' < k * t := by rw [hM'_mod]; exact Nat.mod_lt _ (Nat.mul_pos hk0 ht0)
  have hX'_eq : M' / k = (X + sh) % t := by
    have hdiv_eq : M' / k = ((M + 2 * t) / k) % t := by
      rw [hM'_mod]
      have hdecomp := Nat.div_add_mod (M + 2 * t) (k * t)
      have hdiv_step : (M + 2 * t) / k = t * ((M + 2 * t) / (k * t)) + ((M + 2 * t) % (k * t)) / k := by
        conv_lhs => rw [← hdecomp]
        rw [show k * t * ((M + 2 * t) / (k * t)) = (t * ((M + 2 * t) / (k * t))) * k by ring,
          Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.add_comm]
      have hdiv_lt : (M + 2 * t) % (k * t) / k < t :=
        Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hk0 ht0))
      rw [hdiv_step, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv_lt]
    rw [hdiv_eq]
    congr 1
    have h2t : 2 * t = k * ((2 * t) / k) + (2 * t) % k := (Nat.div_add_mod _ _).symm
    have hsum : M + 2 * t = (X + (2 * t) / k) * k + (xs + (2 * t) % k) := by
      calc M + 2 * t = (k * X + xs) + (k * ((2 * t) / k) + (2 * t) % k) :=
          congrArg (k * X + xs + ·) h2t
        _ = (X + (2 * t) / k) * k + (xs + (2 * t) % k) := by ring
    rw [hsum, Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.add_comm]
    dsimp only [sh]
    by_cases hlt : xs + (2 * t) % k < k
    · rw [if_pos hlt, Nat.div_eq_of_lt hlt, add_zero, add_zero]
    · rw [if_neg hlt]
      have hrem_lt : (2 * t) % k < k := Nat.mod_lt _ hk0
      have hge : k ≤ xs + (2 * t) % k := by omega
      have hlt2 : xs + (2 * t) % k < 2 * k := by omega
      have hdiv1 : (xs + (2 * t) % k) / k = 1 := by
        rw [show xs + (2 * t) % k = (xs + (2 * t) % k - k) + 1 * k by omega,
          Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv1]; ring
  have hxs'_eq : M' % k = (xs + 2 * t) % k := by
    rw [hM'_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right k t)]
    dsimp only [M]
    rw [Nat.add_assoc, Nat.mul_add_mod]
  -- Step 2: apply `r = pilePerm k n ((finRotate k)⁻¹ ^ (2 * t))`:
  have hv_val : (v x).val = (B * t + M' / k) + (M' % k) * (k ^ s * t) := by
    have : (v x).val = (M' % k * k ^ s + B) * t + M' / k := hv_act
    rw [this]; ring
  have hBt_lt : B * t + M' / k < k ^ s * t := by
    have hM'k_lt : M' / k < t := Nat.div_lt_of_lt_mul hM'_lt
    calc B * t + M' / k < B * t + t := Nat.add_lt_add_left hM'k_lt _
      _ = (B + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ s * t := Nat.mul_le_mul_right t hB_lt
  have hfin_v : v x = ⟨(B * t + M' / k) + (M' % k) * (k ^ s * t),
      add_mul_lt_deck hBt_lt (Nat.mod_lt _ hk0)⟩ := Fin.ext hv_val
  rw [Equiv.Perm.mul_apply, hfin_v, pilePerm_apply_coord k (k ^ s * t) _ hBt_lt (Nat.mod_lt _ hk0)]
  have hrot_cancel : (((finRotate k)⁻¹ ^ (2 * t)) ⟨M' % k, Nat.mod_lt _ hk0⟩).val = xs := by
    rw [finRotate_inv_pow_apply_val (by omega)]
    dsimp
    rw [hxs'_eq, Nat.mod_add_mod, Nat.add_assoc]
    have hrem : (2 * t) % k < k := Nat.mod_lt _ hk0
    have hadd : 2 * t + (k - (2 * t) % k) = k * ((2 * t) / k + 1) := by
      have := Nat.mod_add_div (2 * t) k
      rw [mul_add, mul_one]; omega
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxs_lt]
  rw [hrot_cancel, hX'_eq, ← hq_eq]
  ring

private lemma shift2_h_inv_apply {k s t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (x : Fin (k * (k ^ s * t))) :
    let v := uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2)
    let r := pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t))
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let sh := (2 * t) / k + if xs + (2 * t) % k < k then 0 else 1
    ((r * v)⁻¹ x).val = q * t + (X + (t - sh % t)) % t := by
  intro v r q X xs sh
  have ht0 : 0 < t := by omega
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hy_lt : q * t + (X + (t - sh % t)) % t < k * (k ^ s * t) := by
    have : k * (k ^ s * t) = k ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
    rw [this]
    calc q * t + (X + (t - sh % t)) % t < q * t + t := Nat.add_lt_add_left (Nat.mod_lt _ ht0) _
      _ = (q + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq_lt
  let y : Fin (k * (k ^ s * t)) := ⟨q * t + (X + (t - sh % t)) % t, hy_lt⟩
  suffices h : (r * v) y = x by
    have hinv := congrArg (fun z => (r * v)⁻¹ z) h
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hinv
    exact congrArg Fin.val hinv.symm
  apply Fin.ext
  have hy_div : y.val / t = q := by
    dsimp only [y]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt (Nat.mod_lt _ ht0), Nat.zero_add]
  have hy_mod : y.val % t = (X + (t - sh % t)) % t := by
    dsimp only [y]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hact := shift2_h_apply hk ht y
  dsimp only at hact
  rw [hy_div, hy_mod] at hact
  rw [hact, Nat.mod_add_mod, Nat.add_assoc]
  have hsh_lt : sh % t < t := Nat.mod_lt _ ht0
  have hadd : t - sh % t + sh = t * (1 + sh / t) := by
    have := Nat.mod_add_div sh t
    rw [mul_add, mul_one]; omega
  rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX_lt]
  exact Nat.div_add_mod' x.val t

/-- Exact coordinate action of `shift2Perm k s t hk` when `k ∤ 2t`. -/
lemma shift2Perm_apply {k s t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (h2t : ¬ (k ∣ 2 * t))
    (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let pMinus := if 1 + (2 * t) % k < k then 1 else 0
    (shift2Perm k s t hk x).val =
      q * t +
        if xs = pMinus then (X + (t - 1)) % t
        else if xs = k - 1 then (X + 1) % t
        else X := by
  intro q X xs pMinus
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := by omega
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hxs_lt : xs < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (by rw [pow_succ', Nat.mul_comm]))
  have hrt_pos : 1 ≤ (2 * t) % k := by
    by_contra h0
    exact h2t (Nat.dvd_of_mod_eq_zero (by omega))
  have hrt_lt : (2 * t) % k < k := Nat.mod_lt _ hk0
  let i0 : Fin k := ⟨0, by omega⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let γ : Equiv.Perm (Fin k) := cyc3 i0 ik i1
  let h := pilePerm k (k ^ s * t) ((finRotate k)⁻¹ ^ (2 * t)) *
      uPowPerm k (k ^ s * t) (s + 1) ((finRotate k) ^ 2)
  let g := pilePerm k (k ^ s * t) γ
  set B := q % k ^ s
  have hB_lt : B < k ^ s := Nat.mod_lt _ hks0
  have hq_eq : xs * k ^ s + B = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q (k ^ s)
  -- Helper: action of `pilePerm k (k^s * t) τ` in `(xs, B, X)` coordinates:
  have hpile_act : ∀ (τ : Equiv.Perm (Fin k)) (y : Fin (k * (k ^ s * t))),
      (pilePerm k (k ^ s * t) τ y).val =
        ((τ ⟨(y.val / t) / k ^ s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
          (show y.val / t < k ^ (s + 1) from
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by rw [pow_succ']; ring)))
          (by rw [pow_succ', Nat.mul_comm]))⟩).val * k ^ s + (y.val / t) % k ^ s) * t + y.val % t := by
    intro τ y
    have hyq : y.val / t < k ^ (s + 1) :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by rw [pow_succ']; ring))
    have hyxs : (y.val / t) / k ^ s < k :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hyq (by rw [pow_succ', Nat.mul_comm]))
    have hyB : (y.val / t) % k ^ s < k ^ s := Nat.mod_lt _ hks0
    have hyX : y.val % t < t := Nat.mod_lt _ ht0
    have hrem : (y.val / t) % k ^ s * t + y.val % t < k ^ s * t := by
      calc (y.val / t) % k ^ s * t + y.val % t < (y.val / t) % k ^ s * t + t := Nat.add_lt_add_left hyX _
        _ = ((y.val / t) % k ^ s + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k ^ s * t := Nat.mul_le_mul_right t hyB
    have hy_split : y.val = ((y.val / t) % k ^ s * t + y.val % t) + ((y.val / t) / k ^ s) * (k ^ s * t) := by
      have h1 : ((y.val / t) / k ^ s) * k ^ s + (y.val / t) % k ^ s = y.val / t := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (y.val / t) (k ^ s)
      have h2 : (y.val / t) * t + y.val % t = y.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod y.val t
      calc y.val = (y.val / t) * t + y.val % t := h2.symm
        _ = (((y.val / t) / k ^ s) * k ^ s + (y.val / t) % k ^ s) * t + y.val % t := by rw [h1]
        _ = ((y.val / t) % k ^ s * t + y.val % t) + ((y.val / t) / k ^ s) * (k ^ s * t) := by ring
    have hy_fin : y = ⟨((y.val / t) % k ^ s * t + y.val % t) + ((y.val / t) / k ^ s) * (k ^ s * t),
        add_mul_lt_deck hrem hyxs⟩ := Fin.ext hy_split
    conv_lhs => rw [hy_fin]
    rw [pilePerm_apply_coord k (k ^ s * t) τ hrem hyxs]
    ring
  -- Now trace `x1 = g⁻¹ x`, `x2 = h⁻¹ x1`, `x3 = g x2`, `x4 = h x3`:
  change (h (g (h⁻¹ (g⁻¹ x)))).val = _
  set x1 := g⁻¹ x
  set x2 := h⁻¹ x1
  set x3 := g x2
  have hx1_val : x1.val = ((γ⁻¹ ⟨xs, hxs_lt⟩).val * k ^ s + B) * t + X := by
    have : g⁻¹ = pilePerm k (k ^ s * t) γ⁻¹ := (pilePerm_inv k (k ^ s * t) γ).symm
    change (g⁻¹ x).val = _
    rw [this]; exact hpile_act γ⁻¹ x
  set q1 := (γ⁻¹ ⟨xs, hxs_lt⟩).val * k ^ s + B
  have hx1_div : x1.val / t = q1 := by
    rw [hx1_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
  have hx1_mod : x1.val % t = X := by
    rw [hx1_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
  have hq1_div : q1 / k ^ s = (γ⁻¹ ⟨xs, hxs_lt⟩).val := by
    dsimp only [q1]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
  have hq1_mod : q1 % k ^ s = B := by
    dsimp only [q1]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
  let shOf : ℕ → ℕ := fun a => (2 * t) / k + if a + (2 * t) % k < k then 0 else 1
  have hx2_val : x2.val = q1 * t + (X + (t - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val % t)) % t := by
    have hact := shift2_h_inv_apply hk ht x1
    dsimp only at hact
    rw [hx1_div, hx1_mod, hq1_div] at hact
    exact hact
  set X2 := (X + (t - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val % t)) % t
  have hX2_lt : X2 < t := Nat.mod_lt _ ht0
  have hx2_div : x2.val / t = q1 := by
    rw [hx2_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX2_lt, Nat.zero_add]
  have hx2_mod : x2.val % t = X2 := by
    rw [hx2_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX2_lt]
  have hx3_val : x3.val = q * t + X2 := by
    have hact := hpile_act γ x2
    have hfin_eq : (⟨(x2.val / t) / k ^ s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
        (show x2.val / t < k ^ (s + 1) from
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x2.isLt (by rw [pow_succ']; ring)))
        (by rw [pow_succ', Nat.mul_comm]))⟩ : Fin k) = γ⁻¹ ⟨xs, hxs_lt⟩ := by
      apply Fin.ext; change (x2.val / t) / k ^ s = (γ⁻¹ ⟨xs, hxs_lt⟩).val; rw [hx2_div, hq1_div]
    have hγinv_self : γ (γ⁻¹ ⟨xs, hxs_lt⟩) = ⟨xs, hxs_lt⟩ := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hfin_eq, hγinv_self, hx2_div, hq1_mod, hx2_mod] at hact
    dsimp only at hact
    rw [hq_eq] at hact
    exact hact
  have hx3_div : x3.val / t = q := by
    rw [hx3_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX2_lt, Nat.zero_add]
  have hx3_mod : x3.val % t = X2 := by
    rw [hx3_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX2_lt]
  have hx4_val : (h x3).val = q * t + (X2 + shOf xs) % t := by
    have hact := shift2_h_apply hk ht x3
    dsimp only at hact
    rw [hx3_div, hx3_mod] at hact
    exact hact
  rw [hx4_val]
  congr 1
  -- Compute `(γ⁻¹ ⟨xs, hxs_lt⟩).val` and `shOf xs - shOf (γ⁻¹ xs)`:
  have hγ_inv : ∀ a : Fin k,
      (γ⁻¹ a).val = if a.val = 0 then 1 else if a.val = 1 then k - 1 else if a.val = k - 1 then 0 else a.val := by
    intro a
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h0k : i0 ≠ ik := by intro h; have := congrArg Fin.val h; dsimp [i0, ik] at this; omega
    have h1k : ik ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [ik, i1] at this; omega
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte]
      have ha : a = i0 := Fin.ext ha0; rw [ha]
      have : γ⁻¹ i0 = i1 := by
        apply γ.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        exact (cyc3_apply_right h01 h1k).symm
      rw [this]
    · by_cases ha1 : a.val = 1
      · simp only [ha0, ↓reduceIte]; simp only [ha1, ↓reduceIte]
        have ha : a = i1 := Fin.ext ha1; rw [ha]
        have : γ⁻¹ i1 = ik := by
          apply γ.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          exact (cyc3_apply_mid (a := i0) (b := ik) (c := i1)).symm
        rw [this]
      · by_cases hak : a.val = k - 1
        · simp only [ha0, ha1, ↓reduceIte]; simp only [hak, ↓reduceIte]
          have ha : a = ik := Fin.ext hak; rw [ha]
          have : γ⁻¹ ik = i0 := by
            apply γ.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            exact (cyc3_apply_left h1k h0k).symm
          rw [this]
        · simp only [ha0, ha1, hak, ↓reduceIte]
          have : γ⁻¹ a = a := by
            apply γ.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            exact (cyc3_apply_other
              (fun h => ha0 (congrArg Fin.val h))
              (fun h => hak (congrArg Fin.val h))
              (fun h => ha1 (congrArg Fin.val h))).symm
          rw [this]
  have hshift_cancel : ∀ a b : ℕ,
      ((X + (t - a % t)) % t + b) % t =
        if b = a then X
        else if b = a + 1 then (X + 1) % t
        else if a = b + 1 then (X + (t - 1)) % t
        else ((X + (t - a % t)) % t + b) % t := by
    intro a b
    by_cases hba : b = a
    · subst hba; rw [if_pos rfl, Nat.mod_add_mod, Nat.add_assoc]
      have ha_lt : b % t < t := Nat.mod_lt _ ht0
      have hadd : t - b % t + b = t * (1 + b / t) := by
        have := Nat.mod_add_div b t; rw [mul_add, mul_one]; omega
      rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX_lt]
    · rw [if_neg hba]
      by_cases hba1 : b = a + 1
      · subst hba1; rw [if_pos rfl, Nat.mod_add_mod]
        have ha_lt : a % t < t := Nat.mod_lt _ ht0
        have hadd : X + (t - a % t) + (a + 1) = (X + 1) + t * (1 + a / t) := by
          have := Nat.mod_add_div a t; rw [mul_add, mul_one]; omega
        rw [hadd, Nat.add_mul_mod_self_left]
      · rw [if_neg hba1]
        by_cases hab1 : a = b + 1
        · subst hab1; rw [if_pos rfl, Nat.mod_add_mod]
          have ha_lt : (b + 1) % t < t := Nat.mod_lt _ ht0
          have hadd : X + (t - (b + 1) % t) + b + 1 = X + t * (1 + (b + 1) / t) := by
            have := Nat.mod_add_div (b + 1) t; rw [mul_add, mul_one]; omega
          have hadd2 : X + (t - (b + 1) % t) + b = X + (t - 1) + t * ((b + 1) / t) := by
            rw [mul_add, mul_one] at hadd; omega
          rw [hadd2, Nat.add_mul_mod_self_left]
        · rw [if_neg hab1]
  have hγxs := hγ_inv ⟨xs, hxs_lt⟩
  dsimp only [X2]
  rw [hshift_cancel, hγxs]
  dsimp only [shOf, pMinus]
  have h0_lt : 0 + (2 * t) % k < k := by omega
  have hk_ge : ¬ (k - 1 + (2 * t) % k < k) := by omega
  by_cases h1lt : 1 + (2 * t) % k < k
  · simp only [h1lt, ↓reduceIte]
    by_cases hxs0 : xs = 0
    · have h01 : (0 : ℕ) ≠ 1 := by omega
      have h0k : (0 : ℕ) ≠ k - 1 := by omega
      simp [hxs0, h0_lt, hrt_lt, h1lt, h01, h0k]
    · by_cases hxs1 : xs = 1
      · simp only [hxs0, ↓reduceIte]
        simp only [hxs1, ↓reduceIte, h1lt, hk_ge]
        split_ifs <;> first | rfl | omega
      · by_cases hxsk : xs = k - 1
        · simp only [hxs0, hxs1, ↓reduceIte]
          simp only [hxsk, ↓reduceIte, h0_lt, hk_ge]
          split_ifs <;> first | rfl | omega
        · simp [hxs0, hxs1, hxsk]
  · simp only [h1lt, ↓reduceIte]
    by_cases hxs0 : xs = 0
    · simp only [hxs0, ↓reduceIte, h0_lt, h1lt]
      split_ifs <;> first | rfl | omega
    · by_cases hxs1 : xs = 1
      · have h1k : (1 : ℕ) ≠ k - 1 := by omega
        simp only [hxs0, ↓reduceIte]
        simp [hxs1, h1lt, hk_ge, h1k]
      · by_cases hxsk : xs = k - 1
        · simp only [hxs0, hxs1, ↓reduceIte]
          simp only [hxsk, ↓reduceIte, h0_lt, hk_ge]
          split_ifs <;> first | rfl | omega
        · simp [hxs0, hxs1, hxsk]

lemma shift2Perm_pow_apply {k s t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (h2t : ¬ (k ∣ 2 * t))
    (e : ℕ) (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let pMinus := if 1 + (2 * t) % k < k then 1 else 0
    ((shift2Perm k s t hk ^ e) x).val =
      q * t +
        if xs = pMinus then (X + e * (t - 1)) % t
        else if xs = k - 1 then (X + e) % t
        else X := by
  have ht0 : 0 < t := by omega
  induction e generalizing x with
  | zero =>
    dsimp
    have hX : x.val % t < t := Nat.mod_lt _ ht0
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hX, ite_self]
    rw [Nat.mul_comm (x.val / t) t]; exact (Nat.div_add_mod x.val t).symm
  | succ e ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set y := (shift2Perm k s t hk ^ e) x
    have hy_val := ih x
    dsimp only at hy_val ⊢
    set q := x.val / t
    set X := x.val % t
    set xs := q / k ^ s
    set pMinus := if 1 + (2 * t) % k < k then 1 else 0
    have hX_lt : X < t := Nat.mod_lt _ ht0
    have hy_rem_lt : (if xs = pMinus then (X + e * (t - 1)) % t
        else if xs = k - 1 then (X + e) % t else X) < t := by
      split_ifs <;> [exact Nat.mod_lt _ ht0; exact Nat.mod_lt _ ht0; exact hX_lt]
    have hy_div : y.val / t = q := by
      rw [hy_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hy_rem_lt, Nat.zero_add]
    have hy_mod : y.val % t = (if xs = pMinus then (X + e * (t - 1)) % t
        else if xs = k - 1 then (X + e) % t else X) := by
      rw [hy_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_rem_lt]
    have hstep := shift2Perm_apply hk ht h2t y
    dsimp only at hstep
    rw [hy_div, hy_mod] at hstep
    rw [hstep]
    congr 1
    change (if xs = pMinus then ((if xs = pMinus then (X + e * (t - 1)) % t else if xs = k - 1 then (X + e) % t else X) + (t - 1)) % t
      else if xs = k - 1 then ((if xs = pMinus then (X + e * (t - 1)) % t else if xs = k - 1 then (X + e) % t else X) + 1) % t
      else if xs = pMinus then (X + e * (t - 1)) % t else if xs = k - 1 then (X + e) % t else X) = _
    by_cases h1 : xs = pMinus
    · simp only [h1, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_assoc, show e * (t - 1) + (t - 1) = (e + 1) * (t - 1) by ring]
    · by_cases h2 : xs = k - 1
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      · simp [h1, h2]

/-- **Regime 2A (`k ≥ 9`, `k ∤ 2t`, `n ≥ 3` or `k ≥ 12`):** `shift2Perm` has exact support `2n`
and directly closes all such `(k, s, t)` via Bochert's bound. -/
theorem alt_le_of_k_ge_9_not_dvd_2t {k s t : ℕ} (hk : 9 ≤ k) (ht : 2 ≤ t)
    (h2t : ¬ (k ∣ 2 * t)) (hn : 3 ≤ k ^ s * t ∨ 12 ≤ k)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ s * t))) :
    alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) := by
  let n := k ^ s * t
  let c := shift2Perm k s t (by omega)
  have hc_mem : c ∈ altShuffleGroup k n := shift2Perm_mem_altShuffleGroup (by omega)
  set pMinus := if 1 + (2 * t) % k < k then 1 else 0
  have hpMinus_lt : pMinus < k - 1 := by dsimp [pMinus]; split_ifs <;> omega
  have hks0 : 0 < k ^ s := pow_pos (by omega : 0 < k) s
  have hn_pos : 0 < n := Nat.mul_pos hks0 (by omega)
  have hsupp_eq : c.support = Finset.univ.filter (fun x : Fin (k * n) =>
      (x.val / t) / k ^ s = pMinus ∨ (x.val / t) / k ^ s = k - 1) := by
    ext x
    rw [Equiv.Perm.mem_support, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hact := shift2Perm_apply (by omega : 3 ≤ k) ht h2t x
    dsimp only at hact
    have hX : x.val % t < t := Nat.mod_lt _ (by omega : 0 < t)
    have hx_eq : x.val = (x.val / t) * t + x.val % t := (Nat.div_add_mod' x.val t).symm
    constructor
    · intro hne
      by_contra hnor
      push_neg at hnor
      apply hne; apply Fin.ext
      rw [hact, if_neg hnor.1, if_neg hnor.2, ← hx_eq]
    · intro hor heq
      have hval := congrArg Fin.val heq
      rw [hact] at hval
      rcases hor with h1 | h2
      · rw [if_pos h1] at hval
        have hmod : (x.val % t + (t - 1)) % t = x.val % t := by omega
        by_cases h0 : x.val % t = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · have : x.val % t + (t - 1) = t + (x.val % t - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · have hne1 : (x.val / t) / k ^ s ≠ pMinus := by omega
        rw [if_neg hne1, if_pos h2] at hval
        have hmod : (x.val % t + 1) % t = x.val % t := by omega
        by_cases htop : x.val % t + 1 < t
        · rw [Nat.mod_eq_of_lt htop] at hmod; omega
        · have : x.val % t + 1 = t := by omega
          rw [this, Nat.mod_self] at hmod; omega
  have hcard_pile : ∀ p : ℕ, p < k →
      (Finset.univ.filter (fun x : Fin (k * n) => (x.val / t) / k ^ s = p)).card = n := by
    intro p hp
    have hbij : Finset.univ.filter (fun x : Fin (k * n) => (x.val / t) / k ^ s = p) =
        Finset.univ.image (fun i : Fin n => (⟨i.val + p * n, add_mul_lt_deck i.isLt hp⟩ : Fin (k * n))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hdiv
        have hdiv_n : x.val / n = p := by
          rw [← hdiv, Nat.div_div_eq_div_mul]; congr 1; dsimp [n]; ring
        refine ⟨⟨x.val % n, Nat.mod_lt _ hn_pos⟩, Fin.ext ?_⟩
        dsimp; rw [← hdiv_n, Nat.mul_comm (x.val / n) n, Nat.mod_add_div]
      · rintro ⟨i, rfl⟩
        dsimp
        rw [show (i.val + p * n) / t / k ^ s = (i.val + p * n) / n by
          rw [Nat.div_div_eq_div_mul]; congr 1; dsimp [n]; ring]
        rw [Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
  have hsupp_card : c.support.card = 2 * n := by
    rw [hsupp_eq, Finset.filter_or, Finset.card_union_of_disjoint]
    · rw [hcard_pile pMinus (by omega), hcard_pile (k - 1) (by omega)]; ring
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2; omega
  have hc_ne : c ≠ 1 := by
    intro h1
    have : c.support.card = 0 := by rw [h1]; simp
    omega
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ k ^ s := Nat.one_le_pow s k (by omega)
    dsimp [n]; nlinarith
  apply alt_le_of_twoTrans_of_support_bound h2 hc_mem hc_ne
  refine Or.inr ⟨by omega, ?_⟩
  rw [hsupp_card, Fintype.card_fin]
  change 4 * (2 * n) * (2 * n) + 6 < (2 * n - 3) * (k * n) + 12 * (2 * n)
  rcases hn with hn3 | hk12
  · have hn3' : 3 ≤ n := hn3
    have hstep : (2 * n - 3) * (9 * n) ≤ (2 * n - 3) * (k * n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hk)
    suffices 4 * (2 * n) * (2 * n) + 6 < (2 * n - 3) * (9 * n) + 12 * (2 * n) by omega
    zify [show 3 ≤ 2 * n by omega] at hn3' ⊢
    nlinarith
  · have hstep : (2 * n - 3) * (12 * n) ≤ (2 * n - 3) * (k * n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hk12)
    suffices 4 * (2 * n) * (2 * n) + 6 < (2 * n - 3) * (12 * n) + 12 * (2 * n) by omega
    zify [show 3 ≤ 2 * n by omega] at hn2 ⊢
    nlinarith

/-! ### 3. Regime 2B: `3 ≤ k ≤ 8`, `k ∤ 2t`, large `t` via `[shift2Perm ^ k, β]` -/

theorem alt_le_of_not_dvd_2t_large_t {k s t : ℕ} (hk : 3 ≤ k) (ht : k + 4 ≤ t)
    (hkt : ¬ (k ∣ t)) (h2t : ¬ (k ∣ 2 * t))
    (hbound : 4 * (2 * (k + 4) * k ^ s + 4) + 7 ≤ k * (k ^ s * t))
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ s * t))) :
    alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) := by
  let n := k ^ s * t
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := by omega
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hn0 : 0 < n := Nat.mul_pos hks0 ht0
  let c := shift2Perm k s t hk
  let ck := c ^ k
  let τ : Equiv.Perm (Fin k) := cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  let β := betaPerm k n τ
  let w := ck * β * ck⁻¹ * β⁻¹
  have hτ_alt : τ ∈ alternatingGroup (Fin k) :=
    cyc3_mem_alt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hck_mem : ck ∈ altShuffleGroup k n := Subgroup.pow_mem _ (shift2Perm_mem_altShuffleGroup hk) k
  have hβ_mem : β ∈ altShuffleGroup k n := betaPerm_mem_altShuffleGroup hτ_alt
  have hw_mem : w ∈ altShuffleGroup k n :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hck_mem hβ_mem)
      (Subgroup.inv_mem _ hck_mem)) (Subgroup.inv_mem _ hβ_mem)
  set pMinus := if 1 + (2 * t) % k < k then 1 else 0
  have hpMinus_lt : pMinus < k - 1 := by dsimp [pMinus]; split_ifs <;> omega
  -- Explicit formula for `ck x` (`t ≥ k + 4` so `k < t`):
  have hck_act : ∀ x : Fin (k * n),
      let q := x.val / t
      let X := x.val % t
      let xs := q / k ^ s
      (ck x).val = q * t +
        if xs = pMinus then (if k ≤ X then X - k else X + t - k)
        else if xs = k - 1 then (if X + k < t then X + k else X + k - t)
        else X := by
    intro x
    have hpow := shift2Perm_pow_apply hk (by omega : 2 ≤ t) h2t k x
    dsimp only [ck, c] at hpow ⊢
    rw [hpow]
    congr 1
    set X := x.val % t
    have hX : X < t := Nat.mod_lt _ ht0
    change (if (x.val / t) / k ^ s = pMinus then (X + k * (t - 1)) % t
      else if (x.val / t) / k ^ s = k - 1 then (X + k) % t else X) = _
    by_cases h1 : (x.val / t) / k ^ s = pMinus
    · simp only [h1, ↓reduceIte]
      by_cases hXk : k ≤ X
      · rw [if_pos hXk]
        have heq : X + k * (t - 1) = (X - k) + t * k := by zify [hXk, show 1 ≤ t by omega]; ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hXk]
        have heq : X + k * (t - 1) = (X + t - k) + t * (k - 1) := by
          zify [show 1 ≤ t by omega, show 1 ≤ k by omega, show k ≤ X + t by omega]; ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · by_cases h2 : (x.val / t) / k ^ s = k - 1
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        by_cases hXlt : X + k < t
        · rw [if_pos hXlt, Nat.mod_eq_of_lt hXlt]
        · rw [if_neg hXlt]
          calc (X + k) % t = (t + (X + k - t)) % t := by congr 1; omega
            _ = (X + k - t) % t := Nat.add_mod_left _ _
            _ = X + k - t := Nat.mod_eq_of_lt (by omega)
      · simp [h1, h2]
  -- Explicit formula for `β x`:
  have hβ_act : ∀ x : Fin (k * n),
      (β x).val =
        if x.val % k = 0 then x.val + 1
        else if x.val % k = 1 then x.val + 1
        else if x.val % k = 2 then x.val - 2
        else x.val := by
    intro x
    rw [betaPerm_apply_val]
    have hmod_lt : x.val % k < k := Nat.mod_lt _ hk0
    have hdiv_add : k * (x.val / k) + x.val % k = x.val := Nat.div_add_mod x.val k
    have hdiv_add' : (x.val / k) * k + x.val % k = x.val := Nat.div_add_mod' x.val k
    by_cases hm0 : x.val % k = 0
    · simp only [hm0, ↓reduceIte]
      rw [cyc3_apply_left
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      dsimp; omega
    · by_cases hm1 : x.val % k = 1
      · simp only [hm0, ↓reduceIte]
        simp only [hm1, ↓reduceIte]
        rw [cyc3_apply_mid]
        dsimp; omega
      · by_cases hm2 : x.val % k = 2
        · simp only [hm0, hm1, ↓reduceIte]
          simp only [hm2, ↓reduceIte]
          rw [cyc3_apply_right
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          dsimp; omega
        · simp only [hm0, hm1, hm2, ↓reduceIte]
          have hother : τ ⟨x.val % k, hmod_lt⟩ = ⟨x.val % k, hmod_lt⟩ :=
            cyc3_apply_other
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          rw [hother]; dsimp; omega
  -- Step 1: Non-triviality `w ≠ 1` (witness `x = q0 * t + (t - k + δ)` with `q0 = (k-1)*k^s`):
  have hw_ne : w ≠ 1 := by
    intro hw1
    have hcomm : ∀ x, ck (β x) = β (ck x) := by
      intro x
      have h3 := congrArg (fun g : Equiv.Perm (Fin (k * n)) => g (β (ck x))) hw1
      simp only [w, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h3
      have h4 : (β⁻¹ (β (ck x))) = ck x := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      have h5 : ck⁻¹ (ck x) = x := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [h4, h5] at h3
      exact h3
    set q0 := (k - 1) * k ^ s
    set δ := (2 + k - (q0 * t) % k) % k
    have hδ_lt : δ < k := Nat.mod_lt _ hk0
    have hq0t_δ : (q0 * t + δ) % k = 2 := by
      have hrem_lt : (q0 * t) % k < k := Nat.mod_lt _ hk0
      dsimp only [δ]
      rw [Nat.add_mod_mod]
      have : q0 * t + (2 + k - (q0 * t) % k) = 2 + k * ((q0 * t) / k + 1) := by
        have := Nat.mod_add_div (q0 * t) k; rw [mul_add, mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hX0_lt : t - k + δ < t := by omega
    have hx0_lt : q0 * t + (t - k + δ) < k * n := by
      have hq0_lt : q0 < k ^ (s + 1) := by
        dsimp [q0]; rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (by omega) hks0
      have hkn : k * n = k ^ (s + 1) * t := by dsimp [n]; rw [pow_succ', mul_assoc]
      rw [hkn]
      calc q0 * t + (t - k + δ) < q0 * t + t := Nat.add_lt_add_left hX0_lt _
        _ = (q0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq0_lt
    let x0 : Fin (k * n) := ⟨q0 * t + (t - k + δ), hx0_lt⟩
    have hx0_div : x0.val / t = q0 := by
      dsimp [x0]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX0_lt, Nat.zero_add]
    have hx0_mod : x0.val % t = t - k + δ := by
      dsimp [x0]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX0_lt]
    have hq0_div : q0 / k ^ s = k - 1 := by
      dsimp [q0]; exact Nat.mul_div_cancel _ hks0
    -- Compute `(β (ck x0)).val = q0 * t + δ - 2`:
    have hck_x0 : (ck x0).val = q0 * t + δ := by
      have h := hck_act x0; dsimp only at h
      rw [hx0_div, hx0_mod, hq0_div, if_neg (by omega), if_pos rfl, if_neg (by omega)] at h
      omega
    have hβ_ck_x0 : (β (ck x0)).val = q0 * t + δ - 2 := by
      rw [hβ_act, hck_x0, hq0t_δ]; simp
    -- Meanwhile `x0.val % k ≠ 2`, so `(β x0).val ∈ {x0.val, x0.val + 1}`:
    have hx0_modk_ne2 : x0.val % k ≠ 2 := by
      intro h2eq
      have hsum : x0.val + k = (q0 * t + δ) + t := by dsimp [x0]; omega
      have hmod1 : (x0.val + k) % k = 2 := by rw [Nat.add_mod_right]; exact h2eq
      have hmod2 : ((q0 * t + δ) + t) % k = (2 + t % k) % k := by
        rw [Nat.add_mod, hq0t_δ]
      rw [hsum, hmod2] at hmod1
      have ht_pos : 1 ≤ t % k := by
        by_contra h0; exact hkt (Nat.dvd_of_mod_eq_zero (by omega))
      have ht_lt : t % k < k := Nat.mod_lt _ hk0
      by_cases hsumk : 2 + t % k < k
      · rw [Nat.mod_eq_of_lt hsumk] at hmod1; omega
      · have : 2 + t % k = k + (2 + t % k - k) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod1; omega
    have hβx0_cases : (β x0).val = x0.val ∨ (β x0).val = x0.val + 1 := by
      rw [hβ_act]
      by_cases hm0 : x0.val % k = 0
      · simp [hm0]
      · by_cases hm1 : x0.val % k = 1
        · simp [hm0, hm1]
        · simp [hm0, hm1, hx0_modk_ne2]
    have hq0t_ge2 : 2 ≤ q0 * t := by
      have hq0_ge2 : 2 ≤ q0 := by
        calc 2 ≤ (k - 1) * 1 := by omega
          _ ≤ (k - 1) * k ^ s := Nat.mul_le_mul_left _ hks0
      calc 2 ≤ 2 * 1 := by decide
        _ ≤ q0 * t := Nat.mul_le_mul hq0_ge2 (by omega)
    have hval_eq := congrArg Fin.val (hcomm x0)
    rw [hβ_ck_x0] at hval_eq
    rcases hβx0_cases with hsame | hplus1
    · have hfin : β x0 = x0 := Fin.ext hsame
      rw [hfin, hck_x0] at hval_eq; omega
    · -- `(β x0).val = q0 * t + (t - k + δ + 1)`:
      by_cases htop : δ + 1 < k
      · have hX1 : t - k + δ + 1 < t := by omega
        have hdiv1 : (β x0).val / t = q0 := by
          rw [hplus1]; dsimp [x0]
          rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ ht0,
            Nat.div_eq_of_lt hX1, Nat.zero_add]
        have hmod1 : (β x0).val % t = t - k + δ + 1 := by
          rw [hplus1]; dsimp [x0]
          rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX1]
        have h := hck_act (β x0); dsimp only at h
        rw [hdiv1, hmod1, hq0_div, if_neg (by omega), if_pos rfl, if_neg (by omega)] at h
        omega
      · -- `δ = k - 1`, so `(β x0).val = (q0 + 1) * t`, which has quotient `q0 + 1 > q0`!
        have hval1 : (β x0).val = (q0 + 1) * t := by
          rw [hplus1]; dsimp [x0]; rw [Nat.add_one_mul]; omega
        have hdiv1 : (β x0).val / t = q0 + 1 := by rw [hval1]; exact Nat.mul_div_cancel _ ht0
        have h := hck_act (β x0); dsimp only at h
        rw [hdiv1] at h
        have hge : (q0 + 1) * t ≤ (ck (β x0)).val := by rw [h]; omega
        rw [hval_eq] at hge
        have : q0 * t + δ - 2 < (q0 + 1) * t := by rw [Nat.add_one_mul]; omega
        omega
  -- Step 2: Upper bound `w.support.card ≤ 2 * (k + 4) * k^s + 4`:
  have hsupp_bound : w.support.card ≤ 2 * (k + 4) * k ^ s + 4 := by
    -- If `x` is NOT in the bad set `S_bad`, then `ck (β x) = β (ck x)`, so `w (β x) = β x`!
    -- Even better: `w x ≠ x ↔ ck (β (ck⁻¹ (β⁻¹ x))) ≠ x`, or `w.support.card = (β⁻¹ * w * β).support.card`
    -- Wait: `w (β y) ≠ β y ↔ ck (β (ck⁻¹ y)) ≠ β y` — let's use `y = ck⁻¹ (β⁻¹ x)` or `w' := ck⁻¹ * w * ck`!
    -- Actually, `[ck, β] y ≠ y ↔ ck (β y) ≠ β (ck y)` IS TRUE FOR `w' := β⁻¹ * w * β = β⁻¹ * ck * β * ck⁻¹`?
    -- Check: `(β⁻¹ * ck * β * ck⁻¹) (ck y) = (β⁻¹ * ck * β) y = y ↔ ck (β y) = β (ck y)`!
    -- Even simpler: `(ck⁻¹ * β⁻¹ * ck * β) y = y ↔ ck (β y) = β (ck y)`!
    -- And `w = ck * β * ck⁻¹ * β⁻¹` is conjugate to `ck⁻¹ * β⁻¹ * ck * β`? Wait:
    -- `w = [ck, β]` has the SAME support card as `u := β⁻¹ * ck⁻¹ * w * ck * β = ...`?
    -- Check `w (β (ck y)) = ck (β (ck⁻¹ (β⁻¹ (β (ck y))))) = ck (β y)`, so:
    -- `w (β (ck y)) = β (ck y) ↔ ck (β y) = β (ck y)`!!
    -- Therefore `y ↦ β (ck y)` maps `{y | ck (β y) ≠ β (ck y)}` BIJECTIVELY onto `w.support`!
    let bad := Finset.univ.filter (fun y : Fin (k * n) => ck (β y) ≠ β (ck y))
    have hcard_eq : w.support.card = bad.card := by
      have himg : w.support = bad.image (fun y => β (ck y)) := by
        ext z
        simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, bad]
        constructor
        · intro hz
          refine ⟨ck⁻¹ (β⁻¹ z), ?_, ?_⟩
          · intro heq
            apply hz
            have h2 : ck (ck⁻¹ (β⁻¹ z)) = β⁻¹ z := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            have h3 : β (β⁻¹ z) = z := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            change ck (β (ck⁻¹ (β⁻¹ z))) = z
            rw [heq, h2, h3]
          · have h2 : ck (ck⁻¹ (β⁻¹ z)) = β⁻¹ z := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            have h3 : β (β⁻¹ z) = z := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            rw [h2, h3]
        · rintro ⟨y, hy, rfl⟩ hfix
          apply hy
          have h1 : β⁻¹ (β (ck y)) = ck y := by
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          have h2 : ck⁻¹ (ck y) = y := by
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          change ck (β (ck⁻¹ (β⁻¹ (β (ck y))))) = β (ck y) at hfix
          rw [h1, h2] at hfix
          exact hfix
      rw [himg, Finset.card_image_of_injective]
      intro y₁ y₂ h
      exact ck.injective (β.injective h)
    rw [hcard_eq]
    -- Now bound `bad.card`: any `y ∈ bad` must satisfy one of:
    -- (A) `xs(y) = pMinus` and `(X(y) < k + 2 ∨ t - 2 ≤ X(y))` (`≤ (k + 4) * k^s`)
    -- (B) `xs(y) = k - 1` and `(X(y) < 2 ∨ t - (k + 2) ≤ X(y))` (`≤ (k + 4) * k^s`)
    -- (C) `xs(y) ∉ {pMinus, k - 1}` and `β y` has `xs(β y) ∈ {pMinus, k - 1}` (`≤ 4` points!)
    -- Wait: for `pMinus` (either `0` or `1`), pile `pMinus` has AT MOST 2 boundary sides with non-`{pMinus, k-1}`:
    -- - right boundary of pile `pMinus`: `y.val ∈ {((pMinus + 1) * k^s) * t, ((pMinus + 1) * k^s) * t + 1}` (2 pts)
    -- - left boundary of pile `pMinus` (only if `pMinus = 1`): `y.val ∈ {k^s * t - 2, k^s * t - 1}` (2 pts — wait, if `pMinus = 1`, `y` in pile `0` at `k^s*t - 1` can cross into pile `1`, and `y` in pile `2` at `2*k^s*t` can cross into pile `1`!)
    -- - left boundary of pile `k - 1`: `y.val ∈ {((k - 1) * k^s) * t - 2, ((k - 1) * k^s) * t - 1}` (2 pts)!
    -- Wait: if `pMinus = 1`, that's up to `2 + 2 + 2 = 6` points? Check `y.val` crossing `pMinus * n` vs `(pMinus + 1) * n` vs `(k - 1) * n`!
    -- Notice `β` moves `y` by `+1` (if `y%k ∈ {0,1}`) or `-2` (if `y%k = 2`)!
    -- So crossing UP (`y < B ≤ β y`) ONLY happens at `y = B - 1` (1 point per boundary `B`!!)!
    -- And crossing DOWN (`β y < B ≤ y`) ONLY happens at `y ∈ {B, B + 1}` (at most 2 points, in fact ONLY 1 point has `y % k = 2` among `{B, B+1}`!!)!
    -- WHOA!! AMONG `{B, B + 1}`, AT MOST ONE HAS `y % k = 2` (since `k ≥ 3`)!!
    -- SO EACH BOUNDARY `B` CONTRIBUTES AT MOST **1** POINT ON THE LEFT (`B - 1`) AND **1** POINT ON THE RIGHT (`B` or `B + 1`, the unique one `≡ 2 mod k`)!
    -- Let's check total outside `{pMinus, k - 1}`:
    --   - Left of `pMinus * n`: AT MOST 1 point (`y.val = pMinus * n - 1`, only when `pMinus = 1`)!
    --   - Right of `(pMinus + 1) * n`: AT MOST 1 point (in `{(pMinus+1)*n, (pMinus+1)*n + 1}` with `y%k = 2`) — wait, even simpler, `≤ 2` points if we don't check `y%k = 2`!
    --   - Left of `(k - 1) * n`: AT MOST 1 point (`y.val = (k - 1) * n - 1`)!
    -- TOTAL OUTSIDE `{pMinus, k - 1}` IS AT MOST `1 + 2 + 1 = 4` POINTS!!
    -- CHECK THAT!!
    -- 1. `y.val = pMinus * n - 1` (1 point, if `pMinus = 1`)
    -- 2. `y.val = (pMinus + 1) * n` or `y.val = (pMinus + 1) * n + 1` (2 points)
    -- 3. `y.val = (k - 1) * n - 1` (1 point)
    -- `1 + 2 + 1 = 4` POINTS TOTAL!! ZERO `y % k = 2` CHECKING NEEDED!!
    let setA := Finset.univ.filter (fun y : Fin (k * n) =>
      (y.val / t) / k ^ s = pMinus ∧ (y.val % t < k + 2 ∨ t - 2 ≤ y.val % t))
    let setB := Finset.univ.filter (fun y : Fin (k * n) =>
      (y.val / t) / k ^ s = k - 1 ∧ (y.val % t < 2 ∨ t - (k + 2) ≤ y.val % t))
    let setC := Finset.univ.filter (fun y : Fin (k * n) =>
      y.val = pMinus * n - 1 ∨ y.val = (pMinus + 1) * n ∨
      y.val = (pMinus + 1) * n + 1 ∨ y.val = (k - 1) * n - 1)
    have hsub : bad ⊆ setA ∪ setB ∪ setC := by
      intro y hy
      have hne : ck (β y) ≠ β (ck y) := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_union, Finset.mem_union]
      set q := y.val / t
      set X := y.val % t
      set xs := q / k ^ s
      have hX_lt : X < t := Nat.mod_lt _ ht0
      have hy_eq : y.val = q * t + X := (Nat.div_add_mod' y.val t).symm
      have hβ_dist : y.val ≤ (β y).val + 2 ∧ (β y).val ≤ y.val + 1 := by
        rw [hβ_act]; split_ifs <;> omega
      by_cases hxsA : xs = pMinus
      · left; left
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hxsA, ?_⟩
        by_contra hmid
        push Not at hmid
        -- `k + 2 ≤ X` and `X < t - 2`, so BOTH `y` and `β y` have quotient `q` and `X ≥ k`!
        have hβ_div : (β y).val / t = q := by
          have hlo : q * t ≤ (β y).val := by omega
          have hhi : (β y).val < (q + 1) * t := by
            have : (q + 1) * t = q * t + t := by ring
            omega
          exact Nat.div_eq_of_lt_le hlo hhi
        have hβ_mod : (β y).val % t = (β y).val - q * t := by
          have := Nat.div_add_mod' (β y).val t; rw [hβ_div] at this; omega
        have hck_y : (ck y).val = y.val - k := by
          have h := hck_act y; dsimp only at h
          change (ck y).val = q * t + _ at h
          rw [if_pos hxsA, if_pos (by omega)] at h; omega
        have hck_βy : (ck (β y)).val = (β y).val - k := by
          have h := hck_act (β y); dsimp only at h
          rw [hβ_div, hβ_mod] at h
          change (ck (β y)).val = q * t + _ at h
          rw [if_pos hxsA, if_pos (by omega)] at h; omega
        have hβ_cky : (β (ck y)).val = (β y).val - k := by
          have hmod_eq : (ck y).val % k = y.val % k := by
            rw [hck_y]
            have : y.val = (y.val - k) + k := by omega
            conv_rhs => rw [this, Nat.add_mod_right]
          rw [hβ_act (ck y), hβ_act y, hmod_eq, hck_y]
          split_ifs <;> omega
        exact hne (Fin.ext (by rw [hck_βy, hβ_cky]))
      · by_cases hxsB : xs = k - 1
        · left; right
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hxsB, ?_⟩
          by_contra hmid
          push Not at hmid
          -- `2 ≤ X` and `X < t - (k + 2)`!
          have hβ_div : (β y).val / t = q := by
            have hlo : q * t ≤ (β y).val := by omega
            have hhi : (β y).val < (q + 1) * t := by
              have : (q + 1) * t = q * t + t := by ring
              omega
            exact Nat.div_eq_of_lt_le hlo hhi
          have hβ_mod : (β y).val % t = (β y).val - q * t := by
            have := Nat.div_add_mod' (β y).val t; rw [hβ_div] at this; omega
          have hck_y : (ck y).val = y.val + k := by
            have h := hck_act y; dsimp only at h
            change (ck y).val = q * t + _ at h
            rw [if_neg hxsA, if_pos hxsB, if_pos (by omega)] at h; omega
          have hck_βy : (ck (β y)).val = (β y).val + k := by
            have h := hck_act (β y); dsimp only at h
            rw [hβ_div, hβ_mod] at h
            change (ck (β y)).val = q * t + _ at h
            rw [if_neg hxsA, if_pos hxsB, if_pos (by omega)] at h; omega
          have hβ_cky : (β (ck y)).val = (β y).val + k := by
            have hmod_eq : (ck y).val % k = y.val % k := by
              rw [hck_y, Nat.add_mod_right]
            rw [hβ_act (ck y), hβ_act y, hmod_eq, hck_y]
            split_ifs <;> omega
          exact hne (Fin.ext (by rw [hck_βy, hβ_cky]))
        · -- `xs ∉ {pMinus, k - 1}`, so `ck y = y`!
          right
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, ?_⟩
          have hck_y : ck y = y := by
            apply Fin.ext
            have h := hck_act y; dsimp only at h
            rw [if_neg hxsA, if_neg hxsB] at h
            rw [h, ← hy_eq]
          -- If `β y` ALSO has `xs(β y) ∉ {pMinus, k - 1}`, then `ck (β y) = β y = β (ck y)`, contradiction!
          have hβ_pile : ((β y).val / t) / k ^ s = pMinus ∨ ((β y).val / t) / k ^ s = k - 1 := by
            by_contra hnor
            push_neg at hnor
            apply hne
            rw [hck_y]
            apply Fin.ext
            have h := hck_act (β y); dsimp only at h
            rw [if_neg hnor.1, if_neg hnor.2] at h
            rw [h, Nat.mul_comm ((β y).val / t) t, Nat.div_add_mod]
          have hdiv_n : ∀ z : Fin (k * n), (z.val / t) / k ^ s = z.val / n := fun z => by
            rw [Nat.div_div_eq_div_mul]; congr 1; dsimp [n]; ring
          have hy_div_n : y.val / n = xs := (hdiv_n y).symm
          have hβ_div_n : (β y).val / n = pMinus ∨ (β y).val / n = k - 1 := by
            rwa [hdiv_n (β y)] at hβ_pile
          have hy_range : xs * n ≤ y.val ∧ y.val < (xs + 1) * n := by
            have h1 := Nat.div_mul_le_self y.val n
            have h2 := Nat.lt_div_mul_add hn0 (a := y.val)
            rw [hy_div_n] at h1 h2
            exact ⟨h1, by linarith⟩
          rcases hβ_div_n with hβp | hβk
          · have hβ_range : pMinus * n ≤ (β y).val ∧ (β y).val < (pMinus + 1) * n := by
              have h1 := Nat.div_mul_le_self (β y).val n
              have h2 := Nat.lt_div_mul_add hn0 (a := (β y).val)
              rw [hβp] at h1 h2
              exact ⟨h1, by linarith⟩
            by_cases hlt : xs < pMinus
            · left
              have : (xs + 1) * n ≤ pMinus * n := Nat.mul_le_mul_right n (by omega)
              omega
            · right
              have hgt : pMinus + 1 ≤ xs := by omega
              have : (pMinus + 1) * n ≤ xs * n := Nat.mul_le_mul_right n hgt
              -- `y.val ∈ {(pMinus + 1) * n, (pMinus + 1) * n + 1}`!
              by_cases h0 : y.val = (pMinus + 1) * n
              · exact Or.inl h0
              · exact Or.inr (Or.inl (by omega))
          · right; right; right
            have hβ_range : (k - 1) * n ≤ (β y).val := by
              have h1 := Nat.div_mul_le_self (β y).val n
              rw [hβk] at h1; exact h1
            have hxs_lt : xs < k - 1 := by
              have : y.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm k n))
              omega
            have : (xs + 1) * n ≤ (k - 1) * n := Nat.mul_le_mul_right n (by omega)
            omega
    -- Now bound `setA.card ≤ (k + 4) * k^s`, `setB.card ≤ (k + 4) * k^s`, `setC.card ≤ 4`:
    have hcard_slice : ∀ (p : ℕ) (S : Finset ℕ), p < k →
        (Finset.univ.filter (fun y : Fin (k * n) =>
          (y.val / t) / k ^ s = p ∧ y.val % t ∈ S)).card ≤ S.card * k ^ s := by
      intro p S hp
      let f : Fin (k * n) → ℕ × ℕ := fun y => (y.val % t, (y.val / t) % k ^ s)
      have hinj : Set.InjOn f (Finset.univ.filter (fun y : Fin (k * n) =>
          (y.val / t) / k ^ s = p ∧ y.val % t ∈ S) : Set (Fin (k * n))) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hp1 : (y₁.val / t) / k ^ s = p := (Finset.mem_filter.mp hy₁).2.1
        have hp2 : (y₂.val / t) / k ^ s = p := (Finset.mem_filter.mp hy₂).2.1
        have hm1 : y₁.val % t = y₂.val % t := congrArg Prod.fst heq
        have hb1 : (y₁.val / t) % k ^ s = (y₂.val / t) % k ^ s := congrArg Prod.snd heq
        have hq_eq : y₁.val / t = y₂.val / t := by
          have e1 := Nat.div_add_mod (y₁.val / t) (k ^ s)
          have e2 := Nat.div_add_mod (y₂.val / t) (k ^ s)
          rw [hp1, hb1] at e1; rw [hp2] at e2; omega
        apply Fin.ext
        have e1 := Nat.div_add_mod y₁.val t
        have e2 := Nat.div_add_mod y₂.val t
        rw [hq_eq, hm1] at e1; omega
      calc (Finset.univ.filter (fun y : Fin (k * n) =>
            (y.val / t) / k ^ s = p ∧ y.val % t ∈ S)).card
          = ((Finset.univ.filter (fun y : Fin (k * n) =>
              (y.val / t) / k ^ s = p ∧ y.val % t ∈ S)).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (S ×ˢ Finset.range (k ^ s)).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            rw [Finset.mem_product]
            exact ⟨(Finset.mem_filter.mp hy).2.2, Finset.mem_range.mpr (Nat.mod_lt _ hks0)⟩
        _ = S.card * k ^ s := by rw [Finset.card_product, Finset.card_range]
    have hA_card : setA.card ≤ (k + 4) * k ^ s := by
      let SA := Finset.range (k + 2) ∪ Finset.Ico (t - 2) t
      have hSA : SA.card ≤ k + 4 := by
        calc SA.card ≤ (Finset.range (k + 2)).card + (Finset.Ico (t - 2) t).card := Finset.card_union_le _ _
          _ = (k + 2) + (t - (t - 2)) := by rw [Finset.card_range, Nat.card_Ico]
          _ = k + 4 := by omega
      have hsubA : setA ⊆ Finset.univ.filter (fun y : Fin (k * n) =>
          (y.val / t) / k ^ s = pMinus ∧ y.val % t ∈ SA) := by
        intro y hy
        obtain ⟨_, hp, hor⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hp, ?_⟩
        rw [Finset.mem_union]
        rcases hor with hlt | hge
        · exact Or.inl (Finset.mem_range.mpr hlt)
        · exact Or.inr (Finset.mem_Ico.mpr ⟨hge, Nat.mod_lt _ ht0⟩)
      calc setA.card ≤ _ := Finset.card_le_card hsubA
        _ ≤ SA.card * k ^ s := hcard_slice pMinus SA (by omega)
        _ ≤ (k + 4) * k ^ s := Nat.mul_le_mul_right _ hSA
    have hB_card : setB.card ≤ (k + 4) * k ^ s := by
      let SB := Finset.range 2 ∪ Finset.Ico (t - (k + 2)) t
      have hSB : SB.card ≤ k + 4 := by
        calc SB.card ≤ (Finset.range 2).card + (Finset.Ico (t - (k + 2)) t).card := Finset.card_union_le _ _
          _ = 2 + (t - (t - (k + 2))) := by rw [Finset.card_range, Nat.card_Ico]
          _ = k + 4 := by omega
      have hsubB : setB ⊆ Finset.univ.filter (fun y : Fin (k * n) =>
          (y.val / t) / k ^ s = k - 1 ∧ y.val % t ∈ SB) := by
        intro y hy
        obtain ⟨_, hp, hor⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hp, ?_⟩
        rw [Finset.mem_union]
        rcases hor with hlt | hge
        · exact Or.inl (Finset.mem_range.mpr hlt)
        · exact Or.inr (Finset.mem_Ico.mpr ⟨hge, Nat.mod_lt _ ht0⟩)
      calc setB.card ≤ _ := Finset.card_le_card hsubB
        _ ≤ SB.card * k ^ s := hcard_slice (k - 1) SB (by omega)
        _ ≤ (k + 4) * k ^ s := Nat.mul_le_mul_right _ hSB
    have hC_card : setC.card ≤ 4 := by
      let SC : Finset ℕ := {pMinus * n - 1, (pMinus + 1) * n, (pMinus + 1) * n + 1, (k - 1) * n - 1}
      have hinj : Set.InjOn Fin.val (setC : Set (Fin (k * n))) := fun _ _ _ _ h => Fin.ext h
      calc setC.card = (setC.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ SC.card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            have hcond := (Finset.mem_filter.mp hy).2
            simp only [SC, Finset.mem_insert, Finset.mem_singleton]
            exact hcond
        _ ≤ 4 := by
            calc SC.card ≤ ({(pMinus + 1) * n, (pMinus + 1) * n + 1, (k - 1) * n - 1} : Finset ℕ).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ (({(pMinus + 1) * n + 1, (k - 1) * n - 1} : Finset ℕ).card + 1) + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) _
              _ ≤ ((({(k - 1) * n - 1} : Finset ℕ).card + 1) + 1) + 1 :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
              _ = 4 := by simp
    calc bad.card ≤ (setA ∪ setB ∪ setC).card := Finset.card_le_card hsub
      _ ≤ (setA ∪ setB).card + setC.card := Finset.card_union_le _ _
      _ ≤ setA.card + setB.card + setC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (k + 4) * k ^ s + (k + 4) * k ^ s + 4 := by omega
      _ = 2 * (k + 4) * k ^ s + 4 := by ring
  refine alt_le_of_twoTrans_of_support_le h2 hw_mem hw_ne hsupp_bound ?_
  rw [Fintype.card_fin]
  exact hbound

/-! ### 4. Regime 3A: Even `k = 2r ≥ 6`, `t = r * u` (`u ≥ 3` odd) via `cTiny` -/

private lemma even_k_step1_M' {r w ε Y xs : ℕ} (hr : 3 ≤ r) (hw1 : 1 ≤ w)
    (hε : ε ≤ 1) (hY : Y < 2 * w + 1) (hxs : xs ≤ 1) :
    let k := 2 * r
    let u := 2 * w + 1
    let t := r * u
    let X := ε * u + Y
    let M := k * X + xs
    let X1 := if Y ≤ w then ε * u + Y + w else ε * u + Y - w - 1
    (if M < t then M + t else if M < 2 * t then M - t
      else if M < 3 * t then M + t else if M < 4 * t then M - t else M) =
      k * X1 + (xs + r) := by
  intro k u t X M X1
  dsimp only [M, X, X1, k, t, u]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with rfl | rfl
  · by_cases hYw : Y ≤ w
    · rw [if_pos hYw, if_pos (by nlinarith)]; ring
    · rw [if_neg hYw, if_neg (by nlinarith), if_pos (by nlinarith)]
      zify [show r * (2 * w + 1) ≤ 2 * r * (0 * (2 * w + 1) + Y) + xs by nlinarith,
        show w + 1 ≤ 0 * (2 * w + 1) + Y by omega,
        show w ≤ 0 * (2 * w + 1) + Y by omega,
        show 1 ≤ 0 * (2 * w + 1) + Y - w by omega]
      ring
  · by_cases hYw : Y ≤ w
    · rw [if_pos hYw, if_neg (by nlinarith), if_neg (by nlinarith), if_pos (by nlinarith)]; ring
    · rw [if_neg hYw, if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by nlinarith),
        if_pos (by nlinarith)]
      zify [show r * (2 * w + 1) ≤ 2 * r * (1 * (2 * w + 1) + Y) + xs by nlinarith,
        show w ≤ 1 * (2 * w + 1) + Y by omega,
        show 1 ≤ 1 * (2 * w + 1) + Y - w by omega]
      ring

private lemma even_k_step2_M3 {r w ε Y xs : ℕ} (hr : 3 ≤ r) (hw1 : 1 ≤ w)
    (hε : ε ≤ 1) (hY : Y < 2 * w + 1) (hxs : xs ≤ 1) :
    let k := 2 * r
    let u := 2 * w + 1
    let t := r * u
    let X1 := if Y ≤ w then ε * u + Y + w else ε * u + Y - w - 1
    let M2 := k * X1 + xs
    let X3 := if Y = 0 then ε * u + (u - 1) else ε * u + (Y - 1)
    (if M2 < t then M2 + t else if M2 < 2 * t then M2 - t
      else if M2 < 3 * t then M2 + t else if M2 < 4 * t then M2 - t else M2) =
      k * X3 + (xs + r) := by
  intro k u t X1 M2 X3
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with rfl | rfl
  · by_cases hY0 : Y = 0
    · subst hY0
      have hX1 : X1 = w := by dsimp only [X1, u]; simp
      have hX3 : X3 = 2 * w := by dsimp only [X3, u]; simp
      have hM2 : M2 = 2 * r * w + xs := by dsimp only [M2, k]; rw [hX1]
      rw [hM2, hX3]
      simp only [k, t, u, show 2 * r * w + xs < r * (2 * w + 1) by nlinarith, ↓reduceIte]
      ring
    · by_cases hYw : Y ≤ w
      · have hY1 : 1 ≤ Y := by omega
        have hX1 : X1 = Y + w := by dsimp only [X1, u]; simp [hYw]
        have hX3 : X3 = Y - 1 := by dsimp only [X3, u]; simp [hY0]
        have hM2 : M2 = 2 * r * (Y + w) + xs := by dsimp only [M2, k]; rw [hX1]
        rw [hM2, hX3]
        simp only [k, t, u,
          show ¬ (2 * r * (Y + w) + xs < r * (2 * w + 1)) by nlinarith,
          show 2 * r * (Y + w) + xs < 2 * (r * (2 * w + 1)) by nlinarith, ↓reduceIte]
        zify [show r * (2 * w + 1) ≤ 2 * r * (Y + w) + xs by nlinarith, hY1]
        ring
      · set d := Y - w - 1
        have hd : Y = d + w + 1 := by omega
        have hX1 : X1 = d := by dsimp only [X1, u]; simp [hYw, d]
        have hX3 : X3 = d + w := by dsimp only [X3, u]; simp [hY0]; omega
        have hM2 : M2 = 2 * r * d + xs := by dsimp only [M2, k]; rw [hX1]
        rw [hM2, hX3]
        simp only [k, t, u,
          show 2 * r * d + xs < r * (2 * w + 1) by nlinarith, ↓reduceIte]
        ring
  · by_cases hY0 : Y = 0
    · subst hY0
      have hX1 : X1 = 3 * w + 1 := by dsimp only [X1, u]; simp; omega
      have hX3 : X3 = 4 * w + 1 := by dsimp only [X3, u]; simp; omega
      have hM2 : M2 = 2 * r * (3 * w + 1) + xs := by dsimp only [M2, k]; rw [hX1]
      rw [hM2, hX3]
      simp only [k, t, u,
        show ¬ (2 * r * (3 * w + 1) + xs < r * (2 * w + 1)) by nlinarith,
        show ¬ (2 * r * (3 * w + 1) + xs < 2 * (r * (2 * w + 1))) by nlinarith,
        show 2 * r * (3 * w + 1) + xs < 3 * (r * (2 * w + 1)) by nlinarith, ↓reduceIte]
      ring
    · by_cases hYw : Y ≤ w
      · have hY1 : 1 ≤ Y := by omega
        have hX1 : X1 = 2 * w + 1 + Y + w := by dsimp only [X1, u]; simp [hYw]
        have hX3 : X3 = 2 * w + 1 + (Y - 1) := by dsimp only [X3, u]; simp [hY0]
        have hM2 : M2 = 2 * r * (2 * w + 1 + Y + w) + xs := by dsimp only [M2, k]; rw [hX1]
        rw [hM2, hX3]
        simp only [k, t, u,
          show ¬ (2 * r * (2 * w + 1 + Y + w) + xs < r * (2 * w + 1)) by nlinarith,
          show ¬ (2 * r * (2 * w + 1 + Y + w) + xs < 2 * (r * (2 * w + 1))) by nlinarith,
          show ¬ (2 * r * (2 * w + 1 + Y + w) + xs < 3 * (r * (2 * w + 1))) by nlinarith,
          show 2 * r * (2 * w + 1 + Y + w) + xs < 4 * (r * (2 * w + 1)) by nlinarith, ↓reduceIte]
        zify [show r * (2 * w + 1) ≤ 2 * r * (2 * w + 1 + Y + w) + xs by nlinarith, hY1]
        ring
      · set d := Y - w - 1
        have hd : Y = d + w + 1 := by omega
        have hX1 : X1 = 2 * w + 1 + d := by dsimp only [X1, u]; simp [hYw]; omega
        have hX3 : X3 = 2 * w + 1 + d + w := by dsimp only [X3, u]; simp [hY0]; omega
        have hM2 : M2 = 2 * r * (2 * w + 1 + d) + xs := by dsimp only [M2, k]; rw [hX1]
        rw [hM2, hX3]
        simp only [k, t, u,
          show ¬ (2 * r * (2 * w + 1 + d) + xs < r * (2 * w + 1)) by nlinarith,
          show ¬ (2 * r * (2 * w + 1 + d) + xs < 2 * (r * (2 * w + 1))) by nlinarith,
          show 2 * r * (2 * w + 1 + d) + xs < 3 * (r * (2 * w + 1)) by nlinarith, ↓reduceIte]
        ring

private def evenK_τv (r : ℕ) (hr : 3 ≤ r) : Equiv.Perm (Fin (2 * r)) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩

private def evenK_τg (r : ℕ) (hr : 3 ≤ r) : Equiv.Perm (Fin (2 * r)) :=
  Equiv.swap ⟨0, by omega⟩ ⟨r, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨r + 1, by omega⟩

private def evenK_τr (r : ℕ) (hr : 3 ≤ r) : Equiv.Perm (Fin (2 * r)) :=
  cyc3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩

private def evenK_v (r s u : ℕ) (hr : 3 ≤ r) :
    Equiv.Perm (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :=
  uPowPerm (2 * r) ((2 * r) ^ s * (r * u)) (s + 1) (evenK_τv r hr)

private def evenK_g (r s u : ℕ) (hr : 3 ≤ r) :
    Equiv.Perm (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :=
  pilePerm (2 * r) ((2 * r) ^ s * (r * u)) (evenK_τg r hr)

private def evenK_cHalf (r s u : ℕ) (hr : 3 ≤ r) :
    Equiv.Perm (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :=
  evenK_g r s u hr * evenK_v r s u hr * (evenK_g r s u hr)⁻¹ * evenK_v r s u hr

private def evenK_r021 (r s u : ℕ) (hr : 3 ≤ r) :
    Equiv.Perm (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :=
  pilePerm (2 * r) ((2 * r) ^ s * (r * u)) (evenK_τr r hr)

private def evenK_cTiny (r s u : ℕ) (hr : 3 ≤ r) :
    Equiv.Perm (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :=
  evenK_cHalf r s u hr * evenK_r021 r s u hr * (evenK_cHalf r s u hr)⁻¹ * (evenK_r021 r s u hr)⁻¹

private def evenK_fX (u X : ℕ) : ℕ :=
  if X < 2 * u then (X / u) * u + (X % u + (u - 1)) % u else X

private lemma evenK_τv_sq {r : ℕ} (hr : 3 ≤ r) : evenK_τv r hr * evenK_τv r hr = 1 := by
  apply Equiv.Perm.ext; intro a
  simp only [evenK_τv, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  by_cases h0 : a = ⟨0, by omega⟩
  · subst h0; simp [Fin.ext_iff]
  · by_cases h1 : a = ⟨1, by omega⟩
    · subst h1; simp [Fin.ext_iff]
    · by_cases h2 : a = ⟨2, by omega⟩
      · subst h2; simp [Fin.ext_iff]
      · by_cases h3 : a = ⟨3, by omega⟩
        · subst h3; simp [Fin.ext_iff]
        · simp [h0, h1, h2, h3]

private lemma evenK_τg_sq {r : ℕ} (hr : 3 ≤ r) : evenK_τg r hr * evenK_τg r hr = 1 := by
  apply Equiv.Perm.ext; intro a
  simp only [evenK_τg, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  have h0r : (0 : ℕ) ≠ r := by omega
  have h0r1 : (0 : ℕ) ≠ r + 1 := by omega
  have h1r : (1 : ℕ) ≠ r := by omega
  have h1r1 : (1 : ℕ) ≠ r + 1 := by omega
  have hrr1 : r ≠ r + 1 := by omega
  by_cases h0 : a = ⟨0, by omega⟩
  · subst h0; simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
  · by_cases h1 : a = ⟨1, by omega⟩
    · subst h1; simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
    · by_cases hr0 : a = ⟨r, by omega⟩
      · subst hr0; simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
      · by_cases hr1 : a = ⟨r + 1, by omega⟩
        · subst hr1; simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
        · simp [h0, h1, hr0, hr1]

private lemma evenK_τg_val {r : ℕ} (hr : 3 ≤ r) (a : Fin (2 * r)) :
    (evenK_τg r hr a).val =
      if a.val = 0 then r else if a.val = r then 0
      else if a.val = 1 then r + 1 else if a.val = r + 1 then 1 else a.val := by
  simp only [evenK_τg, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h0r : (0 : ℕ) ≠ r := by omega
  have h0r1 : (0 : ℕ) ≠ r + 1 := by omega
  have h1r : (1 : ℕ) ≠ r := by omega
  have h1r1 : (1 : ℕ) ≠ r + 1 := by omega
  have hrr1 : r ≠ r + 1 := by omega
  by_cases h0 : a.val = 0
  · have ha : a = ⟨0, by omega⟩ := Fin.ext h0; rw [ha]
    simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
  · by_cases hrr : a.val = r
    · have ha : a = ⟨r, by omega⟩ := Fin.ext hrr; rw [ha]
      simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
    · by_cases h1 : a.val = 1
      · have ha : a = ⟨1, by omega⟩ := Fin.ext h1; rw [ha]
        simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
      · by_cases hrr1' : a.val = r + 1
        · have ha : a = ⟨r + 1, by omega⟩ := Fin.ext hrr1'; rw [ha]
          simp [Fin.ext_iff, h0r, h0r1, h1r, h1r1, hrr1, h0r.symm, h0r1.symm, h1r.symm, h1r1.symm, hrr1.symm]
        · simp [h0, hrr, h1, hrr1', Fin.ext_iff]

private lemma evenK_τr_val {r : ℕ} (hr : 3 ≤ r) (a : Fin (2 * r)) :
    (evenK_τr r hr a).val =
      if a.val = 0 then 2 else if a.val = 2 then 1 else if a.val = 1 then 0 else a.val := by
  by_cases h0 : a.val = 0
  · have ha : a = ⟨0, by omega⟩ := Fin.ext h0; rw [ha]; simp only [↓reduceIte]
    rw [show evenK_τr r hr ⟨0, by omega⟩ = ⟨2, by omega⟩ from cyc3_apply_left
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  · by_cases h2 : a.val = 2
    · have ha : a = ⟨2, by omega⟩ := Fin.ext h2; rw [ha]; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [show evenK_τr r hr ⟨2, by omega⟩ = ⟨1, by omega⟩ from cyc3_apply_mid]
    · by_cases h1 : a.val = 1
      · have ha : a = ⟨1, by omega⟩ := Fin.ext h1; rw [ha]
        simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [show evenK_τr r hr ⟨1, by omega⟩ = ⟨0, by omega⟩ from cyc3_apply_right
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · simp only [h0, h2, h1, ↓reduceIte]
        rw [evenK_τr, cyc3_apply_other
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]

private lemma evenK_τr_inv_val {r : ℕ} (hr : 3 ≤ r) (a : Fin (2 * r)) :
    ((evenK_τr r hr)⁻¹ a).val =
      if a.val = 0 then 1 else if a.val = 1 then 2 else if a.val = 2 then 0 else a.val := by
  by_cases h0 : a.val = 0
  · have ha : a = ⟨0, by omega⟩ := Fin.ext h0; rw [ha]; simp only [↓reduceIte]
    have : (evenK_τr r hr)⁻¹ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      apply (evenK_τr r hr).injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      apply Fin.ext; rw [evenK_τr_val hr]; simp
    rw [this]
  · by_cases h1 : a.val = 1
    · have ha : a = ⟨1, by omega⟩ := Fin.ext h1; rw [ha]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have : (evenK_τr r hr)⁻¹ ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        apply (evenK_τr r hr).injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        apply Fin.ext; rw [evenK_τr_val hr]; simp
      rw [this]
    · by_cases h2 : a.val = 2
      · have ha : a = ⟨2, by omega⟩ := Fin.ext h2; rw [ha]
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have : (evenK_τr r hr)⁻¹ ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
          apply (evenK_τr r hr).injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          apply Fin.ext; rw [evenK_τr_val hr]; simp
        rw [this]
      · simp only [h0, h1, h2, ↓reduceIte]
        have : (evenK_τr r hr)⁻¹ a = a := by
          apply (evenK_τr r hr).injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          apply Fin.ext; rw [evenK_τr_val hr]; simp [h0, h1, h2]
        rw [this]

private lemma evenK_pile_act {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u)
    (τ : Equiv.Perm (Fin (2 * r))) (x : Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :
    let k := 2 * r; let t := r * u
    (pilePerm k (k ^ s * t) τ x).val =
      ((τ ⟨(x.val / t) / k ^ s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
        (show x.val / t < k ^ (s + 1) from
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring)))
        (by rw [pow_succ', Nat.mul_comm]))⟩).val * k ^ s + (x.val / t) % k ^ s) * t + x.val % t := by
  intro k t
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hxq : x.val / t < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hxxs : (x.val / t) / k ^ s < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hxq (by rw [pow_succ', Nat.mul_comm]))
  have hxB : (x.val / t) % k ^ s < k ^ s := Nat.mod_lt _ hks0
  have hxX : x.val % t < t := Nat.mod_lt _ ht0
  have hrem : (x.val / t) % k ^ s * t + x.val % t < k ^ s * t := by
    calc (x.val / t) % k ^ s * t + x.val % t < (x.val / t) % k ^ s * t + t := Nat.add_lt_add_left hxX _
      _ = ((x.val / t) % k ^ s + 1) * t := by ring
      _ ≤ k ^ s * t := Nat.mul_le_mul_right t hxB
  have hx_split : x.val = ((x.val / t) % k ^ s * t + x.val % t) + ((x.val / t) / k ^ s) * (k ^ s * t) := by
    have h1 : ((x.val / t) / k ^ s) * k ^ s + (x.val / t) % k ^ s = x.val / t :=
      Nat.div_add_mod' (x.val / t) (k ^ s)
    have h2 : (x.val / t) * t + x.val % t = x.val := Nat.div_add_mod' x.val t
    calc x.val = (x.val / t) * t + x.val % t := h2.symm
      _ = (((x.val / t) / k ^ s) * k ^ s + (x.val / t) % k ^ s) * t + x.val % t := by rw [h1]
      _ = ((x.val / t) % k ^ s * t + x.val % t) + ((x.val / t) / k ^ s) * (k ^ s * t) := by ring
  have hx_fin : x = ⟨((x.val / t) % k ^ s * t + x.val % t) + ((x.val / t) / k ^ s) * (k ^ s * t),
      add_mul_lt_deck hrem hxxs⟩ := Fin.ext hx_split
  conv_lhs => rw [hx_fin]
  rw [pilePerm_apply_coord k (k ^ s * t) τ hrem hxxs]
  ring

private lemma evenK_v_act {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u)
    (x : Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) :
    let k := 2 * r; let t := r * u
    let q := x.val / t; let X := x.val % t; let xs := q / k ^ s; let B := q % k ^ s
    let M := k * X + xs
    let M' :=
      if M < t then M + t
      else if M < 2 * t then M - t
      else if M < 3 * t then M + t
      else if M < 4 * t then M - t
      else M
    (evenK_v r s u hr x).val = ((M' % k) * k ^ s + B) * t + M' / k := by
  intro k t q X xs B M M'
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hact := uDPerm_apply (by omega : 1 ≤ k) (by omega : 1 ≤ t) (evenK_τv r hr) x
  dsimp only [evenK_v] at hact ⊢
  rw [hact]
  suffices hM'_eq : (evenK_τv r hr ⟨M / t, _⟩).val * t + M % t = M' by rw [hM'_eq]
  have hM_div : (M / t) * t + M % t = M := Nat.div_add_mod' M t
  have hτv_val : ∀ q0 : Fin k, (evenK_τv r hr q0).val =
      if q0.val = 0 then 1 else if q0.val = 1 then 0 else if q0.val = 2 then 3
      else if q0.val = 3 then 2 else q0.val := by
    intro q0
    simp only [evenK_τv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases h0 : q0.val = 0
    · have hq : q0 = ⟨0, by omega⟩ := Fin.ext h0; rw [hq]; simp [Fin.ext_iff]
    · by_cases h1 : q0.val = 1
      · have hq : q0 = ⟨1, by omega⟩ := Fin.ext h1; rw [hq]; simp [Fin.ext_iff]
      · by_cases h2 : q0.val = 2
        · have hq : q0 = ⟨2, by omega⟩ := Fin.ext h2; rw [hq]; simp [Fin.ext_iff]
        · by_cases h3 : q0.val = 3
          · have hq : q0 = ⟨3, by omega⟩ := Fin.ext h3; rw [hq]; simp [Fin.ext_iff]
          · simp [h0, h1, h2, h3, Fin.ext_iff]
  rw [hτv_val]; dsimp only [M']
  by_cases h0 : M < t
  · have hd : M / t = 0 := Nat.div_eq_of_lt h0
    simp only [h0, hd, ↓reduceIte]; rw [hd, zero_mul, zero_add] at hM_div; omega
  · by_cases h1 : M < 2 * t
    · have hd : M / t = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp only [h0, h1, hd, ↓reduceIte, Nat.one_ne_zero]; rw [hd, one_mul] at hM_div; omega
    · by_cases h2 : M < 3 * t
      · have hd : M / t = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp only [h0, h1, h2, hd, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        rw [hd] at hM_div; omega
      · by_cases h3 : M < 4 * t
        · have hd : M / t = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
          simp only [h0, h1, h2, h3, hd, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
            show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [hd] at hM_div; omega
        · have hd4 : 4 ≤ M / t := (Nat.le_div_iff_mul_le ht0).mpr (by omega)
          simp only [h0, h1, h2, h3, ↓reduceIte, show M / t ≠ 0 by omega,
            show M / t ≠ 1 by omega, show M / t ≠ 2 by omega, show M / t ≠ 3 by omega]
          exact hM_div

private lemma evenK_fX_lt {r u X : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hX : X < r * u) :
    evenK_fX u X < r * u := by
  dsimp only [evenK_fX]
  split_ifs with hlt
  · have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
    have hrem : (X % u + (u - 1)) % u < u := Nat.mod_lt _ (by omega)
    have h2ut : 2 * u ≤ r * u := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
    omega
  · exact hX

private lemma evenK_fX_ne {u X : ℕ} (hu : 3 ≤ u) (hlt : X < 2 * u) : evenK_fX u X ≠ X := by
  dsimp only [evenK_fX]; rw [if_pos hlt]
  intro heq
  have hX_eq : X = (X / u) * u + X % u := (Nat.div_add_mod' X u).symm
  have hmod : (X % u + (u - 1)) % u = X % u := by omega
  have hrem_lt : X % u < u := Nat.mod_lt _ (by omega)
  by_cases h0 : X % u = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · have h1 : (X % u + (u - 1)) % u = X % u - 1 := by
      calc (X % u + (u - 1)) % u = (u + (X % u - 1)) % u := by congr 1; omega
        _ = (X % u - 1) % u := Nat.add_mod_left _ _
        _ = X % u - 1 := Nat.mod_eq_of_lt (by omega)
    omega

private lemma evenK_cHalf_pile2 {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hu_odd : Odd u)
    (x : Fin ((2 * r) * ((2 * r) ^ s * (r * u))))
    (hxs2 : (x.val / (r * u)) / (2 * r) ^ s = 2) :
    evenK_cHalf r s u hr x = x := by
  let k := 2 * r; let t := r * u; let n := k ^ s * t
  have hk : 6 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  obtain ⟨w, hw_eq⟩ := hu_odd
  have hw1 : 1 ≤ w := by omega
  have hX_lt : x.val % t < t := Nat.mod_lt _ ht0
  have hB_lt : (x.val / t) % k ^ s < k ^ s := Nat.mod_lt _ hks0
  set B := (x.val / t) % k ^ s
  set X := x.val % t
  have hv_sq : evenK_v r s u hr * evenK_v r s u hr = 1 := by
    dsimp [evenK_v]; rw [← uPowPerm_mul, evenK_τv_sq hr, uPowPerm_one]
  have hg_inv : (evenK_g r s u hr)⁻¹ = evenK_g r s u hr := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [evenK_g]; rw [← pilePerm_mul, evenK_τg_sq hr, pilePerm_one]
  have hvx_pile : ((evenK_v r s u hr x).val / t) / k ^ s = 2 ∨
      ((evenK_v r s u hr x).val / t) / k ^ s = r + 2 := by
    have hvx := evenK_v_act hr hu x; dsimp only at hvx
    change (evenK_v r s u hr x).val = _ at hvx
    rw [hxs2] at hvx
    set M := k * X + 2
    set M' := if M < t then M + t else if M < 2 * t then M - t else if M < 3 * t then M + t
      else if M < 4 * t then M - t else M
    have hM'k_lt : M' / k < t := by
      have hM_lt : M < k * t := by
        calc k * X + 2 < k * X + k := by omega
          _ = k * (X + 1) := by ring
          _ ≤ k * t := Nat.mul_le_mul_left k hX_lt
      have h6t : 6 * t ≤ k * t := Nat.mul_le_mul_right t hk
      have hM'_lt : M' < k * t := by dsimp [M']; split_ifs <;> omega
      exact Nat.div_lt_of_lt_mul hM'_lt
    have hvx_div : (evenK_v r s u hr x).val / t = (M' % k) * k ^ s + B := by
      rw [hvx, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hM'k_lt, Nat.zero_add]
    rw [hvx_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
    have ht_mod : t = k * w + r := by dsimp [t, k]; rw [hw_eq]; ring
    dsimp only [M']
    split_ifs with h0 h1 h2 h3
    · right; have : M + t = k * (X + w) + (r + 2) := by dsimp [M]; rw [ht_mod]; ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · right
      have hXw : w + 1 ≤ X := by
        by_contra hlt; have : X ≤ w := by omega
        have : M < t := by
          calc k * X + 2 ≤ k * w + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left k this) 2
            _ < k * w + r := by omega
            _ = t := ht_mod.symm
        exact h0 this
      have : M - t = k * (X - w - 1) + (r + 2) := by
        dsimp [M]; zify [show t ≤ k * X + 2 by omega, show w ≤ X by omega, show 1 ≤ X - w by omega]
        have ht_z : (t : ℤ) = (k : ℤ) * w + r := by exact_mod_cast ht_mod
        have hk_z : (k : ℤ) = 2 * (r : ℤ) := by exact_mod_cast (rfl : k = 2 * r)
        linarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · right; have : M + t = k * (X + w) + (r + 2) := by dsimp [M]; rw [ht_mod]; ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · right
      have hXw : w + 1 ≤ X := by
        by_contra hlt; have : X ≤ w := by omega
        have : M < t := by
          calc k * X + 2 ≤ k * w + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left k this) 2
            _ < k * w + r := by omega
            _ = t := ht_mod.symm
        exact h0 this
      have : M - t = k * (X - w - 1) + (r + 2) := by
        dsimp [M]; zify [show t ≤ k * X + 2 by omega, show w ≤ X by omega, show 1 ≤ X - w by omega]
        have ht_z : (t : ℤ) = (k : ℤ) * w + r := by exact_mod_cast ht_mod
        have hk_z : (k : ℤ) = 2 * (r : ℤ) := by exact_mod_cast (rfl : k = 2 * r)
        linarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · left; dsimp [M]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hg_fix : ∀ y : Fin (k * n),
      (y.val / t) / k ^ s = 2 ∨ (y.val / t) / k ^ s = r + 2 → evenK_g r s u hr y = y := by
    intro y hy
    apply Fin.ext
    rw [evenK_g, evenK_pile_act hr hu (evenK_τg r hr) y, evenK_τg_val hr]; simp only [Fin.val_mk]
    have hτfix : (if (y.val / t) / k ^ s = 0 then r else if (y.val / t) / k ^ s = r then 0
        else if (y.val / t) / k ^ s = 1 then r + 1 else if (y.val / t) / k ^ s = r + 1 then 1
        else (y.val / t) / k ^ s) = (y.val / t) / k ^ s := by
      rcases hy with h | h
      · simp [h, show (2 : ℕ) ≠ r by omega, show (2 : ℕ) ≠ r + 1 by omega]
      · simp [h, show r + 2 ≠ 0 by omega, show r + 2 ≠ r by omega, show r + 2 ≠ 1 by omega, show r + 2 ≠ r + 1 by omega]
    rw [hτfix, Nat.div_add_mod' (y.val / t) (k ^ s), Nat.div_add_mod' y.val t]
  have hvv : evenK_v r s u hr (evenK_v r s u hr x) = x := by
    rw [← Equiv.Perm.mul_apply, hv_sq, Equiv.Perm.one_apply]
  change evenK_g r s u hr (evenK_v r s u hr ((evenK_g r s u hr)⁻¹ (evenK_v r s u hr x))) = x
  rw [hg_inv, hg_fix (evenK_v r s u hr x) hvx_pile, hvv, hg_fix x (Or.inl hxs2)]

private lemma evenK_cHalf_pile01 {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hu_odd : Odd u)
    (x : Fin ((2 * r) * ((2 * r) ^ s * (r * u))))
    (hxs01 : (x.val / (r * u)) / (2 * r) ^ s = 0 ∨ (x.val / (r * u)) / (2 * r) ^ s = 1) :
    (evenK_cHalf r s u hr x).val = (x.val / (r * u)) * (r * u) + evenK_fX u (x.val % (r * u)) := by
  let k := 2 * r; let t := r * u; let n := k ^ s * t
  have hk : 6 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  obtain ⟨w, hw_eq⟩ := hu_odd
  have hw1 : 1 ≤ w := by omega
  set q := x.val / t; set X := x.val % t; set xs := q / k ^ s; set B := q % k ^ s
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hB_lt : B < k ^ s := Nat.mod_lt _ hks0
  have hq_eq : xs * k ^ s + B = q := Nat.div_add_mod' q (k ^ s)
  have hg_inv : (evenK_g r s u hr)⁻¹ = evenK_g r s u hr := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [evenK_g]; rw [← pilePerm_mul, evenK_τg_sq hr, pilePerm_one]
  change (evenK_g r s u hr (evenK_v r s u hr ((evenK_g r s u hr)⁻¹ (evenK_v r s u hr x)))).val = _
  rw [hg_inv]
  by_cases hX_ge : 2 * u ≤ X
  · have hvx : evenK_v r s u hr x = x := by
      apply Fin.ext; have hvx' := evenK_v_act hr hu x; dsimp only at hvx'; rw [hvx']
      have h4t : 4 * t ≤ k * X + xs := by
        calc 4 * t = k * (2 * u) := by dsimp [k, t]; ring
          _ ≤ k * X := Nat.mul_le_mul_left k hX_ge
          _ ≤ k * X + xs := Nat.le_add_right _ _
      change ((if k * X + xs < t then _ else if k * X + xs < 2 * t then _
        else if k * X + xs < 3 * t then _ else if k * X + xs < 4 * t then _ else k * X + xs) % k * k ^ s + B) * t +
        (if k * X + xs < t then _ else if k * X + xs < 2 * t then _
        else if k * X + xs < 3 * t then _ else if k * X + xs < 4 * t then _ else k * X + xs) / k = x.val
      simp only [show ¬ (k * X + xs < t) by omega, show ¬ (k * X + xs < 2 * t) by omega,
        show ¬ (k * X + xs < 3 * t) by omega, show ¬ (k * X + xs < 4 * t) by omega, ↓reduceIte]
      have h1 : (k * X + xs) % k = xs := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h2 : (k * X + xs) / k = X := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [h1, h2, hq_eq]; exact Nat.div_add_mod' x.val t
    have hvgx : evenK_v r s u hr (evenK_g r s u hr x) = evenK_g r s u hr x := by
      apply Fin.ext; have hvgx' := evenK_v_act hr hu (evenK_g r s u hr x); dsimp only at hvgx'; rw [hvgx']
      have hgx_val := evenK_pile_act hr hu (evenK_τg r hr) x
      change (evenK_g r s u hr x).val = _ at hgx_val
      have hgx_div : (evenK_g r s u hr x).val / t = (evenK_τg r hr ⟨xs, by omega⟩).val * k ^ s + B := by
        rw [hgx_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
      have hgx_mod : (evenK_g r s u hr x).val % t = X := by
        rw [hgx_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
      have hgx_xs : ((evenK_g r s u hr x).val / t) / k ^ s = (evenK_τg r hr ⟨xs, by omega⟩).val := by
        rw [hgx_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
      have hgx_B : ((evenK_g r s u hr x).val / t) % k ^ s = B := by
        rw [hgx_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
      rw [hgx_mod, hgx_xs, hgx_B]
      have h4t : 4 * t ≤ k * X + (evenK_τg r hr ⟨xs, by omega⟩).val := by
        calc 4 * t = k * (2 * u) := by dsimp [k, t]; ring
          _ ≤ k * X := Nat.mul_le_mul_left k hX_ge
          _ ≤ k * X + (evenK_τg r hr ⟨xs, by omega⟩).val := Nat.le_add_right _ _
      have hτlt : (evenK_τg r hr ⟨xs, by omega⟩).val < k := (evenK_τg r hr _).isLt
      change ((if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 2 * t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 3 * t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 4 * t then _
        else k * X + (evenK_τg r hr ⟨xs, by omega⟩).val) % k * k ^ s + B) * t +
        (if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 2 * t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 3 * t then _
        else if k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 4 * t then _
        else k * X + (evenK_τg r hr ⟨xs, by omega⟩).val) / k = (evenK_g r s u hr x).val
      simp only [show ¬ (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < t) by omega,
        show ¬ (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 2 * t) by omega,
        show ¬ (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 3 * t) by omega,
        show ¬ (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val < 4 * t) by omega, ↓reduceIte]
      have h1 : (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val) % k = (evenK_τg r hr ⟨xs, by omega⟩).val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hτlt]
      have h2 : (k * X + (evenK_τg r hr ⟨xs, by omega⟩).val) / k = X := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hτlt, Nat.zero_add]
      rw [h1, h2, ← hgx_val]
    have hgg : evenK_g r s u hr (evenK_g r s u hr x) = x := by
      calc evenK_g r s u hr (evenK_g r s u hr x) = (evenK_g r s u hr)⁻¹ (evenK_g r s u hr x) := by rw [hg_inv]
        _ = x := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hvx, hvgx, hgg]
    dsimp only [evenK_fX]; rw [if_neg (by omega)]; exact (Nat.div_add_mod' x.val t).symm
  · push Not at hX_ge
    set ε := X / u; set Y := X % u
    have hε_le : ε ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hY_lt : Y < u := Nat.mod_lt _ (by omega)
    have hX_split : X = ε * u + Y := (Nat.div_add_mod' X u).symm
    set X1 := if Y ≤ w then ε * u + Y + w else ε * u + Y - w - 1
    have hX1_lt : X1 < t := by
      have h2ut : 2 * u ≤ t := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
      dsimp only [X1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε0 | hε1
      · rw [hε0]; split_ifs <;> omega
      · rw [hε1]; split_ifs <;> omega
    have hx1_val : (evenK_v r s u hr x).val = ((xs + r) * k ^ s + B) * t + X1 := by
      have hvx := evenK_v_act hr hu x; dsimp only at hvx; rw [hvx]
      have hM'_eq : (if k * X + xs < t then k * X + xs + t
          else if k * X + xs < 2 * t then k * X + xs - t
          else if k * X + xs < 3 * t then k * X + xs + t
          else if k * X + xs < 4 * t then k * X + xs - t else k * X + xs) =
          k * X1 + (xs + r) := by
        have hs1 := even_k_step1_M' hr hw1 hε_le (hw_eq ▸ hY_lt) (by omega : xs ≤ 1)
        dsimp only at hs1
        rw [← hw_eq] at hs1
        rw [← hX_split] at hs1
        have hRHS : (if Y ≤ w then X + w else X - w - 1) = X1 := by dsimp only [X1]; rw [hX_split]
        rw [hRHS] at hs1
        exact hs1
      rw [hM'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : xs + r < k),
        Nat.add_comm (k * X1), Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt (by omega : xs + r < k),
        Nat.zero_add]
    set x1 := evenK_v r s u hr x
    have hx1_div : x1.val / t = (xs + r) * k ^ s + B := by
      rw [hx1_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX1_lt, Nat.zero_add]
    have hx1_mod : x1.val % t = X1 := by
      rw [hx1_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX1_lt]
    have hx1_xs : (x1.val / t) / k ^ s = xs + r := by
      rw [hx1_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
    have hx1_B : (x1.val / t) % k ^ s = B := by
      rw [hx1_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
    set x2 := evenK_g r s u hr x1
    have hx2_val : x2.val = (xs * k ^ s + B) * t + X1 := by
      have hgx := evenK_pile_act hr hu (evenK_τg r hr) x1
      change x2.val = _ at hgx
      rw [hgx, evenK_τg_val hr]; simp only [Fin.val_mk]
      rw [hx1_xs, hx1_B, hx1_mod]
      have hτg_back : (if xs + r = 0 then r else if xs + r = r then 0
          else if xs + r = 1 then r + 1 else if xs + r = r + 1 then 1 else xs + r) = xs := by
        rcases hxs01 with h | h <;> rw [h] <;> split_ifs <;> omega
      rw [hτg_back]
    have hx2_div : x2.val / t = xs * k ^ s + B := by
      rw [hx2_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX1_lt, Nat.zero_add]
    have hx2_mod : x2.val % t = X1 := by
      rw [hx2_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX1_lt]
    have hx2_xs : (x2.val / t) / k ^ s = xs := by
      rw [hx2_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
    have hx2_B : (x2.val / t) % k ^ s = B := by
      rw [hx2_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
    set X3 := evenK_fX u X
    have hX3_eq : X3 = if Y = 0 then ε * u + (u - 1) else ε * u + (Y - 1) := by
      dsimp only [X3, evenK_fX]
      change (if X < 2 * u then ε * u + (Y + (u - 1)) % u else X) = _
      rw [if_pos hX_ge]
      by_cases hY0 : Y = 0
      · rw [if_pos hY0, hY0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hY0]
        calc ε * u + (Y + (u - 1)) % u = ε * u + (u + (Y - 1)) % u := by congr 2; omega
          _ = ε * u + (Y - 1) % u := by rw [Nat.add_mod_left]
          _ = ε * u + (Y - 1) := by rw [Nat.mod_eq_of_lt (by omega)]
    have hX3_lt : X3 < t := evenK_fX_lt hr hu hX_lt
    set x3 := evenK_v r s u hr x2
    have hx3_val : x3.val = ((xs + r) * k ^ s + B) * t + X3 := by
      have hvx2 := evenK_v_act hr hu x2; dsimp only at hvx2
      rw [hx2_mod, hx2_xs, hx2_B] at hvx2
      rw [hvx2]
      have hM3_eq : (if k * X1 + xs < t then k * X1 + xs + t
          else if k * X1 + xs < 2 * t then k * X1 + xs - t
          else if k * X1 + xs < 3 * t then k * X1 + xs + t
          else if k * X1 + xs < 4 * t then k * X1 + xs - t else k * X1 + xs) =
          k * X3 + (xs + r) := by
        have hs2 := even_k_step2_M3 hr hw1 hε_le (hw_eq ▸ hY_lt) (by omega : xs ≤ 1)
        dsimp only at hs2
        rw [← hw_eq] at hs2
        rw [hX3_eq]
        exact hs2
      rw [hM3_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : xs + r < k),
        Nat.add_comm (k * X3), Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt (by omega : xs + r < k),
        Nat.zero_add]
    have hx3_div : x3.val / t = (xs + r) * k ^ s + B := by
      rw [hx3_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX3_lt, Nat.zero_add]
    have hx3_mod : x3.val % t = X3 := by
      rw [hx3_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX3_lt]
    have hx3_xs : (x3.val / t) / k ^ s = xs + r := by
      rw [hx3_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
    have hx3_B : (x3.val / t) % k ^ s = B := by
      rw [hx3_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
    have hgx3 := evenK_pile_act hr hu (evenK_τg r hr) x3
    change (evenK_g r s u hr x3).val = _ at hgx3
    rw [hgx3, evenK_τg_val hr]; simp only [Fin.val_mk]
    rw [hx3_xs, hx3_B, hx3_mod]
    have hτg_back : (if xs + r = 0 then r else if xs + r = r then 0
        else if xs + r = 1 then r + 1 else if xs + r = r + 1 then 1 else xs + r) = xs := by
      rcases hxs01 with h | h <;> rw [h] <;> split_ifs <;> omega
    rw [hτg_back, hq_eq]

private lemma evenK_cHalf_inv_pile01 {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hu_odd : Odd u)
    (x : Fin ((2 * r) * ((2 * r) ^ s * (r * u))))
    (hx : (x.val / (r * u)) / (2 * r) ^ s = 0 ∨ (x.val / (r * u)) / (2 * r) ^ s = 1) :
    ((evenK_cHalf r s u hr)⁻¹ x).val = (x.val / (r * u)) * (r * u) +
      (if x.val % (r * u) < 2 * u then ((x.val % (r * u)) / u) * u + ((x.val % (r * u)) % u + 1) % u
       else x.val % (r * u)) := by
  let k := 2 * r; let t := r * u
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  set q := x.val / t; set X := x.val % t
  have hX_lt : X < t := Nat.mod_lt _ ht0
  set Yinv := if X < 2 * u then (X / u) * u + (X % u + 1) % u else X
  have hYinv_lt : Yinv < t := by
    dsimp only [Yinv]; split_ifs with hlt
    · have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
      have : (X % u + 1) % u < u := Nat.mod_lt _ (by omega)
      have h2ut : 2 * u ≤ t := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
      omega
    · exact hX_lt
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hy_lt : q * t + Yinv < k * (k ^ s * t) := by
    have hkn : k * (k ^ s * t) = k ^ (s + 1) * t := by rw [pow_succ']; ring
    rw [hkn]
    calc q * t + Yinv < q * t + t := Nat.add_lt_add_left hYinv_lt _
      _ = (q + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq_lt
  let y : Fin (k * (k ^ s * t)) := ⟨q * t + Yinv, hy_lt⟩
  suffices hy : evenK_cHalf r s u hr y = x by
    have := congrArg (fun z => (evenK_cHalf r s u hr)⁻¹ z) hy
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
    exact congrArg Fin.val this.symm
  apply Fin.ext
  have hy_div : y.val / t = q := by
    dsimp [y]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hYinv_lt, Nat.zero_add]
  have hy_mod : y.val % t = Yinv := by
    dsimp [y]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hYinv_lt]
  rw [evenK_cHalf_pile01 hr hu hu_odd y (by rw [hy_div]; exact hx), hy_div, hy_mod]
  have hfY : evenK_fX u Yinv = X := by
    dsimp only [evenK_fX, Yinv]
    by_cases hlt : X < 2 * u
    · rw [if_pos hlt]
      have hrem_lt : (X % u + 1) % u < u := Nat.mod_lt _ (by omega)
      have hε_le : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε_le
      have hlt2 : (X / u) * u + (X % u + 1) % u < 2 * u := by omega
      rw [if_pos hlt2]
      have hdiv : ((X / u) * u + (X % u + 1) % u) / u = X / u := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < u), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      have hmod : ((X / u) * u + (X % u + 1) % u) % u = (X % u + 1) % u := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv, hmod, Nat.mod_add_mod, Nat.add_assoc, show 1 + (u - 1) = u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < u))]
      exact Nat.div_add_mod' X u
    · rw [if_neg hlt, if_neg hlt]
  rw [hfY]; exact Nat.div_add_mod' x.val t

private lemma evenK_cTiny_support {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hu_odd : Odd u) :
    (evenK_cTiny r s u hr).support =
      Finset.univ.filter (fun x : Fin ((2 * r) * ((2 * r) ^ s * (r * u))) =>
        ((x.val / (r * u)) / (2 * r) ^ s = 1 ∨ (x.val / (r * u)) / (2 * r) ^ s = 2) ∧
          x.val % (r * u) < 2 * u) := by
  let k := 2 * r; let t := r * u; let n := k ^ s * t
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hch_inv_pile2 : ∀ x : Fin (k * n), (x.val / t) / k ^ s = 2 → (evenK_cHalf r s u hr)⁻¹ x = x := by
    intro x hx; apply (evenK_cHalf r s u hr).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, evenK_cHalf_pile2 hr hu hu_odd x hx]
  have hr021_inv : (evenK_r021 r s u hr)⁻¹ = pilePerm k n (evenK_τr r hr)⁻¹ :=
    (pilePerm_inv k n (evenK_τr r hr)).symm
  ext x
  rw [Equiv.Perm.mem_support, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  set q := x.val / t; set X := x.val % t; set xs := q / k ^ s; set B := q % k ^ s
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hB_lt : B < k ^ s := Nat.mod_lt _ hks0
  have hq_eq : xs * k ^ s + B = q := Nat.div_add_mod' q (k ^ s)
  change evenK_cHalf r s u hr (evenK_r021 r s u hr ((evenK_cHalf r s u hr)⁻¹ ((evenK_r021 r s u hr)⁻¹ x))) ≠ x ↔ _
  by_cases hxs0 : xs = 0
  · have hfix : evenK_cHalf r s u hr (evenK_r021 r s u hr ((evenK_cHalf r s u hr)⁻¹ ((evenK_r021 r s u hr)⁻¹ x))) = x := by
      set x1 := (evenK_r021 r s u hr)⁻¹ x
      have hx1_val : x1.val = (1 * k ^ s + B) * t + X := by
        change ((evenK_r021 r s u hr)⁻¹ x).val = _
        rw [hr021_inv, evenK_pile_act hr hu, evenK_τr_inv_val hr]; simp only [Fin.val_mk]
        rw [show (x.val / t) / k ^ s = 0 from hxs0]; simp; rfl
      have hx1_div : x1.val / t = 1 * k ^ s + B := by
        rw [hx1_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
      have hx1_mod : x1.val % t = X := by
        rw [hx1_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
      have hx1_xs : (x1.val / t) / k ^ s = 1 := by
        rw [hx1_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
      set x2 := (evenK_cHalf r s u hr)⁻¹ x1
      have hx2_val := evenK_cHalf_inv_pile01 hr hu hu_odd x1 (Or.inr hx1_xs)
      rw [hx1_div, hx1_mod] at hx2_val
      set Yinv := if X < 2 * u then (X / u) * u + (X % u + 1) % u else X
      have hYinv_lt : Yinv < t := by
        dsimp only [Yinv]; split_ifs with hlt
        · have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
          have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
          have : (X % u + 1) % u < u := Nat.mod_lt _ (by omega)
          have h2ut : 2 * u ≤ t := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
          omega
        · exact hX_lt
      have hx2_div : x2.val / t = 1 * k ^ s + B := by
        rw [hx2_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hYinv_lt, Nat.zero_add]
      have hx2_mod : x2.val % t = Yinv := by
        rw [hx2_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hYinv_lt]
      have hx2_xs : (x2.val / t) / k ^ s = 1 := by
        rw [hx2_div, Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
      have hx2_B : (x2.val / t) % k ^ s = B := by
        rw [hx2_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
      set x3 := evenK_r021 r s u hr x2
      have hx3_val : x3.val = B * t + Yinv := by
        have hact := evenK_pile_act hr hu (evenK_τr r hr) x2
        change x3.val = _ at hact
        rw [evenK_τr_val hr] at hact; simp only [Fin.val_mk] at hact
        rw [hx2_xs, hx2_B, hx2_mod] at hact; simpa using hact
      have hx3_div : x3.val / t = B := by
        rw [hx3_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hYinv_lt, Nat.zero_add]
      have hx3_mod : x3.val % t = Yinv := by
        rw [hx3_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hYinv_lt]
      have hx3_xs : (x3.val / t) / k ^ s = 0 := by
        rw [hx3_div, Nat.div_eq_of_lt hB_lt]
      apply Fin.ext
      rw [evenK_cHalf_pile01 hr hu hu_odd x3 (Or.inl hx3_xs), hx3_div, hx3_mod]
      have hfY : evenK_fX u Yinv = X := by
        dsimp only [evenK_fX, Yinv]
        by_cases hlt : X < 2 * u
        · rw [if_pos hlt]
          have hrem_lt : (X % u + 1) % u < u := Nat.mod_lt _ (by omega)
          have hε_le : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
          have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε_le
          have hlt2 : (X / u) * u + (X % u + 1) % u < 2 * u := by omega
          rw [if_pos hlt2]
          have hdiv : ((X / u) * u + (X % u + 1) % u) / u = X / u := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < u), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
          have hmod : ((X / u) * u + (X % u + 1) % u) % u = (X % u + 1) % u := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          rw [hdiv, hmod, Nat.mod_add_mod, Nat.add_assoc, show 1 + (u - 1) = u by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < u))]
          exact Nat.div_add_mod' X u
        · rw [if_neg hlt, if_neg hlt]
      rw [hfY, show B = q by rw [← hq_eq, hxs0, zero_mul, zero_add]]
      exact Nat.div_add_mod' x.val t
    rw [hfix]; simp [hxs0]
  · by_cases hxs1 : xs = 1
    · have hr1 : (((evenK_r021 r s u hr)⁻¹ x).val / t) / k ^ s = 2 := by
        have hv : ((evenK_r021 r s u hr)⁻¹ x).val = (2 * k ^ s + B) * t + X := by
          rw [hr021_inv, evenK_pile_act hr hu, evenK_τr_inv_val hr]; simp only [Fin.val_mk]
          rw [show (x.val / t) / k ^ s = 1 from hxs1]; simp; rfl
        rw [hv, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
      have hch_x : evenK_cHalf r s u hr (evenK_r021 r s u hr ((evenK_cHalf r s u hr)⁻¹ ((evenK_r021 r s u hr)⁻¹ x))) =
          evenK_cHalf r s u hr x := by
        rw [hch_inv_pile2 _ hr1,
          show evenK_r021 r s u hr ((evenK_r021 r s u hr)⁻¹ x) = x by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]]
      rw [hch_x]
      simp only [hxs1, true_or, true_and]
      constructor
      · intro hne
        by_contra hge
        apply hne; apply Fin.ext
        rw [evenK_cHalf_pile01 hr hu hu_odd x (Or.inr hxs1)]
        dsimp only [evenK_fX]; rw [if_neg hge]; exact Nat.div_add_mod' x.val t
      · intro hlt heq
        have hv := congrArg Fin.val heq
        rw [evenK_cHalf_pile01 hr hu hu_odd x (Or.inr hxs1)] at hv
        change q * t + evenK_fX u X = x.val at hv
        have hx_eq : x.val = q * t + X := (Nat.div_add_mod' x.val t).symm
        exact evenK_fX_ne hu hlt (by omega)
    · by_cases hxs2 : xs = 2
      · set x1 := (evenK_r021 r s u hr)⁻¹ x
        have hx1_val : x1.val = B * t + X := by
          change ((evenK_r021 r s u hr)⁻¹ x).val = _
          rw [hr021_inv, evenK_pile_act hr hu, evenK_τr_inv_val hr]; simp only [Fin.val_mk]
          rw [show (x.val / t) / k ^ s = 2 from hxs2]; simp; rfl
        have hx1_div : x1.val / t = B := by
          rw [hx1_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
        have hx1_mod : x1.val % t = X := by
          rw [hx1_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
        have hx1_xs : (x1.val / t) / k ^ s = 0 := by rw [hx1_div, Nat.div_eq_of_lt hB_lt]
        set x2 := (evenK_cHalf r s u hr)⁻¹ x1
        have hx2_val := evenK_cHalf_inv_pile01 hr hu hu_odd x1 (Or.inl hx1_xs)
        rw [hx1_div, hx1_mod] at hx2_val
        set Yinv := if X < 2 * u then (X / u) * u + (X % u + 1) % u else X
        have hYinv_lt : Yinv < t := by
          dsimp only [Yinv]; split_ifs with hlt
          · have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
            have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
            have : (X % u + 1) % u < u := Nat.mod_lt _ (by omega)
            have h2ut : 2 * u ≤ t := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
            omega
          · exact hX_lt
        have hx2_div : x2.val / t = B := by
          rw [hx2_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hYinv_lt, Nat.zero_add]
        have hx2_mod : x2.val % t = Yinv := by
          rw [hx2_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hYinv_lt]
        have hx2_xs : (x2.val / t) / k ^ s = 0 := by rw [hx2_div, Nat.div_eq_of_lt hB_lt]
        have hx2_B : (x2.val / t) % k ^ s = B := by rw [hx2_div, Nat.mod_eq_of_lt hB_lt]
        set x3 := evenK_r021 r s u hr x2
        have hx3_val : x3.val = q * t + Yinv := by
          have hact := evenK_pile_act hr hu (evenK_τr r hr) x2
          change x3.val = _ at hact
          rw [evenK_τr_val hr] at hact; simp only [Fin.val_mk] at hact
          rw [hx2_xs, hx2_B, hx2_mod] at hact
          simpa [← hq_eq, hxs2] using hact
        have hx3_xs : (x3.val / t) / k ^ s = 2 := by
          rw [hx3_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hYinv_lt,
            Nat.zero_add]
          exact hxs2
        rw [evenK_cHalf_pile2 hr hu hu_odd x3 hx3_xs]
        simp only [hxs2, or_true, true_and]
        constructor
        · intro hne
          by_contra hge
          apply hne; apply Fin.ext
          rw [hx3_val]; dsimp only [Yinv]; rw [if_neg hge]; exact Nat.div_add_mod' x.val t
        · intro hlt heq
          have hv := congrArg Fin.val heq
          rw [hx3_val] at hv
          have hx_eq : x.val = q * t + X := (Nat.div_add_mod' x.val t).symm
          have hYeq : Yinv = X := by omega
          dsimp only [Yinv] at hYeq; rw [if_pos hlt] at hYeq
          have hX_eq : X = (X / u) * u + X % u := (Nat.div_add_mod' X u).symm
          have hmod : (X % u + 1) % u = X % u := by omega
          have hrem_lt : X % u < u := Nat.mod_lt _ (by omega)
          by_cases htop : X % u + 1 < u
          · rw [Nat.mod_eq_of_lt htop] at hmod; omega
          · have : X % u + 1 = u := by omega
            rw [this, Nat.mod_self] at hmod; omega
      · have hr_fix_x : (evenK_r021 r s u hr)⁻¹ x = x := by
          apply Fin.ext; rw [hr021_inv, evenK_pile_act hr hu, evenK_τr_inv_val hr]; simp only [Fin.val_mk]
          change ((if xs = 0 then 1 else if xs = 1 then 2 else if xs = 2 then 0 else xs) * k ^ s + B) * t + X = x.val
          simp only [hxs0, hxs1, hxs2, ↓reduceIte]
          rw [hq_eq]; exact Nat.div_add_mod' x.val t
        have hy_not012 : (((evenK_cHalf r s u hr)⁻¹ x).val / t) / k ^ s ≠ 0 ∧
            (((evenK_cHalf r s u hr)⁻¹ x).val / t) / k ^ s ≠ 1 ∧
            (((evenK_cHalf r s u hr)⁻¹ x).val / t) / k ^ s ≠ 2 := by
          set y := (evenK_cHalf r s u hr)⁻¹ x
          have hcy : evenK_cHalf r s u hr y = x := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            have := evenK_cHalf_pile01 hr hu hu_odd y (Or.inl h0); rw [hcy] at this
            have hx_div : x.val / t = y.val / t := by
              rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ ht0,
                Nat.div_eq_of_lt (evenK_fX_lt hr hu (Nat.mod_lt _ ht0)), Nat.zero_add]
            exact hxs0 (by dsimp only [xs, q]; rw [hx_div]; exact h0)
          · intro h1
            have := evenK_cHalf_pile01 hr hu hu_odd y (Or.inr h1); rw [hcy] at this
            have hx_div : x.val / t = y.val / t := by
              rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ ht0,
                Nat.div_eq_of_lt (evenK_fX_lt hr hu (Nat.mod_lt _ ht0)), Nat.zero_add]
            exact hxs1 (by dsimp only [xs, q]; rw [hx_div]; exact h1)
          · intro h2
            have := evenK_cHalf_pile2 hr hu hu_odd y h2; rw [hcy] at this
            exact hxs2 (by dsimp only [xs, q]; rw [this]; exact h2)
        have hr_fix_y : evenK_r021 r s u hr ((evenK_cHalf r s u hr)⁻¹ x) = (evenK_cHalf r s u hr)⁻¹ x := by
          apply Fin.ext; rw [evenK_r021, evenK_pile_act hr hu, evenK_τr_val hr]
          dsimp only [k, t] at hy_not012
          simp only [hy_not012.1, hy_not012.2.1, hy_not012.2.2, ↓reduceIte]
          rw [Nat.div_add_mod' (((evenK_cHalf r s u hr)⁻¹ x).val / t) (k ^ s),
            Nat.div_add_mod' ((evenK_cHalf r s u hr)⁻¹ x).val t]
        have hfix : evenK_cHalf r s u hr (evenK_r021 r s u hr ((evenK_cHalf r s u hr)⁻¹ ((evenK_r021 r s u hr)⁻¹ x))) = x := by
          rw [hr_fix_x, hr_fix_y, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        rw [hfix]; simp [hxs1, hxs2]

/-- Exact support `4 * (2r)^s * u` (`8/k^2` of `N`) element closing ALL even `k ≥ 6`, `u ≥ 3` odd,
`s ≥ 0` with zero exceptions. -/
theorem alt_le_of_even_k_ge_6_dvd_2t {r s u : ℕ} (hr : 3 ≤ r) (hu : 3 ≤ u) (hu_odd : Odd u)
    (h2 : IsTwoTrans (altShuffleGroup (2 * r) ((2 * r) ^ s * (r * u)))) :
    alternatingGroup (Fin ((2 * r) * ((2 * r) ^ s * (r * u)))) ≤
      altShuffleGroup (2 * r) ((2 * r) ^ s * (r * u)) := by
  let k := 2 * r; let t := r * u; let n := k ^ s * t
  have hk0 : 0 < k := by omega
  have ht0 : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hks0 : 0 < k ^ s := pow_pos hk0 s
  have hτv_alt : evenK_τv r hr ∈ alternatingGroup (Fin k) := by
    rw [evenK_τv, Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    decide
  have hτg_alt : evenK_τg r hr ∈ alternatingGroup (Fin k) := by
    rw [evenK_τg, Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    decide
  have hτr_alt : evenK_τr r hr ∈ alternatingGroup (Fin k) :=
    cyc3_mem_alt (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hv_mem : evenK_v r s u hr ∈ altShuffleGroup k n := uPowPerm_mem_altShuffleGroup hτv_alt
  have hg_mem : evenK_g r s u hr ∈ altShuffleGroup k n := pilePerm_mem_altShuffleGroup hτg_alt
  have hch_mem : evenK_cHalf r s u hr ∈ altShuffleGroup k n :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg_mem hv_mem) (Subgroup.inv_mem _ hg_mem)) hv_mem
  have hr_mem : evenK_r021 r s u hr ∈ altShuffleGroup k n := pilePerm_mem_altShuffleGroup hτr_alt
  have hct_mem : evenK_cTiny r s u hr ∈ altShuffleGroup k n :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hch_mem hr_mem) (Subgroup.inv_mem _ hch_mem))
      (Subgroup.inv_mem _ hr_mem)
  have hsupp_eq := evenK_cTiny_support (s := s) hr hu hu_odd
  have hcard_one : ∀ p : ℕ, p < k →
      (Finset.univ.filter (fun x : Fin (k * n) =>
        (x.val / t) / k ^ s = p ∧ x.val % t < 2 * u)).card = 2 * u * k ^ s := by
    intro p hp
    have h2ut : 2 * u ≤ t := Nat.mul_le_mul_right u (by omega : 2 ≤ r)
    let f : Fin (2 * u) × Fin (k ^ s) → Fin (k * n) := fun z =>
      ⟨(p * k ^ s + z.2.val) * t + z.1.val, by
        have hq : p * k ^ s + z.2.val < k ^ (s + 1) := by
          rw [pow_succ']
          calc p * k ^ s + z.2.val < p * k ^ s + k ^ s := Nat.add_lt_add_left z.2.isLt _
            _ = (p + 1) * k ^ s := by rw [Nat.succ_mul]
            _ ≤ k * k ^ s := Nat.mul_le_mul_right _ hp
        have hkn : k * n = k ^ (s + 1) * t := by dsimp [n]; rw [pow_succ']; ring
        rw [hkn]
        calc (p * k ^ s + z.2.val) * t + z.1.val < (p * k ^ s + z.2.val) * t + t :=
              Nat.add_lt_add_left (lt_of_lt_of_le z.1.isLt h2ut) _
          _ = (p * k ^ s + z.2.val + 1) * t := by ring
          _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq⟩
    have hbij : Finset.univ.filter (fun x : Fin (k * n) =>
        (x.val / t) / k ^ s = p ∧ x.val % t < 2 * u) = Finset.univ.image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hxp, hxX⟩
        refine ⟨(⟨x.val % t, hxX⟩, ⟨(x.val / t) % k ^ s, Nat.mod_lt _ hks0⟩), Fin.ext ?_⟩
        dsimp [f]
        have h1 : p * k ^ s + (x.val / t) % k ^ s = x.val / t := by
          rw [← hxp]; exact Nat.div_add_mod' (x.val / t) (k ^ s)
        rw [h1]; exact Nat.div_add_mod' x.val t
      · rintro ⟨⟨a, b⟩, rfl⟩
        dsimp [f]
        have ha_lt : a.val < t := lt_of_lt_of_le a.isLt h2ut
        have hdiv : ((p * k ^ s + b.val) * t + a.val) / t = p * k ^ s + b.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt ha_lt, Nat.zero_add]
        have hmod : ((p * k ^ s + b.val) * t + a.val) % t = a.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
        rw [hdiv, hmod]
        exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hks0, Nat.div_eq_of_lt b.isLt, Nat.zero_add],
          a.isLt⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro z₁ z₂ h
      have hv := congrArg Fin.val h; dsimp [f] at hv
      have h1 : z₁.1.val < t := lt_of_lt_of_le z₁.1.isLt h2ut
      have h2 : z₂.1.val < t := lt_of_lt_of_le z₂.1.isLt h2ut
      have hdiv1 : ((p * k ^ s + z₁.2.val) * t + z₁.1.val) / t = p * k ^ s + z₁.2.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt h1, Nat.zero_add]
      have hdiv2 : ((p * k ^ s + z₂.2.val) * t + z₂.1.val) / t = p * k ^ s + z₂.2.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt h2, Nat.zero_add]
      have hmod1 : ((p * k ^ s + z₁.2.val) * t + z₁.1.val) % t = z₁.1.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
      have hmod2 : ((p * k ^ s + z₂.2.val) * t + z₂.1.val) % t = z₂.1.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
      have hdiv : p * k ^ s + z₁.2.val = p * k ^ s + z₂.2.val := by
        rw [← hdiv1, ← hdiv2, hv]
      have hmod : z₁.1.val = z₂.1.val := by
        rw [← hmod1, ← hmod2, hv]
      exact Prod.ext (Fin.ext hmod) (Fin.ext (by omega))
  have hsupp_card : (evenK_cTiny r s u hr).support.card = 4 * k ^ s * u := by
    rw [hsupp_eq]
    have hsplit : Finset.univ.filter (fun x : Fin (k * n) =>
        ((x.val / t) / k ^ s = 1 ∨ (x.val / t) / k ^ s = 2) ∧ x.val % t < 2 * u) =
        Finset.univ.filter (fun x : Fin (k * n) => (x.val / t) / k ^ s = 1 ∧ x.val % t < 2 * u) ∪
        Finset.univ.filter (fun x : Fin (k * n) => (x.val / t) / k ^ s = 2 ∧ x.val % t < 2 * u) := by
      ext x; simp [and_comm, or_and_right]
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [hcard_one 1 (by omega), hcard_one 2 (by omega)]; ring
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hct_ne : evenK_cTiny r s u hr ≠ 1 := by
    intro h1
    have hc0 : (evenK_cTiny r s u hr).support.card = 0 := by rw [h1]; simp
    have hpos : 0 < 4 * k ^ s * u := Nat.mul_pos (Nat.mul_pos (by decide) hks0) (by omega)
    omega
  apply alt_le_of_twoTrans_of_support_bound h2 hct_mem hct_ne
  refine Or.inr ⟨?_, ?_⟩
  · rw [hsupp_card]
    have hks1 : 1 ≤ k ^ s := Nat.one_le_pow s k hk0
    have h12 : 4 * 1 * 3 ≤ 4 * k ^ s * u := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hks1) hu
    omega
  · rw [hsupp_card, Fintype.card_fin]
    set A := k ^ s * u
    have hA : 3 ≤ A := by
      have hks1 : 1 ≤ k ^ s := Nat.one_le_pow s k hk0
      calc 3 = 1 * 3 := by ring
        _ ≤ k ^ s * u := Nat.mul_le_mul hks1 hu
    have hN_ge : 18 * A ≤ k * n := by
      have h18 : 18 ≤ 2 * r * r := by
        calc 18 = 2 * 3 * 3 := by ring
          _ ≤ 2 * r * r := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hr
      calc 18 * A ≤ (2 * r * r) * A := Nat.mul_le_mul_right A h18
        _ = k * n := by dsimp [k, n, t, A]; ring
    have hm_eq : 4 * k ^ s * u = 4 * A := by dsimp [A]; ring
    rw [hm_eq]
    change 4 * (4 * A) * (4 * A) + 6 < (4 * A - 3) * (k * n) + 12 * (4 * A)
    have hstep : (4 * A - 3) * (18 * A) ≤ (4 * A - 3) * (k * n) := Nat.mul_le_mul_left _ hN_ge
    suffices 4 * (4 * A) * (4 * A) + 6 < (4 * A - 3) * (18 * A) + 12 * (4 * A) by omega
    zify [show 3 ≤ 4 * A by omega] at hA ⊢
    nlinarith

/-! ### 5. Regime 3B: `k = 4`, `t = 2u` (`u ≥ 21` odd) via `[c4Even ^ 4, β]` -/

private lemma k4_even_h_M' {u m ε Y xs : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (hε_le : ε ≤ 1) (hY_lt : Y < u) (hxs_lt : xs < 4) :
    let t := 2 * u
    let M := 4 * (ε * u + Y) + xs
    let sh := if xs < 2 then m else m + 1
    let d := M / t
    (if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2) * t + M % t =
      4 * (ε * u + (Y + sh) % u) + (xs + 2) % 4 := by
  intro t M sh d
  have hM_div : d * t + M % t = M := Nat.div_add_mod' M t
  set Mt := 4 * Y + xs
  have hM_split : M = 4 * ε * u + Mt := by dsimp [M, Mt]; ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε0 | hε1
  · rw [hε0] at hM_split ⊢
    by_cases hlt : Mt < 2 * u
    · have hd : d = 0 := Nat.div_eq_of_lt (by dsimp [t]; omega)
      have hMmod : M % t = Mt := by rw [hd] at hM_div; omega
      simp only [hd, ↓reduceIte, hMmod]
      have hY_lt_m : Y + sh < u := by dsimp [Mt, sh] at hlt ⊢; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt hY_lt_m]
      dsimp [sh, Mt, t]; split_ifs <;> omega
    · have hd : d = 1 := Nat.div_eq_of_lt_le (by dsimp [t]; omega) (by dsimp [Mt, t]; omega)
      have hMmod : M % t = Mt - t := by rw [hd] at hM_div; omega
      simp only [hd, ↓reduceIte, Nat.one_ne_zero, hMmod]
      have hY_ge_u : u ≤ Y + sh ∧ Y + sh < 2 * u := by dsimp [Mt, sh] at hlt ⊢; split_ifs <;> omega
      have hmod : (Y + sh) % u = Y + sh - u := by
        calc (Y + sh) % u = (u + (Y + sh - u)) % u := by congr 1; omega
          _ = (Y + sh - u) % u := Nat.add_mod_left _ _
          _ = Y + sh - u := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      dsimp [sh, Mt, t]; split_ifs <;> omega
  · rw [hε1] at hM_split ⊢
    by_cases hlt : Mt < 2 * u
    · have hd : d = 2 := Nat.div_eq_of_lt_le (by dsimp [t]; omega) (by dsimp [t]; omega)
      have hMmod : M % t = Mt := by rw [hd] at hM_div; dsimp [t] at hM_div ⊢; omega
      simp only [hd, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, hMmod]
      have hY_lt_m : Y + sh < u := by dsimp [Mt, sh] at hlt ⊢; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt hY_lt_m]
      dsimp [sh, Mt, t]; split_ifs <;> omega
    · have hd : d = 3 := Nat.div_eq_of_lt_le (by dsimp [t]; omega) (by dsimp [Mt, t]; omega)
      have hMmod : M % t = Mt - t := by rw [hd] at hM_div; dsimp [t] at hM_div ⊢; omega
      simp only [hd, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, hMmod]
      have hY_ge_u : u ≤ Y + sh ∧ Y + sh < 2 * u := by dsimp [Mt, sh] at hlt ⊢; split_ifs <;> omega
      have hmod : (Y + sh) % u = Y + sh - u := by
        calc (Y + sh) % u = (u + (Y + sh - u)) % u := by congr 1; omega
          _ = (Y + sh - u) % u := Nat.add_mod_left _ _
          _ = Y + sh - u := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      dsimp [sh, Mt, t]; split_ifs <;> omega

private def k4Even_τ2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def k4Even_τ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def k4Even_γ : Equiv.Perm (Fin 4) := cyc3 0 1 2

private def k4Even_h (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  pilePerm 4 (4 ^ s * (2 * u)) k4Even_τ1 * uPowPerm 4 (4 ^ s * (2 * u)) (s + 1) k4Even_τ2

private def k4Even_g (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  pilePerm 4 (4 ^ s * (2 * u)) k4Even_γ

private def k4Even_c4 (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  k4Even_h s u * k4Even_g s u * (k4Even_h s u)⁻¹ * (k4Even_g s u)⁻¹

private def k4Even_c4p4 (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  k4Even_c4 s u ^ 4

private def k4Even_β (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  betaPerm 4 (4 ^ s * (2 * u)) k4Even_γ

private def k4Even_w (s u : ℕ) : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))) :=
  k4Even_c4p4 s u * k4Even_β s u * (k4Even_c4p4 s u)⁻¹ * (k4Even_β s u)⁻¹

private lemma k4Even_h_act {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (x : Fin (4 * (4 ^ s * (2 * u)))) :
    let t := 2 * u; let q := x.val / t; let X := x.val % t
    let xs := q / 4 ^ s; let sh := if xs < 2 then m else m + 1
    (k4Even_h s u x).val = q * t + ((X / u) * u + (X % u + sh) % u) := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  let τ2 := k4Even_τ2; let τ1 := k4Even_τ1; let h := k4Even_h s u
  intro _t q X xs sh
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < 4 ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hxs_lt : xs < 4 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (by rw [pow_succ', Nat.mul_comm]))
  set B := q % 4 ^ s
  have hB_lt : B < 4 ^ s := Nat.mod_lt _ h4s0
  have hq_eq : xs * 4 ^ s + B = q := Nat.div_add_mod' q (4 ^ s)
  set ε := X / u
  set Y := X % u
  have hε_le : ε ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp [t] at hX_lt; omega))
  have hY_lt : Y < u := Nat.mod_lt _ (by omega)
  have hX_split : X = ε * u + Y := (Nat.div_add_mod' X u).symm
  -- Step 1: `v x = uPowPerm 4 n (s + 1) τ2 x`:
  have hv := uDPerm_apply (by decide : 1 ≤ 4) (by omega : 1 ≤ t) τ2 x
  dsimp only [n] at hv
  set M := 4 * X + xs
  have hM_lt : M < 4 * t := by dsimp [M]; omega
  have hτ2_val : ∀ a : Fin 4, (τ2 a).val =
      if a.val = 0 then 1 else if a.val = 1 then 0 else if a.val = 2 then 3 else 2 := by
    intro a; fin_cases a <;> simp [τ2, k4Even_τ2, Equiv.swap_apply_def]
  set M' := (τ2 ⟨M / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hM_lt (Nat.mul_comm 4 t))⟩).val * t + M % t
  have hM'_eq : M' = 4 * (ε * u + (Y + sh) % u) + ((xs + 2) % 4) := by
    dsimp only [M']; rw [hτ2_val]; dsimp only
    have hM_eq : M = 4 * (ε * u + Y) + xs := by dsimp [M]; rw [hX_split]
    have hk4 := k4_even_h_M' hu hm_eq hε_le hY_lt hxs_lt
    dsimp only at hk4
    rw [← hM_eq] at hk4
    exact hk4
  -- Step 2: apply `pilePerm 4 n τ1` (which sends `(xs + 2) % 4 ↦ xs`):
  have hX'_lt : ε * u + (Y + sh) % u < t := by
    have hεu : ε * u ≤ u := by simpa using Nat.mul_le_mul_right u hε_le
    have : (Y + sh) % u < u := Nat.mod_lt _ (by omega); dsimp [t]; omega
  have hrem_lt : B * t + (ε * u + (Y + sh) % u) < n := by
    dsimp [n]
    calc B * t + (ε * u + (Y + sh) % u) < B * t + t := Nat.add_lt_add_left hX'_lt _
      _ = (B + 1) * t := by rw [Nat.succ_mul]
      _ ≤ 4 ^ s * t := Nat.mul_le_mul_right t hB_lt
  have hv_val : (uPowPerm 4 n (s + 1) τ2 x).val =
      (B * t + (ε * u + (Y + sh) % u)) + ((xs + 2) % 4) * n := by
    have h1 : M' % 4 = (xs + 2) % 4 := by
      rw [hM'_eq, Nat.mul_add_mod, Nat.mod_mod]
    have h2 : M' / 4 = ε * u + (Y + sh) % u := by
      rw [hM'_eq, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 4)), Nat.zero_add]
    have hv' : (uPowPerm 4 n (s + 1) τ2 x).val = (M' % 4 * 4 ^ s + B) * t + M' / 4 := hv
    rw [hv', h1, h2]; dsimp [n]; ring
  have hfin : uPowPerm 4 n (s + 1) τ2 x =
      ⟨(B * t + (ε * u + (Y + sh) % u)) + ((xs + 2) % 4) * n,
        add_mul_lt_deck hrem_lt (Nat.mod_lt _ (by decide : 0 < 4))⟩ := Fin.ext hv_val
  change (pilePerm 4 n τ1 (uPowPerm 4 n (s + 1) τ2 x)).val = _
  rw [hfin, pilePerm_apply_coord 4 n τ1 hrem_lt (Nat.mod_lt _ (by decide : 0 < 4))]
  have hτ1_cancel : (τ1 ⟨(xs + 2) % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩).val = xs := by
    have hτ1_v : ∀ a : Fin 4, (τ1 a).val = (a.val + 2) % 4 := by
      intro a; fin_cases a <;> simp [τ1, k4Even_τ1, Equiv.swap_apply_def]
    rw [hτ1_v]; dsimp
    have : xs = 0 ∨ xs = 1 ∨ xs = 2 ∨ xs = 3 := by generalize xs = v at hxs_lt ⊢; omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  rw [hτ1_cancel, ← hq_eq]; dsimp [n]; ring

private lemma k4Even_h_inv_act {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (x : Fin (4 * (4 ^ s * (2 * u)))) :
    let t := 2 * u; let q := x.val / t; let X := x.val % t
    let xs := q / 4 ^ s; let sh := if xs < 2 then m else m + 1
    ((k4Even_h s u)⁻¹ x).val = q * t + ((X / u) * u + (X % u + (u - sh)) % u) := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  let h := k4Even_h s u
  have hh_act := k4Even_h_act (s := s) hu hm_eq
  intro _t q X xs sh
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < 4 ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hsh_lt : sh < u := by dsimp [sh]; split_ifs <;> omega
  set Y' := (X / u) * u + (X % u + (u - sh)) % u
  have hY'_lt : Y' < t := by
    have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp [t] at hX_lt; omega))
    have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
    have : (X % u + (u - sh)) % u < u := Nat.mod_lt _ (by omega)
    dsimp [Y', t]; omega
  have hy_lt : q * t + Y' < 4 * n := by
    have hkn : 4 * n = 4 ^ (s + 1) * t := by dsimp [n]; rw [pow_succ', mul_assoc]
    rw [hkn]
    calc q * t + Y' < q * t + t := Nat.add_lt_add_left hY'_lt _
      _ = (q + 1) * t := by rw [Nat.succ_mul]
      _ ≤ 4 ^ (s + 1) * t := Nat.mul_le_mul_right t hq_lt
  let y : Fin (4 * n) := ⟨q * t + Y', hy_lt⟩
  suffices hy : h y = x by
    have := congrArg (fun z => h⁻¹ z) hy
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
    exact congrArg Fin.val this.symm
  apply Fin.ext
  have hy_div : y.val / t = q := by
    dsimp [y]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hY'_lt, Nat.zero_add]
  have hy_mod : y.val % t = Y' := by
    dsimp [y]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hY'_lt]
  have hhy := hh_act y; dsimp only at hhy; rw [hy_div, hy_mod] at hhy; rw [hhy]
  have hY'_div : Y' / u = X / u := by
    dsimp [Y']; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < u),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega : 0 < u)), Nat.zero_add]
  have hY'_mod : Y' % u = (X % u + (u - sh)) % u := by
    dsimp [Y']; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  rw [hY'_div, hY'_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (by omega : sh ≤ u),
    Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < u)),
    Nat.div_add_mod' X u, Nat.div_add_mod' x.val t]
-- Exact action of `c4`:

private lemma k4Even_c4_act {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (x : Fin (4 * (4 ^ s * (2 * u)))) :
    let t := 2 * u; let q := x.val / t; let X := x.val % t; let xs := q / 4 ^ s
    (k4Even_c4 s u x).val = q * t + ((X / u) * u +
      if xs = 0 then (X % u + (u - 1)) % u
      else if xs = 2 then (X % u + 1) % u
      else X % u) := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  let γ := k4Even_γ; let h := k4Even_h s u; let g := k4Even_g s u; let c4 := k4Even_c4 s u
  have hh_act := k4Even_h_act (s := s) hu hm_eq
  have hh_inv_act := k4Even_h_inv_act (s := s) hu hm_eq
  intro _t q X xs
  have hX_lt : X < t := Nat.mod_lt _ ht0
  have hB_lt : q % 4 ^ s < 4 ^ s := Nat.mod_lt _ h4s0
  have hq_lt : q < 4 ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_succ']; ring))
  have hxs_lt : xs < 4 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (by rw [pow_succ', Nat.mul_comm]))
  set B := q % 4 ^ s
  have hq_eq : xs * 4 ^ s + B = q := Nat.div_add_mod' q (4 ^ s)
  have hpile4 : ∀ (τ : Equiv.Perm (Fin 4)) (y : Fin (4 * n)),
      (pilePerm 4 n τ y).val =
        ((τ ⟨(y.val / t) / 4 ^ s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
          (show y.val / t < 4 ^ (s + 1) from
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by dsimp [n]; rw [pow_succ']; ring)))
          (by rw [pow_succ', Nat.mul_comm]))⟩).val * 4 ^ s + (y.val / t) % 4 ^ s) * t + y.val % t := by
    intro τ y
    have hyq : y.val / t < 4 ^ (s + 1) :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by dsimp [n]; rw [pow_succ']; ring))
    have hyxs : (y.val / t) / 4 ^ s < 4 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hyq (by rw [pow_succ', Nat.mul_comm]))
    have hyB : (y.val / t) % 4 ^ s < 4 ^ s := Nat.mod_lt _ h4s0
    have hyX : y.val % t < t := Nat.mod_lt _ ht0
    have hrem : (y.val / t) % 4 ^ s * t + y.val % t < n := by
      dsimp [n]
      calc (y.val / t) % 4 ^ s * t + y.val % t < (y.val / t) % 4 ^ s * t + t := Nat.add_lt_add_left hyX _
        _ = ((y.val / t) % 4 ^ s + 1) * t := by ring
        _ ≤ 4 ^ s * t := Nat.mul_le_mul_right t hyB
    have hy_split : y.val = ((y.val / t) % 4 ^ s * t + y.val % t) + ((y.val / t) / 4 ^ s) * n := by
      have h1 : ((y.val / t) / 4 ^ s) * 4 ^ s + (y.val / t) % 4 ^ s = y.val / t :=
        Nat.div_add_mod' (y.val / t) (4 ^ s)
      have h2 : (y.val / t) * t + y.val % t = y.val :=
        Nat.div_add_mod' y.val t
      calc y.val = (y.val / t) * t + y.val % t := h2.symm
        _ = (((y.val / t) / 4 ^ s) * 4 ^ s + (y.val / t) % 4 ^ s) * t + y.val % t := by rw [h1]
        _ = ((y.val / t) % 4 ^ s * t + y.val % t) + ((y.val / t) / 4 ^ s) * n := by dsimp [n]; ring
    have hy_fin : y = ⟨((y.val / t) % 4 ^ s * t + y.val % t) + ((y.val / t) / 4 ^ s) * n,
        add_mul_lt_deck hrem hyxs⟩ := Fin.ext hy_split
    conv_lhs => rw [hy_fin]
    rw [pilePerm_apply_coord 4 n τ hrem hyxs]
    dsimp [n]; ring
  have hg_inv : g⁻¹ = pilePerm 4 n γ⁻¹ := (pilePerm_inv 4 n γ).symm
  change (h (g (h⁻¹ (g⁻¹ x)))).val = _
  set x1 := g⁻¹ x
  have hx1_val : x1.val = ((γ⁻¹ ⟨xs, hxs_lt⟩).val * 4 ^ s + B) * t + X := by
    change (g⁻¹ x).val = _; rw [hg_inv]; exact hpile4 γ⁻¹ x
  set q1 := (γ⁻¹ ⟨xs, hxs_lt⟩).val * 4 ^ s + B
  have hx1_div : x1.val / t = q1 := by
    rw [hx1_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
  have hx1_mod : x1.val % t = X := by
    rw [hx1_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
  have hq1_div : q1 / 4 ^ s = (γ⁻¹ ⟨xs, hxs_lt⟩).val := by
    dsimp [q1]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ h4s0, Nat.div_eq_of_lt hB_lt, Nat.zero_add]
  have hq1_mod : q1 % 4 ^ s = B := by
    dsimp [q1]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB_lt]
  let shOf : ℕ → ℕ := fun a => if a < 2 then m else m + 1
  set x2 := h⁻¹ x1
  set X2 := (X / u) * u + (X % u + (u - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val)) % u
  have hx2_val : x2.val = q1 * t + X2 := by
    have := hh_inv_act x1; dsimp only at this; rw [hx1_div, hx1_mod, hq1_div] at this; exact this
  have hX2_lt : X2 < t := by
    have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp [t] at hX_lt; omega))
    have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
    have hrem : (X % u + (u - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val)) % u < u := Nat.mod_lt _ (by omega)
    have ht2 : t = 2 * u := rfl
    change X / u * u + (X % u + (u - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val)) % u < t
    omega
  have hx2_div : x2.val / t = q1 := by
    rw [hx2_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX2_lt, Nat.zero_add]
  have hx2_mod : x2.val % t = X2 := by
    rw [hx2_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX2_lt]
  set x3 := g x2
  have hx3_val : x3.val = q * t + X2 := by
    have hact := hpile4 γ x2
    have hfin : (⟨(x2.val / t) / 4 ^ s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
        (show x2.val / t < 4 ^ (s + 1) from
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x2.isLt (by rw [pow_succ']; ring)))
        (by rw [pow_succ', Nat.mul_comm]))⟩ : Fin 4) = γ⁻¹ ⟨xs, hxs_lt⟩ := by
      apply Fin.ext; change (x2.val / t) / 4 ^ s = (γ⁻¹ ⟨xs, hxs_lt⟩).val; rw [hx2_div, hq1_div]
    have hγinv_self : γ (γ⁻¹ ⟨xs, hxs_lt⟩) = ⟨xs, hxs_lt⟩ := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hfin, hγinv_self, hx2_div, hq1_mod, hx2_mod] at hact
    dsimp only at hact; rw [hq_eq] at hact; exact hact
  have hx3_div : x3.val / t = q := by
    rw [hx3_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX2_lt, Nat.zero_add]
  have hx3_mod : x3.val % t = X2 := by
    rw [hx3_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX2_lt]
  have hx4_val := hh_act x3; dsimp only at hx4_val
  rw [hx3_div, hx3_mod] at hx4_val
  rw [hx4_val]
  have hX2_div : X2 / u = X / u := by
    dsimp [X2]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < u),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by omega : 0 < u)), Nat.zero_add]
  have hX2_mod : X2 % u = (X % u + (u - shOf (γ⁻¹ ⟨xs, hxs_lt⟩).val)) % u := by
    dsimp [X2]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  rw [hX2_div, hX2_mod, Nat.mod_add_mod]
  congr 2
  have hγinv : ∀ a : Fin 4, (γ⁻¹ a).val =
      if a.val = 0 then 2 else if a.val = 1 then 0 else if a.val = 2 then 1 else 3 := by
    have hγ_inv_eq : γ⁻¹ = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 2 := by
      symm; apply eq_inv_of_mul_eq_one_right
      ext a; fin_cases a <;> simp [γ, k4Even_γ, cyc3, Equiv.swap_apply_def]
    intro a; rw [hγ_inv_eq]; fin_cases a <;> simp [Equiv.swap_apply_def]
  have hγxs := hγinv ⟨xs, hxs_lt⟩
  dsimp only at hγxs
  rw [hγxs]
  have hY_lt : X % u < u := Nat.mod_lt _ (by omega)
  dsimp only [shOf]
  change (X % u + (u - if (if xs = 0 then 2 else if xs = 1 then 0 else if xs = 2 then 1 else 3) < 2 then m else m + 1) +
    if xs < 2 then m else m + 1) % u = _
  by_cases h0 : xs = 0
  · simp only [h0, ↓reduceIte, show (0 : ℕ) < 2 by decide, show ¬ ((2 : ℕ) < 2) by decide]
    have : X % u + (u - (m + 1)) + m = X % u + (u - 1) := by omega
    rw [this]
  · by_cases h1 : xs = 1
    · simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte, show (1 : ℕ) < 2 by decide, show (0 : ℕ) < 2 by decide,
        show (1 : ℕ) ≠ 2 by decide]
      have : X % u + (u - m) + m = X % u + u := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hY_lt]
    · by_cases h2 : xs = 2
      · simp only [h0, h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, show ¬ ((2 : ℕ) < 2) by decide, show (1 : ℕ) < 2 by decide]
        have : X % u + (u - m) + (m + 1) = (X % u + 1) + u := by omega
        rw [this, Nat.add_mod_right]
      · have h3 : xs = 3 := by generalize xs = v at h0 h1 h2 hxs_lt ⊢; omega
        simp only [h0, h1, h2, ↓reduceIte]
        simp only [h3, ↓reduceIte, show ¬ ((3 : ℕ) < 2) by decide]
        have : X % u + (u - (m + 1)) + (m + 1) = X % u + u := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hY_lt]
-- Exact action of `c4p4 = c4 ^ 4` (`u ≥ 21`, so `4 < u`):

private lemma k4Even_c4p4_act {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (x : Fin (4 * (4 ^ s * (2 * u)))) :
    let t := 2 * u; let q := x.val / t; let X := x.val % t; let xs := q / 4 ^ s; let Y := X % u
    (k4Even_c4p4 s u x).val = q * t + ((X / u) * u +
      if xs = 0 then (if 4 ≤ Y then Y - 4 else Y + u - 4)
      else if xs = 2 then (if Y + 4 < u then Y + 4 else Y + 4 - u)
      else Y) := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  let c4 := k4Even_c4 s u; let c4p4 := k4Even_c4p4 s u
  have hc4_act := k4Even_c4_act (s := s) hu hm_eq
  revert x
  have hpow : ∀ (e : ℕ) (x : Fin (4 * n)),
      ((c4 ^ e) x).val = (x.val / t) * t + (((x.val % t) / u) * u +
        if (x.val / t) / 4 ^ s = 0 then ((x.val % t) % u + e * (u - 1)) % u
        else if (x.val / t) / 4 ^ s = 2 then ((x.val % t) % u + e) % u
        else (x.val % t) % u) := by
    intro e
    induction e with
    | zero =>
      intro x
      have hY : (x.val % t) % u < u := Nat.mod_lt _ (by omega)
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.zero_mul, Nat.add_zero,
        Nat.mod_eq_of_lt hY, ite_self]
      rw [Nat.div_add_mod' (x.val % t) u, Nat.div_add_mod' x.val t]
    | succ e ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      set y := (c4 ^ e) x
      have hy := ih x
      set q := x.val / t; set X := x.val % t; set xs := q / 4 ^ s; set Y := X % u
      have hY_lt : Y < u := Nat.mod_lt _ (by omega)
      have hX_lt : X < t := Nat.mod_lt _ ht0
      set R := if xs = 0 then (Y + e * (u - 1)) % u else if xs = 2 then (Y + e) % u else Y
      have hR_lt : R < u := by dsimp [R]; split_ifs <;> [exact Nat.mod_lt _ (by omega); exact Nat.mod_lt _ (by omega); exact hY_lt]
      have hXR_lt : (X / u) * u + R < t := by
        have hε : X / u ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp [t] at hX_lt; omega))
        have hεu : X / u * u ≤ u := by simpa using Nat.mul_le_mul_right u hε
        dsimp [t]; omega
      have hy_div : y.val / t = q := by
        rw [hy, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hXR_lt, Nat.zero_add]
      have hy_mod : y.val % t = (X / u) * u + R := by
        rw [hy, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hXR_lt]
      have hy_eps : (y.val % t) / u = X / u := by
        rw [hy_mod, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < u),
          Nat.div_eq_of_lt hR_lt, Nat.zero_add]
      have hy_Y : (y.val % t) % u = R := by
        rw [hy_mod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR_lt]
      have hstep := hc4_act y; dsimp only at hstep
      rw [hy_div, hy_eps, hy_Y] at hstep
      rw [hstep]
      change q * t + ((X / u) * u + (if xs = 0 then (R + (u - 1)) % u else if xs = 2 then (R + 1) % u else R)) =
        q * t + ((X / u) * u + (if xs = 0 then (Y + (e + 1) * (u - 1)) % u else if xs = 2 then (Y + (e + 1)) % u else Y))
      congr 2
      dsimp only [R]
      by_cases h0 : xs = 0
      · simp only [h0, ↓reduceIte]
        rw [Nat.mod_add_mod, Nat.add_assoc, show e * (u - 1) + (u - 1) = (e + 1) * (u - 1) by ring]
      · by_cases h2 : xs = 2
        · simp only [h0, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        · simp [h0, h2]
  intro x
  have h4 := hpow 4 x; dsimp only [k4Even_c4p4]; rw [h4]
  set q := x.val / t; set X := x.val % t; set xs := q / 4 ^ s; set Y := X % u
  change q * t + ((X / u) * u + (if xs = 0 then (Y + 4 * (u - 1)) % u else if xs = 2 then (Y + 4) % u else Y)) =
    q * t + ((X / u) * u + (if xs = 0 then (if 4 ≤ Y then Y - 4 else Y + u - 4)
      else if xs = 2 then (if Y + 4 < u then Y + 4 else Y + 4 - u) else Y))
  congr 2
  have hY_lt : Y < u := Nat.mod_lt _ (by omega)
  by_cases h0 : xs = 0
  · simp only [h0, ↓reduceIte]
    by_cases hY4 : 4 ≤ Y
    · rw [if_pos hY4]
      have : Y + 4 * (u - 1) = (Y - 4) + u * 4 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hY4]
      have : Y + 4 * (u - 1) = (Y + u - 4) + u * 3 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · by_cases h2 : xs = 2
    · simp only [h0, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      by_cases hlt : Y + 4 < u
      · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt]
        calc (Y + 4) % u = (u + (Y + 4 - u)) % u := by congr 1; omega
          _ = (Y + 4 - u) % u := Nat.add_mod_left _ _
          _ = Y + 4 - u := Nat.mod_eq_of_lt (by omega)
    · simp [h0, h2]
-- Action of `β`:

private lemma k4Even_β_act {s u : ℕ} (x : Fin (4 * (4 ^ s * (2 * u)))) :
    (k4Even_β s u x).val =
      if x.val % 4 = 0 then x.val + 1
      else if x.val % 4 = 1 then x.val + 1
      else if x.val % 4 = 2 then x.val - 2
      else x.val := by
  let γ := k4Even_γ; let β := k4Even_β s u
  dsimp only [k4Even_β]
  rw [betaPerm_apply_val]
  have hmod_lt : x.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdiv_eq : 4 * (x.val / 4) = x.val - x.val % 4 := by have := Nat.div_add_mod x.val 4; omega
  have hdiv_eq' : (x.val / 4) * 4 = x.val - x.val % 4 := by rw [Nat.mul_comm]; exact hdiv_eq
  have hγ_v : ∀ a : Fin 4, (γ a).val =
      if a.val = 0 then 1 else if a.val = 1 then 2 else if a.val = 2 then 0 else 3 := by
    intro a; fin_cases a <;> simp [γ, k4Even_γ, cyc3, Equiv.swap_apply_def]
  change (x.val / 4) * 4 + (γ ⟨x.val % 4, hmod_lt⟩).val = _
  rw [hγ_v]; dsimp
  by_cases hm0 : x.val % 4 = 0
  · simp only [hm0, ↓reduceIte]; omega
  · by_cases hm1 : x.val % 4 = 1
    · simp only [hm0, ↓reduceIte]; simp only [hm1, ↓reduceIte]; omega
    · by_cases hm2 : x.val % 4 = 2
      · simp only [hm0, hm1, ↓reduceIte]; simp only [hm2, ↓reduceIte]; omega
      · simp only [hm0, hm1, hm2, ↓reduceIte]; omega
-- Step 1: `w ≠ 1` (witness `x0 = q0 * t + (u - 4 + δ)` where `q0 = 2 * 4^s`, `δ < 4` with `(q0*t + δ) % 4 = 2`):

private lemma k4Even_w_ne {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (c4p4 β : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))))
    (hc4p4_act : ∀ x : Fin (4 * (4 ^ s * (2 * u))),
      (c4p4 x).val = (x.val / (2 * u)) * (2 * u) + (((x.val % (2 * u)) / u) * u +
        if (x.val / (2 * u)) / 4 ^ s = 0 then
          (if 4 ≤ (x.val % (2 * u)) % u then (x.val % (2 * u)) % u - 4 else (x.val % (2 * u)) % u + u - 4)
        else if (x.val / (2 * u)) / 4 ^ s = 2 then
          (if (x.val % (2 * u)) % u + 4 < u then (x.val % (2 * u)) % u + 4 else (x.val % (2 * u)) % u + 4 - u)
        else (x.val % (2 * u)) % u))
    (hβ_act : ∀ x : Fin (4 * (4 ^ s * (2 * u))),
      (β x).val =
        if x.val % 4 = 0 then x.val + 1
        else if x.val % 4 = 1 then x.val + 1
        else if x.val % 4 = 2 then x.val - 2
        else x.val) :
    c4p4 * β * c4p4⁻¹ * β⁻¹ ≠ 1 := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  intro hw1
  have hcomm : ∀ x, c4p4 (β x) = β (c4p4 x) := by
    intro x
    have h3 := congrArg (fun g : Equiv.Perm (Fin (4 * n)) => g (β (c4p4 x))) hw1
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h3
    have h4 : β⁻¹ (β (c4p4 x)) = c4p4 x := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have h5 : c4p4⁻¹ (c4p4 x) = x := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [h4, h5] at h3
    exact h3
  set q0 := 2 * 4 ^ s
  set δ := (2 + 4 - (q0 * t) % 4) % 4
  have hδ_lt : δ < 4 := Nat.mod_lt _ (by decide)
  have hq0t_δ : (q0 * t + δ) % 4 = 2 := by
    have : (q0 * t) % 4 < 4 := Nat.mod_lt _ (by decide)
    dsimp [δ]; omega
  have hx0_lt : q0 * t + (u - 4 + δ) < 4 * n := by
    have hq0_lt : q0 < 4 ^ (s + 1) := by
      dsimp [q0]; rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by decide : 2 < 4) h4s0
    have hkn : 4 * n = 4 ^ (s + 1) * t := by dsimp [n]; rw [pow_succ', mul_assoc]
    rw [hkn]
    calc q0 * t + (u - 4 + δ) < q0 * t + t := Nat.add_lt_add_left (by omega) _
      _ = (q0 + 1) * t := by rw [Nat.succ_mul]
      _ ≤ 4 ^ (s + 1) * t := Nat.mul_le_mul_right t hq0_lt
  let x0 : Fin (4 * n) := ⟨q0 * t + (u - 4 + δ), hx0_lt⟩
  have hx0_div : x0.val / t = q0 := by
    dsimp [x0]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hx0_mod : x0.val % t = u - 4 + δ := by
    dsimp [x0]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hq0_div : q0 / 4 ^ s = 2 := by dsimp [q0]; exact Nat.mul_div_cancel _ h4s0
  have hc4_x0 : (c4p4 x0).val = q0 * t + δ := by
    have h := hc4p4_act x0
    change (c4p4 x0).val = (x0.val / t) * t + (((x0.val % t) / u) * u + _) at h
    rw [hx0_div, hx0_mod, hq0_div, Nat.div_eq_of_lt (by omega : u - 4 + δ < u),
      Nat.mod_eq_of_lt (by omega : u - 4 + δ < u), if_neg (by decide), if_pos rfl,
      if_neg (by omega)] at h
    omega
  have hβ_c4_x0 : (β (c4p4 x0)).val = q0 * t + δ - 2 := by
    rw [hβ_act, hc4_x0, hq0t_δ]; simp
  -- Since `u` is odd (`u % 4 ∈ {1, 3}`), `x0.val % 4 = (2 + u) % 4 ∈ {3, 1} ≠ 2`!
  have hx0_mod4 : x0.val % 4 = (2 + u) % 4 := by
    have : x0.val + 4 = (q0 * t + δ) + u := by dsimp [x0]; omega
    have h1 : (x0.val + 4) % 4 = x0.val % 4 := Nat.add_mod_right _ 4
    rw [← h1, this, Nat.add_mod, hq0t_δ, Nat.add_mod_mod]
  have hx0_ne2 : x0.val % 4 ≠ 2 := by rw [hx0_mod4, hm_eq]; omega
  have hβx0_cases : (β x0).val = x0.val ∨ (β x0).val = x0.val + 1 := by
    rw [hβ_act]
    by_cases hm0 : x0.val % 4 = 0
    · simp [hm0]
    · by_cases hm1 : x0.val % 4 = 1
      · simp [hm0, hm1]
      · simp [hm0, hm1, hx0_ne2]
  have hq0t_ge2 : 2 ≤ q0 * t := by
    have hq0_ge2 : 2 ≤ q0 := by dsimp [q0]; omega
    calc 2 = 2 * 1 := by ring
      _ ≤ q0 * t := Nat.mul_le_mul hq0_ge2 ht0
  have hval_eq := congrArg Fin.val (hcomm x0)
  rw [hβ_c4_x0] at hval_eq
  rcases hβx0_cases with hsame | hplus1
  · have : β x0 = x0 := Fin.ext hsame
    rw [this, hc4_x0] at hval_eq; omega
  · by_cases htop : δ + 1 < 4
    · have hdiv1 : (β x0).val / t = q0 := by
        rw [hplus1]; dsimp [x0]
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ ht0,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (β x0).val % t = u - 4 + δ + 1 := by
        rw [hplus1]; dsimp [x0]
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h := hc4p4_act (β x0)
      change (c4p4 (β x0)).val = ((β x0).val / t) * t + ((((β x0).val % t) / u) * u + _) at h
      rw [hdiv1, hmod1, hq0_div, Nat.div_eq_of_lt (by omega : u - 4 + δ + 1 < u),
        Nat.mod_eq_of_lt (by omega : u - 4 + δ + 1 < u), if_neg (by decide), if_pos rfl,
        if_neg (by omega)] at h
      omega
    · -- `δ = 3`, so `(β x0).val = q0 * t + u` (`ε = 1, Y = 0`), hence `(c4p4 (β x0)).val = q0 * t + u + 4 > q0 * t + δ - 2`!
      have hval1 : (β x0).val = q0 * t + u := by rw [hplus1]; dsimp [x0]; omega
      have hdiv1 : (β x0).val / t = q0 := by
        rw [hval1, Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (β x0).val % t = u := by
        rw [hval1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h := hc4p4_act (β x0)
      change (c4p4 (β x0)).val = ((β x0).val / t) * t + ((((β x0).val % t) / u) * u + _) at h
      rw [hdiv1, hmod1, hq0_div, Nat.div_self (by omega : 0 < u), Nat.mod_self,
        if_neg (by decide), if_pos rfl, if_pos (by omega)] at h
      omega
-- Step 2: Upper bound `w.support.card ≤ 32 * 4^s + 6`:

private lemma k4Even_w_support_le {s u m : ℕ} (hu : 21 ≤ u) (hm_eq : u = 2 * m + 1)
    (c4p4 β : Equiv.Perm (Fin (4 * (4 ^ s * (2 * u)))))
    (hc4p4_act : ∀ x : Fin (4 * (4 ^ s * (2 * u))),
      (c4p4 x).val = (x.val / (2 * u)) * (2 * u) + (((x.val % (2 * u)) / u) * u +
        if (x.val / (2 * u)) / 4 ^ s = 0 then
          (if 4 ≤ (x.val % (2 * u)) % u then (x.val % (2 * u)) % u - 4 else (x.val % (2 * u)) % u + u - 4)
        else if (x.val / (2 * u)) / 4 ^ s = 2 then
          (if (x.val % (2 * u)) % u + 4 < u then (x.val % (2 * u)) % u + 4 else (x.val % (2 * u)) % u + 4 - u)
        else (x.val % (2 * u)) % u))
    (hβ_act : ∀ x : Fin (4 * (4 ^ s * (2 * u))),
      (β x).val =
        if x.val % 4 = 0 then x.val + 1
        else if x.val % 4 = 1 then x.val + 1
        else if x.val % 4 = 2 then x.val - 2
        else x.val) :
    (c4p4 * β * c4p4⁻¹ * β⁻¹).support.card ≤ 32 * 4 ^ s + 6 := by
  let t := 2 * u; let n := 4 ^ s * t
  have ht0 : 0 < t := by omega
  have h4s0 : 0 < 4 ^ s := pow_pos (by decide : 0 < 4) s
  have hn0 : 0 < n := Nat.mul_pos h4s0 ht0
  let w := c4p4 * β * c4p4⁻¹ * β⁻¹
  let bad := Finset.univ.filter (fun y : Fin (4 * n) => c4p4 (β y) ≠ β (c4p4 y))
  have hcard_eq : w.support.card = bad.card := by
    have himg : w.support = bad.image (fun y => β (c4p4 y)) := by
      ext z
      simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, bad]
      constructor
      · intro hz
        refine ⟨c4p4⁻¹ (β⁻¹ z), ?_, ?_⟩
        · intro heq; apply hz
          have h2 : c4p4 (c4p4⁻¹ (β⁻¹ z)) = β⁻¹ z := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have h3 : β (β⁻¹ z) = z := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          dsimp only [w]; simp only [Equiv.Perm.mul_apply]
          rw [heq, h2, h3]
        · have h2 : c4p4 (c4p4⁻¹ (β⁻¹ z)) = β⁻¹ z := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have h3 : β (β⁻¹ z) = z := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [h2, h3]
      · rintro ⟨y, hy, rfl⟩ hfix
        apply hy
        have h1 : β⁻¹ (β (c4p4 y)) = c4p4 y := by
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        have h2 : c4p4⁻¹ (c4p4 y) = y := by
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        dsimp only [w] at hfix; simp only [Equiv.Perm.mul_apply] at hfix
        rw [h1, h2] at hfix; exact hfix
    rw [himg, Finset.card_image_of_injective]
    intro y₁ y₂ h; exact c4p4.injective (β.injective h)
  rw [hcard_eq]
  let setA := Finset.univ.filter (fun y : Fin (4 * n) =>
    (y.val / t) / 4 ^ s = 0 ∧ ((y.val % t) % u < 6 ∨ u - 2 ≤ (y.val % t) % u))
  let setB := Finset.univ.filter (fun y : Fin (4 * n) =>
    (y.val / t) / 4 ^ s = 2 ∧ ((y.val % t) % u < 2 ∨ u - 6 ≤ (y.val % t) % u))
  let setC := Finset.univ.filter (fun y : Fin (4 * n) =>
    y.val = n ∨ y.val = n + 1 ∨ y.val = 2 * n - 1 ∨ y.val = 3 * n ∨ y.val = 3 * n + 1)
  have hsub : bad ⊆ setA ∪ setB ∪ setC := by
    intro y hy
    have hne : c4p4 (β y) ≠ β (c4p4 y) := (Finset.mem_filter.mp hy).2
    rw [Finset.mem_union, Finset.mem_union]
    set q := y.val / t; set X := y.val % t; set xs := q / 4 ^ s; set ε := X / u; set Y := X % u
    have hX_lt : X < t := Nat.mod_lt _ ht0
    have hY_lt : Y < u := Nat.mod_lt _ (by omega)
    have hε_le : ε ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp [t] at hX_lt; omega))
    have hy_eq : y.val = q * t + (ε * u + Y) := by
      have h1 : ε * u + Y = X := Nat.div_add_mod' X u
      rw [h1, Nat.div_add_mod' y.val t]
    have hβ_dist : y.val ≤ (β y).val + 2 ∧ (β y).val ≤ y.val + 1 := by
      rw [hβ_act]; split_ifs <;> omega
    by_cases hxs0 : xs = 0
    · left; left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hxs0, ?_⟩
      by_contra hmid; push Not at hmid
      change 6 ≤ Y ∧ Y < u - 2 at hmid
      -- `6 ≤ Y < u - 2`, so `β y` stays in the SAME `(q, ε)` with `4 ≤ Y' < u`!
      have hεuY : ε * u + Y + 1 < t := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε0 | hε1
        · rw [hε0]; dsimp [t]; omega
        · rw [hε1]; dsimp [t]; omega
      have hβ_div : (β y).val / t = q :=
        Nat.div_eq_of_lt_le (by omega) (by have hqt : (q + 1) * t = q * t + t := (by ring); omega)
      have hβ_mod : (β y).val % t = (β y).val - q * t := by
        have := Nat.div_add_mod' (β y).val t; rw [hβ_div] at this; omega
      have hβ_eps : ((β y).val % t) / u = ε :=
        Nat.div_eq_of_lt_le (by omega) (by have hεu : (ε + 1) * u = ε * u + u := (by ring); omega)
      have hβ_Y : ((β y).val % t) % u = (β y).val - q * t - ε * u := by
        have := Nat.div_add_mod' ((β y).val % t) u; rw [hβ_eps] at this; omega
      have hc4_y : (c4p4 y).val = y.val - 4 := by
        have h := hc4p4_act y
        change (c4p4 y).val = q * t + (ε * u + if xs = 0 then (if 4 ≤ Y then Y - 4 else Y + u - 4)
          else if xs = 2 then (if Y + 4 < u then Y + 4 else Y + 4 - u) else Y) at h
        rw [if_pos hxs0, if_pos (by omega)] at h; omega
      have hc4_βy : (c4p4 (β y)).val = (β y).val - 4 := by
        have h := hc4p4_act (β y)
        rw [hβ_div, hβ_eps, hβ_Y] at h
        change (c4p4 (β y)).val = q * t + (ε * u + if xs = 0 then (if 4 ≤ (β y).val - q * t - ε * u then _ else _)
          else if xs = 2 then _ else _) at h
        rw [if_pos hxs0, if_pos (by omega)] at h; omega
      have hβ_c4y : (β (c4p4 y)).val = (β y).val - 4 := by
        have hmod : (c4p4 y).val % 4 = y.val % 4 := by
          rw [hc4_y]; have : y.val = (y.val - 4) + 4 := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        rw [hβ_act (c4p4 y), hβ_act y, hmod, hc4_y]; split_ifs <;> omega
      exact hne (Fin.ext (by rw [hc4_βy, hβ_c4y]))
    · by_cases hxs2 : xs = 2
      · left; right
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hxs2, ?_⟩
        by_contra hmid; push Not at hmid
        change 2 ≤ Y ∧ Y < u - 6 at hmid
        have hεuY : ε * u + Y + 1 < t := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε0 | hε1
          · rw [hε0]; dsimp [t]; omega
          · rw [hε1]; dsimp [t]; omega
        have hβ_div : (β y).val / t = q :=
          Nat.div_eq_of_lt_le (by omega) (by have hqt : (q + 1) * t = q * t + t := (by ring); omega)
        have hβ_mod : (β y).val % t = (β y).val - q * t := by
          have := Nat.div_add_mod' (β y).val t; rw [hβ_div] at this; omega
        have hβ_eps : ((β y).val % t) / u = ε :=
          Nat.div_eq_of_lt_le (by omega) (by have hεu : (ε + 1) * u = ε * u + u := (by ring); omega)
        have hβ_Y : ((β y).val % t) % u = (β y).val - q * t - ε * u := by
          have := Nat.div_add_mod' ((β y).val % t) u; rw [hβ_eps] at this; omega
        have hc4_y : (c4p4 y).val = y.val + 4 := by
          have h := hc4p4_act y
          change (c4p4 y).val = q * t + (ε * u + if xs = 0 then _
            else if xs = 2 then (if Y + 4 < u then Y + 4 else Y + 4 - u) else Y) at h
          rw [if_neg hxs0, if_pos hxs2, if_pos (by omega)] at h; omega
        have hc4_βy : (c4p4 (β y)).val = (β y).val + 4 := by
          have h := hc4p4_act (β y)
          rw [hβ_div, hβ_eps, hβ_Y] at h
          change (c4p4 (β y)).val = q * t + (ε * u + if xs = 0 then _
            else if xs = 2 then (if (β y).val - q * t - ε * u + 4 < u then _ else _) else _) at h
          rw [if_neg hxs0, if_pos hxs2, if_pos (by omega)] at h; omega
        have hβ_c4y : (β (c4p4 y)).val = (β y).val + 4 := by
          have hmod : (c4p4 y).val % 4 = y.val % 4 := by rw [hc4_y, Nat.add_mod_right]
          rw [hβ_act (c4p4 y), hβ_act y, hmod, hc4_y]; split_ifs <;> omega
        exact hne (Fin.ext (by rw [hc4_βy, hβ_c4y]))
      · right
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, ?_⟩
        have hc4_y : c4p4 y = y := by
          apply Fin.ext; have h := hc4p4_act y
          change (c4p4 y).val = q * t + (ε * u + if xs = 0 then _ else if xs = 2 then _ else Y) at h
          rw [if_neg hxs0, if_neg hxs2] at h; rw [h, ← hy_eq]
        have hβ_pile : ((β y).val / t) / 4 ^ s = 0 ∨ ((β y).val / t) / 4 ^ s = 2 := by
          by_contra hnor; push Not at hnor; apply hne; rw [hc4_y]; apply Fin.ext
          have h := hc4p4_act (β y)
          rw [if_neg hnor.1, if_neg hnor.2] at h
          rw [h, Nat.div_add_mod' ((β y).val % t) u, Nat.div_add_mod' (β y).val t]
        have hdiv_n : ∀ z : Fin (4 * n), (z.val / t) / 4 ^ s = z.val / n := fun z => by
          rw [Nat.div_div_eq_div_mul]; congr 1; dsimp [n]; ring
        have hy_div_n : y.val / n = xs := (hdiv_n y).symm
        have hβ_div_n : (β y).val / n = 0 ∨ (β y).val / n = 2 := by rwa [hdiv_n (β y)] at hβ_pile
        have hy_lt4 : xs < 4 := by
          have : y.val / n < 4 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm 4 n))
          omega
        have hy_range : xs * n ≤ y.val ∧ y.val < (xs + 1) * n := by
          have h1 := Nat.div_mul_le_self y.val n
          have h2 := Nat.lt_div_mul_add hn0 (a := y.val)
          rw [hy_div_n] at h1 h2; exact ⟨h1, by linarith⟩
        rcases hβ_div_n with hβ0 | hβ2
        · have hβ_lt : (β y).val < n := by
            have h2 := Nat.lt_div_mul_add hn0 (a := (β y).val); rw [hβ0] at h2; omega
          have hxs_ge1 : 1 ≤ xs := by generalize xs = v at hxs0 ⊢; omega
          have : n ≤ y.val := by have : 1 * n ≤ xs * n := Nat.mul_le_mul_right n hxs_ge1; omega
          by_cases h0 : y.val = n
          · exact Or.inl h0
          · exact Or.inr (Or.inl (by omega))
        · have hβ_range : 2 * n ≤ (β y).val ∧ (β y).val < 3 * n := by
            have h1 := Nat.div_mul_le_self (β y).val n
            have h2 := Nat.lt_div_mul_add hn0 (a := (β y).val)
            rw [hβ2] at h1 h2; exact ⟨h1, by linarith⟩
          have hxs13 : xs = 1 ∨ xs = 3 := by generalize xs = v at hxs0 hxs2 hy_lt4 ⊢; omega
          rcases hxs13 with h1 | h3
          · rw [h1] at hy_range
            have hy_lt2n : y.val < 2 * n := by simpa [show 1 + 1 = 2 by decide] using hy_range.2
            exact Or.inr (Or.inr (Or.inl (by omega)))
          · rw [h3] at hy_range
            by_cases h0 : y.val = 3 * n
            · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  -- Bound cardinalities: `setA ≤ 16 * 4^s`, `setB ≤ 16 * 4^s`, `setC ≤ 5 ≤ 6`:
  have hcard_half : ∀ (p : ℕ) (S : Finset ℕ), p < 4 →
      (Finset.univ.filter (fun y : Fin (4 * n) =>
        (y.val / t) / 4 ^ s = p ∧ (y.val % t) % u ∈ S)).card ≤ 2 * S.card * 4 ^ s := by
    intro p S hp
    let f : Fin (4 * n) → (Fin 2 × ℕ) × ℕ := fun y =>
      ((⟨(y.val % t) / u, Nat.div_lt_of_lt_mul (by have ht2 : t = 2 * u := rfl; have := Nat.mod_lt y.val ht0; omega)⟩,
        (y.val % t) % u), (y.val / t) % 4 ^ s)
    have hinj : Set.InjOn f (Finset.univ.filter (fun y : Fin (4 * n) =>
        (y.val / t) / 4 ^ s = p ∧ (y.val % t) % u ∈ S) : Set (Fin (4 * n))) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hp1 := (Finset.mem_filter.mp hy₁).2.1
      have hp2 := (Finset.mem_filter.mp hy₂).2.1
      have hε := congrArg (fun z => z.1.1.val) heq
      have hY := congrArg (fun z => z.1.2) heq
      have hB := congrArg Prod.snd heq
      dsimp [f] at hε hY hB
      have hX_eq : y₁.val % t = y₂.val % t := by
        have e1 := Nat.div_add_mod' (y₁.val % t) u; have e2 := Nat.div_add_mod' (y₂.val % t) u
        rw [hε, hY] at e1; omega
      have hq_eq : y₁.val / t = y₂.val / t := by
        have e1 := Nat.div_add_mod' (y₁.val / t) (4 ^ s); have e2 := Nat.div_add_mod' (y₂.val / t) (4 ^ s)
        rw [hp1, hB] at e1; rw [hp2] at e2; omega
      apply Fin.ext
      have e1 := Nat.div_add_mod' y₁.val t; have e2 := Nat.div_add_mod' y₂.val t
      rw [hq_eq, hX_eq] at e1; omega
    calc (Finset.univ.filter (fun y : Fin (4 * n) =>
          (y.val / t) / 4 ^ s = p ∧ (y.val % t) % u ∈ S)).card
        = ((Finset.univ.filter (fun y : Fin (4 * n) =>
            (y.val / t) / 4 ^ s = p ∧ (y.val % t) % u ∈ S)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (((Finset.univ : Finset (Fin 2)) ×ˢ S) ×ˢ Finset.range (4 ^ s)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_product, Finset.mem_product]
          exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩,
            Finset.mem_range.mpr (Nat.mod_lt _ h4s0)⟩
      _ = 2 * S.card * 4 ^ s := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            Finset.card_range]
  have hA_card : setA.card ≤ 16 * 4 ^ s := by
    let SA := Finset.range 6 ∪ Finset.Ico (u - 2) u
    have hSA : SA.card ≤ 8 := by
      calc SA.card ≤ (Finset.range 6).card + (Finset.Ico (u - 2) u).card := Finset.card_union_le _ _
        _ = 6 + (u - (u - 2)) := by rw [Finset.card_range, Nat.card_Ico]
        _ = 8 := by omega
    have hsubA : setA ⊆ Finset.univ.filter (fun y : Fin (4 * n) =>
        (y.val / t) / 4 ^ s = 0 ∧ (y.val % t) % u ∈ SA) := by
      intro y hy; obtain ⟨_, hp, hor⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hp, ?_⟩
      rw [Finset.mem_union]
      rcases hor with hlt | hge
      · exact Or.inl (Finset.mem_range.mpr hlt)
      · exact Or.inr (Finset.mem_Ico.mpr ⟨hge, Nat.mod_lt _ (by omega)⟩)
    calc setA.card ≤ _ := Finset.card_le_card hsubA
      _ ≤ 2 * SA.card * 4 ^ s := hcard_half 0 SA (by decide)
      _ ≤ 16 * 4 ^ s := Nat.mul_le_mul_right _ (by omega)
  have hB_card : setB.card ≤ 16 * 4 ^ s := by
    let SB := Finset.range 2 ∪ Finset.Ico (u - 6) u
    have hSB : SB.card ≤ 8 := by
      calc SB.card ≤ (Finset.range 2).card + (Finset.Ico (u - 6) u).card := Finset.card_union_le _ _
        _ = 2 + (u - (u - 6)) := by rw [Finset.card_range, Nat.card_Ico]
        _ = 8 := by omega
    have hsubB : setB ⊆ Finset.univ.filter (fun y : Fin (4 * n) =>
        (y.val / t) / 4 ^ s = 2 ∧ (y.val % t) % u ∈ SB) := by
      intro y hy; obtain ⟨_, hp, hor⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ y, hp, ?_⟩
      rw [Finset.mem_union]
      rcases hor with hlt | hge
      · exact Or.inl (Finset.mem_range.mpr hlt)
      · exact Or.inr (Finset.mem_Ico.mpr ⟨hge, Nat.mod_lt _ (by omega)⟩)
    calc setB.card ≤ _ := Finset.card_le_card hsubB
      _ ≤ 2 * SB.card * 4 ^ s := hcard_half 2 SB (by decide)
      _ ≤ 16 * 4 ^ s := Nat.mul_le_mul_right _ (by omega)
  have hC_card : setC.card ≤ 6 := by
    let SC : Finset ℕ := {n, n + 1, 2 * n - 1, 3 * n, 3 * n + 1}
    have hinj : Set.InjOn Fin.val (setC : Set (Fin (4 * n))) := fun _ _ _ _ h => Fin.ext h
    calc setC.card = (setC.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ SC.card := by
          apply Finset.card_le_card; intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          have hc := (Finset.mem_filter.mp hy).2
          simp only [SC, Finset.mem_insert, Finset.mem_singleton]; exact hc
      _ ≤ 6 := by
          have h1 := Finset.card_insert_le n ({n + 1, 2 * n - 1, 3 * n, 3 * n + 1} : Finset ℕ)
          have h2 := Finset.card_insert_le (n + 1) ({2 * n - 1, 3 * n, 3 * n + 1} : Finset ℕ)
          have h3 := Finset.card_insert_le (2 * n - 1) ({3 * n, 3 * n + 1} : Finset ℕ)
          have h4 := Finset.card_insert_le (3 * n) ({3 * n + 1} : Finset ℕ)
          have h5 : ({3 * n + 1} : Finset ℕ).card = 1 := Finset.card_singleton _
          dsimp only [SC]; omega
  calc bad.card ≤ (setA ∪ setB ∪ setC).card := Finset.card_le_card hsub
    _ ≤ (setA ∪ setB).card + setC.card := Finset.card_union_le _ _
    _ ≤ setA.card + setB.card + setC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 16 * 4 ^ s + 16 * 4 ^ s + 6 := by omega
    _ = 32 * 4 ^ s + 6 := by ring

theorem alt_le_of_k4_even_large_u {s u : ℕ} (hu : 21 ≤ u) (hu_odd : Odd u)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * (2 * u)))) :
    alternatingGroup (Fin (4 * (4 ^ s * (2 * u)))) ≤
      altShuffleGroup 4 (4 ^ s * (2 * u)) := by
  obtain ⟨m, hm_eq⟩ := hu_odd
  let n := 4 ^ s * (2 * u)
  have hτ2_alt : k4Even_τ2 ∈ alternatingGroup (Fin 4) := by
    rw [k4Even_τ2, Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  have hτ1_alt : k4Even_τ1 ∈ alternatingGroup (Fin 4) := by
    rw [k4Even_τ1, Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  have hγ_alt : k4Even_γ ∈ alternatingGroup (Fin 4) := cyc3_mem_alt (by decide) (by decide)
  have hh_mem : k4Even_h s u ∈ altShuffleGroup 4 n :=
    Subgroup.mul_mem _ (pilePerm_mem_altShuffleGroup hτ1_alt) (uPowPerm_mem_altShuffleGroup hτ2_alt)
  have hg_mem : k4Even_g s u ∈ altShuffleGroup 4 n := pilePerm_mem_altShuffleGroup hγ_alt
  have hc4_mem : k4Even_c4 s u ∈ altShuffleGroup 4 n :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh_mem hg_mem) (Subgroup.inv_mem _ hh_mem))
      (Subgroup.inv_mem _ hg_mem)
  have hc4p4_mem : k4Even_c4p4 s u ∈ altShuffleGroup 4 n := Subgroup.pow_mem _ hc4_mem 4
  have hβ_mem : k4Even_β s u ∈ altShuffleGroup 4 n := betaPerm_mem_altShuffleGroup hγ_alt
  have hw_mem : k4Even_w s u ∈ altShuffleGroup 4 n :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hc4p4_mem hβ_mem)
      (Subgroup.inv_mem _ hc4p4_mem)) (Subgroup.inv_mem _ hβ_mem)
  refine alt_le_of_twoTrans_of_support_le h2 hw_mem
    (k4Even_w_ne hu hm_eq (k4Even_c4p4 s u) (k4Even_β s u) (k4Even_c4p4_act hu hm_eq) k4Even_β_act)
    (k4Even_w_support_le hu hm_eq (k4Even_c4p4 s u) (k4Even_β s u) (k4Even_c4p4_act hu hm_eq) k4Even_β_act) ?_
  rw [Fintype.card_fin]
  have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  have h21 : 4 * (4 ^ s * (2 * 21)) ≤ 4 * (4 ^ s * (2 * u)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (4 ^ s) (Nat.mul_le_mul_left 2 hu))
  have hmul : 4 * (4 ^ s * (2 * 21)) = 168 * 4 ^ s := by ring
  omega

end SmallSupport

end XiaZhang2304
