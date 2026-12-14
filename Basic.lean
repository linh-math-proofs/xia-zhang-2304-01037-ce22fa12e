module

public import Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# Basic: Shuffle Identities, Modular Formula, Array Transpose, and Generator Parity

Core coordinate formulas and generator-parity results for `standardShuffle` (`σ`) and
`pilePerm` (`ρ_τ`), corresponding to Sections 1.2 and 3 of the paper:
- Basic homomorphism and coordinate identities for `σ`, `ρ_τ`, `β_τ`, and `u_i(τ)`.
- Modular shuffle identity `(kn - 1)^σ = kn - 1` and `x^σ ≡ kx (mod kn - 1)` (Section 3, eq. (1)).
- Residual decomposition `n = k^s * t` and `k^d`-array transpose (Proposition 3.1).
- Parity of `ρ_τ` and `σ`, and the index-2 dichotomy `A_{kn} ≤ Sh(A_k, n)` (Lemma 1.1).
-/

/-! ## 1. Basic identities for `standardShuffle` and `pilePerm` -/

lemma pilePerm_one (k n : ℕ) : pilePerm k n 1 = 1 := by
  ext x
  change x.val % n + (x.val / n) * n = x.val
  rw [Nat.mul_comm (x.val / n) n, Nat.mod_add_div]

lemma pilePerm_mul (k n : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    pilePerm k n (τ₁ * τ₂) = pilePerm k n τ₁ * pilePerm k n τ₂ := by
  ext x
  have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
  have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
  have hmod : x.val % n < n := Nat.mod_lt _ hn
  have hdiv : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
  have h1 : (x.val % n + (τ₂ ⟨x.val / n, hdiv⟩).val * n) / n = (τ₂ ⟨x.val / n, hdiv⟩).val := by
    rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmod, Nat.zero_add]
  have h2 : (x.val % n + (τ₂ ⟨x.val / n, hdiv⟩).val * n) % n = x.val % n := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod]
  change x.val % n + (τ₁ (τ₂ ⟨x.val / n, hdiv⟩)).val * n =
    (x.val % n + (τ₂ ⟨x.val / n, hdiv⟩).val * n) % n +
    (τ₁ ⟨(x.val % n + (τ₂ ⟨x.val / n, hdiv⟩).val * n) / n, _⟩).val * n
  rw [h2]
  congr 2
  exact congrArg (fun z : Fin k => (τ₁ z).val) (Fin.ext h1.symm)

def pilePermHom (k n : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k * n)) where
  toFun := pilePerm k n
  map_one' := pilePerm_one k n
  map_mul' := pilePerm_mul k n

lemma pilePerm_inv (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    (pilePerm k n τ)⁻¹ = pilePerm k n τ⁻¹ :=
  (pilePermHom k n).map_inv τ |>.symm

lemma pilePerm_apply_val (k n : ℕ) (τ : Equiv.Perm (Fin k)) (x : Fin (k * n)) :
    (pilePerm k n τ x).val =
      x.val % n + (τ ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩).val * n :=
  rfl

lemma standardShuffle_apply_val (k n : ℕ) (x : Fin (k * n)) :
    (standardShuffle k n x).val = (x.val % n) * k + x.val / n :=
  rfl

lemma standardShuffle_symm_apply_val (k n : ℕ) (y : Fin (k * n)) :
    ((standardShuffle k n)⁻¹ y).val = y.val / k + (y.val % k) * n :=
  rfl

lemma add_mul_lt_deck {k n i j : ℕ} (hi : i < n) (hj : j < k) : i + j * n < k * n := by
  calc i + j * n < n + j * n := Nat.add_lt_add_right hi _
    _ = (j + 1) * n := by rw [Nat.add_comm, Nat.succ_mul]
    _ ≤ k * n := Nat.mul_le_mul_right n hj

lemma mul_add_lt_deck {k n i j : ℕ} (hi : i < n) (hj : j < k) : i * k + j < k * n := by
  calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
    _ = (i + 1) * k := by rw [Nat.succ_mul]
    _ ≤ n * k := Nat.mul_le_mul_right k hi
    _ = k * n := Nat.mul_comm n k

lemma standardShuffle_apply_coord (k n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < k)
    (h : i + j * n < k * n := add_mul_lt_deck hi hj) :
    (standardShuffle k n ⟨i + j * n, h⟩).val = i * k + j := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  change ((i + j * n) % n) * k + (i + j * n) / n = i * k + j
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]

lemma standardShuffle_symm_apply_coord (k n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < k)
    (h : i * k + j < k * n := mul_add_lt_deck hi hj) :
    ((standardShuffle k n)⁻¹ ⟨i * k + j, h⟩).val = i + j * n := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  change (i * k + j) / k + ((i * k + j) % k) * n = i + j * n
  rw [Nat.add_comm (i * k) j, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma pilePerm_apply_coord (k n : ℕ) (τ : Equiv.Perm (Fin k)) {i j : ℕ} (hi : i < n) (hj : j < k)
    (h : i + j * n < k * n := add_mul_lt_deck hi hj) :
    (pilePerm k n τ ⟨i + j * n, h⟩).val = i + (τ ⟨j, hj⟩).val * n := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hmod : (i + j * n) % n = i := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hdiv : (i + j * n) / n = j := by
    rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
  change (i + j * n) % n + (τ ⟨(i + j * n) / n, _⟩).val * n = _
  rw [hmod]
  congr 2
  exact congrArg (fun z : Fin k => (τ z).val) (Fin.ext hdiv)

lemma generalisedShuffleGroup_eq_closure (k n : ℕ) (P : Subgroup (Equiv.Perm (Fin k))) :
    generalisedShuffleGroup k n P =
      Subgroup.closure ({standardShuffle k n} ∪ (pilePerm k n '' (P : Set (Equiv.Perm (Fin k))))) := by
  apply le_antisymm
  · rw [generalisedShuffleGroup, Subgroup.closure_le]
    rintro g ⟨τ, hτ, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _)))
      (Subgroup.subset_closure (Set.mem_union_right _ ⟨τ, hτ, rfl⟩))
  · rw [Subgroup.closure_le]
    have hσ : standardShuffle k n ∈ generalisedShuffleGroup k n P := by
      have : standardShuffle k n = standardShuffle k n * pilePerm k n 1 := by
        rw [pilePerm_one, mul_one]
      rw [this]
      exact Subgroup.subset_closure ⟨1, P.one_mem, rfl⟩
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · exact hσ
    · have hprod : standardShuffle k n * pilePerm k n τ ∈ generalisedShuffleGroup k n P :=
        Subgroup.subset_closure ⟨τ, hτ, rfl⟩
      have hmul := Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) hprod
      simpa using hmul

lemma standardShuffle_mem_altShuffleGroup (k n : ℕ) :
    standardShuffle k n ∈ altShuffleGroup k n := by
  rw [altShuffleGroup, generalisedShuffleGroup_eq_closure]
  exact Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))

lemma pilePerm_mem_altShuffleGroup {k n : ℕ} {τ : Equiv.Perm (Fin k)}
    (hτ : τ ∈ alternatingGroup (Fin k)) :
    pilePerm k n τ ∈ altShuffleGroup k n := by
  rw [altShuffleGroup, generalisedShuffleGroup_eq_closure]
  exact Subgroup.subset_closure (Set.mem_union_right _ ⟨τ, hτ, rfl⟩)

/-! ## 2. 3-cycles and derived shuffle elements `betaPerm` and `uPowPerm` -/

/-- The 3-cycle `(a, b, c)` in `Equiv.Perm (Fin k)`: sends `a ↦ b ↦ c ↦ a` when `a, b, c` are
pairwise distinct. -/
def cyc3 {k : ℕ} (a b c : Fin k) : Equiv.Perm (Fin k) :=
  Equiv.swap a c * Equiv.swap a b

lemma cyc3_mem_alt {k : ℕ} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c ∈ alternatingGroup (Fin k) := by
  rw [Equiv.Perm.mem_alternatingGroup, cyc3, map_mul,
    Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hab]
  decide

lemma cyc3_apply_left {k : ℕ} {a b c : Fin k} (hbc : b ≠ c) (hab : a ≠ b) :
    cyc3 a b c a = b := by
  simp [cyc3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

lemma cyc3_apply_mid {k : ℕ} {a b c : Fin k} :
    cyc3 a b c b = c := by
  simp [cyc3, Equiv.swap_apply_right, Equiv.swap_apply_left]

lemma cyc3_apply_right {k : ℕ} {a b c : Fin k} (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c c = a := by
  simp [cyc3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]

lemma cyc3_apply_other {k : ℕ} {a b c x : Fin k} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    cyc3 a b c x = x := by
  simp [cyc3, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]

/-- `β_τ = σ * ρ_τ * σ⁻¹` (in right action: `σ⁻¹ ρ_τ σ`), acting on `x % k` within each `k`-block. -/
def betaPerm (k n : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k * n)) :=
  standardShuffle k n * pilePerm k n τ * (standardShuffle k n)⁻¹

lemma betaPerm_mem_altShuffleGroup {k n : ℕ} {τ : Equiv.Perm (Fin k)}
    (hτ : τ ∈ alternatingGroup (Fin k)) :
    betaPerm k n τ ∈ altShuffleGroup k n := by
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (standardShuffle_mem_altShuffleGroup k n) (pilePerm_mem_altShuffleGroup hτ))
    (Subgroup.inv_mem _ (standardShuffle_mem_altShuffleGroup k n))

lemma betaPerm_apply_val (k n : ℕ) (τ : Equiv.Perm (Fin k)) (x : Fin (k * n)) :
    (betaPerm k n τ x).val =
      (x.val / k) * k + (τ ⟨x.val % k, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt x.isLt))⟩).val := by
  have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
  have hk : 0 < k := Nat.pos_of_mul_pos_right hkn
  have hdiv : x.val / k < n := Nat.div_lt_of_lt_mul x.isLt
  have hmod : x.val % k < k := Nat.mod_lt _ hk
  have h1 : ((standardShuffle k n)⁻¹ x) = ⟨x.val / k + (x.val % k) * n, add_mul_lt_deck hdiv hmod⟩ :=
    Fin.ext rfl
  have h2 : pilePerm k n τ ⟨x.val / k + (x.val % k) * n, add_mul_lt_deck hdiv hmod⟩ =
      ⟨x.val / k + (τ ⟨x.val % k, hmod⟩).val * n, add_mul_lt_deck hdiv (τ _).isLt⟩ :=
    Fin.ext (pilePerm_apply_coord k n τ hdiv hmod)
  change (standardShuffle k n (pilePerm k n τ ((standardShuffle k n)⁻¹ x))).val = _
  rw [h1, h2]
  exact standardShuffle_apply_coord k n hdiv (τ ⟨x.val % k, hmod⟩).isLt

/-- `u_i(τ) = σ⁻¹^i * ρ_τ * σ^i` (in right action: `σ^i ρ_τ σ⁻ⁱ`). -/
def uPowPerm (k n i : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k * n)) :=
  (standardShuffle k n)⁻¹ ^ i * pilePerm k n τ * (standardShuffle k n) ^ i

lemma uPowPerm_mem_altShuffleGroup {k n i : ℕ} {τ : Equiv.Perm (Fin k)}
    (hτ : τ ∈ alternatingGroup (Fin k)) :
    uPowPerm k n i τ ∈ altShuffleGroup k n := by
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ (standardShuffle_mem_altShuffleGroup k n)) i)
      (pilePerm_mem_altShuffleGroup hτ))
    (Subgroup.pow_mem _ (standardShuffle_mem_altShuffleGroup k n) i)

lemma uPowPerm_one (k n i : ℕ) : uPowPerm k n i 1 = 1 := by
  simp [uPowPerm, pilePerm_one]

lemma uPowPerm_mul (k n i : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    uPowPerm k n i (τ₁ * τ₂) = uPowPerm k n i τ₁ * uPowPerm k n i τ₂ := by
  simp only [uPowPerm, pilePerm_mul]
  group

lemma uPowPerm_inv (k n i : ℕ) (τ : Equiv.Perm (Fin k)) :
    (uPowPerm k n i τ)⁻¹ = uPowPerm k n i τ⁻¹ := by
  simp only [uPowPerm, pilePerm_inv, mul_inv_rev, inv_pow, inv_inv, mul_assoc]

/-! ## 3. Modular shuffle identity, residual decomposition `n = k^s * t`, and Proposition 3.1 -/

/-- Modular shuffle identity (Section 3, eq. (1)): `σ` fixes `kn - 1`. -/
lemma standardShuffle_last {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (standardShuffle k n ⟨k * n - 1, Nat.sub_lt (Nat.mul_pos hk hn) Nat.one_pos⟩).val =
      k * n - 1 := by
  have hsplit : k * n - 1 = (n - 1) + (k - 1) * n := by
    calc k * n - 1 = (k - 1 + 1) * n - 1 := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * n + n - 1 := by rw [Nat.succ_mul]
      _ = (n - 1) + (k - 1) * n := by omega
  have hfin : (⟨k * n - 1, Nat.sub_lt (Nat.mul_pos hk hn) Nat.one_pos⟩ : Fin (k * n)) =
      ⟨(n - 1) + (k - 1) * n, add_mul_lt_deck (by omega) (by omega)⟩ := Fin.ext hsplit
  rw [hfin, standardShuffle_apply_coord k n (by omega) (by omega)]
  have : (n - 1) * k + (k - 1) = k * n - 1 := by
    calc (n - 1) * k + (k - 1) = (n - 1 + 1) * k - 1 := by rw [Nat.succ_mul]; omega
      _ = n * k - 1 := by rw [Nat.sub_add_cancel hn]
      _ = k * n - 1 := by rw [Nat.mul_comm]
  exact this

/-- Modular shuffle identity (Section 3, eq. (1)): `x^σ ≡ k * x (mod kn - 1)` for all `x ∈ [kn]`. -/
lemma standardShuffle_modEq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (x : Fin (k * n)) :
    (standardShuffle k n x).val ≡ k * x.val [MOD (k * n - 1)] := by
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have hdiv : x.val = x.val % n + (x.val / n) * n := by
    rw [Nat.mul_comm (x.val / n) n, Nat.mod_add_div]
  have heq : (standardShuffle k n x).val + (x.val / n) * (k * n - 1) = k * x.val := by
    rw [standardShuffle_apply_val]
    have hmul : (x.val / n) * (k * n - 1) + x.val / n = (x.val / n) * (k * n) := by
      have h1 : k * n - 1 + 1 = k * n := Nat.sub_add_cancel hkn
      calc (x.val / n) * (k * n - 1) + x.val / n
          = (x.val / n) * (k * n - 1 + 1) := by rw [Nat.mul_succ]
        _ = (x.val / n) * (k * n) := by rw [h1]
    calc (x.val % n) * k + x.val / n + (x.val / n) * (k * n - 1)
        = (x.val % n) * k + ((x.val / n) * (k * n - 1) + x.val / n) := by ring
      _ = (x.val % n) * k + (x.val / n) * (k * n) := by rw [hmul]
      _ = k * (x.val % n + (x.val / n) * n) := by ring
      _ = k * x.val := by rw [← hdiv]
  change (standardShuffle k n x).val % (k * n - 1) = (k * x.val) % (k * n - 1)
  rw [← heq, Nat.add_mul_mod_self_right]

lemma exists_pow_mul_not_dvd {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ s t : ℕ, 1 ≤ t ∧ ¬ (k ∣ t) ∧ n = k ^ s * t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : k ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn
        · exact hpos
      have hmlt : m < k * m := by
        calc m = 1 * m := (one_mul m).symm
          _ < k * m := Nat.mul_lt_mul_of_pos_right (by omega) hm1
      obtain ⟨s, t, ht1, hndvd, hmeq⟩ := ih m hmlt hm1
      refine ⟨s + 1, t, ht1, hndvd, ?_⟩
      rw [pow_succ', mul_assoc, hmeq]
    · exact ⟨0, n, hn, hd, by simp⟩

/-- Exact value of `(standardShuffle k n ^ i) x` when `n = k^s * t`, for `i ≤ s + 1`:
write `x = q * t + X` (`q < k^(s+1)`, `X < t`). Let `q_lo = q % k^(s+1-i)` and `q_hi = q / k^(s+1-i)`.
Then `(σ^i x).val = (q_lo * k^i) * t + k^i * X + baseKRev k i q_hi`. -/
def baseKRev (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, m => baseKRev k i (m / k) * k + m % k

lemma baseKRev_lt {k i m : ℕ} (hk : 0 < k) : baseKRev k i m < k ^ i := by
  induction i generalizing m with
  | zero => simp [baseKRev, Nat.mod_one]
  | succ i ih =>
    simp only [baseKRev]
    have h1 : baseKRev k i (m / k) < k ^ i := ih
    have h2 : m % k < k := Nat.mod_lt _ hk
    calc baseKRev k i (m / k) * k + m % k
        < baseKRev k i (m / k) * k + k := Nat.add_lt_add_left h2 _
      _ = (baseKRev k i (m / k) + 1) * k := by rw [Nat.succ_mul]
      _ ≤ k ^ i * k := Nat.mul_le_mul_right k h1
      _ = k ^ (i + 1) := by rw [pow_succ]

lemma baseKRev_eq_mod (k i m : ℕ) : baseKRev k i m = m % k ^ i := by
  induction i generalizing m with
  | zero => simp [baseKRev, Nat.mod_one]
  | succ i ih =>
    simp only [baseKRev, ih, pow_succ']
    rw [Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

lemma standardShuffle_pow_residual {k s t i : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hi : i ≤ s + 1)
    (x : Fin (k * (k ^ s * t))) :
    ((standardShuffle k (k ^ s * t) ^ i) x).val =
      ((x.val / t) % k ^ (s + 1 - i)) * k ^ i * t + k ^ i * (x.val % t) +
        baseKRev k i ((x.val / t) / k ^ (s + 1 - i)) := by
  have hk0 : 0 < k := hk
  have ht0 : 0 < t := ht
  have hn0 : 0 < k ^ s * t := Nat.mul_pos (pow_pos hk0 s) ht0
  have hq_lt : x.val / t < k ^ (s + 1) := by
    have hx : x.val < t * k ^ (s + 1) := by
      have := x.isLt
      exact Nat.lt_of_lt_of_eq this (by ring)
    exact Nat.div_lt_of_lt_mul hx
  induction i with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero, mul_one, one_mul,
      baseKRev, add_zero]
    rw [Nat.mod_eq_of_lt hq_lt, Nat.div_add_mod']
  | succ i ih =>
    have hi_le : i ≤ s := by omega
    have ih' := ih (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, standardShuffle_apply_val, ih']
    set q := x.val / t
    set X := x.val % t
    have hX : X < t := Nat.mod_lt _ ht0
    have hsub : s + 1 - i = (s - i) + 1 := by omega
    have hsub' : s + 1 - (i + 1) = s - i := by omega
    rw [hsub']
    -- Split `q % k^(s - i + 1)` into top digit `d` and bottom `lo = q % k^(s - i)`:
    set lo := q % k ^ (s - i)
    set d := (q / k ^ (s - i)) % k
    have hpow_split : k ^ (s + 1 - i) = k ^ (s - i) * k := by rw [hsub, pow_succ]
    have hq_mod_split : q % k ^ (s + 1 - i) = lo + d * k ^ (s - i) := by
      rw [hpow_split, Nat.mod_mul, Nat.mul_comm (k ^ (s - i))]
    have hq_div_split : q / k ^ (s - i) = (q / k ^ (s + 1 - i)) * k + d := by
      rw [hpow_split, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ k, Nat.div_add_mod]
    have hlo_lt : lo < k ^ (s - i) := Nat.mod_lt _ (pow_pos hk0 _)
    have hd_lt : d < k := Nat.mod_lt _ hk0
    have hrev_lt : baseKRev k i (q / k ^ (s + 1 - i)) < k ^ i := baseKRev_lt hk0
    -- Rewrite the value of `(σ^i x).val` as `r + d * n` with `r < n`:
    set r := lo * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
    have hval_eq : (q % k ^ (s + 1 - i)) * k ^ i * t + k ^ i * X +
        baseKRev k i (q / k ^ (s + 1 - i)) = r + d * (k ^ s * t) := by
      rw [hq_mod_split]
      have hkpow : k ^ (s - i) * k ^ i = k ^ s := by
        rw [← pow_add]; congr 1; omega
      dsimp only [r]
      calc (lo + d * k ^ (s - i)) * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
          = lo * k ^ i * t + d * (k ^ (s - i) * k ^ i) * t + k ^ i * X +
              baseKRev k i (q / k ^ (s + 1 - i)) := by ring
        _ = lo * k ^ i * t + d * k ^ s * t + k ^ i * X +
              baseKRev k i (q / k ^ (s + 1 - i)) := by rw [hkpow]
        _ = (lo * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))) +
              d * (k ^ s * t) := by ring
    have hr_lt : r < k ^ s * t := by
      have hkpow : k ^ (s - i) * k ^ i = k ^ s := by
        rw [← pow_add]; congr 1; omega
      have hlo1 : lo + 1 ≤ k ^ (s - i) := hlo_lt
      have h1 : (lo + 1) * k ^ i * t ≤ k ^ s * t := by
        rw [← hkpow]
        exact Nat.mul_le_mul_right t (Nat.mul_le_mul_right (k ^ i) hlo1)
      have hX1 : X + 1 ≤ t := hX
      have h2 : k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i)) < k ^ i * t := by
        calc k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
            < k ^ i * X + k ^ i := Nat.add_lt_add_left hrev_lt _
          _ = k ^ i * (X + 1) := by rw [Nat.mul_succ]
          _ ≤ k ^ i * t := Nat.mul_le_mul_left (k ^ i) hX1
      dsimp only [r]
      calc lo * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
          = lo * k ^ i * t + (k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))) := by ring
        _ < lo * k ^ i * t + k ^ i * t := Nat.add_lt_add_left h2 _
        _ = (lo + 1) * k ^ i * t := by ring
        _ ≤ k ^ s * t := h1
    rw [hval_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt,
      Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
    -- Now simplify `r * k + d`:
    have hrev_step : baseKRev k (i + 1) (q / k ^ (s - i)) =
        baseKRev k i (q / k ^ (s + 1 - i)) * k + d := by
      simp only [baseKRev]
      have hdiv_k : (q / k ^ (s - i)) / k = q / k ^ (s + 1 - i) := by
        rw [Nat.div_div_eq_div_mul, ← hpow_split]
      rw [hdiv_k]
    rw [hrev_step]
    dsimp only [r]
    rw [pow_succ]
    ring

/-- Proposition 3.1(4): for `n = k^s * t` and `0 ≤ i ≤ s`, `uPowPerm k n i τ` acts ONLY on
digit `s - i` of `q = x / t` (leaving `X = x % t` and all other base-`k` digits of `q` fixed). -/
lemma uPowPerm_apply_digit {k s t i : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hi : i ≤ s)
    (τ : Equiv.Perm (Fin k)) (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let d := (q / k ^ (s - i)) % k
    let q' := (q / k ^ (s - i + 1)) * k ^ (s - i + 1) + (τ ⟨d, Nat.mod_lt _ hk⟩).val * k ^ (s - i) + q % k ^ (s - i)
    (uPowPerm k (k ^ s * t) i τ x).val = q' * t + X := by
  intro q X d q'
  have hk0 : 0 < k := hk
  have ht0 : 0 < t := ht
  have hn0 : 0 < k ^ s * t := Nat.mul_pos (pow_pos hk0 s) ht0
  have hX : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hq'_lt : q' < k ^ (s + 1) := by
    have hhi_lt : q / k ^ (s - i + 1) < k ^ i := by
      have hq' : q < k ^ (s - i + 1) * k ^ i :=
        Nat.lt_of_lt_of_eq hq_lt (by rw [← pow_add]; congr 1; omega)
      exact Nat.div_lt_of_lt_mul hq'
    have hd'_lt : (τ ⟨d, Nat.mod_lt _ hk0⟩).val < k := (τ _).isLt
    have hlo_lt : q % k ^ (s - i) < k ^ (s - i) := Nat.mod_lt _ (pow_pos hk0 _)
    have hstep1 : (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i) < k ^ (s - i + 1) := by
      calc (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i)
          < (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + k ^ (s - i) := Nat.add_lt_add_left hlo_lt _
        _ = ((τ ⟨d, Nat.mod_lt _ hk0⟩).val + 1) * k ^ (s - i) := by rw [Nat.succ_mul]
        _ ≤ k * k ^ (s - i) := Nat.mul_le_mul_right _ hd'_lt
        _ = k ^ (s - i + 1) := by rw [pow_succ', Nat.mul_comm]
    have hpow_tot : k ^ i * k ^ (s - i + 1) = k ^ (s + 1) := by
      rw [← pow_add]; congr 1; omega
    calc q' = (q / k ^ (s - i + 1)) * k ^ (s - i + 1) +
            ((τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i)) := by dsimp [q']; ring
      _ < (q / k ^ (s - i + 1)) * k ^ (s - i + 1) + k ^ (s - i + 1) := Nat.add_lt_add_left hstep1 _
      _ = (q / k ^ (s - i + 1) + 1) * k ^ (s - i + 1) := by rw [Nat.succ_mul]
      _ ≤ k ^ i * k ^ (s - i + 1) := Nat.mul_le_mul_right _ hhi_lt
      _ = k ^ (s + 1) := hpow_tot
  have hy_lt : q' * t + X < k * (k ^ s * t) := by
    have : k * (k ^ s * t) = k ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
    rw [this]
    calc q' * t + X < q' * t + t := Nat.add_lt_add_left hX _
      _ = (q' + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq'_lt
  let y : Fin (k * (k ^ s * t)) := ⟨q' * t + X, hy_lt⟩
  suffices h : uPowPerm k (k ^ s * t) i τ x = y by exact congrArg Fin.val h
  -- Equivalent to `(σ^i) (uPowPerm x) = (σ^i) y`, i.e., `ρ_τ (σ^i x) = σ^i y`!
  apply (standardShuffle k (k ^ s * t) ^ i).injective
  have hlhs : (standardShuffle k (k ^ s * t) ^ i) (uPowPerm k (k ^ s * t) i τ x) =
      pilePerm k (k ^ s * t) τ ((standardShuffle k (k ^ s * t) ^ i) x) := by
    simp only [uPowPerm, ← Equiv.Perm.mul_apply]
    group
  rw [hlhs]
  apply Fin.ext
  have hσx := standardShuffle_pow_residual hk ht (by omega : i ≤ s + 1) x
  have hσy := standardShuffle_pow_residual hk ht (by omega : i ≤ s + 1) y
  have hy_div : y.val / t = q' := by
    dsimp [y]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX, Nat.zero_add]
  have hy_mod : y.val % t = X := by
    dsimp [y]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
  rw [hy_div, hy_mod] at hσy
  -- Compute `q' % k^(s + 1 - i)` and `q' / k^(s + 1 - i)`:
  have hsub : s + 1 - i = s - i + 1 := by omega
  have hmid_lt : (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i) < k ^ (s - i + 1) := by
    have hd'_lt : (τ ⟨d, Nat.mod_lt _ hk0⟩).val < k := (τ _).isLt
    have hlo_lt : q % k ^ (s - i) < k ^ (s - i) := Nat.mod_lt _ (pow_pos hk0 _)
    calc (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i)
        < (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + k ^ (s - i) := Nat.add_lt_add_left hlo_lt _
      _ = ((τ ⟨d, Nat.mod_lt _ hk0⟩).val + 1) * k ^ (s - i) := by rw [Nat.succ_mul]
      _ ≤ k * k ^ (s - i) := Nat.mul_le_mul_right _ hd'_lt
      _ = k ^ (s - i + 1) := by rw [pow_succ', Nat.mul_comm]
  have hq'_mod : q' % k ^ (s + 1 - i) = (τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i) := by
    rw [hsub]
    dsimp only [q']
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmid_lt]
  have hq'_div : q' / k ^ (s + 1 - i) = q / k ^ (s + 1 - i) := by
    rw [hsub]
    dsimp only [q']
    rw [add_assoc, Nat.add_comm ((q / k ^ (s - i + 1)) * _),
      Nat.add_mul_div_right _ _ (pow_pos hk0 _), Nat.div_eq_of_lt hmid_lt, Nat.zero_add]
  -- Now compare `pilePerm k (k^s * t) τ (σ^i x)` and `σ^i y` via `r + d * n`:
  have hpow_split : k ^ (s + 1 - i) = k ^ (s - i) * k := by rw [hsub, pow_succ]
  have hq_mod_split : q % k ^ (s + 1 - i) = q % k ^ (s - i) + d * k ^ (s - i) := by
    rw [hpow_split, Nat.mod_mul, Nat.mul_comm (k ^ (s - i))]
  set r := (q % k ^ (s - i)) * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
  have hkpow : k ^ (s - i) * k ^ i = k ^ s := by rw [← pow_add]; congr 1; omega
  have hr_lt : r < k ^ s * t := by
    have hlo_lt : q % k ^ (s - i) < k ^ (s - i) := Nat.mod_lt _ (pow_pos hk0 _)
    have hrev_lt : baseKRev k i (q / k ^ (s + 1 - i)) < k ^ i := baseKRev_lt hk0
    have h2 : k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i)) < k ^ i * t := by
      calc k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
          < k ^ i * X + k ^ i := Nat.add_lt_add_left hrev_lt _
        _ = k ^ i * (X + 1) := by rw [Nat.mul_succ]
        _ ≤ k ^ i * t := Nat.mul_le_mul_left (k ^ i) hX
    dsimp only [r]
    calc (q % k ^ (s - i)) * k ^ i * t + k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))
        = (q % k ^ (s - i)) * k ^ i * t + (k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i))) := by ring
      _ < (q % k ^ (s - i)) * k ^ i * t + k ^ i * t := Nat.add_lt_add_left h2 _
      _ = (q % k ^ (s - i) + 1) * k ^ i * t := by ring
      _ ≤ k ^ (s - i) * k ^ i * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right _ hlo_lt)
      _ = k ^ s * t := by rw [hkpow]
  have hσx_eq : ((standardShuffle k (k ^ s * t) ^ i) x).val = r + d * (k ^ s * t) := by
    rw [hσx, hq_mod_split]
    dsimp only [r]
    calc (q % k ^ (s - i) + d * k ^ (s - i)) * k ^ i * t + k ^ i * X +
          baseKRev k i (q / k ^ (s + 1 - i))
        = (q % k ^ (s - i)) * k ^ i * t + d * (k ^ (s - i) * k ^ i) * t + k ^ i * X +
          baseKRev k i (q / k ^ (s + 1 - i)) := by ring
      _ = r + d * (k ^ s * t) := by rw [hkpow]; dsimp [r]; ring
  have hσy_eq : ((standardShuffle k (k ^ s * t) ^ i) y).val =
      r + (τ ⟨d, Nat.mod_lt _ hk0⟩).val * (k ^ s * t) := by
    rw [hσy, hq'_mod, hq'_div]
    dsimp only [r]
    calc ((τ ⟨d, Nat.mod_lt _ hk0⟩).val * k ^ (s - i) + q % k ^ (s - i)) * k ^ i * t + k ^ i * X +
          baseKRev k i (q / k ^ (s + 1 - i))
        = (q % k ^ (s - i)) * k ^ i * t + (τ ⟨d, Nat.mod_lt _ hk0⟩).val * (k ^ (s - i) * k ^ i) * t +
          k ^ i * X + baseKRev k i (q / k ^ (s + 1 - i)) := by ring
      _ = r + (τ ⟨d, Nat.mod_lt _ hk0⟩).val * (k ^ s * t) := by rw [hkpow]; dsimp [r]; ring
  have hfin : (standardShuffle k (k ^ s * t) ^ i) x =
      ⟨r + d * (k ^ s * t), add_mul_lt_deck hr_lt (Nat.mod_lt _ hk0)⟩ := Fin.ext hσx_eq
  rw [hfin, pilePerm_apply_coord k (k ^ s * t) τ hr_lt (Nat.mod_lt _ hk0), hσy_eq]

/-- Proposition 3.1(6): for `n = k^s * t` and `d = s + 1`, `uPowPerm k n (s + 1) τ` preserves
`B = (x / t) % k^s` and acts on `M = k * X + x_s = q₀ * t + r₀` by `q₀ ↦ τ q₀` (preserving `r₀`). -/
lemma uDPerm_apply {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (τ : Equiv.Perm (Fin k))
    (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let B := q % k ^ s
    let M := k * X + xs
    let q0 : Fin k := ⟨M / t, by
      have hX : X < t := Nat.mod_lt _ ht
      have hxs : xs < k := by
        have hq : q < k ^ (s + 1) :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
        exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (by rw [pow_succ', Nat.mul_comm]))
      have hM : M < t * k := by
        calc k * X + xs < k * X + k := Nat.add_lt_add_left hxs _
          _ = k * (X + 1) := by rw [Nat.mul_succ]
          _ ≤ k * t := Nat.mul_le_mul_left k hX
          _ = t * k := Nat.mul_comm k t
      exact Nat.div_lt_of_lt_mul hM⟩
    let M' := (τ q0).val * t + M % t
    let X' := M' / k
    let xs' := M' % k
    (uPowPerm k (k ^ s * t) (s + 1) τ x).val = (xs' * k ^ s + B) * t + X' := by
  intro q X xs B M q0 M' X' xs'
  have hk0 : 0 < k := hk
  have ht0 : 0 < t := ht
  have hn0 : 0 < k ^ s * t := Nat.mul_pos (pow_pos hk0 s) ht0
  have hX : X < t := Nat.mod_lt _ ht0
  have hq_lt : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hxs : xs < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq_lt (by rw [pow_succ', Nat.mul_comm]))
  have hB : B < k ^ s := Nat.mod_lt _ (pow_pos hk0 s)
  have hM'_lt : M' < k * t := by
    have hrm : M % t < t := Nat.mod_lt _ ht0
    calc (τ q0).val * t + M % t < (τ q0).val * t + t := Nat.add_lt_add_left hrm _
      _ = ((τ q0).val + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k * t := Nat.mul_le_mul_right t (τ q0).isLt
  have hX' : X' < t := Nat.div_lt_of_lt_mul hM'_lt
  have hxs' : xs' < k := Nat.mod_lt _ hk0
  have hq'_lt : xs' * k ^ s + B < k ^ (s + 1) := by
    calc xs' * k ^ s + B < xs' * k ^ s + k ^ s := Nat.add_lt_add_left hB _
      _ = (xs' + 1) * k ^ s := by rw [Nat.succ_mul]
      _ ≤ k * k ^ s := Nat.mul_le_mul_right _ hxs'
      _ = k ^ (s + 1) := by rw [pow_succ']
  have hy_lt : (xs' * k ^ s + B) * t + X' < k * (k ^ s * t) := by
    have : k * (k ^ s * t) = k ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
    rw [this]
    calc (xs' * k ^ s + B) * t + X' < (xs' * k ^ s + B) * t + t := Nat.add_lt_add_left hX' _
      _ = (xs' * k ^ s + B + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq'_lt
  let y : Fin (k * (k ^ s * t)) := ⟨(xs' * k ^ s + B) * t + X', hy_lt⟩
  suffices h : uPowPerm k (k ^ s * t) (s + 1) τ x = y by exact congrArg Fin.val h
  apply (standardShuffle k (k ^ s * t) ^ (s + 1)).injective
  have hlhs : (standardShuffle k (k ^ s * t) ^ (s + 1)) (uPowPerm k (k ^ s * t) (s + 1) τ x) =
      pilePerm k (k ^ s * t) τ ((standardShuffle k (k ^ s * t) ^ (s + 1)) x) := by
    simp only [uPowPerm, ← Equiv.Perm.mul_apply]
    group
  rw [hlhs]
  apply Fin.ext
  have hσx := standardShuffle_pow_residual hk ht (le_refl (s + 1)) x
  have hσy := standardShuffle_pow_residual hk ht (le_refl (s + 1)) y
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, Nat.div_one, zero_add] at hσx hσy
  rw [baseKRev_eq_mod, Nat.mod_eq_of_lt hq_lt] at hσx
  have hy_div : y.val / t = xs' * k ^ s + B := by
    dsimp [y]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht0, Nat.div_eq_of_lt hX', Nat.zero_add]
  have hy_mod : y.val % t = X' := by
    dsimp [y]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX']
  rw [hy_div, hy_mod, baseKRev_eq_mod, Nat.mod_eq_of_lt hq'_lt] at hσy
  -- Now `σ^{s+1} x = k^{s+1} * X + q = k^s * (k * X + xs) + B = k^s * M + B = (k^s * (M % t) + B) + q0 * n`!
  have hq_split : q = xs * k ^ s + B := by
    dsimp [xs, B]; rw [Nat.div_add_mod']
  have hM_split : M = q0.val * t + M % t := (Nat.div_add_mod' M t).symm
  have hM'_split : M' = k * X' + xs' := (Nat.div_add_mod M' k).symm
  set rem := k ^ s * (M % t) + B
  have hrem_lt : rem < k ^ s * t := by
    have hrm : M % t < t := Nat.mod_lt _ ht0
    calc k ^ s * (M % t) + B < k ^ s * (M % t) + k ^ s := Nat.add_lt_add_left hB _
      _ = k ^ s * (M % t + 1) := by rw [Nat.mul_succ]
      _ ≤ k ^ s * t := Nat.mul_le_mul_left _ hrm
  have hσx_eq : ((standardShuffle k (k ^ s * t) ^ (s + 1)) x).val = rem + q0.val * (k ^ s * t) := by
    rw [hσx, hq_split]
    have : k ^ (s + 1) * X + (xs * k ^ s + B) = k ^ s * M + B := by
      dsimp only [M]; rw [pow_succ]; ring
    rw [this, hM_split]
    dsimp only [rem]; ring
  have hσy_eq : ((standardShuffle k (k ^ s * t) ^ (s + 1)) y).val = rem + (τ q0).val * (k ^ s * t) := by
    rw [hσy]
    have : k ^ (s + 1) * X' + (xs' * k ^ s + B) = k ^ s * M' + B := by
      rw [hM'_split, pow_succ]; ring
    rw [this]
    dsimp only [M', rem]; ring
  have hfin : (standardShuffle k (k ^ s * t) ^ (s + 1)) x =
      ⟨rem + q0.val * (k ^ s * t), add_mul_lt_deck hrem_lt q0.isLt⟩ := Fin.ext hσx_eq
  rw [hfin, pilePerm_apply_coord k (k ^ s * t) τ hrem_lt q0.isLt, hσy_eq]

/-! ## 4. Sign and Parity (Lemma 1.1) -/

private lemma card_shuffle_inversions (k n : ℕ) :
    Finset.card ({p : Fin (k * n) × Fin (k * n) |
        p.1 < p.2 ∧ ¬ standardShuffle k n p.1 < standardShuffle k n p.2} :
      Finset (Fin (k * n) × Fin (k * n))) =
      k.choose 2 * n.choose 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let A : Finset (Fin k × Fin k) := {q ∈ Finset.univ ×ˢ Finset.univ | q.1 < q.2}
  let B : Finset (Fin n × Fin n) := {r ∈ Finset.univ ×ˢ Finset.univ | r.1 < r.2}
  have hcardA : A.card = k.choose 2 := by
    dsimp only [A]
    rw [Finset.card_product_filter_lt (s := Finset.univ), Finset.card_univ, Fintype.card_fin]
  have hcardB : B.card = n.choose 2 := by
    dsimp only [B]
    rw [Finset.card_product_filter_lt (s := Finset.univ), Finset.card_univ, Fintype.card_fin]
  rw [← hcardA, ← hcardB, ← Finset.card_product]
  refine Finset.card_bij
    (fun (p : Fin (k * n) × Fin (k * n)) _ ↦
      ((⟨p.1.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (Nat.mul_comm k n))⟩,
        ⟨p.2.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (Nat.mul_comm k n))⟩),
       (⟨p.2.val % n, Nat.mod_lt _ hn⟩, ⟨p.1.val % n, Nat.mod_lt _ hn⟩)))
    ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      standardShuffle_apply_val, not_lt] at hxy
    rcases hxy with ⟨hxy_lt, hshuf_le⟩
    have hx_eq : x.val = (x.val / n) * n + x.val % n := (Nat.div_add_mod' x.val n).symm
    have hy_eq : y.val = (y.val / n) * n + y.val % n := (Nat.div_add_mod' y.val n).symm
    have ha_le : x.val / n ≤ y.val / n := Nat.div_le_div_right hxy_lt.le
    have hx_div_lt : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
    have hy_div_lt : y.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm k n))
    have hb_gt : y.val % n < x.val % n := by
      by_contra hle
      rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · have h1 := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at h1
        omega
      · rw [heq] at hshuf_le hx_eq
        have hdiv_eq : x.val / n = y.val / n := by omega
        rw [hdiv_eq] at hx_eq
        omega
    have ha_lt : x.val / n < y.val / n := by
      rcases lt_or_eq_of_le ha_le with hlt | heq
      · exact hlt
      · rw [heq] at hx_eq
        omega
    simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨ha_lt, hb_gt⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
    simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
    rcases hEq with ⟨⟨ha₁, ha₂⟩, ⟨hb₂, hb₁⟩⟩
    ext
    · rw [← Nat.div_add_mod' x₁.val n, ← Nat.div_add_mod' x₂.val n, ha₁, hb₁]
    · rw [← Nat.div_add_mod' y₁.val n, ← Nat.div_add_mod' y₂.val n, ha₂, hb₂]
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₂, b₁⟩⟩ hmem
    simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hmem
    rcases hmem with ⟨ha_lt, hb_lt⟩
    let x : Fin (k * n) := ⟨b₁.val + a₁.val * n, add_mul_lt_deck b₁.isLt a₁.isLt⟩
    let y : Fin (k * n) := ⟨b₂.val + a₂.val * n, add_mul_lt_deck b₂.isLt a₂.isLt⟩
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, not_lt]
      have hxy : x.val < y.val := by
        dsimp only [x, y]
        have h1 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha_lt)
        rw [Nat.succ_mul] at h1
        have h2 := b₁.isLt
        omega
      have hshuf : (standardShuffle k n y).val ≤ (standardShuffle k n x).val := by
        have hsx := standardShuffle_apply_coord k n b₁.isLt a₁.isLt
        have hsy := standardShuffle_apply_coord k n b₂.isLt a₂.isLt
        change (standardShuffle k n x).val = b₁.val * k + a₁.val at hsx
        change (standardShuffle k n y).val = b₂.val * k + a₂.val at hsy
        have h1 := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hb_lt)
        rw [Nat.succ_mul] at h1
        have h2 := a₂.isLt
        omega
      exact ⟨hxy, hshuf⟩
    · have hx_div : x.val / n = a₁.val := by
        dsimp only [x]
        rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b₁.isLt, Nat.zero_add]
      have hy_div : y.val / n = a₂.val := by
        dsimp only [y]
        rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b₂.isLt, Nat.zero_add]
      have hx_mod : x.val % n = b₁.val := by
        dsimp only [x]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₁.isLt]
      have hy_mod : y.val % n = b₂.val := by
        dsimp only [y]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₂.isLt]
      ext <;> simp [hx_div, hy_div, hx_mod, hy_mod]

lemma choose_two_mul_choose_two_eq (k n : ℕ) :
    k.choose 2 * n.choose 2 = k * (k - 1) * n * (n - 1) / 4 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have hk : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  have hn : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hn
  have heq : k * (k - 1) * n * (n - 1) = (k * (k - 1)) * (n * (n - 1)) := by ring
  rw [heq, ha, hb]
  have h1 : 2 * a / 2 = a := by omega
  have h2 : 2 * b / 2 = b := by omega
  have h3 : 2 * a * (2 * b) / 4 = a * b := by
    have : 2 * a * (2 * b) = 4 * (a * b) := by ring
    rw [this]; omega
  rw [h1, h2, h3]

theorem sign_standardShuffle (k n : ℕ) :
    Equiv.Perm.sign (standardShuffle k n) = (-1 : ℤˣ) ^ (k * (k - 1) * n * (n - 1) / 4) := by
  rw [← choose_two_mul_choose_two_eq, Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hprod :
      (∏ i : Fin (k * n), ∏ j ∈ Finset.Ioi i,
          if standardShuffle k n i < standardShuffle k n j then (1 : ℤˣ) else -1) =
        ∏ p ∈ ({p : Fin (k * n) × Fin (k * n) | p.1 < p.2} :
            Finset (Fin (k * n) × Fin (k * n))),
          (if standardShuffle k n p.1 < standardShuffle k n p.2 then (1 : ℤˣ) else -1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun ⟨i, j⟩ _ ↦ (i, j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at h
      simp [h]
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨⟨i, j⟩, by simp [Finset.mem_sigma, Finset.mem_Ioi, h], rfl⟩
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.filter_filter, ← card_shuffle_inversions k n]

private def deckProdEquiv (k n : ℕ) : Fin k × Fin n ≃ Fin (k * n) where
  toFun p := ⟨p.2.val + p.1.val * n, add_mul_lt_deck p.2.isLt p.1.isLt⟩
  invFun x :=
    (⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩,
     ⟨x.val % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.isLt))⟩)
  left_inv p := by
    have hn : 0 < n := Nat.zero_lt_of_lt p.2.isLt
    ext
    · change (p.2.val + p.1.val * n) / n = p.1.val
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · change (p.2.val + p.1.val * n) % n = p.2.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv x := by
    apply Fin.ext
    change x.val % n + (x.val / n) * n = x.val
    rw [Nat.mul_comm (x.val / n) n, Nat.mod_add_div]

theorem sign_pilePerm (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (pilePerm k n τ) = Equiv.Perm.sign τ ^ n := by
  have heq : pilePerm k n τ = (deckProdEquiv k n).permCongr (τ.prodCongr (Equiv.refl (Fin n))) := by
    ext x
    change (pilePerm k n τ x).val =
      (deckProdEquiv k n ((τ.prodCongr (Equiv.refl (Fin n))) ((deckProdEquiv k n).symm x))).val
    rfl
  rw [heq, Equiv.Perm.sign_permCongr]
  have hprod : τ.prodCongr (Equiv.refl (Fin n)) = Equiv.prodCongrLeft (fun _ : Fin n ↦ τ) := rfl
  rw [hprod, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_fin]

theorem altShuffleGroup_le_alternatingGroup_iff (k n : ℕ) :
    altShuffleGroup k n ≤ alternatingGroup (Fin (k * n)) ↔
      ¬ Odd (k * (k - 1) * n * (n - 1) / 4) := by
  rw [altShuffleGroup, generalisedShuffleGroup_eq_closure, Subgroup.closure_le]
  constructor
  · intro h
    have hσ : standardShuffle k n ∈ alternatingGroup (Fin (k * n)) :=
      h (Set.mem_union_left _ (Set.mem_singleton _))
    rw [Equiv.Perm.mem_alternatingGroup, sign_standardShuffle,
      neg_one_pow_eq_one_iff_even (by decide)] at hσ
    exact Nat.not_odd_iff_even.mpr hσ
  · intro hnotodd
    have heven : Even (k * (k - 1) * n * (n - 1) / 4) := Nat.not_odd_iff_even.mp hnotodd
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, sign_standardShuffle,
        neg_one_pow_eq_one_iff_even (by decide)]
      exact heven
    · rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, sign_pilePerm]
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hτ
      rw [hτ, one_pow]

theorem altShuffleGroup_dichotomy_of_alt_le {k n : ℕ}
    (hAlt : alternatingGroup (Fin (k * n)) ≤ altShuffleGroup k n) :
    (Odd (k * (k - 1) * n * (n - 1) / 4) → altShuffleGroup k n = ⊤) ∧
    (¬ Odd (k * (k - 1) * n * (n - 1) / 4) → altShuffleGroup k n = alternatingGroup (Fin (k * n))) := by
  constructor
  · intro hodd
    have hnotle : ¬ altShuffleGroup k n ≤ alternatingGroup (Fin (k * n)) := by
      rw [altShuffleGroup_le_alternatingGroup_iff]
      exact not_not.mpr hodd
    -- Since `alternatingGroup` has index 2 (maximal), any strictly larger subgroup is `⊤`!
    rw [eq_top_iff]
    intro g _
    by_cases hg : g ∈ alternatingGroup (Fin (k * n))
    · exact hAlt hg
    · have hσ : standardShuffle k n ∈ altShuffleGroup k n := standardShuffle_mem_altShuffleGroup k n
      have hσ_odd : Equiv.Perm.sign (standardShuffle k n) = -1 := by
        rw [sign_standardShuffle]
        exact Odd.neg_one_pow hodd
      have hg_odd : Equiv.Perm.sign g = -1 := by
        rw [Equiv.Perm.mem_alternatingGroup] at hg
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h1 | h1
        · exact absurd h1 hg
        · exact h1
      have hprod : (standardShuffle k n)⁻¹ * g ∈ alternatingGroup (Fin (k * n)) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hσ_odd, hg_odd]
        decide
      have hmem := Subgroup.mul_mem _ hσ (hAlt hprod)
      simpa using hmem
  · intro hnotodd
    exact le_antisymm ((altShuffleGroup_le_alternatingGroup_iff k n).mpr hnotodd) hAlt

end XiaZhang2304
