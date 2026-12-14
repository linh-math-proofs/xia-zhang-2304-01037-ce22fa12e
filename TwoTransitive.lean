module

public import Bochert
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# TwoTransitive: Coordinate Shift Formulas and 2-Transitivity for `k = 3`

Formalizes the digit-residual shift formulas of Proposition 3.1(2)–(3) and Section 6.1 of the paper:
- General point-stabilizer 2-transitivity criterion (`isTwoTrans_of_pointStab_transitive`).
- Residual coordinate actions of `σ` and `σ⁻¹` (`standardShuffle_apply_residual`,
  `standardShuffle_symm_apply_residual`).
- Controlled commutator `k3Comm` (Proposition 6.1) and 2-transitivity of `Sh(A_3, n)` for all
  non-power `n` (`altShuffleGroup_isTwoTrans_k3`, Theorem 6.2).
-/

/-! ## 1. General 2-Transitivity Helper & Coordinate Shift Formulas -/

lemma isTwoTrans_of_pointStab_transitive {α : Type*}
    {G H : Subgroup (Equiv.Perm α)} (hHG : H ≤ G)
    (p z₀ : α) (hzp : z₀ ≠ p)
    (hfix : ∀ h ∈ H, h p = p)
    (htrans : ∀ x : α, x ≠ p → ∃ h ∈ H, h x = z₀)
    (hmove : ∃ g ∈ G, g p ≠ p) :
    IsTwoTrans G := by
  have hGtrans : ∀ x : α, ∃ g ∈ G, g x = p := by
    intro x
    by_cases hxp : x = p
    · exact ⟨1, G.one_mem, hxp⟩
    · obtain ⟨g₀, hg₀, hgp⟩ := hmove
      obtain ⟨h₁, hh₁, hh₁_eq⟩ := htrans (g₀ p) hgp
      obtain ⟨h₂, hh₂, hh₂_eq⟩ := htrans x hxp
      refine ⟨g₀⁻¹ * h₁⁻¹ * h₂,
        G.mul_mem (G.mul_mem (G.inv_mem hg₀) (G.inv_mem (hHG hh₁))) (hHG hh₂), ?_⟩
      have hinv : ∀ (a : Equiv.Perm α) (y : α), a⁻¹ (a y) = y := fun a y => by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      simp only [Equiv.Perm.mul_apply, hh₂_eq, ← hh₁_eq, hinv]
  intro a b c d hab hcd
  obtain ⟨g₁, hg₁, hg₁a⟩ := hGtrans a
  obtain ⟨g₂, hg₂, hg₂c⟩ := hGtrans c
  have hg₁b : g₁ b ≠ p := fun h => hab (g₁.injective (hg₁a.trans h.symm))
  have hg₂d : g₂ d ≠ p := fun h => hcd (g₂.injective (hg₂c.trans h.symm))
  obtain ⟨h₁, hh₁, hh₁_eq⟩ := htrans (g₁ b) hg₁b
  obtain ⟨h₂, hh₂, hh₂_eq⟩ := htrans (g₂ d) hg₂d
  have hinv : ∀ (a : Equiv.Perm α) (y : α), a⁻¹ (a y) = y := fun a y => by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  refine ⟨g₂⁻¹ * h₂⁻¹ * h₁ * g₁,
    G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hg₂) (G.inv_mem (hHG hh₂))) (hHG hh₁)) hg₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hg₁a, hfix h₁ hh₁]
    have hh₂p : h₂⁻¹ p = p := by
      apply h₂.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hfix h₂ hh₂]
    rw [hh₂p, ← hg₂c, hinv]
  · simp only [Equiv.Perm.mul_apply, hh₁_eq, ← hh₂_eq, hinv]

/-- Proposition 3.1(2): action of `σ` in digit-residual coordinates `(q, X)` (`n = k^s * t`). -/
lemma standardShuffle_apply_residual {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ s
    let B := q % k ^ s
    (standardShuffle k (k ^ s * t) x).val =
      (B * k + (k * X + xs) / t) * t + (k * X + xs) % t := by
  intro q X xs B
  have h := standardShuffle_pow_residual (i := 1) hk ht (by omega) x
  simp only [pow_one, Nat.add_sub_cancel, baseKRev_eq_mod] at h
  have hq : q < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hxs : xs < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (by rw [pow_succ', Nat.mul_comm]))
  rw [Nat.mod_eq_of_lt hxs] at h
  rw [h]
  have hdiv : (k * X + xs) / t * t + (k * X + xs) % t = k * X + xs := Nat.div_add_mod' _ _
  calc B * k * t + k * X + xs = B * k * t + (k * X + xs) := by ring
    _ = B * k * t + ((k * X + xs) / t * t + (k * X + xs) % t) := by rw [hdiv]
    _ = (B * k + (k * X + xs) / t) * t + (k * X + xs) % t := by ring

/-- Proposition 3.1(3): action of `σ⁻¹` in digit-residual coordinates `(q, X)` (`n = k^s * t`). -/
lemma standardShuffle_symm_apply_residual {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (x : Fin (k * (k ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let x0 := q % k
    let qhi := q / k
    ((standardShuffle k (k ^ s * t))⁻¹ x).val =
      (((x0 * t + X) % k) * k ^ s + qhi) * t + (x0 * t + X) / k := by
  intro q X x0 qhi
  rw [standardShuffle_symm_apply_val]
  have hx_eq : x.val = (qhi * t) * k + (x0 * t + X) := by
    have h1 : x.val = q * t + X := (Nat.div_add_mod' x.val t).symm
    have h2 : q = qhi * k + x0 := (Nat.div_add_mod' q k).symm
    rw [h1, h2]; ring
  have hdiv : x.val / k = qhi * t + (x0 * t + X) / k := by
    rw [hx_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.add_comm]
  have hmod : x.val % k = (x0 * t + X) % k := by
    rw [hx_eq, Nat.mul_add_mod_self_right]
  rw [hdiv, hmod]
  ring

/-! ## 2. Two-Transitivity for `k = 3` (Proposition 6.1 & Theorem 6.2) -/

section TwoTransK3

/-- Exact controlled commutator `c` for `k = 3` (Proposition 6.1): fixes `q = x / t` and shifts
`X = x % t` by `-1, +1, 0 (mod t)` when `t % 3 = 1` or `-1, 0, +1 (mod t)` when `t % 3 = 2`. -/
def k3Comm (s t : ℕ) : Equiv.Perm (Fin (3 * (3 ^ s * t))) :=
  let ρ := pilePerm 3 (3 ^ s * t) (cyc3 0 1 2)
  let vd := uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2)
  ρ * vd * ρ⁻¹ * vd⁻¹

lemma k3Comm_mem (s t : ℕ) : k3Comm s t ∈ altShuffleGroup 3 (3 ^ s * t) := by
  have hcyc : cyc3 (0 : Fin 3) 1 2 ∈ alternatingGroup (Fin 3) := cyc3_mem_alt (by decide) (by decide)
  have hρ := pilePerm_mem_altShuffleGroup (n := 3 ^ s * t) hcyc
  have hvd := uPowPerm_mem_altShuffleGroup (n := 3 ^ s * t) (i := s + 1) hcyc
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hρ hvd) (Subgroup.inv_mem _ hρ))
    (Subgroup.inv_mem _ hvd)

private lemma cyc3_fin3_val (a : Fin 3) : (cyc3 (0 : Fin 3) 1 2 a).val = (a.val + 1) % 3 := by
  fin_cases a <;> decide

private lemma cyc3_fin3_inv_val (a : Fin 3) : ((cyc3 (0 : Fin 3) 1 2)⁻¹ a).val = (a.val + 2) % 3 := by
  have h : (cyc3 (0 : Fin 3) 1 2)⁻¹ = cyc3 0 2 1 := by ext x; fin_cases x <;> decide
  rw [h]; fin_cases a <;> decide

private lemma k3Comm_Q_step {t X xs : ℕ} (ht : 2 ≤ t) (h3 : ¬ 3 ∣ t) (hX : X < t) (hxs : xs < 3) :
    let sh : ℕ :=
      if t % 3 = 1 then (if xs = 0 then t - 1 else if xs = 1 then 1 else 0)
      else (if xs = 0 then t - 1 else if xs = 1 then 0 else 1)
    let Q₀ := 3 * X + xs
    let Q₁ := (Q₀ + 2 * t) % (3 * t)
    let Q₂ := 3 * (Q₁ / 3) + (Q₁ % 3 + 2) % 3
    let Q₃ := (Q₂ + t) % (3 * t)
    let Q₄ := 3 * (Q₃ / 3) + (Q₃ % 3 + 1) % 3
    Q₄ = 3 * ((X + sh) % t) + xs := by
  intro sh Q₀ Q₁ Q₂ Q₃ Q₄
  have hQ₀_lt : Q₀ < 3 * t := by dsimp only [Q₀]; omega
  have hQ₁_lt : Q₁ < 3 * t := Nat.mod_lt _ (by omega)
  have hQ₁_mod3 : Q₁ % 3 = (xs + 2 * t) % 3 := by
    dsimp only [Q₁, Q₀]
    rw [Nat.mod_mod_of_dvd _ ⟨t, rfl⟩]
    omega
  have hQ₂_eq : (Q₁ % 3 = 0 ∧ Q₂ = Q₁ + 2) ∨ (Q₁ % 3 ≠ 0 ∧ 1 ≤ Q₁ ∧ Q₂ = Q₁ - 1) := by
    dsimp only [Q₂]
    rcases (by omega : Q₁ % 3 = 0 ∨ Q₁ % 3 = 1 ∨ Q₁ % 3 = 2) with h | h | h
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  have hQ₃_eq :
      (Q₁ % 3 = 0 ∧ Q₃ = (Q₀ + 2) % (3 * t)) ∨
      (Q₁ % 3 ≠ 0 ∧ Q₃ = (Q₀ + 3 * t - 1) % (3 * t)) := by
    rcases hQ₂_eq with ⟨hr, hQ2⟩ | ⟨hr, hQ1_pos, hQ2⟩
    · refine Or.inl ⟨hr, ?_⟩
      dsimp only [Q₃]
      rw [hQ2]
      have h1 : (Q₁ + 2 + t) % (3 * t) = ((Q₀ + 2 * t) % (3 * t) + (2 + t)) % (3 * t) := by
        dsimp only [Q₁]; congr 1; omega
      rw [h1, Nat.mod_add_mod, show Q₀ + 2 * t + (2 + t) = (Q₀ + 2) + 3 * t by omega,
        Nat.add_mod_right]
    · refine Or.inr ⟨hr, ?_⟩
      dsimp only [Q₃]
      rw [hQ2]
      have hsub : Q₁ - 1 + t = (Q₁ + t) - 1 := by omega
      have hadd_mod : (Q₁ + t) % (3 * t) = Q₀ := by
        dsimp only [Q₁]
        rw [Nat.mod_add_mod, show Q₀ + 2 * t + t = Q₀ + 3 * t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hQ₀_lt]
      have hQ1t_cases : Q₁ + t = Q₀ ∨ Q₁ + t = Q₀ + 3 * t := by
        by_cases hlt : Q₁ + t < 3 * t
        · left; rwa [Nat.mod_eq_of_lt hlt] at hadd_mod
        · right
          have hsub3 : (Q₁ + t) % (3 * t) = Q₁ + t - 3 * t := by
            conv_lhs => rw [show Q₁ + t = (Q₁ + t - 3 * t) + 3 * t by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      rcases hQ1t_cases with heq | heq
      · rw [hsub, heq]
        rw [show Q₀ + 3 * t - 1 = (Q₀ - 1) + 3 * t by omega, Nat.add_mod_right]
      · rw [hsub, heq]
  have hQ₃_mod3 : Q₃ % 3 = (xs + 2) % 3 := by
    rcases hQ₃_eq with ⟨_, h3eq⟩ | ⟨_, h3eq⟩
    · rw [h3eq, Nat.mod_mod_of_dvd _ ⟨t, rfl⟩]; dsimp only [Q₀]; omega
    · rw [h3eq, Nat.mod_mod_of_dvd _ ⟨t, rfl⟩]; dsimp only [Q₀]; omega
  have hQ₄_eq : (xs = 0 ∧ Q₄ = Q₃ - 2) ∨ (xs ≠ 0 ∧ Q₄ = Q₃ + 1) := by
    dsimp only [Q₄]
    rcases (by omega : xs = 0 ∨ xs = 1 ∨ xs = 2) with h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have h3m : Q₃ % 3 = 2 := by rw [hQ₃_mod3, h]
      omega
    · refine Or.inr ⟨by omega, ?_⟩
      have h3m : Q₃ % 3 = 0 := by rw [hQ₃_mod3, h]
      omega
    · refine Or.inr ⟨by omega, ?_⟩
      have h3m : Q₃ % 3 = 1 := by rw [hQ₃_mod3, h]
      omega
  have hrem_t : t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hrem_t with ht1' | ht2' <;>
  rcases (by omega : xs = 0 ∨ xs = 1 ∨ xs = 2) with hxs0 | hxs1 | hxs2
  · have hsh : sh = t - 1 := by simp [sh, ht1', hxs0]
    have hQ3 : Q₃ = (3 * X + 3 * t - 1) % (3 * t) := by
      rcases hQ₃_eq with ⟨h0, _⟩ | ⟨_, h⟩
      · omega
      · simpa only [Q₀, hxs0, add_zero] using h
    have hQ4 : Q₄ = Q₃ - 2 := by rcases hQ₄_eq with ⟨_, h⟩ | ⟨hne, _⟩ <;> [exact h; omega]
    rw [hsh, hQ4, hQ3, hxs0, add_zero]
    by_cases hX0 : X = 0
    · rw [hX0, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show 3 * X + 3 * t - 1 = (3 * X - 1) + 3 * t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show X + (t - 1) = (X - 1) + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hsh : sh = 1 := by simp [sh, ht1', hxs1]
    have hQ3 : Q₃ = (3 * X + 3) % (3 * t) := by
      rcases hQ₃_eq with ⟨_, h⟩ | ⟨hne, _⟩
      · simpa only [Q₀, hxs1] using h
      · omega
    have hQ4 : Q₄ = Q₃ + 1 := by rcases hQ₄_eq with ⟨h0, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
    rw [hsh, hQ4, hQ3, hxs1]
    by_cases hXt : X = t - 1
    · rw [hXt, show 3 * (t - 1) + 3 = 3 * t by omega, Nat.mod_self,
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have hsh : sh = 0 := by simp [sh, ht1', hxs2]
    have hQ3 : Q₃ = (3 * X + 2 + 3 * t - 1) % (3 * t) := by
      rcases hQ₃_eq with ⟨h0, _⟩ | ⟨_, h⟩
      · omega
      · simpa only [Q₀, hxs2] using h
    have hQ4 : Q₄ = Q₃ + 1 := by rcases hQ₄_eq with ⟨h0, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
    rw [hsh, add_zero, Nat.mod_eq_of_lt hX, hQ4, hQ3, hxs2,
      show 3 * X + 2 + 3 * t - 1 = (3 * X + 1) + 3 * t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have hsh : sh = t - 1 := by simp [sh, ht2', hxs0]
    have hQ3 : Q₃ = (3 * X + 3 * t - 1) % (3 * t) := by
      rcases hQ₃_eq with ⟨h0, _⟩ | ⟨_, h⟩
      · omega
      · simpa only [Q₀, hxs0, add_zero] using h
    have hQ4 : Q₄ = Q₃ - 2 := by rcases hQ₄_eq with ⟨_, h⟩ | ⟨hne, _⟩ <;> [exact h; omega]
    rw [hsh, hQ4, hQ3, hxs0, add_zero]
    by_cases hX0 : X = 0
    · rw [hX0, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show 3 * X + 3 * t - 1 = (3 * X - 1) + 3 * t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show X + (t - 1) = (X - 1) + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · have hsh : sh = 0 := by simp [sh, ht2', hxs1]
    have hQ3 : Q₃ = (3 * X + 1 + 3 * t - 1) % (3 * t) := by
      rcases hQ₃_eq with ⟨h0, _⟩ | ⟨_, h⟩
      · omega
      · simpa only [Q₀, hxs1] using h
    have hQ4 : Q₄ = Q₃ + 1 := by rcases hQ₄_eq with ⟨h0, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
    rw [hsh, add_zero, Nat.mod_eq_of_lt hX, hQ4, hQ3, hxs1,
      show 3 * X + 1 + 3 * t - 1 = 3 * X + 3 * t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have hsh : sh = 1 := by simp [sh, ht2', hxs2]
    have hQ3 : Q₃ = (3 * X + 4) % (3 * t) := by
      rcases hQ₃_eq with ⟨_, h⟩ | ⟨hne, _⟩
      · simpa only [Q₀, hxs2] using h
      · omega
    have hQ4 : Q₄ = Q₃ + 1 := by rcases hQ₄_eq with ⟨h0, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
    rw [hsh, hQ4, hQ3, hxs2]
    by_cases hXt : X = t - 1
    · rw [hXt, show 3 * (t - 1) + 4 = 1 + 3 * t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

private lemma mod3_add2_add1 {a : ℕ} (ha : a < 3) : ((a + 2) % 3 + 1) % 3 = a := by omega

private lemma mod3_add1_add2 {a : ℕ} (ha : a < 3) : ((a + 1) % 3 + 2) % 3 = a := by omega

private lemma base3_shift_digit (q v s i : ℕ) (his : i < s) :
    ((v * 3 ^ s + q / 3) / 3 ^ i) % 3 = (q / 3 ^ (i + 1)) % 3 := by
  have hpow : 3 ^ s = (3 * 3 ^ (s - 1 - i)) * 3 ^ i := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h1 : v * 3 ^ s + q / 3 = q / 3 + (v * (3 * 3 ^ (s - 1 - i))) * 3 ^ i := by
    rw [hpow]; ring
  rw [h1, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) i)]
  have h2 : v * (3 * 3 ^ (s - 1 - i)) = (v * 3 ^ (s - 1 - i)) * 3 := by ring
  rw [h2, Nat.add_mul_mod_self_right, Nat.div_div_eq_div_mul, ← pow_succ']

lemma k3Comm_apply {s t : ℕ} (ht : 2 ≤ t) (h3 : ¬ (3 ∣ t))
    (x : Fin (3 * (3 ^ s * t))) :
    let q := x.val / t
    let X := x.val % t
    let xs := q / 3 ^ s
    let sh : ℕ :=
      if t % 3 = 1 then
        if xs = 0 then t - 1 else if xs = 1 then 1 else 0
      else
        if xs = 0 then t - 1 else if xs = 1 then 0 else 1
    (k3Comm s t x).val = q * t + (X + sh) % t := by
  intro q X xs sh
  have ht1 : 1 ≤ t := by omega
  have hX : X < t := Nat.mod_lt _ ht1
  have hq : q < 3 * 3 ^ s := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hxs : xs < 3 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  set B := q % 3 ^ s
  have hB : B < 3 ^ s := Nat.mod_lt _ (pow_pos (by decide : 0 < 3) s)
  -- Express `ρ`, `ρ⁻¹`, `vd`, `vd⁻¹` in terms of `(B, Q)` where `Q = 3 * X + xs ∈ [3 * t]`!
  -- Specifically, for any `y` with `B(y) = B` and `Q(y) = 3 * Y + a`:
  -- `vd` maps `Q ↦ (Q + t) % (3 * t)`, `vd⁻¹` maps `Q ↦ (Q + 2 * t) % (3 * t)`,
  -- `ρ` maps `Q ↦ 3 * Y + (a + 1) % 3`, `ρ⁻¹` maps `Q ↦ 3 * Y + (a + 2) % 3`!
  let mkPt : (Q : ℕ) → Q < 3 * t → Fin (3 * (3 ^ s * t)) := fun Q hQ =>
    ⟨((Q % 3) * 3 ^ s + B) * t + Q / 3, by
      have ha : Q % 3 < 3 := Nat.mod_lt _ (by decide)
      have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
      have hq' : (Q % 3) * 3 ^ s + B < 3 * 3 ^ s := by
        calc (Q % 3) * 3 ^ s + B < (Q % 3) * 3 ^ s + 3 ^ s := Nat.add_lt_add_left hB _
          _ = (Q % 3 + 1) * 3 ^ s := by rw [Nat.succ_mul]
          _ ≤ 3 * 3 ^ s := Nat.mul_le_mul_right _ ha
      calc ((Q % 3) * 3 ^ s + B) * t + Q / 3
          < ((Q % 3) * 3 ^ s + B) * t + t := Nat.add_lt_add_left hY _
        _ = ((Q % 3) * 3 ^ s + B + 1) * t := by rw [Nat.succ_mul]
        _ ≤ (3 * 3 ^ s) * t := Nat.mul_le_mul_right t hq'
        _ = 3 * (3 ^ s * t) := by ring⟩
  have hmk_div : ∀ Q hQ, (mkPt Q hQ).val / t = (Q % 3) * 3 ^ s + B := fun Q hQ => by
    have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
    change (((Q % 3) * 3 ^ s + B) * t + Q / 3) / t = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hY, Nat.zero_add]
  have hmk_mod : ∀ Q hQ, (mkPt Q hQ).val % t = Q / 3 := fun Q hQ => by
    have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
    change (((Q % 3) * 3 ^ s + B) * t + Q / 3) % t = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hY]
  have hmk_xs : ∀ Q hQ, ((mkPt Q hQ).val / t) / 3 ^ s = Q % 3 := fun Q hQ => by
    rw [hmk_div Q hQ, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
      Nat.div_eq_of_lt hB, Nat.zero_add]
  have hmk_B : ∀ Q hQ, ((mkPt Q hQ).val / t) % 3 ^ s = B := fun Q hQ => by
    rw [hmk_div Q hQ, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB]
  -- Action of `vd` on `mkPt Q`:
  have hvd_act : ∀ Q hQ,
      uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2) (mkPt Q hQ) =
        mkPt ((Q + t) % (3 * t)) (Nat.mod_lt _ (by omega)) := by
    intro Q hQ
    apply Fin.ext
    have h := uDPerm_apply (k := 3) (s := s) (t := t) (by decide) ht1 (cyc3 0 1 2) (mkPt Q hQ)
    dsimp only at h
    simp only [hmk_xs Q hQ, hmk_B Q hQ, hmk_mod Q hQ] at h
    have hM_eq : 3 * (Q / 3) + Q % 3 = Q := Nat.div_add_mod Q 3
    simp only [hM_eq] at h
    rw [h, cyc3_fin3_val]
    have hQ'_eq : ((Q / t + 1) % 3) * t + Q % t = (Q + t) % (3 * t) := by
      have hdiv3 : Q / t < 3 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      by_cases h2 : Q / t = 2
      · have hQeq := Nat.div_add_mod' Q t
        rw [h2] at hQeq
        rw [h2]; simp only [Nat.mod_self, zero_mul, zero_add]
        have hQt : Q + t = 3 * t + Q % t := by omega
        rw [hQt, Nat.add_mod_left,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt Q ht1) (by omega))]
      · have hlt2 : Q / t + 1 < 3 := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have hQt : Q + t = (Q / t + 1) * t + Q % t := by
          have := Nat.div_add_mod' Q t; linarith
        rw [hQt]
        symm
        apply Nat.mod_eq_of_lt
        have hrm : Q % t < t := Nat.mod_lt Q ht1
        calc (Q / t + 1) * t + Q % t < (Q / t + 1) * t + t := Nat.add_lt_add_left hrm _
          _ = (Q / t + 2) * t := by ring
          _ ≤ 3 * t := Nat.mul_le_mul_right t (by omega)
    rw [hQ'_eq]
  have hvd_inv_act : ∀ Q hQ,
      (uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2))⁻¹ (mkPt Q hQ) =
        mkPt ((Q + 2 * t) % (3 * t)) (Nat.mod_lt _ (by omega)) := by
    intro Q hQ
    apply (uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2)).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      hvd_act _ (Nat.mod_lt _ (by omega))]
    have hQ' : ((Q + 2 * t) % (3 * t) + t) % (3 * t) = Q := by
      rw [Nat.mod_add_mod, show Q + 2 * t + t = Q + 3 * t by ring, Nat.add_mod_right,
        Nat.mod_eq_of_lt hQ]
    exact Fin.ext (by dsimp [mkPt]; rw [hQ'])
  have hρ_act : ∀ Q hQ,
      pilePerm 3 (3 ^ s * t) (cyc3 0 1 2) (mkPt Q hQ) =
        mkPt (3 * (Q / 3) + (Q % 3 + 1) % 3) (by
          have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
          have hm : (Q % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
          omega) := by
    intro Q hQ
    apply Fin.ext
    have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
    have hrem : B * t + Q / 3 < 3 ^ s * t := by
      calc B * t + Q / 3 < B * t + t := Nat.add_lt_add_left hY _
        _ = (B + 1) * t := by rw [Nat.succ_mul]
        _ ≤ 3 ^ s * t := Nat.mul_le_mul_right t hB
    have hfin : mkPt Q hQ = ⟨(B * t + Q / 3) + (Q % 3) * (3 ^ s * t),
        add_mul_lt_deck hrem (Nat.mod_lt _ (by decide))⟩ := Fin.ext (by dsimp [mkPt]; ring)
    rw [hfin, pilePerm_apply_coord 3 (3 ^ s * t) (cyc3 0 1 2) hrem (Nat.mod_lt _ (by decide)),
      cyc3_fin3_val]
    have hm : (Q % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    change _ = (((3 * (Q / 3) + (Q % 3 + 1) % 3) % 3) * 3 ^ s + B) * t +
      (3 * (Q / 3) + (Q % 3 + 1) % 3) / 3
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm,
      Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hm, add_zero]
    ring
  have hρ_inv_act : ∀ Q hQ,
      (pilePerm 3 (3 ^ s * t) (cyc3 0 1 2))⁻¹ (mkPt Q hQ) =
        mkPt (3 * (Q / 3) + (Q % 3 + 2) % 3) (by
          have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ
          have hm : (Q % 3 + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
          omega) := by
    intro Q hQ
    apply (pilePerm 3 (3 ^ s * t) (cyc3 0 1 2)).injective
    have hm : (Q % 3 + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hQ2_lt : 3 * (Q / 3) + (Q % 3 + 2) % 3 < 3 * t := by
      have hY : Q / 3 < t := Nat.div_lt_of_lt_mul hQ; omega
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hρ_act _ hQ2_lt]
    have hQ' : 3 * ((3 * (Q / 3) + (Q % 3 + 2) % 3) / 3) +
        ((3 * (Q / 3) + (Q % 3 + 2) % 3) % 3 + 1) % 3 = Q := by
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hm, add_zero,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm, Nat.mod_add_mod,
        show Q % 3 + 2 + 1 = Q % 3 + 3 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    exact Fin.ext (by dsimp [mkPt]; rw [hQ'])
  -- Now trace `x = mkPt (3 * X + xs)` through `vd⁻¹`, `ρ⁻¹`, `vd`, `ρ`:
  set Q₀ := 3 * X + xs
  have hQ₀ : Q₀ < 3 * t := by omega
  have hx_mk : x = mkPt Q₀ hQ₀ := by
    apply Fin.ext
    change x.val = (((3 * X + xs) % 3) * 3 ^ s + B) * t + (3 * X + xs) / 3
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hxs,
      Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hxs, add_zero]
    have hq_eq : xs * 3 ^ s + B = q := Nat.div_add_mod' q (3 ^ s)
    rw [hq_eq]; exact (Nat.div_add_mod' x.val t).symm
  change (pilePerm 3 (3 ^ s * t) (cyc3 0 1 2)
    (uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2)
      ((pilePerm 3 (3 ^ s * t) (cyc3 0 1 2))⁻¹
        ((uPowPerm 3 (3 ^ s * t) (s + 1) (cyc3 0 1 2))⁻¹ x)))).val = _
  set Q₁ := (Q₀ + 2 * t) % (3 * t)
  have hQ₁ : Q₁ < 3 * t := Nat.mod_lt _ (by omega)
  set Q₂ := 3 * (Q₁ / 3) + (Q₁ % 3 + 2) % 3
  have hQ₂ : Q₂ < 3 * t := by
    have h1 : Q₁ / 3 < t := Nat.div_lt_of_lt_mul hQ₁
    have h2 : (Q₁ % 3 + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  set Q₃ := (Q₂ + t) % (3 * t)
  have hQ₃ : Q₃ < 3 * t := Nat.mod_lt _ (by omega)
  set Q₄ := 3 * (Q₃ / 3) + (Q₃ % 3 + 1) % 3
  rw [hx_mk, hvd_inv_act Q₀ hQ₀, hρ_inv_act Q₁ hQ₁, hvd_act Q₂ hQ₂, hρ_act Q₃ hQ₃]
  have hQ₄_eq : Q₄ = 3 * ((X + sh) % t) + xs := k3Comm_Q_step ht h3 hX hxs
  change ((Q₄ % 3) * 3 ^ s + B) * t + Q₄ / 3 = q * t + (X + sh) % t
  rw [hQ₄_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hxs,
    Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hxs, add_zero]
  have hq_eq : xs * 3 ^ s + B = q := Nat.div_add_mod' q (3 ^ s)
  rw [hq_eq]

/-- **Theorem 6.2**: `Sh(A_3, n)` is 2-transitive whenever `n` is not a power of `3`. -/
theorem altShuffleGroup_isTwoTrans_k3 {s t : ℕ} (ht : 2 ≤ t) (h3 : ¬ (3 ∣ t)) :
    IsTwoTrans (altShuffleGroup 3 (3 ^ s * t)) := by
  have ht1 : 1 ≤ t := by omega
  have hn1 : 1 ≤ 3 ^ s * t := Nat.mul_pos (pow_pos (by decide) s) ht1
  let σ := standardShuffle 3 (3 ^ s * t)
  let ρ := pilePerm 3 (3 ^ s * t) (cyc3 0 1 2)
  let c := k3Comm s t
  let c0 := if t % 3 = 1 then ρ * c * ρ⁻¹ else ρ⁻¹ * c * ρ
  have hcyc : cyc3 (0 : Fin 3) 1 2 ∈ alternatingGroup (Fin 3) := cyc3_mem_alt (by decide) (by decide)
  have hρ_mem : ρ ∈ altShuffleGroup 3 (3 ^ s * t) := pilePerm_mem_altShuffleGroup hcyc
  have hc0_mem : c0 ∈ altShuffleGroup 3 (3 ^ s * t) := by
    dsimp only [c0]
    split_ifs
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hρ_mem (k3Comm_mem s t)) (Subgroup.inv_mem _ hρ_mem)
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hρ_mem) (k3Comm_mem s t)) hρ_mem
  -- Exact action of `c0`: fixes pile `0`, shifts `X` by `±1 (mod t)` on piles `1` and `2`!
  have hc0_act : ∀ x : Fin (3 * (3 ^ s * t)),
      let q := x.val / t
      let X := x.val % t
      let xs := q / 3 ^ s
      let sh : ℕ :=
        if xs = 0 then 0
        else if t % 3 = 1 then (if xs = 1 then t - 1 else 1)
        else (if xs = 1 then 1 else t - 1)
      (c0 x).val = q * t + (X + sh) % t := by
    intro x q X xs sh
    have hX : X < t := Nat.mod_lt _ ht1
    have hq : q < 3 * 3 ^ s := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
    have hxs : xs < 3 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    set B := q % 3 ^ s
    have hB : B < 3 ^ s := Nat.mod_lt _ (pow_pos (by decide : 0 < 3) s)
    have hrem : B * t + X < 3 ^ s * t := by
      calc B * t + X < B * t + t := Nat.add_lt_add_left hX _
        _ = (B + 1) * t := by rw [Nat.succ_mul]
        _ ≤ 3 ^ s * t := Nat.mul_le_mul_right t hB
    have hq_split : q = xs * 3 ^ s + B := (Nat.div_add_mod' q (3 ^ s)).symm
    have hρ_val : ∀ (a : ℕ) (ha : a < 3) (Y : ℕ) (hY : Y < t)
        (h : (a * 3 ^ s + B) * t + Y < 3 * (3 ^ s * t)),
        (ρ ⟨(a * 3 ^ s + B) * t + Y, h⟩).val = (((a + 1) % 3) * 3 ^ s + B) * t + Y := by
      intro a ha Y hY h
      have hr : B * t + Y < 3 ^ s * t := by
        calc B * t + Y < B * t + t := Nat.add_lt_add_left hY _
          _ = (B + 1) * t := by rw [Nat.succ_mul]
          _ ≤ 3 ^ s * t := Nat.mul_le_mul_right t hB
      have hfin : (⟨(a * 3 ^ s + B) * t + Y, h⟩ : Fin (3 * (3 ^ s * t))) =
          ⟨(B * t + Y) + a * (3 ^ s * t), add_mul_lt_deck hr ha⟩ := Fin.ext (by ring)
      rw [hfin, pilePerm_apply_coord 3 (3 ^ s * t) (cyc3 0 1 2) hr ha, cyc3_fin3_val]; ring
    have hρi_val : ∀ (a : ℕ) (ha : a < 3) (Y : ℕ) (hY : Y < t)
        (h : (a * 3 ^ s + B) * t + Y < 3 * (3 ^ s * t)),
        (ρ⁻¹ ⟨(a * 3 ^ s + B) * t + Y, h⟩).val = (((a + 2) % 3) * 3 ^ s + B) * t + Y := by
      intro a ha Y hY h
      have hlt : (((a + 2) % 3) * 3 ^ s + B) * t + Y < 3 * (3 ^ s * t) := by
        have hm : (a + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
        have hq' : ((a + 2) % 3) * 3 ^ s + B < 3 * 3 ^ s := by
          calc ((a + 2) % 3) * 3 ^ s + B < ((a + 2) % 3) * 3 ^ s + 3 ^ s := Nat.add_lt_add_left hB _
            _ = ((a + 2) % 3 + 1) * 3 ^ s := by rw [Nat.succ_mul]
            _ ≤ 3 * 3 ^ s := Nat.mul_le_mul_right _ hm
        calc (((a + 2) % 3) * 3 ^ s + B) * t + Y < (((a + 2) % 3) * 3 ^ s + B) * t + t := Nat.add_lt_add_left hY _
          _ = (((a + 2) % 3) * 3 ^ s + B + 1) * t := by rw [Nat.succ_mul]
          _ ≤ (3 * 3 ^ s) * t := Nat.mul_le_mul_right t hq'
          _ = 3 * (3 ^ s * t) := by ring
      suffices h_eq : ρ⁻¹ ⟨(a * 3 ^ s + B) * t + Y, h⟩ =
          ⟨(((a + 2) % 3) * 3 ^ s + B) * t + Y, hlt⟩ by exact congrArg Fin.val h_eq
      apply ρ.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      apply Fin.ext; rw [hρ_val _ (Nat.mod_lt _ (by decide)) Y hY]
      have : ((a + 2) % 3 + 1) % 3 = a := by omega
      rw [this]
    have hx_eq : x = ⟨(xs * 3 ^ s + B) * t + X, by
        rw [← hq_split, Nat.div_add_mod']; exact x.isLt⟩ := by
      apply Fin.ext; dsimp; rw [← hq_split, Nat.div_add_mod']
    dsimp only [c0]
    by_cases ht1' : t % 3 = 1
    · simp only [ht1', ↓reduceIte]
      change (ρ (c (ρ⁻¹ x))).val = _
      have h1 : (ρ⁻¹ x).val = (((xs + 2) % 3) * 3 ^ s + B) * t + X := by
        rw [hx_eq]; exact hρi_val xs hxs X hX _
      have h2 := k3Comm_apply ht h3 (ρ⁻¹ x)
      have hdiv1 : (ρ⁻¹ x).val / t = ((xs + 2) % 3) * 3 ^ s + B := by
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hX, Nat.zero_add]
      have hmod1 : (ρ⁻¹ x).val % t = X := by
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
      have hxs1 : ((ρ⁻¹ x).val / t) / 3 ^ s = (xs + 2) % 3 := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
          Nat.div_eq_of_lt hB, Nat.zero_add]
      dsimp only at h2
      rw [hxs1, hdiv1, hmod1] at h2
      have hfin2 : c (ρ⁻¹ x) = ⟨(((xs + 2) % 3) * 3 ^ s + B) * t +
          (X + if t % 3 = 1 then if (xs + 2) % 3 = 0 then t - 1 else if (xs + 2) % 3 = 1 then 1 else 0
               else if (xs + 2) % 3 = 0 then t - 1 else if (xs + 2) % 3 = 1 then 0 else 1) % t,
          by rw [← h2]; exact (c (ρ⁻¹ x)).isLt⟩ := Fin.ext h2
      rw [hfin2, hρ_val _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ ht1)]
      have hback : ((xs + 2) % 3 + 1) % 3 = xs := mod3_add2_add1 hxs
      rw [hback, ← hq_split]
      congr 2; congr 1
      rcases (by omega : xs = 0 ∨ xs = 1 ∨ xs = 2) with h | h | h <;> simp [sh, ht1', h]
    · simp only [ht1', ↓reduceIte]
      change (ρ⁻¹ (c (ρ x))).val = _
      have h1 : (ρ x).val = (((xs + 1) % 3) * 3 ^ s + B) * t + X := by
        rw [hx_eq]; exact hρ_val xs hxs X hX _
      have h2 := k3Comm_apply ht h3 (ρ x)
      have hdiv1 : (ρ x).val / t = ((xs + 1) % 3) * 3 ^ s + B := by
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hX, Nat.zero_add]
      have hmod1 : (ρ x).val % t = X := by
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
      have hxs1 : ((ρ x).val / t) / 3 ^ s = (xs + 1) % 3 := by
        rw [hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
          Nat.div_eq_of_lt hB, Nat.zero_add]
      dsimp only at h2
      rw [hxs1, hdiv1, hmod1] at h2
      have hfin2 : c (ρ x) = ⟨(((xs + 1) % 3) * 3 ^ s + B) * t +
          (X + if t % 3 = 1 then if (xs + 1) % 3 = 0 then t - 1 else if (xs + 1) % 3 = 1 then 1 else 0
               else if (xs + 1) % 3 = 0 then t - 1 else if (xs + 1) % 3 = 1 then 0 else 1) % t,
          by rw [← h2]; exact (c (ρ x)).isLt⟩ := Fin.ext h2
      rw [hfin2, hρi_val _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ ht1)]
      have hback : ((xs + 1) % 3 + 2) % 3 = xs := mod3_add1_add2 hxs
      rw [hback, ← hq_split]
      congr 2; congr 1
      rcases (by omega : xs = 0 ∨ xs = 1 ∨ xs = 2) with h | h | h <;> simp [sh, ht1', h]
  -- Define `H = ⟨σ, c0⟩ ≤ G₀`:
  let H : Subgroup (Equiv.Perm (Fin (3 * (3 ^ s * t)))) := Subgroup.closure {σ, c0}
  have hHG : H ≤ altShuffleGroup 3 (3 ^ s * t) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact standardShuffle_mem_altShuffleGroup _ _
    · exact hc0_mem
  let p0 : Fin (3 * (3 ^ s * t)) := ⟨0, by omega⟩
  have hfix : ∀ h ∈ H, h p0 = p0 := by
    intro h hh
    have hle : H ≤ MulAction.stabilizer (Equiv.Perm (Fin (3 * (3 ^ s * t)))) p0 := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · apply Fin.ext; change (0 % (3 ^ s * t)) * 3 + 0 / (3 ^ s * t) = 0; simp
      · apply Fin.ext
        have h0 := hc0_act p0
        simpa [p0] using h0
    exact hle hh
  -- Transitivity of `⟨c0⟩` on every X-fiber with `xs ∈ {1, 2}`:
  have hc0_pow : ∀ (m : ℕ) (x : Fin (3 * (3 ^ s * t))),
      let q := x.val / t
      let X := x.val % t
      let xs := q / 3 ^ s
      let sh : ℕ :=
        if xs = 0 then 0
        else if t % 3 = 1 then (if xs = 1 then t - 1 else 1)
        else (if xs = 1 then 1 else t - 1)
      ((c0 ^ m) x).val = q * t + (X + m * sh) % t := by
    intro m
    induction m with
    | zero =>
      intro x; simp only [pow_zero, Equiv.Perm.coe_one, id_eq, zero_mul, add_zero]
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ ht1), Nat.div_add_mod']
    | succ m ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hc0_act, ih]
      let sh_x : ℕ := if x.val / t / 3 ^ s = 0 then 0
        else if t % 3 = 1 then if x.val / t / 3 ^ s = 1 then t - 1 else 1
        else if x.val / t / 3 ^ s = 1 then 1 else t - 1
      have hX_lt : (x.val % t + m * sh_x) % t < t := Nat.mod_lt _ ht1
      have hdiv : ((x.val / t) * t + (x.val % t + m * sh_x) % t) / t = x.val / t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hX_lt, Nat.zero_add]
      have hmod : ((x.val / t) * t + (x.val % t + m * sh_x) % t) % t =
          (x.val % t + m * sh_x) % t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX_lt]
      dsimp only
      change (x.val / t * t + (x.val % t + m * sh_x) % t) / t * t +
        ((x.val / t * t + (x.val % t + m * sh_x) % t) % t +
          (if (x.val / t * t + (x.val % t + m * sh_x) % t) / t / 3 ^ s = 0 then 0
           else if t % 3 = 1 then if (x.val / t * t + (x.val % t + m * sh_x) % t) / t / 3 ^ s = 1 then t - 1 else 1
           else if (x.val / t * t + (x.val % t + m * sh_x) % t) / t / 3 ^ s = 1 then 1 else t - 1)) % t =
        x.val / t * t + (x.val % t + (m + 1) * sh_x) % t
      rw [hdiv, hmod, Nat.mod_add_mod]
      congr 2; ring
  have hfiber : ∀ (x : Fin (3 * (3 ^ s * t))) (X' : ℕ),
      1 ≤ (x.val / t) / 3 ^ s → X' < t →
      ∃ h ∈ H, (h x).val = (x.val / t) * t + X' := by
    intro x X' hxs1 hX'
    set X := x.val % t
    have hX : X < t := Nat.mod_lt _ ht1
    set xs := (x.val / t) / 3 ^ s
    have hxs_ne0 : xs ≠ 0 := by omega
    set sh : ℕ :=
      if xs = 0 then 0
      else if t % 3 = 1 then (if xs = 1 then t - 1 else 1)
      else (if xs = 1 then 1 else t - 1)
    have hsh_cases : sh = 1 ∨ sh = t - 1 := by
      dsimp only [sh]; simp only [hxs_ne0, ↓reduceIte]; split_ifs <;> simp
    have hc0H : c0 ∈ H := Subgroup.subset_closure (by simp)
    rcases hsh_cases with hsh1 | hshm1
    · refine ⟨c0 ^ ((X' + t - X) % t), H.pow_mem hc0H _, ?_⟩
      rw [hc0_pow]
      change (x.val / t) * t + (X + ((X' + t - X) % t) * sh) % t = _
      rw [hsh1, mul_one, Nat.add_mod_mod, show X + (X' + t - X) = X' + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hX']
    · refine ⟨c0 ^ ((X + t - X') % t), H.pow_mem hc0H _, ?_⟩
      rw [hc0_pow]
      change (x.val / t) * t + (X + ((X + t - X') % t) * sh) % t = _
      rw [hshm1]
      set m := (X + t - X') % t
      have hm_lt : m < t := Nat.mod_lt _ ht1
      have hcong : (X + m * (t - 1)) % t = X' := by
        have h1 : X + m * (t - 1) + m = X + m * t := by
          have : m * (t - 1) + m = m * t := by
            calc m * (t - 1) + m = m * (t - 1 + 1) := by ring
              _ = m * t := by rw [Nat.sub_add_cancel ht1]
          linarith
        have h2 : (X' + m) % t = X := by
          dsimp only [m]; rw [Nat.add_mod_mod, show X' + (X + t - X') = X + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hX]
        -- Since `(X + m * (t - 1) + m) % t = X = (X' + m) % t`, cancel `+ m` mod `t`!
        have h3 : (X + m * (t - 1) + m) % t = (X' + m) % t := by
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX, h2]
        have h4 : ((X + m * (t - 1)) % t + m) % t = (X' + m) % t := by
          rw [Nat.mod_add_mod]; exact h3
        set r := (X + m * (t - 1)) % t
        have hr_lt : r < t := Nat.mod_lt _ ht1
        by_cases h1' : r + m < t <;> by_cases h2' : X' + m < t
        · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h4; omega
        · rw [Nat.mod_eq_of_lt h1', show X' + m = (X' + m - t) + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4; omega
        · rw [show r + m = (r + m - t) + t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2'] at h4; omega
        · rw [show r + m = (r + m - t) + t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), show X' + m = (X' + m - t) + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4; omega
      rw [hcong]
  -- Step 1: Reach pile `{1, 2}` from any `x ≠ 0` by applying `σ`:
  have hreach_high : ∀ x : Fin (3 * (3 ^ s * t)), x ≠ p0 →
      ∃ h ∈ H, 1 ≤ ((h x).val / t) / 3 ^ s := by
    intro x hx
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx (Fin.ext h0)
    -- Strong induction on `3 * n - x.val`:
    suffices ∀ m (y : Fin (3 * (3 ^ s * t))), 0 < y.val → 3 * (3 ^ s * t) - y.val ≤ m →
        ∃ h ∈ H, 1 ≤ ((h y).val / t) / 3 ^ s by
      exact this (3 * (3 ^ s * t) - x.val) x hpos le_rfl
    intro m
    induction m with
    | zero => intro y _ hm; omega
    | succ m ih =>
      intro y hy hm
      by_cases hge : 3 ^ s * t ≤ y.val
      · refine ⟨1, H.one_mem, ?_⟩
        simp only [Equiv.Perm.coe_one, id_eq]
        have hdiv1 : 3 ^ s ≤ y.val / t := by
          have := Nat.div_le_div_right (c := t) hge
          rwa [Nat.mul_div_cancel _ ht1] at this
        have hdiv2 := Nat.div_le_div_right (c := 3 ^ s) hdiv1
        rwa [Nat.div_self (pow_pos (by decide : 0 < 3) s)] at hdiv2
      · have hlt : y.val < 3 ^ s * t := by omega
        have hσy : (σ y).val = y.val * 3 := by
          change (y.val % (3 ^ s * t)) * 3 + y.val / (3 ^ s * t) = y.val * 3
          rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, add_zero]
        have hσ_pos : 0 < (σ y).val := by omega
        have hσ_dec : 3 * (3 ^ s * t) - (σ y).val ≤ m := by omega
        obtain ⟨h, hh, hdone⟩ := ih (σ y) hσ_pos hσ_dec
        refine ⟨h * σ, H.mul_mem hh (Subgroup.subset_closure (by simp)), hdone⟩
  -- Step 2: Single digit shift step from any `x` with `xs ≥ 1`:
  have hshift_step : ∀ x : Fin (3 * (3 ^ s * t)), 1 ≤ (x.val / t) / 3 ^ s →
      let q := x.val / t
      let v : ℕ := if q % 3 = 0 then 1 else 2
      ∃ h ∈ H, ((h x).val / t) = v * 3 ^ s + q / 3 := by
    intro x hxs1 q v
    let j : ℕ := if q % 3 = 0 then 1 else if q % 3 = 1 then (if t % 3 = 1 then 1 else 0) else t - 1
    have hj_lt : j < t := by dsimp only [j]; split_ifs <;> omega
    obtain ⟨h₁, hh₁, hh₁_val⟩ := hfiber x j hxs1 hj_lt
    refine ⟨σ⁻¹ * h₁, H.mul_mem (H.inv_mem (Subgroup.subset_closure (by simp))) hh₁, ?_⟩
    rw [Equiv.Perm.mul_apply]
    have hsym := standardShuffle_symm_apply_residual (k := 3) (s := s) (t := t) (by decide) ht1 (h₁ x)
    dsimp only at hsym
    have hd1 : (h₁ x).val / t = q := by
      rw [hh₁_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hj_lt, Nat.zero_add]
    have hm1 : (h₁ x).val % t = j := by
      rw [hh₁_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
    rw [hd1, hm1] at hsym
    have hv_eq : ((q % 3) * t + j) % 3 = v := by
      have h3r : t % 3 = 1 ∨ t % 3 = 2 := by omega
      have hqm : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqm with hq0 | hq1 | hq2
      · simp [j, v, hq0]
      · rcases h3r with hr1 | hr2
        · simp only [j, v, hq1, hr1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega
        · simp only [j, v, hq1, hr2, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega
      · simp only [j, v, hq2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega
    have hX'_lt : ((q % 3) * t + j) / 3 < t := by
      have hq3 : q % 3 < 3 := Nat.mod_lt _ (by decide)
      have : (q % 3) * t + j < 3 * t := by
        calc (q % 3) * t + j < (q % 3) * t + t := Nat.add_lt_add_left hj_lt _
          _ = (q % 3 + 1) * t := by rw [Nat.succ_mul]
          _ ≤ 3 * t := Nat.mul_le_mul_right t hq3
      exact Nat.div_lt_of_lt_mul this
    rw [hsym, hv_eq, Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hX'_lt, Nat.zero_add]
  -- Step 3a: After `r ≤ s + 1` steps, the top `r` base-3 digits of `q` are all in `{1, 2}`:
  have hall_pos_digits : ∀ (r : ℕ), r ≤ s + 1 → ∀ x : Fin (3 * (3 ^ s * t)),
      1 ≤ (x.val / t) / 3 ^ s →
      ∃ h ∈ H, 1 ≤ ((h x).val / t) / 3 ^ s ∧
        ∀ i : ℕ, s + 1 - r ≤ i → i ≤ s → 1 ≤ (((h x).val / t) / 3 ^ i) % 3 := by
    intro r
    induction r with
    | zero =>
      intro _ x hxs1
      exact ⟨1, H.one_mem, hxs1, fun i hi1 hi2 => by omega⟩
    | succ r ih =>
      intro hr x hxs1
      obtain ⟨h₁, hh₁, hxs1', htop⟩ := ih (by omega) x hxs1
      obtain ⟨h₂, hh₂, hq2⟩ := hshift_step (h₁ x) hxs1'
      set q₁ := (h₁ x).val / t
      set v₁ : ℕ := if q₁ % 3 = 0 then 1 else 2
      have hv₁ : 1 ≤ v₁ ∧ v₁ < 3 := by dsimp [v₁]; split_ifs <;> omega
      have hq₁_lt : q₁ < 3 * 3 ^ s :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (h₁ x).isLt (by ring))
      have hdiv3_lt : q₁ / 3 < 3 ^ s := Nat.div_lt_of_lt_mul hq₁_lt
      refine ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, ?_, fun i hi1 hi2 => ?_⟩
      · rw [Equiv.Perm.mul_apply, hq2, Nat.add_comm,
          Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
          Nat.div_eq_of_lt hdiv3_lt, Nat.zero_add]
        exact hv₁.1
      · rw [Equiv.Perm.mul_apply, hq2]
        by_cases his : i = s
        · rw [his, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
            Nat.div_eq_of_lt hdiv3_lt, Nat.zero_add, Nat.mod_eq_of_lt hv₁.2]
          exact hv₁.1
        · rw [base3_shift_digit q₁ v₁ s i (by omega)]
          exact htop (i + 1) (by omega) (by omega)
  -- Step 3b: Starting with all digits in `{1, 2}`, after `r ≤ s + 1` steps, top `r` digits are `2` and all digits stay `≥ 1`:
  have hall_two_digits : ∀ (r : ℕ), r ≤ s + 1 → ∀ x : Fin (3 * (3 ^ s * t)),
      (∀ i : ℕ, i ≤ s → 1 ≤ ((x.val / t) / 3 ^ i) % 3) →
      ∃ h ∈ H,
        (∀ i : ℕ, i ≤ s → 1 ≤ (((h x).val / t) / 3 ^ i) % 3) ∧
        (∀ i : ℕ, s + 1 - r ≤ i → i ≤ s → (((h x).val / t) / 3 ^ i) % 3 = 2) := by
    intro r
    induction r with
    | zero =>
      intro _ x hall
      exact ⟨1, H.one_mem, hall, fun i hi1 hi2 => by omega⟩
    | succ r ih =>
      intro hr x hall
      obtain ⟨h₁, hh₁, hall1, htwo1⟩ := ih (by omega) x hall
      have hxs1' : 1 ≤ ((h₁ x).val / t) / 3 ^ s := by
        have h := hall1 s le_rfl
        have hq : (h₁ x).val / t < 3 * 3 ^ s :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (h₁ x).isLt (by ring))
        have hdiv3 : ((h₁ x).val / t) / 3 ^ s < 3 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
        rwa [Nat.mod_eq_of_lt hdiv3] at h
      obtain ⟨h₂, hh₂, hq2⟩ := hshift_step (h₁ x) hxs1'
      have hq₁_mod0 : ((h₁ x).val / t) % 3 ≠ 0 := by
        have := hall1 0 (Nat.zero_le s); simp at this; omega
      have hv_eq2 : (if ((h₁ x).val / t) % 3 = 0 then 1 else 2) = 2 := by
        simp only [hq₁_mod0, ↓reduceIte]
      rw [hv_eq2] at hq2
      refine ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, ?_, ?_⟩
      · intro i hi
        rw [Equiv.Perm.mul_apply, hq2]
        have hq₁_lt : (h₁ x).val / t < 3 * 3 ^ s :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (h₁ x).isLt (by ring))
        have hdiv3_lt : ((h₁ x).val / t) / 3 < 3 ^ s := Nat.div_lt_of_lt_mul hq₁_lt
        by_cases his : i = s
        · rw [his, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
            Nat.div_eq_of_lt hdiv3_lt, Nat.zero_add]; decide
        · rw [base3_shift_digit _ 2 s i (by omega)]
          exact hall1 (i + 1) (by omega)
      · intro i hi1 hi2
        rw [Equiv.Perm.mul_apply, hq2]
        have hq₁_lt : (h₁ x).val / t < 3 * 3 ^ s :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (h₁ x).isLt (by ring))
        have hdiv3_lt : ((h₁ x).val / t) / 3 < 3 ^ s := Nat.div_lt_of_lt_mul hq₁_lt
        by_cases his : i = s
        · rw [his, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 3) s),
            Nat.div_eq_of_lt hdiv3_lt, Nat.zero_add]
        · rw [base3_shift_digit _ 2 s i (by omega)]
          exact htwo1 (i + 1) (by omega) (by omega)
  -- Assemble `htrans` to `z* = (3^(s+1) - 1) * t`:
  let zstar : Fin (3 * (3 ^ s * t)) := ⟨(3 ^ (s + 1) - 1) * t, by
    have h1 : 1 ≤ 3 ^ (s + 1) := pow_pos (by decide : 0 < 3) _
    calc (3 ^ (s + 1) - 1) * t < 3 ^ (s + 1) * t := Nat.mul_lt_mul_of_pos_right (by omega) ht1
      _ = 3 * (3 ^ s * t) := by rw [pow_succ', mul_assoc]⟩
  have hzstar_ne : zstar ≠ p0 := by
    intro h
    have hv := congrArg Fin.val h; dsimp [zstar, p0] at hv
    have : 2 ≤ 3 ^ (s + 1) - 1 := by
      have : 3 ≤ 3 ^ (s + 1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_right 3 (pow_pos (by decide : 0 < 3) s)
      omega
    have : 0 < (3 ^ (s + 1) - 1) * t := Nat.mul_pos (by omega) ht1
    omega
  have hall_eq_max : ∀ q : ℕ, q < 3 ^ (s + 1) →
      (∀ i : ℕ, i ≤ s → (q / 3 ^ i) % 3 = 2) → q = 3 ^ (s + 1) - 1 := by
    suffices ∀ m q, q < 3 ^ m → (∀ i, i < m → (q / 3 ^ i) % 3 = 2) → q = 3 ^ m - 1 by
      intro q hq hdig; exact this (s + 1) q hq (fun i hi => hdig i (by omega))
    intro m
    induction m with
    | zero => intro q hq _; simp at hq ⊢; omega
    | succ m ih =>
      intro q hq hdig
      have h0 : q % 3 = 2 := by simpa using hdig 0 (Nat.zero_lt_succ m)
      have hdiv_lt : q / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hq)
      have hdiv_eq : q / 3 = 3 ^ m - 1 := ih (q / 3) hdiv_lt fun i hi => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hdig (i + 1) (by omega)
      have h1 : 1 ≤ 3 ^ m := pow_pos (by decide : 0 < 3) m
      have hq_eq : q = 3 * (q / 3) + q % 3 := (Nat.div_add_mod q 3).symm
      rw [hq_eq, hdiv_eq, h0, pow_succ']
      omega
  apply isTwoTrans_of_pointStab_transitive hHG p0 zstar hzstar_ne hfix
  · intro x hx
    obtain ⟨h₁, hh₁, hxs1⟩ := hreach_high x hx
    obtain ⟨h₂, hh₂, _, hall1⟩ := hall_pos_digits (s + 1) le_rfl (h₁ x) hxs1
    obtain ⟨h₃, hh₃, hall2, htwo⟩ := hall_two_digits (s + 1) le_rfl (h₂ (h₁ x)) (fun i hi => hall1 i (by omega) hi)
    have hq_max : (h₃ (h₂ (h₁ x))).val / t = 3 ^ (s + 1) - 1 := by
      have hqlt : (h₃ (h₂ (h₁ x))).val / t < 3 ^ (s + 1) :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (h₃ (h₂ (h₁ x))).isLt (by rw [pow_succ']; ring))
      exact hall_eq_max _ hqlt (fun i hi => htwo i (by omega) hi)
    have hxs_max : 1 ≤ ((h₃ (h₂ (h₁ x))).val / t) / 3 ^ s := by
      rw [hq_max]
      have h1 : 1 ≤ 3 ^ s := pow_pos (by decide : 0 < 3) s
      have hge : 2 * 3 ^ s ≤ 3 ^ (s + 1) - 1 := by rw [pow_succ']; omega
      have hdiv := Nat.div_le_div_right (c := 3 ^ s) hge
      rw [Nat.mul_div_cancel _ h1] at hdiv; omega
    obtain ⟨h₄, hh₄, hval4⟩ := hfiber (h₃ (h₂ (h₁ x))) 0 hxs_max ht1
    refine ⟨h₄ * h₃ * h₂ * h₁, H.mul_mem (H.mul_mem (H.mul_mem hh₄ hh₃) hh₂) hh₁, ?_⟩
    apply Fin.ext
    simp only [Equiv.Perm.mul_apply]
    rw [hval4, hq_max, add_zero]
  · refine ⟨ρ, hρ_mem, ?_⟩
    intro hfix0
    have hv := congrArg Fin.val hfix0
    have h0 : (ρ p0).val = 3 ^ s * t := by
      have hfin : p0 = ⟨0 + 0 * (3 ^ s * t), add_mul_lt_deck hn1 (by decide : 0 < 3)⟩ := Fin.ext (by simp [p0])
      rw [hfin, pilePerm_apply_coord 3 (3 ^ s * t) (cyc3 0 1 2) hn1 (by decide : 0 < 3), cyc3_fin3_val]
      simp
    rw [h0] at hv
    dsimp [p0] at hv
    omega

end TwoTransK3

end XiaZhang2304
