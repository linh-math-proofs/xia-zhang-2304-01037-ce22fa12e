module

public import Defs
public import PowerAndAffine
public import FiniteCases
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# Solution: Complete Classification of Alternating Shuffle Groups `Sh(A_k, n)`

Top-level assembly proving **Conjecture 5.2** of Xia, Zhang, Zhang, and Zhu (*A complete
classification of shuffle groups*, Forum of Mathematics, Sigma 12 (2024), e104; `arXiv:2304.01037`)
for all integers `k ≥ 3` and `n ≥ 1`, using only standard Lean axioms (zero CFSG).

## Proof Architecture (mirroring the paper)
- **`Basic`**: Coordinate identities for `σ` and `ρ_τ`, the modular shuffle identity
  `(kn - 1)^σ = kn - 1` and `x^σ ≡ kx (mod kn - 1)` (Section 3, eq. (1)), the `k^d`-array
  transpose (Proposition 3.1), and generator parity / index-2 dichotomy (Lemma 1.1).
- **`PowerAndAffine`**:
  - **Part (a)** (`altShuffleGroup_power_isomorphic`, Section 1.1): `kn = k^m ⇒ Sh(A_k, n) ≅ A_k ≀ C_m`.
  - **Part (b)** (`altShuffleGroup_four_affine_isomorphic`, Section 2, Theorem 2.1):
    `k = 4, 4n = 2^m` (`m` odd) `⇒ Sh(A_4, n) ≅ AGL(m, 2)` via the 5-syllable basis swap `S_{0,1}`
    and 1-step transvection `T_{0,1}`.
- **`TwoTransitive`** & **`UniversalTwoTrans`**:
  - **Theorem 4.2** (`generalisedShuffleGroup_isTwoTrans_ge4`): case-free Universal 2-Transitivity
    for every `k ≥ 4`, every 2-transitive pile group `P ≤ Sym(Fin k)`, and every non-power `n`.
  - **Theorem 6.2** (`altShuffleGroup_isTwoTrans_k3`): 2-transitivity for `k = 3` via the
    controlled commutator `c` (Proposition 6.1).
- **`Bochert`**, **`SmallSupport`**, & **`FiniteCases`**:
  - Elementary zero-CFSG Bochert `N/4` recognition theorem, infinite-family small-support
    commutators, and kernel-verified finite-slice certificates establishing
    `A_{kn} ≤ Sh(A_k, n)` in all generic regimes (`alt_le_altShuffleGroup_of_generic`,
    Theorems 5.2, 5.4, and 6.3).
- **Section 7 Assembly (`main_target`)**: combines Parts (a)–(d) with Lemma 1.1.
-/

/-! ## Section 7: Assembly of Theorem 1 (Conjecture 5.2) -/

/-- Conjecture 5.2 of Xia–Zhang–Zhang–Zhu (`arXiv:2304.01037`) holds for all `k ≥ 3` and `n ≥ 1`. -/
def answer : Bool := true

/-- **Theorem 1** (Conjecture 5.2 of Xia–Zhang–Zhang–Zhu): complete classification of the
alternating shuffle group `Sh(A_k, n)` for all integers `k ≥ 3` and `n ≥ 1`. -/
theorem main_target :
    if answer then AltShuffleClassification else ¬ AltShuffleClassification := by
  show AltShuffleClassification
  intro k n hk hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (a): power decks `k * n = k ^ m` (Section 1.1)
    intro m hm
    exact altShuffleGroup_power_isomorphic hk hn hm
  · -- Part (b): affine case `k = 4`, `4 * n = 2 ^ m` with `m` odd (Section 2, Theorem 2.1)
    rintro rfl m hm_odd hm
    exact altShuffleGroup_four_affine_isomorphic hn hm_odd hm
  · -- Part (c): non-power decks with odd shuffle parity ⇒ `Sh(A_k, n) = S_{kn}` (Sections 4–6 & Lemma 1.1)
    intro hnpow hodd
    obtain ⟨s, t, ht1, hkt, rfl⟩ := exists_pow_mul_not_dvd (by omega : 2 ≤ k) hn
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht_eq : t = 1 := by omega
      subst ht_eq
      exact hnpow ⟨s, by simp⟩
    have hnot42 : ¬ (k = 4 ∧ t = 2) := by
      rintro ⟨rfl, rfl⟩
      have hdiv : 4 * (4 - 1) * (4 ^ s * 2) * (4 ^ s * 2 - 1) / 4 =
          3 * ((4 ^ s * 2) * (4 ^ s * 2 - 1)) := by
        have hmul : 4 * (4 - 1) * (4 ^ s * 2) * (4 ^ s * 2 - 1) =
            4 * (3 * ((4 ^ s * 2) * (4 ^ s * 2 - 1))) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rw [hdiv] at hodd
      have heven : Even (3 * ((4 ^ s * 2) * (4 ^ s * 2 - 1))) := by
        refine ⟨3 * (4 ^ s * (4 ^ s * 2 - 1)), ?_⟩; ring
      exact (Nat.not_odd_iff_even.mpr heven) hodd
    have halt : alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) :=
      alt_le_altShuffleGroup_of_generic hk ht2 hkt hnot42
    exact (altShuffleGroup_dichotomy_of_alt_le halt).1 hodd
  · -- Part (d): all remaining generic decks ⇒ `Sh(A_k, n) = A_{kn}` (Sections 4–6 & Lemma 1.1)
    intro hnpow hnotaff heven
    obtain ⟨s, t, ht1, hkt, rfl⟩ := exists_pow_mul_not_dvd (by omega : 2 ≤ k) hn
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht_eq : t = 1 := by omega
      subst ht_eq
      exact hnpow ⟨s + 1, by rw [Nat.mul_one, pow_succ']⟩
    have hnot42 : ¬ (k = 4 ∧ t = 2) := by
      rintro ⟨rfl, rfl⟩
      apply hnotaff
      refine ⟨rfl, 2 * s + 3, ⟨s + 1, by omega⟩, ?_⟩
      have h4 : 4 ^ s = 2 ^ (2 * s) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [h4, show 2 * s + 3 = 2 + 2 * s + 1 by omega, pow_add, pow_add]
      ring
    have halt : alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) :=
      alt_le_altShuffleGroup_of_generic hk ht2 hkt hnot42
    exact (altShuffleGroup_dichotomy_of_alt_le halt).2 heven

end XiaZhang2304
