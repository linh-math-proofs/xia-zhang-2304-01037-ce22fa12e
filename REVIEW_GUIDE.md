# Review guide: The Alternating Shuffle Group Classification

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25041690](https://doi.org/10.5281/zenodo.25041690)
- **Source problem:** [arXiv:2304.01037](https://arxiv.org/abs/2304.01037)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 282 | `72c471c084146b8993d71c1b90cebbb36ad738e2680240cd42b33d271ddd4a5d` |
| [`Defs.lean`](Defs.lean) | 238 | `5d91f9482bb66fe1c990ab45a214167acb408c3a03b62ec5e8404eda64c94732` |
| [`comparator.json`](comparator.json) | 15 | `698c0812448f8730edd29c8114edfd3bb1213c7f60a7a2c253c5737d1349bd82` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `XiaZhang2304.main_target`
- **Exported answer/definition(s):** `XiaZhang2304.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

namespace XiaZhang2304

/-- The standard `k`-shuffle `σ ∈ Sym([kn])` of Xia–Zhang–Zhang–Zhu (`arXiv:2304.01037`,
Section 1), defined on `[kn] = {0, 1, …, kn - 1}` by `(i + jn)^σ = ik + j` for all
`i ∈ [n]` and `j ∈ [k]`. -/
def standardShuffle (k n : ℕ) : Equiv.Perm (Fin (k * n)) where
  toFun x :=
    ⟨(x.val % n) * k + x.val / n, by
      have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
      have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
      have hmod : x.val % n < n := Nat.mod_lt _ hn
      have hdiv : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
      calc (x.val % n) * k + x.val / n
          < (x.val % n) * k + k := Nat.add_lt_add_left hdiv _
        _ = (x.val % n + 1) * k := by rw [Nat.succ_mul]
        _ ≤ n * k := Nat.mul_le_mul_right k hmod
        _ = k * n := Nat.mul_comm n k⟩
  invFun y :=
    ⟨y.val / k + (y.val % k) * n, by
      have hkn : 0 < k * n := Nat.zero_lt_of_lt y.isLt
      have hk : 0 < k := Nat.pos_of_mul_pos_right hkn
      have hmod : y.val % k < k := Nat.mod_lt _ hk
      have hdiv : y.val / k < n := Nat.div_lt_of_lt_mul y.isLt
      calc y.val / k + (y.val % k) * n
          < n + (y.val % k) * n := Nat.add_lt_add_right hdiv _
        _ = (y.val % k + 1) * n := by rw [Nat.add_comm, Nat.succ_mul]
        _ ≤ k * n := Nat.mul_le_mul_right n hmod⟩
  left_inv x := by
    have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
    have hk : 0 < k := Nat.pos_of_mul_pos_right hkn
    have hdiv : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
    apply Fin.ext
    dsimp
    rw [Nat.add_comm ((x.val % n) * k) (x.val / n),
      Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiv,
      Nat.mul_comm (x.val / n) n, Nat.mod_add_div]
  right_inv y := by
    have hkn : 0 < k * n := Nat.zero_lt_of_lt y.isLt
    have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
    have hdiv : y.val / k < n := Nat.div_lt_of_lt_mul y.isLt
    apply Fin.ext
    dsimp
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiv,
      Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hdiv, Nat.zero_add,
      Nat.mul_comm (y.val / k) k, Nat.div_add_mod]

/-- The pile permutation `ρ_τ ∈ Sym([kn])` induced by `τ ∈ Sym([k])` (`arXiv:2304.01037`,
Section 1, eq. (1)), defined by `(i + jn)^{ρ_τ} = i + j^τ n` for `i ∈ [n]` and `j ∈ [k]`. -/
def pilePerm (k n : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k * n)) where
  toFun x :=
    ⟨x.val % n +
        (τ ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩).val * n,
      by
        have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
        have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
        have hmod : x.val % n < n := Nat.mod_lt _ hn
        have hτ := (τ ⟨x.val / n,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩).isLt
        calc x.val % n + (τ _).val * n
            < n + (τ _).val * n := Nat.add_lt_add_right hmod _
          _ = ((τ _).val + 1) * n := by rw [Nat.add_comm, Nat.succ_mul]
          _ ≤ k * n := Nat.mul_le_mul_right n hτ⟩
  invFun x :=
    ⟨x.val % n +
        (τ.symm ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩).val * n,
      by
        have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
        have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
        have hmod : x.val % n < n := Nat.mod_lt _ hn
        have hτ := (τ.symm ⟨x.val / n,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))⟩).isLt
        calc x.val % n + (τ.symm _).val * n
            < n + (τ.symm _).val * n := Nat.add_lt_add_right hmod _
          _ = ((τ.symm _).val + 1) * n := by rw [Nat.add_comm, Nat.succ_mul]
          _ ≤ k * n := Nat.mul_le_mul_right n hτ⟩
  left_inv x := by
    have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
    have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
    have hmod : x.val % n < n := Nat.mod_lt _ hn
    have hdiv : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
    apply Fin.ext
    dsimp
    have h1 : (x.val % n + (τ ⟨x.val / n, hdiv⟩).val * n) / n = (τ ⟨x.val / n, hdiv⟩).val := by
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmod, Nat.zero_add]
    have h2 : (x.val % n + (τ ⟨x.val / n, hdiv⟩).val * n) % n = x.val % n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod]
    have hfin : ∀ hlt, (⟨(x.val % n + (τ ⟨x.val / n, hdiv⟩).val * n) / n, hlt⟩ : Fin k) =
        τ ⟨x.val / n, hdiv⟩ := fun _ => Fin.ext h1
    rw [h2, hfin, τ.symm_apply_apply, Nat.mul_comm (x.val / n) n, Nat.mod_add_div]
  right_inv x := by
    have hkn : 0 < k * n := Nat.zero_lt_of_lt x.isLt
    have hn : 0 < n := Nat.pos_of_mul_pos_left hkn
    have hmod : x.val % n < n := Nat.mod_lt _ hn
    have hdiv : x.val / n < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
    apply Fin.ext
    dsimp
    have h1 : (x.val % n + (τ.symm ⟨x.val / n, hdiv⟩).val * n) / n = (τ.symm ⟨x.val / n, hdiv⟩).val := by
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmod, Nat.zero_add]
    have h2 : (x.val % n + (τ.symm ⟨x.val / n, hdiv⟩).val * n) % n = x.val % n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod]
    have hfin : ∀ hlt, (⟨(x.val % n + (τ.symm ⟨x.val / n, hdiv⟩).val * n) / n, hlt⟩ : Fin k) =
        τ.symm ⟨x.val / n, hdiv⟩ := fun _ => Fin.ext h1
    rw [h2, hfin, τ.apply_symm_apply, Nat.mul_comm (x.val / n) n, Nat.mod_add_div]

/-- The generalised shuffle group `Sh(P, n) = ⟨ρ_τ σ | τ ∈ P⟩ ≤ Sym([kn])` (`arXiv:2304.01037`,
Section 5). In left-action permutation composition, applying `ρ_τ` followed by `σ` is
`standardShuffle k n * pilePerm k n τ`. -/
def generalisedShuffleGroup (k n : ℕ) (P : Subgroup (Equiv.Perm (Fin k))) :
    Subgroup (Equiv.Perm (Fin (k * n))) :=
  Subgroup.closure {g | ∃ τ ∈ P, g = standardShuffle k n * pilePerm k n τ}

/-- The alternating shuffle group `Sh(A_k, n)` (`arXiv:2304.01037`, Section 5, Conjecture 5.2). -/
def altShuffleGroup (k n : ℕ) : Subgroup (Equiv.Perm (Fin (k * n))) :=
  generalisedShuffleGroup k n (alternatingGroup (Fin k))

/-- Permutation isomorphism between permutation groups `G ≤ Sym(α)` and `H ≤ Sym(β)`:
there is a bijection `e : α ≃ β` conjugating `G` onto `H`. -/
def PermIsomorphic {α β : Type*} (G : Subgroup (Equiv.Perm α))
    (H : Subgroup (Equiv.Perm β)) : Prop :=
  ∃ e : α ≃ β, G.map e.permCongrHom.toMonoidHom = H

/-- The wreath product `P ≀ C_m` in its product action on `[k]^m` (`Fin m → Fin k`), referred to in
the shuffle-group literature (`arXiv:2304.01037`, Sections 1 & 5) as the primitive wreath product
`P ≀ C_m` to distinguish it from the imprimitive action of degree `km`. Each element acts by a
cyclic coordinate shift `r ↦ (r + c) mod m` followed by coordinatewise permutations `f r ∈ P`. -/
def wreathProductAction (k m : ℕ) (P : Subgroup (Equiv.Perm (Fin k))) :
    Subgroup (Equiv.Perm (Fin m → Fin k)) where
  carrier := {g | ∃ (c : ℕ) (f : Fin m → Equiv.Perm (Fin k)),
    (∀ r, f r ∈ P) ∧
    ∀ (v : Fin m → Fin k) (r : Fin m),
      g v r = f r (v ⟨(r.val + c) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)}
  one_mem' := by
    refine ⟨0, fun _ => 1, fun _ => P.one_mem, fun v r => ?_⟩
    have hmod : (⟨(r.val + 0) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ : Fin m) = r :=
      Fin.ext (Nat.mod_eq_of_lt r.isLt)
    rw [hmod]
    rfl
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, f₁, hf₁, hg₁⟩ ⟨c₂, f₂, hf₂, hg₂⟩
    refine ⟨c₁ + c₂,
      fun r => f₁ r * f₂ ⟨(r.val + c₁) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩,
      fun r => P.mul_mem (hf₁ r) (hf₂ _),
      fun v r => ?_⟩
    change g₁ (g₂ v) r = _
    rw [hg₁, hg₂]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    congr 2
    apply congrArg v
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, Nat.add_assoc]
  inv_mem' := by
    rintro g ⟨c, f, hf, hg⟩
    refine ⟨m - c % m,
      fun r => (f ⟨(r.val + (m - c % m)) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)⁻¹,
      fun r => P.inv_mem (hf _),
      fun v r => ?_⟩
    have hm : 0 < m := Nat.zero_lt_of_lt r.isLt
    have hc : c % m < m := Nat.mod_lt c hm
    let r' : Fin m := ⟨(r.val + (m - c % m)) % m, Nat.mod_lt _ hm⟩
    have hrr' : (r'.val + c) % m = r.val := by
      have hsub : m - c % m + c % m = m := Nat.sub_add_cancel (Nat.le_of_lt hc)
      have hadd : r.val + (m - c % m) + c = r.val + m * (1 + c / m) := by
        calc r.val + (m - c % m) + c
            = r.val + (m - c % m) + (c % m + m * (c / m)) := by rw [Nat.mod_add_div]
          _ = r.val + ((m - c % m) + c % m) + m * (c / m) := by
                rw [Nat.add_assoc r.val, ← Nat.add_assoc (m - c % m), ← Nat.add_assoc r.val]
          _ = r.val + m + m * (c / m) := by rw [hsub]
          _ = r.val + (m * 1 + m * (c / m)) := by rw [Nat.mul_one, Nat.add_assoc]
          _ = r.val + m * (1 + c / m) := by rw [← Nat.mul_add]
      dsimp [r']
      rw [Nat.mod_add_mod, hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have hstep := hg (g⁻¹ v) r'
    change (g * g⁻¹) v r' = _ at hstep
    rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hstep
    have hrfin : (⟨(r'.val + c) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)⟩ : Fin m) = r :=
      Fin.ext hrr'
    rw [hrfin] at hstep
    have hinv := congrArg (fun a => (f r')⁻¹ a) hstep
    have hcancel : (f r')⁻¹ ((f r') (g⁻¹ v r)) = g⁻¹ v r := by
      change ((f r')⁻¹ * f r') (g⁻¹ v r) = g⁻¹ v r
      rw [inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
    rw [hcancel] at hinv
    exact hinv.symm

/-- The affine general linear group `AGL(m, 2)` in its natural permutation action on `𝔽₂^m`
(`Fin m → ZMod 2`), consisting of all affine bijections `v ↦ L v + b` with
`L ∈ GL(m, 2)` and `b ∈ 𝔽₂^m`. -/
def agl2 (m : ℕ) : Subgroup (Equiv.Perm (Fin m → ZMod 2)) where
  carrier := {g | ∃ (L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2),
    ∀ v, g v = L v + b}
  one_mem' := ⟨LinearEquiv.refl (ZMod 2) _, 0, fun v => by rw [LinearEquiv.refl_apply, add_zero]; rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨L₁, b₁, hg₁⟩ ⟨L₂, b₂, hg₂⟩
    refine ⟨L₂.trans L₁, L₁ b₂ + b₁, fun v => ?_⟩
    change g₁ (g₂ v) = _
    rw [hg₁, hg₂, LinearEquiv.trans_apply, map_add, add_assoc]
  inv_mem' := by
    rintro g ⟨L, b, hg⟩
    refine ⟨L.symm, L.symm (-b), fun w => ?_⟩
    apply g.injective
    have hgg : g (g⁻¹ w) = w := by
      change (g * g⁻¹) w = w
      rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    rw [hgg, hg, map_add, L.apply_symm_apply, L.apply_symm_apply,
      add_assoc, neg_add_cancel, add_zero]

/-- **Conjecture 5.2** of Xia, Zhang, Zhang, and Zhu (*A complete classification of shuffle groups*,
Forum of Mathematics, Sigma 12 (2024), e104; `arXiv:2304.01037`, Section 5, `\label{conj:A_k}`).
For all `k ≥ 3` and `n ≥ 1`:
- (a) If `kn = k^m`, then `Sh(A_k, n)` is the primitive wreath product `A_k ≀ C_m`.
- (b) If `k = 4` and `kn = 2^m` with `m` odd, then `Sh(A_k, n)` is the affine group `AGL(m, 2)`.
- (c) If `n` is not a power of `k` and `k(k-1)n(n-1)/4` is odd, then `Sh(A_k, n) = S_{kn}`.
- (d) In all other cases, `Sh(A_k, n) = A_{kn}`. -/
def AltShuffleClassification : Prop :=
  ∀ (k n : ℕ), 3 ≤ k → 1 ≤ n →
    (∀ m : ℕ, k * n = k ^ m →
      PermIsomorphic (altShuffleGroup k n) (wreathProductAction k m (alternatingGroup (Fin k)))) ∧
    (k = 4 → ∀ m : ℕ, Odd m → k * n = 2 ^ m →
      PermIsomorphic (altShuffleGroup k n) (agl2 m)) ∧
    ((¬ ∃ r : ℕ, n = k ^ r) → Odd (k * (k - 1) * n * (n - 1) / 4) →
      altShuffleGroup k n = ⊤) ∧
    ((¬ ∃ m : ℕ, k * n = k ^ m) →
      ¬ (k = 4 ∧ ∃ m : ℕ, Odd m ∧ k * n = 2 ^ m) →
      ¬ Odd (k * (k - 1) * n * (n - 1) / 4) →
      altShuffleGroup k n = alternatingGroup (Fin (k * n)))

/-- Anchor 1 (`arXiv:2304.01037`, Section 1, eq. (1)): `σ`, `ρ_τ`, and `ρ_τ σ` satisfy the exact
defining coordinate formulas `(i + jn)^σ = ik + j`, `(i + jn)^{ρ_τ} = i + j^τ n`, and
`(i + jn)^{ρ_τ σ} = ik + j^τ`. -/
theorem sanity_shuffle_formulas (k n : ℕ) (i : Fin n) (j : Fin k) (τ : Equiv.Perm (Fin k))
    (h : i.val + j.val * n < k * n) :
    (standardShuffle k n ⟨i.val + j.val * n, h⟩).val = i.val * k + j.val ∧
    (pilePerm k n τ ⟨i.val + j.val * n, h⟩).val = i.val + (τ j).val * n ∧
    ((standardShuffle k n * pilePerm k n τ) ⟨i.val + j.val * n, h⟩).val =
      i.val * k + (τ j).val := by
  sorry

/-- Anchor 2 (`arXiv:2304.01037`, Section 5): `Sh(P, n) = ⟨ρ_τ σ | τ ∈ P⟩ = ⟨σ, ρ_τ | τ ∈ P⟩`. -/
theorem sanity_generalisedShuffleGroup_eq_closure (k n : ℕ)
    (P : Subgroup (Equiv.Perm (Fin k))) :
    generalisedShuffleGroup k n P =
      Subgroup.closure ({standardShuffle k n} ∪ (pilePerm k n '' (P : Set (Equiv.Perm (Fin k))))) := by
  sorry

/-- Anchor 3 (Conjecture 5.2(c), smallest non-power odd-parity instance `(k, n) = (3, 2)`):
`Sh(A_3, 2) = S_6`. -/
theorem sanity_k3_n2_eq_top : altShuffleGroup 3 2 = ⊤ := by
  sorry

/-- Anchor 4 (Conjecture 5.2(a) & `arXiv:2304.01037`, eq. (3), smallest nontrivial power deck
`(k, n) = (3, 3)`, `kn = 3^2`): `Sh(A_3, 3)` is permutation isomorphic to `A_3 ≀ C_2`. -/
theorem sanity_k3_n3_wreath :
    PermIsomorphic (altShuffleGroup 3 3) (wreathProductAction 3 2 (alternatingGroup (Fin 3))) := by
  sorry

/-- Anchor 5 (Conjecture 5.2(b), smallest affine instance `(k, n) = (4, 2)`, `kn = 2^3`):
`Sh(A_4, 2)` is permutation isomorphic to `AGL(3, 2)`. -/
theorem sanity_k4_n2_agl3 :
    PermIsomorphic (altShuffleGroup 4 2) (agl2 3) := by
  sorry

/-- The truth value of Conjecture 5.2 (open in `arXiv:2304.01037`). -/
def answer : Bool := sorry

/-- Settle Conjecture 5.2 of Xia–Zhang–Zhang–Zhu affirmatively or negatively according to
`answer`. -/
theorem main_target :
    if answer then AltShuffleClassification else ¬ AltShuffleClassification := by
  sorry

end XiaZhang2304
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `XiaZhang2304.standardShuffle k n` | the standard shuffle σ, (i + jn)^σ = ik + j |
| `XiaZhang2304.pilePerm k n τ` | the pile permutation ρ_τ |
| `XiaZhang2304.generalisedShuffleGroup k n P` | Sh(P, n) |
| `XiaZhang2304.altShuffleGroup k n` | Sh(A_k, n) |
| `XiaZhang2304.wreathProductAction k m P` | P wr C_m in product action on [k]^m |
| `XiaZhang2304.agl2 m` | AGL(m, 2) on F_2^m |
| `XiaZhang2304.PermIsomorphic` | permutation isomorphism |
| `XiaZhang2304.AltShuffleClassification` | Theorem 1 (Conjecture 5.2) |
| `XiaZhang2304.altShuffleGroup_power_isomorphic` | Theorem 1(a) |
| `XiaZhang2304.altShuffleGroup_four_affine_isomorphic` | Theorem 1(b), Proposition 3 |
| `XiaZhang2304.altShuffleGroup_dichotomy_of_alt_le` | Lemma 2 (parity) |
| `XiaZhang2304.K0_orbit_connected_on_slice` | Lemma 5 (K_0-connectivity of [t, kt)) |
| `XiaZhang2304.generalisedShuffleGroup_isTwoTrans_ge4` | Theorem 6 (two-transitivity, k >= 4, n not a power of k) |
| `XiaZhang2304.altShuffleGroup_isTwoTrans_k3` | Theorem 12 (two-transitivity, k = 3, n not a power of 3) |
| `XiaZhang2304.alt_le_of_twoTrans_of_support_bound` | Bochert-type minimal-support bound (Lean substitute for Lemma 7) |
| `XiaZhang2304.alt_le_altShuffleGroup_of_generic` | A_kn <= Sh(A_k, n) for non-power n (Theorems 8, 10, 13) |

- **Formalized scope:** main_target proves AltShuffleClassification: for all natural numbers k >= 3 and n >= 1, (a) if k*n = k^m then altShuffleGroup k n is permutation-isomorphic to the product-action wreath product A_k wr C_m on Fin m -> Fin k; (b) if k = 4 and k*n = 2^m with m odd then it is permutation-isomorphic to AGL(m, 2) on Fin m -> ZMod 2; (c) if n is not a power of k and k(k-1)n(n-1)/4 is odd then it is the whole symmetric group; (d) otherwise it is alternatingGroup (Fin (k*n)). There are no parameter restrictions beyond those of the conjecture. Within the full classification, part (a) was previously established by Amarra–Morgan–Praeger (Theorem 1.4(1), reproved directly in Lean) and the odd-k cases were settled by Marsh (Corollary 9.2, reproved independently in Lean); the even-k non-power cases (part (b) and the even-k cases of parts (c)–(d)) together with the general two-transitivity theorem for every two-transitive pile group when k >= 4 and n is not a power of k are original to this work.
- **Mechanization boundary:** The full four-part statement of Theorem 1 is formalized and proved. The note's recognition step (Burnside's theorem and the Burness–Guralnick fixed-point-ratio theorem, which depends on the classification of finite simple groups) is not mechanized. Lean proves the same conclusions A_kn <= Sh(A_k, n) by a separate elementary route. The Amarra–Morgan–Praeger product-action theorem cited for part (a) is likewise replaced by a direct formal proof. The note's two-transitivity arguments, parity lemma, and affine construction are mechanized.
- **Statement divergences from source paper:** There is no divergence in the statement. Lean composes permutations as functions (left action), so the generator rho_tau then sigma is written standardShuffle k n * pilePerm k n tau. The note uses right actions. Lean's clause (c) uses 'n is not a power of k', and clause (d) uses 'kn is not a power of k'; these are equivalent. The proof route for A_kn <= Sh(A_k, n) differs from the note. Lean does not use Burnside or Burness–Guralnick. It uses a formalized Bochert-type minimal-support bound for two-transitive groups, together with small-support commutators and kernel-checked finite certificates. Part (a) is formalized directly rather than imported from Amarra–Morgan–Praeger.

## 3. Proof architecture and module map

Defs states the shuffle, pile permutations, the wreath product and AGL actions, and the classification. Basic proves the modular shuffle identity, the transpose coordinates, and the parity dichotomy. PowerAndAffine proves parts (a) and (b) as explicit permutation isomorphisms. UniversalTwoTrans and TwoTransitive prove two-transitivity for non-power n when k >= 4 (any two-transitive pile group) and when k = 3. Bochert, SmallSupport, and FiniteCases give the alternating-group inclusion: an elementary Bochert-type support bound, applied to explicit small-support commutators in the large regimes, plus kernel-evaluated certificates for the finitely many remaining small slices. Solution assembles main_target.

Total Lean source: **10 modules** (**11,815 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Basic.lean`](Basic.lean) | 836 | Basic: Shuffle Identities, Modular Formula, Array Transpose, and Generator Parity — `pilePerm_one` (L29), `pilePerm_mul` (L34), `pilePermHom` (L52), `pilePerm_inv` (L57), `pilePerm_apply_val` (L61), `standardShuffle_apply_val` (L66), +37 more |
| [`Bochert.lean`](Bochert.lean) | 1342 | Bochert: Elementary Zero-CFSG `N/4` Support Bound and Slice-Lifting — `IsTwoTrans` (L28), `alt_le_of_twoTrans_of_swap` (L57), `alt_le_of_twoTrans_of_threeCycle` (L71), `alt_le_of_twoTrans_of_card_support_le_three` (L260), `alt_le_of_twoTrans_of_support_bound` (L412), `WordK` (L671), +13 more |
| [`Challenge.lean`](Challenge.lean) | 282 | `standardShuffle` (L15), `pilePerm` (L59), `generalisedShuffleGroup` (L118), `altShuffleGroup` (L123), `PermIsomorphic` (L128), `wreathProductAction` (L136), +9 more |
| [`Defs.lean`](Defs.lean) | 238 | `standardShuffle` (L15), `pilePerm` (L59), `generalisedShuffleGroup` (L118), `altShuffleGroup` (L123), `PermIsomorphic` (L128), `wreathProductAction` (L136), +2 more |
| [`FiniteCases.lean`](FiniteCases.lean) | 2636 | FiniteCases: Kernel-Verified Finite-Slice Certificates and Generic Assembly — `alt_le_altShuffleGroup_of_generic` (L2326) |
| [`PowerAndAffine.lean`](PowerAndAffine.lean) | 1517 | PowerAndAffine: Power Decks (Part (a)) and the 4-Pile Affine Classification (Part (b)) — `altShuffleGroup_power_isomorphic` (L116), `altShuffleGroup_four_affine_isomorphic` (L1473) |
| [`SmallSupport.lean`](SmallSupport.lean) | 3146 | SmallSupport: Infinite-Family Small-Support Elements for `A_{kn} ≤ Sh(A_k, n)` — `alt_le_of_twoTrans_of_support_le` (L29), `alt_le_of_k_ge_16` (L48), `shift2Perm` (L169), `shift2Perm_mem_altShuffleGroup` (L176), `shift2Perm_apply` (L352), `shift2Perm_pow_apply` (L574), +4 more |
| [`Solution.lean`](Solution.lean) | 101 | Solution: Complete Classification of Alternating Shuffle Groups `Sh(A_k, n)` — `answer` (L44), `main_target` (L48) |
| [`TwoTransitive.lean`](TwoTransitive.lean) | 888 | TwoTransitive: Coordinate Shift Formulas and 2-Transitivity for `k = 3` — `isTwoTrans_of_pointStab_transitive` (L23), `standardShuffle_apply_residual` (L60), `standardShuffle_symm_apply_residual` (L83), `k3Comm` (L110), `k3Comm_mem` (L115), `k3Comm_apply` (L287), +1 more |
| [`UniversalTwoTrans.lean`](UniversalTwoTrans.lean) | 829 | UniversalTwoTrans: Case-Free Universal 2-Transitivity for All `k ≥ 4` — `alternatingGroup_isTwoTrans` (L37), `coordB` (L88), `coordM` (L92), `mkBM` (L112), `stabZeroK0` (L230), `stabZeroH` (L237), +4 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=10 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms XiaZhang2304.main_target'
```
