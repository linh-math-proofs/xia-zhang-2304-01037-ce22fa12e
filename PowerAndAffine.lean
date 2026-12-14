module

public import Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# PowerAndAffine: Power Decks (Part (a)) and the 4-Pile Affine Classification (Part (b))

Establishes the two exceptional infinite families of Conjecture 5.2 (Sections 1.1 and 2):
- **Part (a)** (`altShuffleGroup_power_isomorphic`): for `kn = k^m`, `Sh(A_k, n) ≅ A_k ≀ C_m` in
  product action on `[k]^m`.
- **Part (b)** (`altShuffleGroup_four_affine_isomorphic`, Theorem 2.1): for `k = 4` and `4n = 2^m`
  with `m` odd, `Sh(A_4, n) ≅ AGL(m, 2)` via binary coordinates, generating all translations and
  obtaining the basis swap `S_{0,1} = M_1⁻¹ (M_0 M_1 M_0) M_1⁻¹` and elementary transvection
  `T_{0,1} = M_0 S_{0,1}` (in left-action composition), which together with `σ`-conjugation
  generate `GL(m, 2)`.
-/

/-! ## 1. Part (a): Power Decks (`k * n = k ^ m`) -/

section PowerDecks

private lemma baseK_sum_lt {k m : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin k) :
    ∑ r : Fin m, (v r).val * k ^ (m - 1 - r.val) < k ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∀ x : Fin m, m - (x.val + 1) = m - 1 - x.val := fun x => by omega
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel, hsub]
    have hrest : ∑ x : Fin m, (v x.succ).val * k ^ (m - 1 - x.val) < k ^ m :=
      ih (fun x => v x.succ)
    have h0 : (v 0).val < k := (v 0).isLt
    calc (v 0).val * k ^ m + ∑ x : Fin m, (v x.succ).val * k ^ (m - 1 - x.val)
        < (v 0).val * k ^ m + k ^ m := Nat.add_lt_add_left hrest _
      _ = ((v 0).val + 1) * k ^ m := by rw [Nat.succ_mul]
      _ ≤ k * k ^ m := Nat.mul_le_mul_right _ h0
      _ = k ^ (m + 1) := by rw [pow_succ']

private lemma baseK_sum_div_mod {k m : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin k) (i : Fin m) :
    ((∑ r : Fin m, (v r).val * k ^ (m - 1 - r.val)) / k ^ (m - 1 - i.val)) % k = (v i).val := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∀ x : Fin m, m - (x.val + 1) = m - 1 - x.val := fun x => by omega
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel, hsub]
    have hrest : ∑ x : Fin m, (v x.succ).val * k ^ (m - 1 - x.val) < k ^ m :=
      baseK_sum_lt hk (fun x => v x.succ)
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk m), Nat.div_eq_of_lt hrest,
        Nat.zero_add, Nat.mod_eq_of_lt (v 0).isLt]
    · intro j
      have hsub' : m - (j.val + 1) = m - 1 - j.val := by omega
      simp only [Fin.val_succ, Nat.add_sub_cancel, hsub']
      have hpow : k ^ m = k ^ (m - 1 - j.val) * (k * k ^ j.val) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hdiv : ((v 0).val * k ^ m + ∑ x : Fin m, (v x.succ).val * k ^ (m - 1 - x.val)) /
          k ^ (m - 1 - j.val) =
          (v 0).val * (k * k ^ j.val) +
            (∑ x : Fin m, (v x.succ).val * k ^ (m - 1 - x.val)) / k ^ (m - 1 - j.val) := by
        rw [hpow, show (v 0).val * (k ^ (m - 1 - j.val) * (k * k ^ j.val)) =
          ((v 0).val * (k * k ^ j.val)) * k ^ (m - 1 - j.val) by ring,
          Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk _), Nat.add_comm]
      rw [hdiv, show (v 0).val * (k * k ^ j.val) = ((v 0).val * k ^ j.val) * k by ring,
        Nat.mul_add_mod_self_right]
      exact ih (fun x => v x.succ) j

private lemma baseK_reconstruct {k m : ℕ} (hk : 1 ≤ k) (x : ℕ) (hx : x < k ^ m) :
    ∑ r : Fin m, ((x / k ^ (m - 1 - r.val)) % k) * k ^ (m - 1 - r.val) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsub : ∀ x : Fin m, m - (x.val + 1) = m - 1 - x.val := fun x => by omega
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel, hsub]
    have hdiv_lt : x / k ^ m < k := by
      rw [pow_succ', Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [Nat.mod_eq_of_lt hdiv_lt]
    have hmod_lt : x % k ^ m < k ^ m := Nat.mod_lt _ (pow_pos hk m)
    have hterms : ∀ r : Fin m,
        (x / k ^ (m - 1 - r.val)) % k = ((x % k ^ m) / k ^ (m - 1 - r.val)) % k := by
      intro r
      have hpow : k ^ m = k ^ (m - 1 - r.val) * (k * k ^ r.val) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hsplit : x = (x % k ^ m) + ((x / k ^ m) * (k * k ^ r.val)) * k ^ (m - 1 - r.val) := by
        calc x = x % k ^ m + k ^ m * (x / k ^ m) := (Nat.mod_add_div x (k ^ m)).symm
          _ = x % k ^ m + ((x / k ^ m) * (k * k ^ r.val)) * k ^ (m - 1 - r.val) := by
                rw [hpow]; ring
      conv_lhs => rw [hsplit]
      rw [Nat.add_mul_div_right _ _ (pow_pos hk _),
        show (x / k ^ m) * (k * k ^ r.val) = ((x / k ^ m) * k ^ r.val) * k by ring,
        Nat.add_mul_mod_self_right]
    simp_rw [hterms]
    rw [ih (x % k ^ m) hmod_lt, Nat.div_add_mod']

/-- Base-`k` digit bijection `Fin (k ^ m) ≃ (Fin m → Fin k)` with coordinate `0` most significant. -/
private def baseKEquiv (k m : ℕ) (hk : 1 ≤ k) : Fin (k ^ m) ≃ (Fin m → Fin k) where
  toFun x r := ⟨(x.val / k ^ (m - 1 - r.val)) % k, Nat.mod_lt _ hk⟩
  invFun v := ⟨∑ r : Fin m, (v r).val * k ^ (m - 1 - r.val), baseK_sum_lt hk v⟩
  left_inv x := Fin.ext (baseK_reconstruct hk x.val x.isLt)
  right_inv v := funext fun r => Fin.ext (baseK_sum_div_mod hk v r)

theorem altShuffleGroup_power_isomorphic {k n m : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hm : k * n = k ^ m) :
    PermIsomorphic (altShuffleGroup k n) (wreathProductAction k m (alternatingGroup (Fin k))) := by
  have hk1 : 1 ≤ k := by omega
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
    omega
  have hn_eq : n = k ^ (m - 1) := by
    have hmul : k * n = k * k ^ (m - 1) := by
      rw [hm, ← pow_succ', Nat.sub_add_cancel hm_pos]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
  subst hn_eq
  let e : Fin (k * k ^ (m - 1)) ≃ (Fin m → Fin k) :=
    (finCongr hm).trans (baseKEquiv k m hk1)
  refine ⟨e, ?_⟩
  let φ : Equiv.Perm (Fin (k * k ^ (m - 1))) →* Equiv.Perm (Fin m → Fin k) :=
    e.permCongrHom.toMonoidHom
  -- Helper: compute `e.symm v` in terms of `v 0` and the tail `i < k^(m-1)`:
  have he_symm_split : ∀ v : Fin m → Fin k,
      ∃ i : ℕ, i < k ^ (m - 1) ∧
        (e.symm v).val = i + (v ⟨0, hm_pos⟩).val * k ^ (m - 1) ∧
        ∀ r : Fin m, 1 ≤ r.val → (i / k ^ (m - 1 - r.val)) % k = (v r).val := by
    intro v
    have hsum : (e.symm v).val = ∑ r : Fin m, (v r).val * k ^ (m - 1 - r.val) := rfl
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm_pos).symm⟩
    simp only [Nat.add_sub_cancel] at hsum ⊢
    let i := ∑ x : Fin m', (v x.succ).val * k ^ (m' - 1 - x.val)
    refine ⟨i, baseK_sum_lt hk1 (fun x => v x.succ), ?_, ?_⟩
    · rw [hsum, Fin.sum_univ_succ]
      have hsub : ∀ x : Fin m', m' - (x.val + 1) = m' - 1 - x.val := fun x => by omega
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, hsub]
      rw [Nat.add_comm]
      rfl
    · intro r hr
      obtain ⟨j, rfl⟩ : ∃ j : Fin m', r = j.succ :=
        ⟨⟨r.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hsub : m' - (j.val + 1) = m' - 1 - j.val := by omega
      simpa only [Fin.val_succ, hsub] using baseK_sum_div_mod hk1 (fun x => v x.succ) j
  -- Action of `φ σ`: cyclic shift `r ↦ (r + 1) % m`:
  have hσ_act : ∀ (v : Fin m → Fin k) (r : Fin m),
      φ (standardShuffle k (k ^ (m - 1))) v r =
        v ⟨(r.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ := by
    intro v r
    obtain ⟨i, hi_lt, hval, hdig⟩ := he_symm_split v
    have hfin : e.symm v = ⟨i + (v ⟨0, hm_pos⟩).val * k ^ (m - 1),
        add_mul_lt_deck hi_lt (v ⟨0, hm_pos⟩).isLt⟩ := Fin.ext hval
    have hshuf : (standardShuffle k (k ^ (m - 1)) (e.symm v)).val =
        i * k + (v ⟨0, hm_pos⟩).val := by
      rw [hfin]
      exact standardShuffle_apply_coord k (k ^ (m - 1)) hi_lt (v ⟨0, hm_pos⟩).isLt
    apply Fin.ext
    change ((standardShuffle k (k ^ (m - 1)) (e.symm v)).val / k ^ (m - 1 - r.val)) % k = _
    rw [hshuf]
    by_cases hlast : r.val + 1 = m
    · have hsub : m - 1 - r.val = 0 := by omega
      have hmodm : (r.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      rw [hsub, pow_zero, Nat.div_one, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (v ⟨0, hm_pos⟩).isLt]
      exact congrArg (fun z : Fin m => (v z).val) (Fin.ext hmodm.symm)
    · have hlt : r.val + 1 < m := by have := r.isLt; omega
      have hsub : m - 1 - r.val = (m - 1 - (r.val + 1)) + 1 := by have := r.isLt; omega
      have hdiv : (i * k + (v ⟨0, hm_pos⟩).val) / k ^ (m - 1 - r.val) =
          i / k ^ (m - 1 - (r.val + 1)) := by
        rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm,
          Nat.add_mul_div_right _ _ (by omega : 0 < k),
          Nat.div_eq_of_lt (v ⟨0, hm_pos⟩).isLt, Nat.zero_add]
      rw [hdiv, hdig ⟨r.val + 1, hlt⟩ (by dsimp; omega)]
      exact congrArg (fun z : Fin m => (v z).val) (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
  -- Action of `φ (ρ_τ)`: applies `τ` at coordinate `0`, identity elsewhere:
  have hρ_act : ∀ (τ : Equiv.Perm (Fin k)) (v : Fin m → Fin k) (r : Fin m),
      φ (pilePerm k (k ^ (m - 1)) τ) v r =
        (if r.val = 0 then τ else 1) (v r) := by
    intro τ v r
    obtain ⟨i, hi_lt, hval, hdig⟩ := he_symm_split v
    have hfin : e.symm v = ⟨i + (v ⟨0, hm_pos⟩).val * k ^ (m - 1),
        add_mul_lt_deck hi_lt (v ⟨0, hm_pos⟩).isLt⟩ := Fin.ext hval
    have hpile : (pilePerm k (k ^ (m - 1)) τ (e.symm v)).val =
        i + (τ (v ⟨0, hm_pos⟩)).val * k ^ (m - 1) := by
      rw [hfin]
      exact pilePerm_apply_coord k (k ^ (m - 1)) τ hi_lt (v ⟨0, hm_pos⟩).isLt
    apply Fin.ext
    change ((pilePerm k (k ^ (m - 1)) τ (e.symm v)).val / k ^ (m - 1 - r.val)) % k = _
    rw [hpile]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, Nat.sub_zero]
      rw [Nat.add_mul_div_right _ _ (pow_pos hk1 _), Nat.div_eq_of_lt hi_lt, Nat.zero_add,
        Nat.mod_eq_of_lt (τ _).isLt]
      exact congrArg (fun z : Fin m => (τ (v z)).val) (Fin.ext hr0.symm)
    · simp only [hr0, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
      have hpow : k ^ (m - 1) = k ^ (m - 1 - r.val) * (k * k ^ (r.val - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show (τ (v ⟨0, hm_pos⟩)).val * (k ^ (m - 1 - r.val) * (k * k ^ (r.val - 1))) =
        ((τ (v ⟨0, hm_pos⟩)).val * (k * k ^ (r.val - 1))) * k ^ (m - 1 - r.val) by ring,
        Nat.add_mul_div_right _ _ (pow_pos hk1 _),
        show (τ (v ⟨0, hm_pos⟩)).val * (k * k ^ (r.val - 1)) =
          ((τ (v ⟨0, hm_pos⟩)).val * k ^ (r.val - 1)) * k by ring,
        Nat.add_mul_mod_self_right]
      exact hdig r (by omega)
  -- Action of `(φ σ)^c`: shift by `c mod m`:
  have hσ_pow : ∀ (c : ℕ) (v : Fin m → Fin k) (r : Fin m),
      (φ (standardShuffle k (k ^ (m - 1))) ^ c) v r =
        v ⟨(r.val + c) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ := by
    intro c
    induction c with
    | zero =>
      intro v r
      simp [Nat.mod_eq_of_lt r.isLt]
    | succ c ih =>
      intro v r
      rw [pow_succ', Equiv.Perm.mul_apply, hσ_act, ih]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 c]
  -- Coordinatewise permutation at coordinate `j`:
  have hcoord : ∀ (j : Fin m) (τ : Equiv.Perm (Fin k)),
      τ ∈ alternatingGroup (Fin k) →
      ∃ g ∈ altShuffleGroup k (k ^ (m - 1)),
        ∀ (v : Fin m → Fin k) (r : Fin m),
          φ g v r = (if r = j then τ else 1) (v r) := by
    intro j τ hτ
    let g := (standardShuffle k (k ^ (m - 1))) ^ (m - j.val) *
      pilePerm k (k ^ (m - 1)) τ * (standardShuffle k (k ^ (m - 1))) ^ j.val
    refine ⟨g, ?_, ?_⟩
    · exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.pow_mem _ (standardShuffle_mem_altShuffleGroup _ _) _)
          (pilePerm_mem_altShuffleGroup hτ))
        (Subgroup.pow_mem _ (standardShuffle_mem_altShuffleGroup _ _) _)
    · intro v r
      simp only [g, map_mul, map_pow, Equiv.Perm.mul_apply]
      rw [hσ_pow, hρ_act, hσ_pow]
      have hidx_eq : ((r.val + (m - j.val)) % m + j.val) % m = r.val := by
        rw [Nat.mod_add_mod]
        have : r.val + (m - j.val) + j.val = r.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      have hfin_eq : (⟨((r.val + (m - j.val)) % m + j.val) % m,
          Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ : Fin m) = r := Fin.ext hidx_eq
      rw [hfin_eq]
      have hzero_iff : (r.val + (m - j.val)) % m = 0 ↔ r = j := by
        constructor
        · intro h0
          have hrj : r.val < m := r.isLt
          have hj : j.val < m := j.isLt
          by_cases hle : j.val ≤ r.val
          · have : r.val + (m - j.val) = m + (r.val - j.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
            exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt (by omega)] at h0
            omega
        · rintro rfl
          have : r.val + (m - r.val) = m := by omega
          rw [this, Nat.mod_self]
      by_cases hrj : r = j
      · simp [hrj, hzero_iff.mpr hrj]
      · have hne : (r.val + (m - j.val)) % m ≠ 0 := fun h0 => hrj (hzero_iff.mp h0)
        simp [hrj, hne]
  -- Now prove equality of the two subgroups:
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, altShuffleGroup, generalisedShuffleGroup_eq_closure,
      Subgroup.closure_le]
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · refine ⟨1, fun _ => 1, fun _ => (alternatingGroup (Fin k)).one_mem, fun v r => ?_⟩
      exact hσ_act v r
    · refine ⟨0, fun r => if r.val = 0 then τ else 1, fun r => ?_, fun v r => ?_⟩
      · by_cases hr0 : r.val = 0
        · dsimp only; rw [if_pos hr0]; exact hτ
        · dsimp only; rw [if_neg hr0]; exact (alternatingGroup (Fin k)).one_mem
      · have hmod : (⟨(r.val + 0) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩ : Fin m) = r :=
          Fin.ext (Nat.mod_eq_of_lt r.isLt)
        rw [hmod]
        exact hρ_act τ v r
  · rintro h ⟨c, f, hf, hh⟩
    -- Build the coordinatewise product `∏ j ∈ s, coordPerm j (f j)` by induction on `s : Finset (Fin m)`:
    have hbase : ∀ s : Finset (Fin m), ∃ g ∈ altShuffleGroup k (k ^ (m - 1)),
        ∀ (v : Fin m → Fin k) (r : Fin m),
          φ g v r = (if r ∈ s then f r else 1) (v r) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨1, Subgroup.one_mem _, fun v r => by simp⟩
      | insert a s ha ih =>
        obtain ⟨g₁, hg₁, hact₁⟩ := hcoord a (f a) (hf a)
        obtain ⟨g₂, hg₂, hact₂⟩ := ih
        refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, fun v r => ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hact₁, hact₂]
        by_cases hra : r = a
        · subst hra; simp [ha]
        · simp [hra]
    obtain ⟨gB, hgB, hactB⟩ := hbase Finset.univ
    refine ⟨gB * standardShuffle k (k ^ (m - 1)) ^ c,
      Subgroup.mul_mem _ hgB (Subgroup.pow_mem _ (standardShuffle_mem_altShuffleGroup _ _) c), ?_⟩
    apply Equiv.Perm.ext; intro v; funext r
    rw [map_mul, map_pow, Equiv.Perm.mul_apply, hactB, hσ_pow, hh]
    simp

end PowerDecks

/-! ### 2. Part (b): The Affine Case (`k = 4`, `4 * n = 2 ^ m` with `m` odd) -/

section FourPileAffine

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma bin_sum_lt (m : ℕ) (v : Fin m → ZMod 2) :
    ∑ r : Fin m, (v r).val * 2 ^ r.val < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hrest : ∑ x : Fin m, (v x.castSucc).val * 2 ^ x.val < 2 ^ m :=
      ih (fun x => v x.castSucc)
    have hlast : (v (Fin.last m)).val ≤ 1 := by
      have := ZMod.val_lt (v (Fin.last m)); omega
    calc (∑ x : Fin m, (v x.castSucc).val * 2 ^ x.val) + (v (Fin.last m)).val * 2 ^ m
        < 2 ^ m + 1 * 2 ^ m := by
          have := Nat.mul_le_mul_right (2 ^ m) hlast; omega
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

private lemma bin_sum_bit (m : ℕ) (v : Fin m → ZMod 2) (i : Fin m) :
    ((∑ r : Fin m, (v r).val * 2 ^ r.val) / 2 ^ i.val) % 2 = (v i).val := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hrest : ∑ x : Fin m, (v x.castSucc).val * 2 ^ x.val < 2 ^ m :=
      bin_sum_lt m (fun x => v x.castSucc)
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) m), Nat.div_eq_of_lt hrest,
        Nat.zero_add, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · intro j
      simp only [Fin.coe_castSucc]
      have hpow : 2 ^ m = 2 ^ j.val * (2 * 2 ^ (m - 1 - j.val)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show (v (Fin.last m)).val * (2 ^ j.val * (2 * 2 ^ (m - 1 - j.val))) =
        ((v (Fin.last m)).val * (2 * 2 ^ (m - 1 - j.val))) * 2 ^ j.val by ring,
        Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _),
        show (v (Fin.last m)).val * (2 * 2 ^ (m - 1 - j.val)) =
          ((v (Fin.last m)).val * 2 ^ (m - 1 - j.val)) * 2 by ring,
        Nat.add_mul_mod_self_right]
      exact ih (fun x => v x.castSucc) j

private lemma bin_reconstruct (m : ℕ) (x : ℕ) (hx : x < 2 ^ m) :
    ∑ r : Fin m, (((((x / 2 ^ r.val) % 2 : ℕ) : ZMod 2)).val) * 2 ^ r.val = x := by
  have hval : ∀ r : Fin m, ((((x / 2 ^ r.val) % 2 : ℕ) : ZMod 2)).val = (x / 2 ^ r.val) % 2 := by
    intro r
    rw [ZMod.val_natCast, Nat.mod_mod]
  simp_rw [hval]
  clear hval
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hdiv_lt : x / 2 ^ m < 2 := by
      rw [pow_succ', Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [Nat.mod_eq_of_lt hdiv_lt]
    have hmod_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) m)
    have hterms : ∀ r : Fin m, (x / 2 ^ r.val) % 2 = ((x % 2 ^ m) / 2 ^ r.val) % 2 := by
      intro r
      have hpow : 2 ^ m = 2 ^ r.val * (2 * 2 ^ (m - 1 - r.val)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hsplit : x = x % 2 ^ m + ((x / 2 ^ m) * (2 * 2 ^ (m - 1 - r.val))) * 2 ^ r.val := by
        calc x = x % 2 ^ m + 2 ^ m * (x / 2 ^ m) := (Nat.mod_add_div x (2 ^ m)).symm
          _ = x % 2 ^ m + ((x / 2 ^ m) * (2 * 2 ^ (m - 1 - r.val))) * 2 ^ r.val := by
                rw [hpow]; ring
      conv_lhs => rw [hsplit]
      rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _),
        show (x / 2 ^ m) * (2 * 2 ^ (m - 1 - r.val)) =
          ((x / 2 ^ m) * 2 ^ (m - 1 - r.val)) * 2 by ring,
        Nat.add_mul_mod_self_right]
    simp_rw [hterms]
    rw [ih (x % 2 ^ m) hmod_lt, Nat.mul_comm (x / 2 ^ m), Nat.mod_add_div]

/-- Binary bijection `Fin (2 ^ m) ≃ (Fin m → ZMod 2)` with bit `0` least significant. -/
private def binEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun x r := (((x.val / 2 ^ r.val) % 2 : ℕ) : ZMod 2)
  invFun v := ⟨∑ r : Fin m, (v r).val * 2 ^ r.val, bin_sum_lt m v⟩
  left_inv x := Fin.ext (bin_reconstruct m x.val x.isLt)
  right_inv v := funext fun r => by
    change (((∑ r' : Fin m, (v r').val * 2 ^ r'.val) / 2 ^ r.val % 2 : ℕ) : ZMod 2) = v r
    rw [bin_sum_bit m v r, ZMod.natCast_zmod_val]

private def transvectionPerm {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    Equiv.Perm (Fin m → ZMod 2) where
  toFun v r := if r = a then v a + v b else v r
  invFun v r := if r = a then v a + v b else v r
  left_inv v := funext fun r => by
    by_cases h : r = a
    · subst h; simp [hab.symm, add_assoc, zmod2_add_self]
    · simp [h]
  right_inv v := funext fun r => by
    by_cases h : r = a
    · subst h; simp [hab.symm, add_assoc, zmod2_add_self]
    · simp [h]

private lemma transvectionPerm_mulVec {m : ℕ} (a b : Fin m) (hab : a ≠ b)
    (v : Fin m → ZMod 2) :
    transvectionPerm a b hab v = (Matrix.transvection a b (1 : ZMod 2)).mulVec v := by
  ext r
  simp only [transvectionPerm, Equiv.coe_fn_mk, Matrix.transvection]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
  by_cases hra : r = a
  · subst hra
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [Matrix.single_apply]; simp
    · intro x _ hxb; rw [Matrix.single_apply]; simp [Ne.symm hxb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hra, ↓reduceIte]
    have h0 : ∑ x : Fin m, Matrix.single a b (1 : ZMod 2) r x * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Matrix.single_apply]
      simp [Ne.symm hra]
    rw [h0, add_zero]

private lemma transvectionPerm_comm {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    transvectionPerm a b hab * transvectionPerm b c hbc *
      transvectionPerm a b hab * transvectionPerm b c hbc =
      transvectionPerm a c hac := by
  ext v r
  simp only [Equiv.Perm.mul_apply, transvectionPerm, Equiv.coe_fn_mk]
  by_cases hra : r = a
  · subst hra
    simp only [↓reduceIte, hab, hab.symm, hbc, hbc.symm, hac, hac.symm]
    calc v r + (v b + v c) + (v b + v c + v c)
        = v r + (v b + v b) + ((v c + v c) + v c) := by ring
      _ = v r + 0 + (0 + v c) := by rw [zmod2_add_self, zmod2_add_self]
      _ = v r + v c := by ring
  · by_cases hrb : r = b
    · subst hrb
      simp only [↓reduceIte, hra, hbc, hbc.symm, hac, hac.symm]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp [hra, hrb]

private def translationPerm {m : ℕ} (b : Fin m → ZMod 2) : Equiv.Perm (Fin m → ZMod 2) where
  toFun v := v + b
  invFun v := v + b
  left_inv v := funext fun r => by simp [add_assoc, zmod2_add_self]
  right_inv v := funext fun r => by simp [add_assoc, zmod2_add_self]

private lemma mem_agl2_of_affine {m : ℕ} (g : Equiv.Perm (Fin m → ZMod 2))
    (haff : ∀ v w, g (v + w) = g v + g w + g 0) : g ∈ agl2 m := by
  have h2 : ∀ x : Fin m → ZMod 2, x + x = 0 := fun x => funext fun i => zmod2_add_self (x i)
  let Lfun : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun v => g v + g 0
  have hLadd : ∀ v w, Lfun (v + w) = Lfun v + Lfun w := by
    intro v w; dsimp [Lfun]; rw [haff v w]
    calc g v + g w + g 0 + g 0 = g v + g w + (g 0 + g 0) := by rw [add_assoc]
      _ = g v + g w := by rw [h2, add_zero]
      _ = g v + (g 0 + g 0) + g w := by rw [h2, add_zero]
      _ = (g v + g 0) + (g w + g 0) := by abel
  have hLsmul : ∀ (a : ZMod 2) (v : Fin m → ZMod 2), Lfun (a • v) = a • Lfun v := by
    intro a v
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp [Lfun, h2]
    · simp [Lfun]
  let L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := Lfun
      invFun := fun w => g⁻¹ (w + g 0)
      map_add' := hLadd
      map_smul' := hLsmul
      left_inv := fun v => by
        dsimp [Lfun]; rw [add_assoc, h2, add_zero]
        exact g.symm_apply_apply v
      right_inv := fun w => by
        dsimp [Lfun]; rw [g.apply_symm_apply, add_assoc, h2, add_zero] }
  refine ⟨L, g 0, fun v => ?_⟩
  change g v = g v + g 0 + g 0
  rw [add_assoc, h2, add_zero]

private lemma linearEquiv_mem_of_all_transvections {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m → ZMod 2))}
    (htrans : ∀ (a b : Fin m) (hab : a ≠ b), transvectionPerm a b hab ∈ H)
    (L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    L.toEquiv ∈ H := by
  let M : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' L.toLinearMap
  have hM_mul : ∀ v, M.mulVec v = L v := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hM_det : M.det ≠ 0 := by
    have hinv : M * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    intro h0
    have h1 := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  -- By `Matrix.diagonal_transvection_induction_of_det_ne_zero`, any invertible matrix over `ZMod 2`
  -- yields a permutation in `H`!
  have hind : ∀ (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (hQ : Q.det ≠ 0),
      ∃ g ∈ H, ∀ v, g v = Q.mulVec v := by
    intro Q hQ
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun R => ∃ g ∈ H, ∀ v, g v = R.mulVec v) Q hQ ?_ ?_ ?_
    · intro D hD
      have hD1 : D = 1 := funext fun r => by
        rw [Matrix.det_diagonal] at hD
        have hne : D r ≠ 0 := fun h0 => hD (Finset.prod_eq_zero (Finset.mem_univ r) h0)
        rcases zmod2_eq_zero_or_one (D r) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      subst hD1
      exact ⟨1, H.one_mem, fun v => by simp⟩
    · intro t
      rcases zmod2_eq_zero_or_one t.c with hc0 | hc1
      · refine ⟨1, H.one_mem, fun v => ?_⟩
        change v = (Matrix.transvection t.i t.j t.c).mulVec v
        rw [hc0, Matrix.transvection_zero, Matrix.one_mulVec]
      · refine ⟨transvectionPerm t.i t.j t.hij, htrans t.i t.j t.hij, fun v => ?_⟩
        change transvectionPerm t.i t.j t.hij v = (Matrix.transvection t.i t.j t.c).mulVec v
        rw [transvectionPerm_mulVec, hc1]
    · rintro B₁ B₂ _ _ ⟨g₁, hg₁, hact₁⟩ ⟨g₂, hg₂, hact₂⟩
      refine ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, fun v => ?_⟩
      rw [Equiv.Perm.mul_apply, hact₁, hact₂, Matrix.mulVec_mulVec]
  obtain ⟨g, hg, hact⟩ := hind M hM_det
  have hgeq : g = L.toEquiv := Equiv.Perm.ext fun v => by rw [hact, hM_mul]; rfl
  rwa [← hgeq]

private def τ_v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def τ_v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def τ_c3 : Equiv.Perm (Fin 4) := cyc3 1 2 3

private lemma τ_v1_mem_alt : τ_v1 ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup, τ_v1, map_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

private lemma τ_v2_mem_alt : τ_v2 ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup, τ_v2, map_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

private lemma τ_c3_mem_alt : τ_c3 ∈ alternatingGroup (Fin 4) :=
  cyc3_mem_alt (by decide) (by decide)

private lemma alternatingGroup_fin4_le_closure :
    alternatingGroup (Fin 4) ≤ Subgroup.closure ({τ_v1, τ_v2, τ_c3} : Set (Equiv.Perm (Fin 4))) := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  set G4 := Subgroup.closure ({τ_v1, τ_v2, τ_c3} : Set (Equiv.Perm (Fin 4)))
  have h1 : τ_v1 ∈ G4 := Subgroup.subset_closure (by simp)
  have h2 : τ_v2 ∈ G4 := Subgroup.subset_closure (by simp)
  have h3 : τ_c3 ∈ G4 := Subgroup.subset_closure (by simp)
  have h12 : τ_v1 * τ_v2 ∈ G4 := G4.mul_mem h1 h2
  have hfix : ∃ p : Fin 4, σ p = p := by
    have hcard : σ.support.card = 3 := hσ.card_support
    have hlt : σ.support.card < (Finset.univ : Finset (Fin 4)).card := by simp [hcard]
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨p, Equiv.Perm.notMem_support.mp hp⟩
  obtain ⟨p, hp⟩ := hfix
  have h3cyc_eq : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c → σ a ≠ a → σ b ≠ b → σ c ≠ c →
      σ = cyc3 a b c ∨ σ = (cyc3 a b c)⁻¹ := by
    intro a b c hab hac hbc hσa hσb hσc
    have hmem_abc : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = p := by
      intro x
      have hap : a ≠ p := fun h => hσa (h ▸ hp)
      have hbp : b ≠ p := fun h => hσb (h ▸ hp)
      have hcp : c ≠ p := fun h => hσc (h ▸ hp)
      by_cases hx1 : x = a
      · exact Or.inl hx1
      · by_cases hx2 : x = b
        · exact Or.inr (Or.inl hx2)
        · by_cases hx3 : x = c
          · exact Or.inr (Or.inr (Or.inl hx3))
          · refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
            have := a.isLt; have := b.isLt; have := c.isLt; have := p.isLt; have := x.isLt
            have : a.val ≠ b.val := fun h => hab (Fin.ext h)
            have : a.val ≠ c.val := fun h => hac (Fin.ext h)
            have : b.val ≠ c.val := fun h => hbc (Fin.ext h)
            have : a.val ≠ p.val := fun h => hap (Fin.ext h)
            have : b.val ≠ p.val := fun h => hbp (Fin.ext h)
            have : c.val ≠ p.val := fun h => hcp (Fin.ext h)
            have : x.val ≠ a.val := fun h => hx1 (Fin.ext h)
            have : x.val ≠ b.val := fun h => hx2 (Fin.ext h)
            have : x.val ≠ c.val := fun h => hx3 (Fin.ext h)
            omega
    have hσa_ne_p : σ a ≠ p := fun h => hσa (by rw [← hp] at h; exact absurd (σ.injective h) (by rintro rfl; exact hσa hp))
    have hσb_ne_p : σ b ≠ p := fun h => hσb (by rw [← hp] at h; exact absurd (σ.injective h) (by rintro rfl; exact hσb hp))
    have hσc_ne_p : σ c ≠ p := fun h => hσc (by rw [← hp] at h; exact absurd (σ.injective h) (by rintro rfl; exact hσc hp))
    rcases hmem_abc (σ a) with h | h | h | h
    · exact absurd h hσa
    · left
      have hσb_c : σ b = c := by
        rcases hmem_abc (σ b) with hb | hb | hb | hb
        · exfalso
          rcases hmem_abc (σ c) with hc | hc | hc | hc
          · exact hbc.symm (σ.injective (hc.trans hb.symm))
          · exact hac.symm (σ.injective (hc.trans h.symm))
          · exact hσc hc
          · exact hσc_ne_p hc
        · exact absurd hb hσb
        · exact hb
        · exact absurd hb hσb_ne_p
      have hσc_a : σ c = a := by
        rcases hmem_abc (σ c) with hc | hc | hc | hc
        · exact hc
        · exact absurd (σ.injective (hc.trans h.symm)) hac.symm
        · exact absurd hc hσc
        · exact absurd hc hσc_ne_p
      apply Equiv.Perm.ext; intro x
      rcases hmem_abc x with hx | hx | hx | hx
      · rw [hx, h, cyc3_apply_left hbc hab]
      · rw [hx, hσb_c, cyc3_apply_mid]
      · rw [hx, hσc_a, cyc3_apply_right hac hbc]
      · rw [hx, hp, cyc3_apply_other (fun he => hσa (by rw [← he]; exact hp))
          (fun he => hσb (by rw [← he]; exact hp)) (fun he => hσc (by rw [← he]; exact hp))]
    · right
      have hσc_b : σ c = b := by
        rcases hmem_abc (σ c) with hc | hc | hc | hc
        · exfalso
          rcases hmem_abc (σ b) with hb | hb | hb | hb
          · exact hbc (σ.injective (hb.trans hc.symm))
          · exact hσb hb
          · exact hab.symm (σ.injective (hb.trans h.symm))
          · exact hσb_ne_p hb
        · exact hc
        · exact absurd hc hσc
        · exact absurd hc hσc_ne_p
      have hσb_a : σ b = a := by
        rcases hmem_abc (σ b) with hb | hb | hb | hb
        · exact hb
        · exact absurd hb hσb
        · exact absurd (σ.injective (hb.trans h.symm)) hab.symm
        · exact absurd hb hσb_ne_p
      apply Equiv.Perm.ext; intro x
      rcases hmem_abc x with hx | hx | hx | hx
      · rw [hx, h]; symm; apply (cyc3 a b c).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_right hac hbc]
      · rw [hx, hσb_a]; symm; apply (cyc3 a b c).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_left hbc hab]
      · rw [hx, hσc_b]; symm; apply (cyc3 a b c).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_mid]
      · rw [hx, hp]; symm; apply (cyc3 a b c).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          cyc3_apply_other (fun he => hσa (by rw [← he]; exact hp))
          (fun he => hσb (by rw [← he]; exact hp)) (fun he => hσc (by rw [← he]; exact hp))]
    · exact absurd h hσa_ne_p
  have hsupp3 : ∀ x : Fin 4, x ≠ p → σ x ≠ x := by
    intro x hxp
    have hsub : σ.support ⊆ Finset.univ.erase p := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => Equiv.Perm.mem_support.mp hw (h ▸ hp), Finset.mem_univ w⟩
    have heq : σ.support = Finset.univ.erase p :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hσ.card_support])
    exact Equiv.Perm.mem_support.mp (heq ▸ Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩)
  fin_cases p
  · rcases h3cyc_eq 1 2 3 (by decide) (by decide) (by decide)
      (hsupp3 1 (by decide)) (hsupp3 2 (by decide)) (hsupp3 3 (by decide)) with rfl | rfl
    · exact h3
    · exact G4.inv_mem h3
  · have heq : cyc3 (0 : Fin 4) 3 2 = τ_v1 * τ_c3 * τ_v1 :=
      Equiv.Perm.ext fun x => by fin_cases x <;> simp [τ_v1, τ_c3, cyc3, Equiv.swap_apply_def]
    rcases h3cyc_eq 0 3 2 (by decide) (by decide) (by decide)
      (hsupp3 0 (by decide)) (hsupp3 3 (by decide)) (hsupp3 2 (by decide)) with rfl | rfl
    · rw [heq]; exact G4.mul_mem (G4.mul_mem h1 h3) h1
    · rw [heq]; exact G4.inv_mem (G4.mul_mem (G4.mul_mem h1 h3) h1)
  · have heq : cyc3 (3 : Fin 4) 0 1 = τ_v2 * τ_c3 * τ_v2 :=
      Equiv.Perm.ext fun x => by fin_cases x <;> simp [τ_v2, τ_c3, cyc3, Equiv.swap_apply_def]
    rcases h3cyc_eq 3 0 1 (by decide) (by decide) (by decide)
      (hsupp3 3 (by decide)) (hsupp3 0 (by decide)) (hsupp3 1 (by decide)) with rfl | rfl
    · rw [heq]; exact G4.mul_mem (G4.mul_mem h2 h3) h2
    · rw [heq]; exact G4.inv_mem (G4.mul_mem (G4.mul_mem h2 h3) h2)
  · have heq : cyc3 (2 : Fin 4) 1 0 = (τ_v1 * τ_v2) * τ_c3 * (τ_v1 * τ_v2) :=
      Equiv.Perm.ext fun x => by fin_cases x <;> simp [τ_v1, τ_v2, τ_c3, cyc3, Equiv.swap_apply_def]
    rcases h3cyc_eq 2 1 0 (by decide) (by decide) (by decide)
      (hsupp3 2 (by decide)) (hsupp3 1 (by decide)) (hsupp3 0 (by decide)) with rfl | rfl
    · rw [heq]; exact G4.mul_mem (G4.mul_mem h12 h3) h12
    · rw [heq]; exact G4.inv_mem (G4.mul_mem (G4.mul_mem h12 h3) h12)

private lemma fourPile_symm_split {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m)
    (v : Fin m → ZMod 2) :
    ∃ i : ℕ, i < 2 ^ (m - 2) ∧
      (((finCongr hm).trans (binEquiv m)).symm v).val =
        i + ((v ⟨m - 2, by omega⟩).val + 2 * (v ⟨m - 1, by omega⟩).val) * 2 ^ (m - 2) ∧
      ∀ r : Fin m, r.val < m - 2 → ((i / 2 ^ r.val) % 2 : ℕ) = (v r).val := by
  revert hm v
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  intro hm v
  have hsum : (((finCongr hm).trans (binEquiv (m' + 2))).symm v).val =
      ∑ r : Fin (m' + 2), (v r).val * 2 ^ r.val := rfl
  have hm1 : m' + 2 - 1 = m' + 1 := by omega
  simp only [Nat.add_sub_cancel, hm1] at hsum ⊢
  let v_lo : Fin m' → ZMod 2 := fun x => v ⟨x.val, by omega⟩
  let i := ∑ x : Fin m', (v_lo x).val * 2 ^ x.val
  refine ⟨i, bin_sum_lt m' v_lo, ?_, ?_⟩
  · rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hpow1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ']
    rw [hpow1]
    have hlo_eq : (∑ x : Fin m', (v x.castSucc.castSucc).val * 2 ^ x.val) = i := rfl
    rw [hlo_eq]
    have hf1 : (Fin.last m').castSucc = ⟨m', by omega⟩ := Fin.ext rfl
    have hf2 : Fin.last (m' + 1) = ⟨m' + 1, by omega⟩ := Fin.ext rfl
    rw [hf1, hf2]
    ring
  · intro r hr
    exact bin_sum_bit m' v_lo ⟨r.val, hr⟩

private lemma fourPile_sigma_act {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m)
    (v : Fin m → ZMod 2) (r : Fin m) :
    ((finCongr hm).trans (binEquiv m)).permCongrHom (standardShuffle 4 (2 ^ (m - 2))) v r =
      v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ := by
  let e := (finCongr hm).trans (binEquiv m)
  obtain ⟨i, hi_lt, hval, hbit⟩ := fourPile_symm_split hm3 hm v
  set a := (v ⟨m - 2, by omega⟩).val + 2 * (v ⟨m - 1, by omega⟩).val
  have ha_lt : a < 4 := by
    have h1 := ZMod.val_lt (v ⟨m - 2, by omega⟩)
    have h2 := ZMod.val_lt (v ⟨m - 1, by omega⟩)
    omega
  have hfin : e.symm v = ⟨i + a * 2 ^ (m - 2), add_mul_lt_deck hi_lt ha_lt⟩ := Fin.ext hval
  have hshuf : (standardShuffle 4 (2 ^ (m - 2)) (e.symm v)).val = i * 4 + a := by
    rw [hfin]
    exact standardShuffle_apply_coord 4 (2 ^ (m - 2)) hi_lt ha_lt
  change ((((standardShuffle 4 (2 ^ (m - 2)) (e.symm v)).val / 2 ^ r.val) % 2 : ℕ) : ZMod 2) = _
  rw [hshuf]
  by_cases hr0 : r.val = 0
  · have hidx : (⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 2, by omega⟩ := by
      apply Fin.ext; dsimp; rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, hr0, pow_zero, Nat.div_one]
    have hmod2 : (i * 4 + a) % 2 = (v ⟨m - 2, by omega⟩).val := by
      have h1 := ZMod.val_lt (v ⟨m - 2, by omega⟩)
      dsimp only [a]; omega
    rw [hmod2, ZMod.natCast_zmod_val]
  · by_cases hr1 : r.val = 1
    · have hidx : (⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
        apply Fin.ext; dsimp; rw [hr1, show 1 + (m - 2) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hidx, hr1, pow_one]
      have hmod2 : ((i * 4 + a) / 2) % 2 = (v ⟨m - 1, by omega⟩).val := by
        have h1 := ZMod.val_lt (v ⟨m - 2, by omega⟩)
        have h2 := ZMod.val_lt (v ⟨m - 1, by omega⟩)
        dsimp only [a]; omega
      rw [hmod2, ZMod.natCast_zmod_val]
    · have hr2 : 2 ≤ r.val := by omega
      have hidx : (⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨r.val - 2, by omega⟩ := by
        apply Fin.ext; dsimp
        have : r.val + (m - 2) = m + (r.val - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hidx]
      have hpow : 2 ^ r.val = 4 * 2 ^ (r.val - 2) := by
        have : r.val = 2 + (r.val - 2) := by omega
        conv_lhs => rw [this]
        rw [pow_add]; norm_num
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.div_eq_of_lt ha_lt, Nat.zero_add,
        hbit ⟨r.val - 2, by omega⟩ (by dsimp; have := r.isLt; omega), ZMod.natCast_zmod_val]

private lemma fourPile_rho_act {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m)
    (τ : Equiv.Perm (Fin 4)) (v : Fin m → ZMod 2) (r : Fin m) :
    let a : Fin 4 := ⟨(v ⟨m - 2, by omega⟩).val + 2 * (v ⟨m - 1, by omega⟩).val, by
      have h1 := ZMod.val_lt (v ⟨m - 2, by omega⟩)
      have h2 := ZMod.val_lt (v ⟨m - 1, by omega⟩)
      omega⟩
    ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ) v r =
      if r.val = m - 2 then (((τ a).val % 2 : ℕ) : ZMod 2)
      else if r.val = m - 1 then (((τ a).val / 2 : ℕ) : ZMod 2)
      else v r := by
  intro a
  let e := (finCongr hm).trans (binEquiv m)
  obtain ⟨i, hi_lt, hval, hbit⟩ := fourPile_symm_split hm3 hm v
  have hfin : e.symm v = ⟨i + a.val * 2 ^ (m - 2), add_mul_lt_deck hi_lt a.isLt⟩ := Fin.ext hval
  have hpile : (pilePerm 4 (2 ^ (m - 2)) τ (e.symm v)).val = i + (τ a).val * 2 ^ (m - 2) := by
    rw [hfin]
    exact pilePerm_apply_coord 4 (2 ^ (m - 2)) τ hi_lt a.isLt
  change ((((pilePerm 4 (2 ^ (m - 2)) τ (e.symm v)).val / 2 ^ r.val) % 2 : ℕ) : ZMod 2) = _
  rw [hpile]
  by_cases hrm2 : r.val = m - 2
  · simp only [hrm2, ↓reduceIte]
    rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _), Nat.div_eq_of_lt hi_lt, Nat.zero_add]
  · by_cases hrm1 : r.val = m - 1
    · simp only [hrm2, ↓reduceIte]
      simp only [hrm1, ↓reduceIte]
      have hpow : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _),
        Nat.div_eq_of_lt hi_lt, Nat.zero_add]
      have hτ4 : (τ a).val < 4 := (τ a).isLt
      have : ((τ a).val / 2) % 2 = (τ a).val / 2 := by omega
      rw [this]
    · simp only [hrm2, hrm1, ↓reduceIte]
      have hrlt : r.val < m - 2 := by omega
      have hpow : 2 ^ (m - 2) = 2 ^ r.val * (2 * 2 ^ (m - 3 - r.val)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show (τ a).val * (2 ^ r.val * (2 * 2 ^ (m - 3 - r.val))) =
        ((τ a).val * (2 * 2 ^ (m - 3 - r.val))) * 2 ^ r.val by ring,
        Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _),
        show (τ a).val * (2 * 2 ^ (m - 3 - r.val)) =
          ((τ a).val * 2 ^ (m - 3 - r.val)) * 2 by ring,
        Nat.add_mul_mod_self_right, hbit r hrlt, ZMod.natCast_zmod_val]

private lemma τ_v1_bit0 (b0 b1 : ZMod 2) :
    (((τ_v1 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val % 2 : ℕ) : ZMod 2) =
      b0 + 1 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_v1, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma τ_v1_bit1 (b0 b1 : ZMod 2) :
    (((τ_v1 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val / 2 : ℕ) : ZMod 2) =
      b1 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_v1, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma τ_v2_bit0 (b0 b1 : ZMod 2) :
    (((τ_v2 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val % 2 : ℕ) : ZMod 2) =
      b0 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_v2, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma τ_v2_bit1 (b0 b1 : ZMod 2) :
    (((τ_v2 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val / 2 : ℕ) : ZMod 2) =
      b1 + 1 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_v2, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma τ_c3_bit0 (b0 b1 : ZMod 2) :
    (((τ_c3 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val % 2 : ℕ) : ZMod 2) =
      b1 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_c3, cyc3, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma τ_c3_bit1 (b0 b1 : ZMod 2) :
    (((τ_c3 ⟨b0.val + 2 * b1.val, by have := ZMod.val_lt b0; have := ZMod.val_lt b1; omega⟩).val / 2 : ℕ) : ZMod 2) =
      b0 + b1 := by
  fin_cases b0 <;> fin_cases b1 <;>
    simp [τ_c3, cyc3, Equiv.swap_apply_def, ZMod.val_zero, ZMod.val_one] <;> rfl

private lemma fourPile_v1_eq {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m) :
    ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_v1) =
      translationPerm (Pi.single ⟨m - 2, by omega⟩ 1) := by
  apply Equiv.Perm.ext; intro v; funext r
  rw [fourPile_rho_act hm3 hm τ_v1 v r]
  simp only [translationPerm, Equiv.coe_fn_mk, Pi.add_apply]
  by_cases hrm2 : r.val = m - 2
  · have hreq : r = ⟨m - 2, by omega⟩ := Fin.ext hrm2
    rw [hreq]
    simp only [↓reduceIte, Pi.single_eq_same]
    exact τ_v1_bit0 _ _
  · by_cases hrm1 : r.val = m - 1
    · have hreq : r = ⟨m - 1, by omega⟩ := Fin.ext hrm1
      have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨m - 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hreq]
      simp only [show m - 1 ≠ m - 2 by omega, ↓reduceIte, Pi.single_eq_of_ne hne, add_zero]
      exact τ_v1_bit1 _ _
    · have hne : r ≠ ⟨m - 2, by omega⟩ := fun h => hrm2 (congrArg Fin.val h)
      simp [hrm2, hrm1, Pi.single_eq_of_ne hne]

private lemma fourPile_v2_eq {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m) :
    ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_v2) =
      translationPerm (Pi.single ⟨m - 1, by omega⟩ 1) := by
  apply Equiv.Perm.ext; intro v; funext r
  rw [fourPile_rho_act hm3 hm τ_v2 v r]
  simp only [translationPerm, Equiv.coe_fn_mk, Pi.add_apply]
  by_cases hrm2 : r.val = m - 2
  · have hreq : r = ⟨m - 2, by omega⟩ := Fin.ext hrm2
    have hne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [hreq]
    simp only [↓reduceIte, Pi.single_eq_of_ne hne, add_zero]
    exact τ_v2_bit0 _ _
  · by_cases hrm1 : r.val = m - 1
    · have hreq : r = ⟨m - 1, by omega⟩ := Fin.ext hrm1
      rw [hreq]
      simp only [show m - 1 ≠ m - 2 by omega, ↓reduceIte, Pi.single_eq_same]
      exact τ_v2_bit1 _ _
    · have hne : r ≠ ⟨m - 1, by omega⟩ := fun h => hrm1 (congrArg Fin.val h)
      simp [hrm2, hrm1, Pi.single_eq_of_ne hne]

private lemma fourPile_c3_act {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m)
    (v : Fin m → ZMod 2) (r : Fin m) :
    ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3) v r =
      if r.val = m - 2 then v ⟨m - 1, by omega⟩
      else if r.val = m - 1 then v ⟨m - 2, by omega⟩ + v ⟨m - 1, by omega⟩
      else v r := by
  rw [fourPile_rho_act hm3 hm τ_c3 v r]
  by_cases hrm2 : r.val = m - 2
  · simp only [hrm2, ↓reduceIte]
    exact τ_c3_bit0 _ _
  · by_cases hrm1 : r.val = m - 1
    · simp only [hrm2, ↓reduceIte]
      simp only [hrm1, ↓reduceIte]
      exact τ_c3_bit1 _ _
    · simp [hrm2, hrm1]

private lemma fourPile_le_agl2 {m : ℕ} (hm3 : 3 ≤ m) (hm : 4 * 2 ^ (m - 2) = 2 ^ m) :
    (altShuffleGroup 4 (2 ^ (m - 2))).map
      (((finCongr hm).trans (binEquiv m)).permCongrHom.toMonoidHom) ≤ agl2 m := by
  let φ := ((finCongr hm).trans (binEquiv m)).permCongrHom.toMonoidHom
  rw [Subgroup.map_le_iff_le_comap, altShuffleGroup, generalisedShuffleGroup_eq_closure,
    Subgroup.closure_le]
  rintro g (rfl | ⟨τ, hτ, rfl⟩)
  · apply mem_agl2_of_affine
    intro v w; funext r
    change ((finCongr hm).trans (binEquiv m)).permCongrHom (standardShuffle 4 (2 ^ (m - 2))) (v + w) r =
      ((finCongr hm).trans (binEquiv m)).permCongrHom (standardShuffle 4 (2 ^ (m - 2))) v r +
      ((finCongr hm).trans (binEquiv m)).permCongrHom (standardShuffle 4 (2 ^ (m - 2))) w r +
      ((finCongr hm).trans (binEquiv m)).permCongrHom (standardShuffle 4 (2 ^ (m - 2))) 0 r
    rw [fourPile_sigma_act hm3 hm, fourPile_sigma_act hm3 hm, fourPile_sigma_act hm3 hm, fourPile_sigma_act hm3 hm]
    simp
  · have hv1_agl : φ (pilePerm 4 (2 ^ (m - 2)) τ_v1) ∈ agl2 m := by
      change ((finCongr hm).trans (binEquiv m)).permCongrHom _ ∈ agl2 m
      rw [fourPile_v1_eq hm3 hm]
      exact ⟨LinearEquiv.refl (ZMod 2) _, Pi.single ⟨m - 2, by omega⟩ 1, fun _ => rfl⟩
    have hv2_agl : φ (pilePerm 4 (2 ^ (m - 2)) τ_v2) ∈ agl2 m := by
      change ((finCongr hm).trans (binEquiv m)).permCongrHom _ ∈ agl2 m
      rw [fourPile_v2_eq hm3 hm]
      exact ⟨LinearEquiv.refl (ZMod 2) _, Pi.single ⟨m - 1, by omega⟩ 1, fun _ => rfl⟩
    have hc3_agl : φ (pilePerm 4 (2 ^ (m - 2)) τ_c3) ∈ agl2 m := by
      apply mem_agl2_of_affine
      intro v w; funext r
      change ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3) (v + w) r =
        ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3) v r +
        ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3) w r +
        ((finCongr hm).trans (binEquiv m)).permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3) 0 r
      rw [fourPile_c3_act hm3 hm, fourPile_c3_act hm3 hm, fourPile_c3_act hm3 hm, fourPile_c3_act hm3 hm]
      by_cases hrm2 : r.val = m - 2
      · simp [hrm2]
      · by_cases hrm1 : r.val = m - 1
        · simp only [hrm2, ↓reduceIte]
          simp only [hrm1, ↓reduceIte, Pi.add_apply, Pi.zero_apply, add_zero]
          ring
        · simp [hrm2, hrm1]
    have hhom : Subgroup.closure ({τ_v1, τ_v2, τ_c3} : Set (Equiv.Perm (Fin 4))) ≤
        (agl2 m).comap (φ.comp (pilePermHom 4 (2 ^ (m - 2)))) := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact hv1_agl
      · exact hv2_agl
      · exact hc3_agl
    exact hhom (alternatingGroup_fin4_le_closure hτ)

private lemma shift2_pow_act {m : ℕ} (hm3 : 3 ≤ m)
    {S : Equiv.Perm (Fin m → ZMod 2)}
    (hS : ∀ v r, S v r = v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩)
    (k : ℕ) (v : Fin m → ZMod 2) (r : Fin m) :
    (S ^ k) v r = v ⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing r with
  | zero => simp [Nat.mod_eq_of_lt r.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hS, ih]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.succ_mul]
    congr 1; ring

private lemma shift2_inv_pow_act {m : ℕ} (hm3 : 3 ≤ m)
    {S : Equiv.Perm (Fin m → ZMod 2)}
    (hS : ∀ v r, S v r = v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩)
    (k : ℕ) (v : Fin m → ZMod 2) (r : Fin m) :
    (S⁻¹ ^ k) v r = v ⟨(r.val + 2 * k) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hSinv : ∀ u (r' : Fin m), S⁻¹ u r' = u ⟨(r'.val + 2) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro u r'
    have h := congrFun (S.apply_symm_apply u) ⟨(r'.val + 2) % m, Nat.mod_lt _ (by omega)⟩
    rw [hS] at h
    have hidx : ((r'.val + 2) % m + (m - 2)) % m = r'.val := by
      rw [Nat.mod_add_mod, show r'.val + 2 + (m - 2) = r'.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r'.isLt]
    have hfin : (⟨((r'.val + 2) % m + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r' :=
      Fin.ext hidx
    rw [hfin] at h
    exact h
  induction k generalizing r with
  | zero => simp [Nat.mod_eq_of_lt r.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hSinv, ih]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod]
    congr 1; ring

private lemma fourPile_translations_mem {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : Odd m)
    {H : Subgroup (Equiv.Perm (Fin m → ZMod 2))}
    {S : Equiv.Perm (Fin m → ZMod 2)}
    (hS_mem : S ∈ H)
    (hS : ∀ v r, S v r = v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩)
    (hv1_mem : translationPerm (Pi.single ⟨m - 2, by omega⟩ 1) ∈ H)
    (b : Fin m → ZMod 2) :
    translationPerm b ∈ H := by
  have htrans_basis : ∀ i : Fin m, translationPerm (Pi.single i 1) ∈ H := by
    intro i
    let k := ((m + 1) / 2) * (i.val + 2)
    have h2k : (2 * k + (m - 2)) % m = i.val := by
      obtain ⟨j, rfl⟩ := hm_odd
      have hhalf : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      dsimp only [k]; rw [hhalf]
      have heq : 2 * ((j + 1) * (i.val + 2)) + (2 * j + 1 - 2) =
          i.val + (2 * j + 1) * (i.val + 3) := by
        zify [show 2 ≤ 2 * j + 1 by omega]; ring
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hconj : S ^ k * translationPerm (Pi.single ⟨m - 2, by omega⟩ 1) * S⁻¹ ^ k =
        translationPerm (Pi.single i 1) := by
      apply Equiv.Perm.ext; intro v; funext r
      simp only [Equiv.Perm.mul_apply, translationPerm, Equiv.coe_fn_mk, Pi.add_apply]
      rw [shift2_pow_act hm3 hS, Pi.add_apply, shift2_inv_pow_act hm3 hS]
      have hcancel : ((r.val + k * (m - 2)) % m + 2 * k) % m = r.val := by
        rw [Nat.mod_add_mod, show r.val + k * (m - 2) + 2 * k = r.val + m * k by
          have : m - 2 + 2 = m := by omega
          calc r.val + k * (m - 2) + 2 * k = r.val + k * (m - 2 + 2) := by ring
            _ = r.val + m * k := by rw [this, Nat.mul_comm]]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      have hv_eq : v ⟨((r.val + k * (m - 2)) % m + 2 * k) % m, Nat.mod_lt _ (by omega)⟩ = v r :=
        congrArg v (Fin.ext hcancel)
      rw [hv_eq]
      congr 1
      have hiff : (⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨m - 2, by omega⟩ ↔ r = i := by
        constructor
        · intro heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have hstep : r.val = ((r.val + k * (m - 2)) % m + 2 * k) % m := hcancel.symm
          rw [hv, Nat.add_comm (m - 2), h2k] at hstep
          exact Fin.ext hstep
        · intro hri
          rw [hri]
          apply Fin.ext; dsimp
          have hstep : (i.val + k * (m - 2)) % m =
              ((2 * k + (m - 2)) % m + k * (m - 2)) % m := by rw [h2k]
          rw [hstep, Nat.mod_add_mod]
          have : 2 * k + (m - 2) + k * (m - 2) = (m - 2) + m * k := by
            have : m - 2 + 2 = m := by omega
            calc 2 * k + (m - 2) + k * (m - 2) = (m - 2) + k * (m - 2 + 2) := by ring
              _ = (m - 2) + m * k := by rw [this, Nat.mul_comm]
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hri : r = i
      · have h1 := hiff.mpr hri
        rw [h1, hri]; simp
      · have hne : (⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
            ⟨m - 2, by omega⟩ := fun h => hri (hiff.mp h)
        simp [hne, hri]
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (H.pow_mem hS_mem k) hv1_mem) (H.pow_mem (H.inv_mem hS_mem) k)
  have hb : b = ∑ r : Fin m, (b r) • Pi.single (M := fun _ => ZMod 2) r 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hb]
  suffices ∀ s : Finset (Fin m),
      translationPerm (∑ r ∈ s, (b r) • Pi.single (M := fun _ => ZMod 2) r 1) ∈ H from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    convert H.one_mem
    ext v r; simp [translationPerm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hmul : translationPerm ((b a) • Pi.single a 1 +
        ∑ r ∈ s, (b r) • Pi.single r 1) =
        translationPerm ((b a) • Pi.single a 1) *
          translationPerm (∑ r ∈ s, (b r) • Pi.single r 1) := by
      apply Equiv.Perm.ext; intro v; funext r
      simp only [Equiv.Perm.mul_apply, translationPerm, Equiv.coe_fn_mk, Pi.add_apply]
      ring
    rw [hmul]
    refine H.mul_mem ?_ ih
    rcases zmod2_eq_zero_or_one (b a) with h0 | h1
    · rw [h0, zero_smul]
      convert H.one_mem
      ext v r; simp [translationPerm]
    · rw [h1, one_smul]
      exact htrans_basis a

private lemma fourPile_T10_mem {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : Odd m)
    {H : Subgroup (Equiv.Perm (Fin m → ZMod 2))}
    {S C3 : Equiv.Perm (Fin m → ZMod 2)}
    (hS_mem : S ∈ H) (hC3_mem : C3 ∈ H)
    (hS : ∀ v r, S v r = v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩)
    (hC3 : ∀ v r, C3 v r =
      if r.val = m - 2 then v ⟨m - 1, by omega⟩
      else if r.val = m - 1 then v ⟨m - 2, by omega⟩ + v ⟨m - 1, by omega⟩
      else v r) :
    transvectionPerm (⟨1, by omega⟩ : Fin m) ⟨0, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ∈ H := by
  let M0 : Equiv.Perm (Fin m → ZMod 2) := S * C3 * S⁻¹
  let r1 : ℕ := (m + 3) / 2
  let M1 : Equiv.Perm (Fin m → ZMod 2) := S ^ r1 * C3 * S⁻¹ ^ r1
  have hM0_mem : M0 ∈ H := H.mul_mem (H.mul_mem hS_mem hC3_mem) (H.inv_mem hS_mem)
  have hM1_mem : M1 ∈ H :=
    H.mul_mem (H.mul_mem (H.pow_mem hS_mem r1) hC3_mem) (H.pow_mem (H.inv_mem hS_mem) r1)
  have hM0_act : ∀ (v : Fin m → ZMod 2) (r : Fin m),
      M0 v r = if r.val = 0 then v ⟨1, by omega⟩
        else if r.val = 1 then v ⟨0, by omega⟩ + v ⟨1, by omega⟩
        else v r := by
    intro v r
    have hSinv1 : ∀ u (r' : Fin m), S⁻¹ u r' = u ⟨(r'.val + 2) % m, Nat.mod_lt _ (by omega)⟩ := by
      intro u r'; simpa using shift2_inv_pow_act hm3 hS 1 u r'
    change S (C3 (S⁻¹ v)) r = _
    rw [hS, hC3]
    by_cases hr0 : r.val = 0
    · have hidx : (r.val + (m - 2)) % m = m - 2 := by rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hidx, ↓reduceIte]
      simp only [hr0, ↓reduceIte]
      rw [hSinv1]
      congr 1; apply Fin.ext; dsimp
      have : m - 1 + 2 = m + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · by_cases hr1 : r.val = 1
      · have hidx : (r.val + (m - 2)) % m = m - 1 := by
          rw [hr1, show 1 + (m - 2) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hne : m - 1 ≠ m - 2 := by omega
        simp only [hidx, hne, ↓reduceIte]
        simp only [hr0, hr1, ↓reduceIte]
        rw [hSinv1, hSinv1]
        congr 1
        · congr 1; apply Fin.ext; dsimp
          have : m - 2 + 2 = m := by omega
          rw [this, Nat.mod_self]
        · congr 1; apply Fin.ext; dsimp
          have : m - 1 + 2 = m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hr2 : 2 ≤ r.val := by omega
        have hidx : (r.val + (m - 2)) % m = r.val - 2 := by
          have : r.val + (m - 2) = m + (r.val - 2) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne1 : r.val - 2 ≠ m - 2 := by omega
        have hne2 : r.val - 2 ≠ m - 1 := by omega
        simp only [hidx, hne1, hne2, ↓reduceIte]
        simp only [hr0, hr1, ↓reduceIte]
        rw [hSinv1]
        congr 1; apply Fin.ext; dsimp
        rw [show r.val - 2 + 2 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
  have hM1_act : ∀ (v : Fin m → ZMod 2) (r : Fin m),
      M1 v r = if r.val = 1 then v ⟨2, by omega⟩
        else if r.val = 2 then v ⟨1, by omega⟩ + v ⟨2, by omega⟩
        else v r := by
    intro v r
    change (S ^ r1) (C3 ((S⁻¹ ^ r1) v)) r = _
    rw [shift2_pow_act hm3 hS, hC3]
    have h2r1 : (2 * r1) % m = 3 % m := by
      obtain ⟨j, rfl⟩ := hm_odd
      have hr1_eq : r1 = j + 2 := by dsimp [r1]; omega
      rw [hr1_eq, show 2 * (j + 2) = (2 * j + 1) + 3 by omega, Nat.add_mod_left]
    have hrm2 : ∀ x : ℕ, x < m → (x + r1 * (m - 2)) % m = (x + m - 3 % m) % m := by
      intro x hx
      obtain ⟨j, rfl⟩ := hm_odd
      have hr1_eq : r1 = j + 2 := by dsimp [r1]; omega
      rw [hr1_eq]
      rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj2
      · have : (x + 3 * (3 - 2)) % 3 = x % 3 := by omega
        have : (x + 3 - 3 % 3) % 3 = x % 3 := by omega
        omega
      · have h3 : 3 % (2 * j + 1) = 3 := Nat.mod_eq_of_lt (by omega)
        rw [h3]
        have heq : x + (j + 2) * (2 * j + 1 - 2) = (x + (2 * j + 1) - 3) + (2 * j + 1) * j := by
          zify [show 2 ≤ 2 * j + 1 by omega, show 3 ≤ x + (2 * j + 1) by omega]; ring
        rw [heq, Nat.add_mul_mod_self_left]
    have hadd2r1 : ∀ a : ℕ, (a + 2 * r1) % m = (a + 3) % m := by
      intro a; rw [Nat.add_mod, h2r1, ← Nat.add_mod]
    by_cases hr1 : r.val = 1
    · have hidx : (r.val + r1 * (m - 2)) % m = m - 2 := by
        rw [hrm2 r.val r.isLt, hr1]
        rcases eq_or_lt_of_le hm3 with rfl | hm5
        · decide
        · rw [Nat.mod_eq_of_lt (by omega : 3 < m), show 1 + m - 3 = m - 2 by omega,
            Nat.mod_eq_of_lt (by omega)]
      simp only [hidx, ↓reduceIte]
      simp only [hr1, ↓reduceIte]
      rw [shift2_inv_pow_act hm3 hS]
      congr 1; apply Fin.ext; dsimp
      rw [hadd2r1, show m - 1 + 3 = m + 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · by_cases hr2 : r.val = 2
      · have hidx : (r.val + r1 * (m - 2)) % m = m - 1 := by
          rw [hrm2 r.val r.isLt, hr2]
          rcases eq_or_lt_of_le hm3 with rfl | hm5
          · decide
          · rw [Nat.mod_eq_of_lt (by omega : 3 < m), show 2 + m - 3 = m - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
        have hne : m - 1 ≠ m - 2 := by omega
        simp only [hidx, hne, ↓reduceIte]
        simp only [hr1, hr2, ↓reduceIte]
        rw [shift2_inv_pow_act hm3 hS, shift2_inv_pow_act hm3 hS]
        congr 1
        · congr 1; apply Fin.ext; dsimp
          rw [hadd2r1, show m - 2 + 3 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · congr 1; apply Fin.ext; dsimp
          rw [hadd2r1, show m - 1 + 3 = m + 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hne1 : (r.val + r1 * (m - 2)) % m ≠ m - 2 := by
          intro h; rw [hrm2 r.val r.isLt] at h
          rcases eq_or_lt_of_le hm3 with rfl | hm5
          · have := r.isLt; omega
          · rw [Nat.mod_eq_of_lt (by omega : 3 < m)] at h
            have := r.isLt
            by_cases hr0 : r.val = 0
            · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
            · have : r.val + m - 3 = m + (r.val - 3) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
        have hne2 : (r.val + r1 * (m - 2)) % m ≠ m - 1 := by
          intro h; rw [hrm2 r.val r.isLt] at h
          rcases eq_or_lt_of_le hm3 with rfl | hm5
          · have := r.isLt; omega
          · rw [Nat.mod_eq_of_lt (by omega : 3 < m)] at h
            have := r.isLt
            by_cases hr0 : r.val = 0
            · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
            · have : r.val + m - 3 = m + (r.val - 3) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
        simp only [hr1, hr2, hne1, hne2, ↓reduceIte]
        rw [shift2_inv_pow_act hm3 hS]
        congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, show r.val + r1 * (m - 2) + 2 * r1 = r.val + m * r1 by
          have : m - 2 + 2 = m := by omega
          calc r.val + r1 * (m - 2) + 2 * r1 = r.val + r1 * (m - 2 + 2) := by ring
            _ = r.val + m * r1 := by rw [this, Nat.mul_comm]]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  have hM1_inv : ∀ (v : Fin m → ZMod 2) (r : Fin m),
      M1⁻¹ v r = if r.val = 1 then v ⟨1, by omega⟩ + v ⟨2, by omega⟩
        else if r.val = 2 then v ⟨1, by omega⟩
        else v r := by
    intro v r
    have h := congrFun (M1.apply_symm_apply v)
    have h1 := h ⟨1, by omega⟩; rw [hM1_act] at h1; simp only [↓reduceIte] at h1
    have h2 := h ⟨2, by omega⟩; rw [hM1_act] at h2
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2
    by_cases hr1 : r.val = 1
    · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hreq]
      simp only [↓reduceIte]
      have : M1⁻¹ v ⟨1, by omega⟩ + M1⁻¹ v ⟨2, by omega⟩ + M1⁻¹ v ⟨2, by omega⟩ =
          v ⟨2, by omega⟩ + v ⟨1, by omega⟩ := by
        change (Equiv.symm M1) v ⟨1, by omega⟩ + (Equiv.symm M1) v ⟨2, by omega⟩ +
          (Equiv.symm M1) v ⟨2, by omega⟩ = _
        rw [h2, h1]
      rw [add_assoc, zmod2_add_self, add_zero, add_comm] at this
      exact this
    · by_cases hr2 : r.val = 2
      · have hreq : r = ⟨2, by omega⟩ := Fin.ext hr2; rw [hreq]
        simpa using h1
      · have hr := h r; rw [hM1_act] at hr
        simp [hr1, hr2] at hr ⊢; exact hr
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have hi10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  -- 5-syllable basis swap `S01 = M1⁻¹ * (M0 * M1 * M0) * M1⁻¹` swapping coordinates `0 ↔ 1`:
  let S01 : Equiv.Perm (Fin m → ZMod 2) := M1⁻¹ * M0 * M1 * M0 * M1⁻¹
  have hS01_mem : S01 ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hM1_mem) hM0_mem) hM1_mem) hM0_mem)
      (H.inv_mem hM1_mem)
  have hS01_act : ∀ (v : Fin m → ZMod 2) (r : Fin m),
      S01 v r = if r.val = 0 then v i1 else if r.val = 1 then v i0 else v r := by
    intro v r
    dsimp only [S01]
    simp only [Equiv.Perm.mul_apply]
    set v1 := M1⁻¹ v
    set v2 := M0 v1
    set v3 := M1 v2
    set v4 := M0 v3
    set v5 := M1⁻¹ v4
    have hv1_0 : v1 i0 = v i0 := by simpa [v1, i0] using hM1_inv v i0
    have hv1_1 : v1 i1 = v i1 + v i2 := by simpa [v1, i1, i2] using hM1_inv v i1
    have hv1_2 : v1 i2 = v i1 := by simpa [v1, i1, i2] using hM1_inv v i2
    have hv2_0 : v2 i0 = v1 i1 := by simpa [v2, i0, i1] using hM0_act v1 i0
    have hv2_1 : v2 i1 = v1 i0 + v1 i1 := by simpa [v2, i0, i1] using hM0_act v1 i1
    have hv2_2 : v2 i2 = v1 i2 := by simpa [v2, i2] using hM0_act v1 i2
    have hv3_0 : v3 i0 = v2 i0 := by simpa [v3, i0] using hM1_act v2 i0
    have hv3_1 : v3 i1 = v2 i2 := by simpa [v3, i1, i2] using hM1_act v2 i1
    have hv3_2 : v3 i2 = v2 i1 + v2 i2 := by simpa [v3, i1, i2] using hM1_act v2 i2
    have hv4_0 : v4 i0 = v3 i1 := by simpa [v4, i0, i1] using hM0_act v3 i0
    have hv4_1 : v4 i1 = v3 i0 + v3 i1 := by simpa [v4, i0, i1] using hM0_act v3 i1
    have hv4_2 : v4 i2 = v3 i2 := by simpa [v4, i2] using hM0_act v3 i2
    have hv5_0 : v5 i0 = v4 i0 := by simpa [v5, i0] using hM1_inv v4 i0
    have hv5_1 : v5 i1 = v4 i1 + v4 i2 := by simpa [v5, i1, i2] using hM1_inv v4 i1
    have hv5_2 : v5 i2 = v4 i1 := by simpa [v5, i1, i2] using hM1_inv v4 i2
    by_cases hr0 : r.val = 0
    · have hreq : r = i0 := Fin.ext hr0; subst hreq
      dsimp only [i0]
      simp only [↓reduceIte]
      rw [hv5_0, hv4_0, hv3_1, hv2_2, hv1_2]
    · by_cases hr1 : r.val = 1
      · have hreq : r = i1 := Fin.ext hr1; subst hreq
        dsimp only [i1]
        simp only [Nat.one_ne_zero, ↓reduceIte]
        rw [hv5_1, hv4_1, hv4_2, hv3_0, hv3_1, hv3_2, hv2_0, hv2_1, hv2_2, hv1_0, hv1_1, hv1_2]
        generalize v i0 = a, v i1 = b, v i2 = c; revert a b c; decide
      · by_cases hr2 : r.val = 2
        · have hreq : r = i2 := Fin.ext hr2; subst hreq
          dsimp only [i2]
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          rw [hv5_2, hv4_1, hv3_0, hv3_1, hv2_0, hv2_2, hv1_1, hv1_2]
          generalize v i1 = b, v i2 = c; revert b c; decide
        · simp only [hr0, hr1, ↓reduceIte]
          have h5 : v5 r = v4 r := by have := hM1_inv v4 r; simp [hr1, hr2] at this; exact this
          have h4 : v4 r = v3 r := by have := hM0_act v3 r; simp [hr0, hr1] at this; exact this
          have h3 : v3 r = v2 r := by have := hM1_act v2 r; simp [hr1, hr2] at this; exact this
          have h2 : v2 r = v1 r := by have := hM0_act v1 r; simp [hr0, hr1] at this; exact this
          have h1 : v1 r = v r := by have := hM1_inv v r; simp [hr1, hr2] at this; exact this
          rw [h5, h4, h3, h2, h1]
  -- 1-step elementary transvection `M0 * S01 = transvectionPerm i1 i0` (right action: `S_{0,1} M_0`):
  have hT_eq : M0 * S01 = transvectionPerm i1 i0 hi10 := by
    ext v r
    simp only [Equiv.Perm.mul_apply, transvectionPerm, Equiv.coe_fn_mk]
    rw [hM0_act]
    by_cases hr0 : r.val = 0
    · have hreq : r = i0 := Fin.ext hr0; subst hreq
      have hne : i0 ≠ i1 := hi10.symm
      simp only [hne, ↓reduceIte]
      dsimp only [i0]
      simp only [↓reduceIte]
      simpa [i0, i1] using hS01_act v i1
    · by_cases hr1 : r.val = 1
      · have hreq : r = i1 := Fin.ext hr1; subst hreq
        simp only [↓reduceIte]
        have h01 : (i1 : Fin m).val ≠ 0 := by dsimp [i1]; decide
        have h11 : (i1 : Fin m).val = 1 := rfl
        simp only [h01, h11, ↓reduceIte]
        change S01 v i0 + S01 v i1 = v i1 + v i0
        rw [show S01 v i0 = v i1 by simpa [i0, i1] using hS01_act v i0,
          show S01 v i1 = v i0 by simpa [i0, i1] using hS01_act v i1]
      · have hne : r ≠ i1 := fun h => hr1 (congrArg Fin.val h)
        simp only [hr0, hr1, hne, ↓reduceIte]
        have := hS01_act v r; simp [hr0, hr1] at this; exact this
  rw [← hT_eq]
  exact H.mul_mem hM0_mem hS01_mem

private lemma fourPile_all_transvections_mem {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : Odd m)
    {H : Subgroup (Equiv.Perm (Fin m → ZMod 2))}
    {S : Equiv.Perm (Fin m → ZMod 2)}
    (hS_mem : S ∈ H)
    (hS : ∀ v r, S v r = v ⟨(r.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩)
    (hT10_mem : transvectionPerm (⟨1, by omega⟩ : Fin m) ⟨0, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ∈ H)
    (a b : Fin m) (hab : a ≠ b) :
    transvectionPerm a b hab ∈ H := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hT_adj : ∀ (i : Fin m) (hne : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ i),
      transvectionPerm ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ i hne ∈ H := by
    intro i hne
    let k := ((m + 1) / 2) * i.val
    have h2k : (2 * k) % m = i.val := by
      obtain ⟨j, rfl⟩ := hm_odd
      have hhalf : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      dsimp only [k]; rw [hhalf]
      have : 2 * ((j + 1) * i.val) = i.val + (2 * j + 1) * i.val := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hconj : S ^ k * transvectionPerm i1 i0 hi10 * S⁻¹ ^ k =
        transvectionPerm ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ i hne := by
      apply Equiv.Perm.ext; intro v; funext r
      simp only [Equiv.Perm.mul_apply, transvectionPerm, Equiv.coe_fn_mk]
      rw [shift2_pow_act hm3 hS]
      have hcancel : ∀ x : Fin m, ((x.val + k * (m - 2)) % m + 2 * k) % m = x.val := fun x => by
        rw [Nat.mod_add_mod, show x.val + k * (m - 2) + 2 * k = x.val + m * k by
          have : m - 2 + 2 = m := by omega
          calc x.val + k * (m - 2) + 2 * k = x.val + k * (m - 2 + 2) := by ring
            _ = x.val + m * k := by rw [this, Nat.mul_comm]]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      have hiff : (⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 ↔
          r = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        constructor
        · intro h
          have hv := congrArg Fin.val h; dsimp [i1] at hv
          have hr := hcancel r
          rw [hv, Nat.add_mod, h2k, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.add_comm 1] at hr
          exact Fin.ext hr.symm
        · rintro rfl
          apply Fin.ext; dsimp [i1]
          have : ((i.val + 1) % m + k * (m - 2)) % m = (1 + (2 * k + k * (m - 2))) % m := by
            rw [Nat.mod_add_mod, ← h2k, Nat.add_assoc, Nat.mod_add_mod,
              Nat.add_comm (2 * k), Nat.add_assoc, Nat.add_comm (k * (m - 2))]
          rw [this]
          have : 1 + (2 * k + k * (m - 2)) = 1 + m * k := by
            have : m - 2 + 2 = m := by omega
            calc 1 + (2 * k + k * (m - 2)) = 1 + k * (m - 2 + 2) := by ring
              _ = 1 + m * k := by rw [this, Nat.mul_comm]
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hri : r = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      · have h1 : (⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 := hiff.mpr hri
        simp only [h1, ↓reduceIte]
        simp only [hri, ↓reduceIte]
        rw [shift2_inv_pow_act hm3 hS, shift2_inv_pow_act hm3 hS]
        congr 1
        · congr 1; apply Fin.ext; dsimp [i1]
          rw [Nat.add_mod, h2k, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.add_comm 1]
        · congr 1; apply Fin.ext; dsimp [i0]; simpa using h2k
      · have hne' : (⟨(r.val + k * (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ i1 :=
          fun h => hri (hiff.mp h)
        simp only [hne', ↓reduceIte]
        simp only [hri, ↓reduceIte]
        rw [shift2_inv_pow_act hm3 hS]
        exact congrArg v (Fin.ext (hcancel r))
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (H.pow_mem hS_mem k) hT10_mem) (H.pow_mem (H.inv_mem hS_mem) k)
  have hT_dist : ∀ (d : ℕ), 1 ≤ d → d < m → ∀ (i : Fin m)
      (hne : (⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ i),
      transvectionPerm ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩ i hne ∈ H := by
    intro d
    induction d with
    | zero => intro h1; omega
    | succ d ih =>
      intro _ hdlt i hne
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · exact hT_adj i hne
      · let b' : Fin m := ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩
        let a' : Fin m := ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩
        have hab' : a' ≠ b' := by
          intro h
          have hv := congrArg Fin.val h; dsimp [a', b'] at hv
          have hmod_eq : (i.val + d + 1) % m = (i.val + d) % m := by rw [Nat.add_assoc]; exact hv
          have hlt1 : (i.val + d) % m < m := Nat.mod_lt _ (by omega)
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod_eq
          by_cases htop : (i.val + d) % m + 1 < m
          · rw [Nat.mod_eq_of_lt htop] at hmod_eq; omega
          · have htop_eq : (i.val + d) % m + 1 = m := by omega
            rw [htop_eq, Nat.mod_self] at hmod_eq; omega
        have hbi' : b' ≠ i := by
          intro h
          have hv := congrArg Fin.val h; dsimp [b'] at hv
          have hi := i.isLt
          by_cases hsum : i.val + d < m
          · rw [Nat.mod_eq_of_lt hsum] at hv; omega
          · have : i.val + d = m + (i.val + d - m) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        have ha_eq : a' = ⟨(b'.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [a', b']
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hTab : transvectionPerm a' b' hab' ∈ H := by
          have h := hT_adj b' (ha_eq ▸ hab')
          have heq : transvectionPerm a' b' hab' = transvectionPerm ⟨(b'.val + 1) % m, Nat.mod_lt _ (by omega)⟩ b' (ha_eq ▸ hab') := by
            ext v r; simp [transvectionPerm, ha_eq]
          rwa [heq]
        have hTbi : transvectionPerm b' i hbi' ∈ H := ih hdpos (by omega) i hbi'
        rw [← transvectionPerm_comm hab' hbi' hne]
        exact H.mul_mem (H.mul_mem (H.mul_mem hTab hTbi) hTab) hTbi
  let d := (a.val + m - b.val) % m
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    dsimp only [d] at hd0
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : b.val ≤ a.val
    · have : a.val + m - b.val = m + (a.val - b.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hd0
      exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
  have hdlt : d < m := Nat.mod_lt _ (by omega)
  have hbd : (⟨(b.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := by
    apply Fin.ext; dsimp [d]
    rw [Nat.add_mod_mod]
    have ha := a.isLt; have hb := b.isLt
    have : b.val + (a.val + m - b.val) = a.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have h := hT_dist d hd1 hdlt b (hbd.symm ▸ hab)
  have heq : transvectionPerm a b hab = transvectionPerm ⟨(b.val + d) % m, Nat.mod_lt _ (by omega)⟩ b (hbd.symm ▸ hab) := by
    ext v r; simp [transvectionPerm, hbd]
  rwa [heq]

theorem altShuffleGroup_four_affine_isomorphic {n m : ℕ} (hn : 1 ≤ n) (hm_odd : Odd m)
    (hm : 4 * n = 2 ^ m) :
    PermIsomorphic (altShuffleGroup 4 n) (agl2 m) := by
  have hm3 : 3 ≤ m := by
    obtain ⟨j, rfl⟩ := hm_odd
    by_contra hlt
    have hj0 : j = 0 := by omega
    subst hj0
    simp at hm
    omega
  have hn_eq : n = 2 ^ (m - 2) := by
    have hmul : 4 * n = 4 * 2 ^ (m - 2) := by
      rw [hm]
      have : m = 2 + (m - 2) := by omega
      conv_lhs => rw [this]
      rw [pow_add]; norm_num
    omega
  subst hn_eq
  let e : Fin (4 * 2 ^ (m - 2)) ≃ (Fin m → ZMod 2) := (finCongr hm).trans (binEquiv m)
  refine ⟨e, le_antisymm (fourPile_le_agl2 hm3 hm) ?_⟩
  let H := (altShuffleGroup 4 (2 ^ (m - 2))).map e.permCongrHom.toMonoidHom
  let S := e.permCongrHom (standardShuffle 4 (2 ^ (m - 2)))
  let C3 := e.permCongrHom (pilePerm 4 (2 ^ (m - 2)) τ_c3)
  have hS_mem : S ∈ H := ⟨standardShuffle 4 (2 ^ (m - 2)), standardShuffle_mem_altShuffleGroup _ _, rfl⟩
  have hC3_mem : C3 ∈ H := ⟨pilePerm 4 (2 ^ (m - 2)) τ_c3, pilePerm_mem_altShuffleGroup τ_c3_mem_alt, rfl⟩
  have hv1_mem : translationPerm (Pi.single ⟨m - 2, by omega⟩ 1) ∈ H :=
    (fourPile_v1_eq hm3 hm) ▸ ⟨pilePerm 4 (2 ^ (m - 2)) τ_v1, pilePerm_mem_altShuffleGroup τ_v1_mem_alt, rfl⟩
  have hT10_mem := fourPile_T10_mem hm3 hm_odd hS_mem hC3_mem (fourPile_sigma_act hm3 hm) (fourPile_c3_act hm3 hm)
  have hT_all : ∀ (a b : Fin m) (hab : a ≠ b), transvectionPerm a b hab ∈ H :=
    fourPile_all_transvections_mem hm3 hm_odd hS_mem (fourPile_sigma_act hm3 hm) hT10_mem
  have htrans_all : ∀ b : Fin m → ZMod 2, translationPerm b ∈ H :=
    fourPile_translations_mem hm3 hm_odd hS_mem (fourPile_sigma_act hm3 hm) hv1_mem
  rintro g ⟨L, b, hg⟩
  have hL : L.toEquiv ∈ H := linearEquiv_mem_of_all_transvections hT_all L
  have hb : translationPerm b ∈ H := htrans_all b
  have hgeq : g = translationPerm b * L.toEquiv := by
    ext v r
    simp only [Equiv.Perm.mul_apply, translationPerm, Equiv.coe_fn_mk, Pi.add_apply]
    exact congrFun (hg v) r
  rw [hgeq]
  exact H.mul_mem hb hL

end FourPileAffine

end XiaZhang2304
