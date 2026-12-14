module

public import TwoTransitive
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# UniversalTwoTrans: Case-Free Universal 2-Transitivity for All `k ≥ 4`

Formalizes Section 4 of the paper: a completely case-free proof that for **every** integer `k ≥ 4`,
**every** 2-transitive pile subgroup `P ≤ Sym(Fin k)` (in particular `P = A_k`), and **every**
integer `n ≥ 1` that is not a power of `k`, the generalised shuffle group `Sh(P, n)` is
2-transitive on `Fin (k * n)`.

## Proof structure (mirroring Section 4)
1. **Alternating 2-transitivity** (`alternatingGroup_isTwoTrans`): `A_k` is 2-transitive on
   `Fin k` for all `k ≥ 4`.
2. **`(B, M)`-coordinates** (`coordB`, `coordM`, `mkBM`): packages the `k^d`-array transpose
   coordinates of Proposition 3.1(4), under which `ρ_γ` and `u_d(τ)` preserve `B ∈ [k^s]` and act
   independently on `M = kX + x_s ∈ [kt]`.
3. **`K_0`-connectivity on `[t, kt)`** (`K0_orbit_connected_on_slice`, Lemma 4.1): for every fixed
   `B ∈ [k^s]`, all elements with `M ∈ [t, kt)` lie in a single orbit of
   `K_0 = ⟨ρ_γ, u_d(τ) | γ, τ ∈ Stab_P(0)⟩ ≤ Stab_G(0)`.
4. **Universal 2-transitivity** (`generalisedShuffleGroup_isTwoTrans_ge4`, Theorem 4.2):
   combines `σ`-scaling, `s` iterations of `(K_0-align to kt - 1, then apply σ)`, and a final
   `K_0`-move to prove `H = ⟨σ, K_0⟩ ≤ Stab_G(0)` is transitive on `[kn] \ {0}`.
5. **Unified 2-transitivity for `k ≥ 3`** (`altShuffleGroup_isTwoTrans`): combines Theorem 4.2
   (`k ≥ 4`) with Theorem 6.2 (`k = 3`, `altShuffleGroup_isTwoTrans_k3`).
-/

/-! ## 1. Alternating group `A_k` is 2-transitive for `k ≥ 4` -/

/-- For every `k ≥ 4`, the alternating group `A_k` is 2-transitive on `Fin k`. -/
theorem alternatingGroup_isTwoTrans {k : ℕ} (hk : 4 ≤ k) :
    IsTwoTrans (alternatingGroup (Fin k)) := by
  intro a b c d hab hcd
  let s1 : Equiv.Perm (Fin k) := Equiv.swap a c
  let b' : Fin k := s1 b
  have hb'c : b' ≠ c := by
    intro h
    have : s1 b = s1 a := by simpa [b', s1, Equiv.swap_apply_left] using h
    exact hab (s1.injective this).symm
  let σ : Equiv.Perm (Fin k) := Equiv.swap b' d * s1
  have hσa : σ a = c := by
    simp only [σ, Equiv.Perm.mul_apply, s1, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hb'c.symm hcd
  have hσb : σ b = d := by
    simp only [σ, Equiv.Perm.mul_apply]
    change Equiv.swap b' d b' = d
    exact Equiv.swap_apply_left b' d
  by_cases hsign : Equiv.Perm.sign σ = 1
  · exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hsign, hσa, hσb⟩
  · have hsign_neg : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · exact absurd h1 hsign
      · exact h1
    let S : Finset (Fin k) := (Finset.univ.erase c).erase d
    have hcard : 2 ≤ S.card := by
      have hc_mem : c ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ c
      have hd_mem : d ∈ (Finset.univ : Finset (Fin k)).erase c :=
        Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩
      have h1 : S.card + 1 = ((Finset.univ : Finset (Fin k)).erase c).card :=
        Finset.card_erase_add_one hd_mem
      have h2 : ((Finset.univ : Finset (Fin k)).erase c).card + 1 = k := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_erase_add_one hc_mem
      omega
    obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have huc : u ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).1
    have hud : u ≠ d := (Finset.mem_erase.mp huS).1
    have hvc : v ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hvS).2).1
    have hvd : v ≠ d := (Finset.mem_erase.mp hvS).1
    refine ⟨Equiv.swap u v * σ, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap huv, hsign_neg]
      decide
    · simp only [Equiv.Perm.mul_apply, hσa]
      exact Equiv.swap_apply_of_ne_of_ne huc.symm hvc.symm
    · simp only [Equiv.Perm.mul_apply, hσb]
      exact Equiv.swap_apply_of_ne_of_ne hud.symm hvd.symm

/-! ## 2. `(B, M)`-coordinates and actions of `ρ_γ` and `u_d(τ)` -/

section BMCoords

/-- The slice index `B(x) = (x / t) % k^s ∈ [k^s]` in digit-residual coordinates. -/
def coordB (k s t : ℕ) (x : Fin (k * (k ^ s * t))) : ℕ :=
  (x.val / t) % k ^ s

/-- The `k^d`-array transpose coordinate `M(x) = k * (x % t) + (x / t) / k^s ∈ [k * t]`. -/
def coordM (k s t : ℕ) (x : Fin (k * (k ^ s * t))) : ℕ :=
  k * (x.val % t) + (x.val / t) / k ^ s

private lemma coordB_lt {k s t : ℕ} (hk : 1 ≤ k) (x : Fin (k * (k ^ s * t))) :
    coordB k s t x < k ^ s :=
  Nat.mod_lt _ (pow_pos hk s)

private lemma coordM_lt {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (x : Fin (k * (k ^ s * t))) :
    coordM k s t x < k * t := by
  have hX : x.val % t < t := Nat.mod_lt _ ht
  have hq : x.val / t < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hxs : (x.val / t) / k ^ s < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (by rw [pow_succ', Nat.mul_comm]))
  calc k * (x.val % t) + (x.val / t) / k ^ s
      < k * (x.val % t) + k := Nat.add_lt_add_left hxs _
    _ = k * (x.val % t + 1) := by rw [Nat.mul_succ]
    _ ≤ k * t := Nat.mul_le_mul_left k hX

/-- Reconstruct `x ∈ Fin (k * (k^s * t))` from its `(B, M)` coordinates. -/
def mkBM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (B M : ℕ) (hB : B < k ^ s) (hM : M < k * t) : Fin (k * (k ^ s * t)) :=
  ⟨((M % k) * k ^ s + B) * t + M / k, by
    have hxs : M % k < k := Nat.mod_lt _ hk
    have hX : M / k < t := Nat.div_lt_of_lt_mul hM
    have hq : (M % k) * k ^ s + B < k ^ (s + 1) := by
      calc (M % k) * k ^ s + B < (M % k) * k ^ s + k ^ s := Nat.add_lt_add_left hB _
        _ = (M % k + 1) * k ^ s := by rw [Nat.succ_mul]
        _ ≤ k * k ^ s := Nat.mul_le_mul_right _ hxs
        _ = k ^ (s + 1) := by rw [pow_succ']
    have hkn : k * (k ^ s * t) = k ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
    rw [hkn]
    calc ((M % k) * k ^ s + B) * t + M / k
        < ((M % k) * k ^ s + B) * t + t := Nat.add_lt_add_left hX _
      _ = ((M % k) * k ^ s + B + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ (s + 1) * t := Nat.mul_le_mul_right t hq⟩

private lemma mkBM_eq_of_eq {k s t : ℕ} {hk : 1 ≤ k} {ht : 1 ≤ t}
    {B₁ B₂ M₁ M₂ : ℕ} {hB₁ : B₁ < k ^ s} {hB₂ : B₂ < k ^ s}
    {hM₁ : M₁ < k * t} {hM₂ : M₂ < k * t}
    (hB : B₁ = B₂) (hM : M₁ = M₂) :
    mkBM hk ht B₁ M₁ hB₁ hM₁ = mkBM hk ht B₂ M₂ hB₂ hM₂ := by
  subst hB; subst hM; rfl

private lemma coordB_mkBM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {B M : ℕ} (hB : B < k ^ s) (hM : M < k * t) :
    coordB k s t (mkBM hk ht B M hB hM) = B := by
  have hX : M / k < t := Nat.div_lt_of_lt_mul hM
  dsimp only [coordB, mkBM]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB]

private lemma coordM_mkBM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {B M : ℕ} (hB : B < k ^ s) (hM : M < k * t) :
    coordM k s t (mkBM hk ht B M hB hM) = M := by
  have hX : M / k < t := Nat.div_lt_of_lt_mul hM
  have hpow : 0 < k ^ s := pow_pos hk s
  dsimp only [coordM, mkBM]
  rw [Nat.add_comm (((M % k) * k ^ s + B) * t) (M / k),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX,
    Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add,
    Nat.add_comm ((M % k) * k ^ s) B,
    Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hB, Nat.zero_add,
    Nat.div_add_mod]

private lemma mkBM_coordB_coordM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (x : Fin (k * (k ^ s * t))) :
    mkBM hk ht (coordB k s t x) (coordM k s t x) (coordB_lt hk x) (coordM_lt hk ht x) = x := by
  apply Fin.ext
  have hq : x.val / t < k ^ (s + 1) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
  have hxs : (x.val / t) / k ^ s < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (by rw [pow_succ', Nat.mul_comm]))
  dsimp only [mkBM, coordB, coordM]
  have hmod : (k * (x.val % t) + (x.val / t) / k ^ s) % k = (x.val / t) / k ^ s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hxs]
  have hdiv : (k * (x.val % t) + (x.val / t) / k ^ s) / k = x.val % t := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hxs, add_zero]
  rw [hmod, hdiv, Nat.div_add_mod', Nat.div_add_mod']

/-- Proposition 3.1(4a): `ρ_γ` preserves `B` and maps `M = kX + a` to `kX + γ(a)`. -/
private lemma pilePerm_mkBM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (γ : Equiv.Perm (Fin k)) {B M : ℕ} (hB : B < k ^ s) (hM : M < k * t) :
    pilePerm k (k ^ s * t) γ (mkBM hk ht B M hB hM) =
      mkBM hk ht B (k * (M / k) + (γ ⟨M % k, Nat.mod_lt _ hk⟩).val) hB (by
        have hX : M / k < t := Nat.div_lt_of_lt_mul hM
        have ha' : (γ ⟨M % k, Nat.mod_lt _ hk⟩).val < k := (γ _).isLt
        calc k * (M / k) + (γ ⟨M % k, Nat.mod_lt _ hk⟩).val
            < k * (M / k) + k := Nat.add_lt_add_left ha' _
          _ = k * (M / k + 1) := by rw [Nat.mul_succ]
          _ ≤ k * t := Nat.mul_le_mul_left k hX) := by
  have hX : M / k < t := Nat.div_lt_of_lt_mul hM
  have ha : M % k < k := Nat.mod_lt _ hk
  have ha' : (γ ⟨M % k, ha⟩).val < k := (γ _).isLt
  have hrem : B * t + M / k < k ^ s * t := by
    calc B * t + M / k < B * t + t := Nat.add_lt_add_left hX _
      _ = (B + 1) * t := by rw [Nat.succ_mul]
      _ ≤ k ^ s * t := Nat.mul_le_mul_right t hB
  have hfin : mkBM hk ht B M hB hM =
      ⟨(B * t + M / k) + (M % k) * (k ^ s * t), add_mul_lt_deck hrem ha⟩ := by
    apply Fin.ext; dsimp only [mkBM]; ring
  apply Fin.ext
  rw [hfin, pilePerm_apply_coord k (k ^ s * t) γ hrem ha]
  dsimp only [mkBM]
  have hmod' : (k * (M / k) + (γ ⟨M % k, ha⟩).val) % k = (γ ⟨M % k, ha⟩).val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
  have hdiv' : (k * (M / k) + (γ ⟨M % k, ha⟩).val) / k = M / k := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt ha', add_zero]
  rw [hmod', hdiv']
  ring

/-- Proposition 3.1(4b): `u_d(τ)` preserves `B` and maps `M = q_0 t + r_0` to `τ(q_0) t + r_0`. -/
private lemma uDPerm_mkBM {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (τ : Equiv.Perm (Fin k)) {B M : ℕ} (hB : B < k ^ s) (hM : M < k * t) :
    uPowPerm k (k ^ s * t) (s + 1) τ (mkBM hk ht B M hB hM) =
      mkBM hk ht B ((τ ⟨M / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hM (Nat.mul_comm k t))⟩).val * t + M % t) hB (by
        have hrm : M % t < t := Nat.mod_lt _ ht
        have hq' : (τ ⟨M / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hM (Nat.mul_comm k t))⟩).val < k := (τ _).isLt
        calc (τ _).val * t + M % t < (τ _).val * t + t := Nat.add_lt_add_left hrm _
          _ = ((τ _).val + 1) * t := by rw [Nat.succ_mul]
          _ ≤ k * t := Nat.mul_le_mul_right t hq') := by
  apply Fin.ext
  have hu := uDPerm_apply hk ht τ (mkBM hk ht B M hB hM)
  dsimp only at hu
  have hB_eq : ((mkBM hk ht B M hB hM).val / t) % k ^ s = B := coordB_mkBM hk ht hB hM
  have hM_eq : k * ((mkBM hk ht B M hB hM).val % t) + ((mkBM hk ht B M hB hM).val / t) / k ^ s = M :=
    coordM_mkBM hk ht hB hM
  rw [hu]
  simp only [hB_eq, hM_eq]
  rfl

end BMCoords

/-! ## 3. Point-stabilizer subgroups `K_0` and `H` and Lemma 4.1 (`K_0`-connectivity) -/

section UniversalGe4

/-- The subgroup `K_0 = ⟨ρ_γ, u_d(τ) | γ, τ ∈ Stab_P(0)⟩ ≤ Stab_{Sh(P, n)}(0)` (Section 4). -/
def stabZeroK0 (k s t : ℕ) (hk : 1 ≤ k) (P : Subgroup (Equiv.Perm (Fin k))) :
    Subgroup (Equiv.Perm (Fin (k * (k ^ s * t)))) :=
  Subgroup.closure
    {g | ∃ τ ∈ P, τ ⟨0, hk⟩ = ⟨0, hk⟩ ∧
      (g = pilePerm k (k ^ s * t) τ ∨ g = uPowPerm k (k ^ s * t) (s + 1) τ)}

/-- The subgroup `H = ⟨σ, K_0⟩ ≤ Stab_{Sh(P, n)}(0)` (Section 4). -/
def stabZeroH (k s t : ℕ) (hk : 1 ≤ k) (P : Subgroup (Equiv.Perm (Fin k))) :
    Subgroup (Equiv.Perm (Fin (k * (k ^ s * t)))) :=
  Subgroup.closure ({standardShuffle k (k ^ s * t)} ∪ (stabZeroK0 k s t hk P : Set _))

private lemma standardShuffle_mem_generalisedShuffleGroup (k n : ℕ)
    (P : Subgroup (Equiv.Perm (Fin k))) :
    standardShuffle k n ∈ generalisedShuffleGroup k n P := by
  rw [generalisedShuffleGroup_eq_closure]
  exact Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))

private lemma pilePerm_mem_generalisedShuffleGroup {k n : ℕ}
    {P : Subgroup (Equiv.Perm (Fin k))} {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ P) :
    pilePerm k n τ ∈ generalisedShuffleGroup k n P := by
  rw [generalisedShuffleGroup_eq_closure]
  exact Subgroup.subset_closure (Set.mem_union_right _ ⟨τ, hτ, rfl⟩)

private lemma uPowPerm_mem_generalisedShuffleGroup {k n i : ℕ}
    {P : Subgroup (Equiv.Perm (Fin k))} {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ P) :
    uPowPerm k n i τ ∈ generalisedShuffleGroup k n P := by
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.inv_mem _ (standardShuffle_mem_generalisedShuffleGroup k n P)) i)
      (pilePerm_mem_generalisedShuffleGroup hτ))
    (Subgroup.pow_mem _ (standardShuffle_mem_generalisedShuffleGroup k n P) i)

private lemma stabZeroK0_le_H (k s t : ℕ) (hk : 1 ≤ k) (P : Subgroup (Equiv.Perm (Fin k))) :
    stabZeroK0 k s t hk P ≤ stabZeroH k s t hk P := by
  intro g hg
  exact Subgroup.subset_closure (Set.mem_union_right _ hg)

private lemma stabZeroH_le_generalisedShuffleGroup (k s t : ℕ) (hk : 1 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) :
    stabZeroH k s t hk P ≤ generalisedShuffleGroup k (k ^ s * t) P := by
  rw [stabZeroH, Subgroup.closure_le]
  rintro g (rfl | hg)
  · exact standardShuffle_mem_generalisedShuffleGroup k (k ^ s * t) P
  · refine Subgroup.closure_induction ?_ (Subgroup.one_mem _)
      (fun _ _ _ _ ha hb => Subgroup.mul_mem _ ha hb)
      (fun _ _ ha => Subgroup.inv_mem _ ha) hg
    rintro x ⟨τ, hτ, _, rfl | rfl⟩
    · exact pilePerm_mem_generalisedShuffleGroup hτ
    · exact uPowPerm_mem_generalisedShuffleGroup hτ

private lemma standardShuffle_fixes_zero {k n : ℕ} (h0 : 0 < k * n) :
    standardShuffle k n ⟨0, h0⟩ = ⟨0, h0⟩ := by
  apply Fin.ext
  rw [standardShuffle_apply_val]
  simp

private lemma pilePerm_fixes_zero {k n : ℕ} (hk : 1 ≤ k) (h0 : 0 < k * n)
    {τ : Equiv.Perm (Fin k)} (hτ0 : τ ⟨0, hk⟩ = ⟨0, hk⟩) :
    pilePerm k n τ ⟨0, h0⟩ = ⟨0, h0⟩ := by
  apply Fin.ext
  rw [pilePerm_apply_val]
  simp [hτ0]

private lemma perm_apply_inv' {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply' {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma stabZeroH_fixes_zero {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (P : Subgroup (Equiv.Perm (Fin k))) :
    let p0 : Fin (k * (k ^ s * t)) := ⟨0, Nat.mul_pos hk (Nat.mul_pos (pow_pos hk s) ht)⟩
    ∀ h ∈ stabZeroH k s t hk P, h p0 = p0 := by
  intro p0
  have hσ0 : standardShuffle k (k ^ s * t) p0 = p0 := standardShuffle_fixes_zero p0.isLt
  have hσ_pow : ∀ i : ℕ, (standardShuffle k (k ^ s * t) ^ i) p0 = p0 := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ0]
  have hσ_inv : (standardShuffle k (k ^ s * t))⁻¹ p0 = p0 := by
    apply (standardShuffle k (k ^ s * t)).injective
    rw [perm_apply_inv', hσ0]
  have hσ_inv_pow : ∀ i : ℕ, ((standardShuffle k (k ^ s * t))⁻¹ ^ i) p0 = p0 := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ_inv]
  have hK0_fix : ∀ g ∈ stabZeroK0 k s t hk P, g p0 = p0 := by
    intro g hg
    refine Subgroup.closure_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp only [Equiv.Perm.mul_apply, hb, ha])
      (fun a _ ha => by apply a.injective; rw [perm_apply_inv', ha]) hg
    rintro x ⟨τ, _, hτ0, rfl | rfl⟩
    · exact pilePerm_fixes_zero hk p0.isLt hτ0
    · simp only [uPowPerm, Equiv.Perm.mul_apply]
      rw [hσ_pow, pilePerm_fixes_zero hk p0.isLt hτ0, hσ_inv_pow]
  intro h hh
  refine Subgroup.closure_induction ?_ (by simp)
    (fun a b _ _ ha hb => by simp only [Equiv.Perm.mul_apply, hb, ha])
    (fun a _ ha => by apply a.injective; rw [perm_apply_inv', ha]) hh
  rintro x (rfl | hx)
  · exact hσ0
  · exact hK0_fix x hx

/-- Elementary modular fact from Lemma 4.1: for `k ≥ 4` and `k ∤ t`, among `M_q = q * t + r`
(`q ∈ {1, 2, 3}`), at least one has residue modulo `k` in `{1, …, k - 2}`. -/
private lemma exists_q_mod_interior {k t : ℕ} (hk : 4 ≤ k) (hkt : ¬ (k ∣ t)) (r : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 3 ∧ 1 ≤ (q * t + r) % k ∧ (q * t + r) % k ≤ k - 2 := by
  have hk0 : 0 < k := by omega
  have htk_pos : 1 ≤ t % k := by
    by_contra h0
    have : t % k = 0 := by omega
    exact hkt (Nat.dvd_of_mod_eq_zero this)
  have htk_lt : t % k < k := Nat.mod_lt t hk0
  set m1 := (1 * t + r) % k
  set m2 := (2 * t + r) % k
  set m3 := (3 * t + r) % k
  have hm1_lt : m1 < k := Nat.mod_lt _ hk0
  have hm2_lt : m2 < k := Nat.mod_lt _ hk0
  have hm3_lt : m3 < k := Nat.mod_lt _ hk0
  by_cases h1 : 1 ≤ m1 ∧ m1 ≤ k - 2
  · exact ⟨1, by omega, by omega, h1.1, h1.2⟩
  by_cases h2 : 1 ≤ m2 ∧ m2 ≤ k - 2
  · exact ⟨2, by omega, by omega, h2.1, h2.2⟩
  by_cases h3 : 1 ≤ m3 ∧ m3 ≤ k - 2
  · exact ⟨3, by omega, by omega, h3.1, h3.2⟩
  exfalso
  have hm2_eq : m2 = (m1 + t % k) % k := by
    have : 2 * t + r = (1 * t + r) + t := by ring
    dsimp only [m2, m1]; rw [this, Nat.add_mod]
  have hm3_eq : m3 = (m2 + t % k) % k := by
    have : 3 * t + r = (2 * t + r) + t := by ring
    dsimp only [m3, m2]; rw [this, Nat.add_mod]
  have hm1_end : m1 = 0 ∨ m1 = k - 1 := by omega
  have hm2_end : m2 = 0 ∨ m2 = k - 1 := by omega
  have hm3_end : m3 = 0 ∨ m3 = k - 1 := by omega
  rcases hm1_end with hm1_0 | hm1_top
  · rw [hm1_0, zero_add, Nat.mod_eq_of_lt htk_lt] at hm2_eq
    have htk_top : t % k = k - 1 := by omega
    rw [hm2_eq, htk_top] at hm3_eq
    have hsum : (k - 1) + (k - 1) = k + (k - 2) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k - 2 < k)] at hm3_eq
    omega
  · rw [hm1_top] at hm2_eq
    have hsum : (k - 1) + t % k = k + (t % k - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t % k - 1 < k)] at hm2_eq
    have htk_one : t % k = 1 := by omega
    have hm2_0 : m2 = 0 := by omega
    rw [hm2_0, htk_one, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)] at hm3_eq
    omega

/-- **Lemma 4.1 (`K_0`-connectivity on `[t, kt)`)**: For every `k ≥ 4`, `t ≥ 2` with `k ∤ t`,
every 2-transitive subgroup `P ≤ Sym(Fin k)`, and every fixed slice `B < k^s`, all elements
`(x_s, B, X)` with `M ∈ [t, kt)` lie in a single `K_0`-orbit. -/
theorem K0_orbit_connected_on_slice {k s t : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t) (hkt : ¬ (k ∣ t))
    {P : Subgroup (Equiv.Perm (Fin k))} (h2P : IsTwoTrans P)
    {B M₁ M₂ : ℕ} (hB : B < k ^ s) (hM₁_lo : t ≤ M₁) (hM₁_hi : M₁ < k * t)
    (hM₂_lo : t ≤ M₂) (hM₂_hi : M₂ < k * t) :
    ∃ g ∈ stabZeroK0 k s t (by omega) P,
      g (mkBM (by omega) (by omega) B M₁ hB hM₁_hi) =
        mkBM (by omega) (by omega) B M₂ hB hM₂_hi := by
  have hk1 : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := by omega
  -- Step 1: adjacent move `t + r ↦ t + (r + 1)` inside `K_0` for `r + 1 < t`.
  have hstep : ∀ (r : ℕ) (hr : r + 1 < t),
      ∃ g ∈ stabZeroK0 k s t hk1 P,
        g (mkBM hk1 ht1 B (t + r) hB (by nlinarith)) =
          mkBM hk1 ht1 B (t + (r + 1)) hB (by nlinarith) := by
    intro r hr
    obtain ⟨q, hq1, hq3, ha1, ha2⟩ := exists_q_mod_interior hk hkt r
    have hqk : q < k := by omega
    let Mq := q * t + r
    have hMq_lt : Mq < k * t := by dsimp only [Mq]; nlinarith
    have hMq1_lt : Mq + 1 < k * t := by dsimp only [Mq]; nlinarith
    let a := Mq % k
    have ha_lt : a < k := Nat.mod_lt _ hk1
    have ha1_lt : a + 1 < k := by dsimp only [a, Mq]; omega
    obtain ⟨τ, hτP, hτ0, hτ1⟩ := h2P ⟨0, hk1⟩ ⟨1, by omega⟩ ⟨0, hk1⟩ ⟨q, hqk⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    obtain ⟨γ, hγP, hγ0, hγa⟩ := h2P ⟨0, hk1⟩ ⟨a, ha_lt⟩ ⟨0, hk1⟩ ⟨a + 1, ha1_lt⟩
      (by intro h; have := congrArg Fin.val h; dsimp [a, Mq] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a, Mq] at this; omega)
    let uτ := uPowPerm k (k ^ s * t) (s + 1) τ
    let ργ := pilePerm k (k ^ s * t) γ
    have huτ_mem : uτ ∈ stabZeroK0 k s t hk1 P :=
      Subgroup.subset_closure ⟨τ, hτP, hτ0, Or.inr rfl⟩
    have hργ_mem : ργ ∈ stabZeroK0 k s t hk1 P :=
      Subgroup.subset_closure ⟨γ, hγP, hγ0, Or.inl rfl⟩
    refine ⟨uτ⁻¹ * ργ * uτ,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ huτ_mem) hργ_mem) huτ_mem, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    -- Apply `u_d(τ)` to `t + r`:
    have h1 : uτ (mkBM hk1 ht1 B (t + r) hB (by nlinarith)) = mkBM hk1 ht1 B Mq hB hMq_lt := by
      dsimp only [uτ]
      rw [uDPerm_mkBM hk1 ht1 τ hB (by nlinarith)]
      apply mkBM_eq_of_eq rfl
      have hdiv : (t + r) / t = 1 := by
        rw [show t + r = r + 1 * t by ring, Nat.add_mul_div_right _ _ ht1,
          Nat.div_eq_of_lt (by omega : r < t), Nat.zero_add]
      have hmod : (t + r) % t = r := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r < t)]
      have hfin : (⟨(t + r) / t, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq (by nlinarith : t + r < k * t) (Nat.mul_comm k t))⟩ : Fin k) =
          ⟨1, by omega⟩ := Fin.ext hdiv
      rw [hfin, hτ1, hmod]
    rw [h1]
    -- Apply `ρ_γ` to `Mq`:
    have h2 : ργ (mkBM hk1 ht1 B Mq hB hMq_lt) = mkBM hk1 ht1 B (Mq + 1) hB hMq1_lt := by
      dsimp only [ργ]
      rw [pilePerm_mkBM hk1 ht1 γ hB hMq_lt]
      apply mkBM_eq_of_eq rfl
      have hfin : (⟨Mq % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨a, ha_lt⟩ := rfl
      rw [hfin, hγa]
      have := Nat.div_add_mod Mq k
      dsimp only [a]
      omega
    rw [h2]
    -- Apply `u_d(τ)⁻¹ = u_d(τ⁻¹)` to `Mq + 1 = q * t + (r + 1)`:
    have h3 : uτ⁻¹ (mkBM hk1 ht1 B (Mq + 1) hB hMq1_lt) =
        mkBM hk1 ht1 B (t + (r + 1)) hB (by nlinarith) := by
      dsimp only [uτ]
      rw [uPowPerm_inv, uDPerm_mkBM hk1 ht1 τ⁻¹ hB hMq1_lt]
      apply mkBM_eq_of_eq rfl
      have hMq1_eq : Mq + 1 = q * t + (r + 1) := by dsimp only [Mq]; ring
      have hdiv : (Mq + 1) / t = q := by
        rw [hMq1_eq, Nat.add_comm, Nat.add_mul_div_right _ _ ht1, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hmod : (Mq + 1) % t = r + 1 := by
        rw [hMq1_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hτinv : τ⁻¹ ⟨q, hqk⟩ = ⟨1, by omega⟩ := by
        rw [← hτ1, perm_inv_apply']
      have hfin : (⟨(Mq + 1) / t, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq hMq1_lt (Nat.mul_comm k t))⟩ : Fin k) = ⟨q, hqk⟩ := Fin.ext hdiv
      rw [hfin, hτinv, hmod]
      simp
    exact h3
  -- Step 2: reach every `t + r` (`r < t`) from `t` by induction on `r`.
  have hreach_base : ∀ (r : ℕ) (hr : r < t),
      ∃ g ∈ stabZeroK0 k s t hk1 P,
        g (mkBM hk1 ht1 B t hB (by nlinarith)) =
          mkBM hk1 ht1 B (t + r) hB (by nlinarith) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨1, Subgroup.one_mem _, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨g1, hg1, h1⟩ := ih (by omega)
      obtain ⟨g2, hg2, h2⟩ := hstep r hr
      refine ⟨g2 * g1, Subgroup.mul_mem _ hg2 hg1, ?_⟩
      simp only [Equiv.Perm.mul_apply, h1, h2]
  -- Step 3: connect any `M ∈ [t, k * t)` to `t` via `u_d(τ)` and Step 2.
  have hto_t : ∀ (M : ℕ) (hlo : t ≤ M) (hhi : M < k * t),
      ∃ g ∈ stabZeroK0 k s t hk1 P,
        g (mkBM hk1 ht1 B M hB hhi) = mkBM hk1 ht1 B t hB (by nlinarith) := by
    intro M hlo hhi
    let q0 := M / t
    let r0 := M % t
    have hq0_pos : 1 ≤ q0 := by
      have : 1 * t ≤ M := by omega
      exact (Nat.le_div_iff_mul_le ht1).mpr this
    have hq0_lt : q0 < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hhi (Nat.mul_comm k t))
    have hr0_lt : r0 < t := Nat.mod_lt M ht1
    obtain ⟨τ, hτP, hτ0, hτq⟩ := h2P ⟨0, hk1⟩ ⟨q0, hq0_lt⟩ ⟨0, hk1⟩ ⟨1, by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    let uτ := uPowPerm k (k ^ s * t) (s + 1) τ
    have huτ_mem : uτ ∈ stabZeroK0 k s t hk1 P :=
      Subgroup.subset_closure ⟨τ, hτP, hτ0, Or.inr rfl⟩
    have h1 : uτ (mkBM hk1 ht1 B M hB hhi) = mkBM hk1 ht1 B (t + r0) hB (by nlinarith) := by
      dsimp only [uτ]
      rw [uDPerm_mkBM hk1 ht1 τ hB hhi]
      apply mkBM_eq_of_eq rfl
      have hfin : (⟨M / t, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq hhi (Nat.mul_comm k t))⟩ : Fin k) = ⟨q0, hq0_lt⟩ := rfl
      rw [hfin, hτq]
      simp [r0]
    obtain ⟨g0, hg0, h0⟩ := hreach_base r0 hr0_lt
    refine ⟨g0⁻¹ * uτ, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg0) huτ_mem, ?_⟩
    simp only [Equiv.Perm.mul_apply, h1]
    rw [← h0, perm_inv_apply']
  obtain ⟨g1, hg1, h1⟩ := hto_t M₁ hM₁_lo hM₁_hi
  obtain ⟨g2, hg2, h2⟩ := hto_t M₂ hM₂_lo hM₂_hi
  refine ⟨g2⁻¹ * g1, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg2) hg1, ?_⟩
  simp only [Equiv.Perm.mul_apply, h1, ← h2, perm_inv_apply']

/-! ## 4. Theorem 4.2: Universal 2-Transitivity for `k ≥ 4` -/

/-- Scaling step (Theorem 4.2, Step 1): for any `x ≠ 0`, some power `σ^m` maps `x` into `[n, kn)`. -/
private lemma exists_pow_shuffle_ge_n {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (x : Fin (k * n)) (hx : x.val ≠ 0) :
    ∃ m : ℕ, n ≤ ((standardShuffle k n ^ m) x).val := by
  suffices ∀ (d : ℕ) (y : Fin (k * n)), y.val ≠ 0 → k * n - y.val = d →
      ∃ m : ℕ, n ≤ ((standardShuffle k n ^ m) y).val from
    this (k * n - x.val) x hx rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro y hy hd
    by_cases hge : n ≤ y.val
    · exact ⟨0, by simpa using hge⟩
    · have hylt : y.val < n := by omega
      have hσy : (standardShuffle k n y).val = y.val * k := by
        rw [standardShuffle_apply_val, Nat.mod_eq_of_lt hylt, Nat.div_eq_of_lt hylt, add_zero]
      have hgt : y.val < (standardShuffle k n y).val := by
        rw [hσy]
        calc y.val = y.val * 1 := (mul_one _).symm
          _ < y.val * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hd' : k * n - (standardShuffle k n y).val < d := by
        have := y.isLt; omega
      obtain ⟨m, hm⟩ := ih _ hd' (standardShuffle k n y) (by omega) rfl
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact hm

/-- **Theorem 4.2 (Universal 2-transitivity for `k ≥ 4`)**: For every `k ≥ 4`, every 2-transitive
subgroup `P ≤ Sym(Fin k)`, and every `n = k^s * t` (`t ≥ 2`, `k ∤ t`), the generalised shuffle
group `Sh(P, n)` is 2-transitive on `Fin (k * n)`. -/
theorem generalisedShuffleGroup_isTwoTrans_ge4 {k s t : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (hkt : ¬ (k ∣ t)) {P : Subgroup (Equiv.Perm (Fin k))} (h2P : IsTwoTrans P) :
    IsTwoTrans (generalisedShuffleGroup k (k ^ s * t) P) := by
  have hk1 : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := by omega
  have hpow_pos : 0 < k ^ s := pow_pos hk1 s
  have hn1 : 1 ≤ k ^ s * t := Nat.mul_pos hpow_pos ht1
  have hkn_pos : 0 < k * (k ^ s * t) := Nat.mul_pos hk1 hn1
  have hkt_pos : 0 < k * t := Nat.mul_pos hk1 ht1
  have hkt_sub : k * t - 1 < k * t := Nat.sub_lt hkt_pos Nat.one_pos
  have ht_le_kt1 : t ≤ k * t - 1 := by
    have : t + 1 ≤ k * t := by nlinarith
    omega
  let p0 : Fin (k * (k ^ s * t)) := ⟨0, hkn_pos⟩
  let zStar : Fin (k * (k ^ s * t)) :=
    mkBM hk1 ht1 (k ^ s - 1) (k * t - 1) (Nat.sub_lt hpow_pos Nat.one_pos) hkt_sub
  have hzStar_ne : zStar ≠ p0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [zStar, mkBM, p0] at hv
    have hmod : (k * t - 1) % k = k - 1 := by
      have : k * t - 1 = (t - 1) * k + (k - 1) := by
        calc k * t - 1 = (t - 1 + 1) * k - 1 := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
          _ = (t - 1) * k + k - 1 := by rw [Nat.succ_mul]
          _ = (t - 1) * k + (k - 1) := by omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hv
    have hpos1 : 0 < (k - 1) * k ^ s := Nat.mul_pos (by omega) hpow_pos
    have hpos2 : 0 < ((k - 1) * k ^ s + (k ^ s - 1)) * t := Nat.mul_pos (by omega) ht1
    have hzero : ((k - 1) * k ^ s + (k ^ s - 1)) * t = 0 := (Nat.add_eq_zero_iff.mp hv).1
    omega
  have hσ_mem : standardShuffle k (k ^ s * t) ∈ stabZeroH k s t hk1 P :=
    Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))
  -- Transitivity of `H = ⟨σ, K_0⟩` on `[kn] \ {0}`:
  have htrans : ∀ x : Fin (k * (k ^ s * t)), x ≠ p0 → ∃ h ∈ stabZeroH k s t hk1 P, h x = zStar := by
    intro x hx
    have hx_val : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
    -- Step 1: reach `z` with `t ≤ coordM k s t z`.
    obtain ⟨m, hm⟩ := exists_pow_shuffle_ge_n (by omega) hn1 x hx_val
    let h0 : Equiv.Perm (Fin (k * (k ^ s * t))) :=
      (standardShuffle k (k ^ s * t))⁻¹ ^ (s + 1) * standardShuffle k (k ^ s * t) ^ m
    have hh0_mem : h0 ∈ stabZeroH k s t hk1 P :=
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ hσ_mem) (s + 1))
        (Subgroup.pow_mem _ hσ_mem m)
    let z := h0 x
    have hzM : t ≤ coordM k s t z := by
      have hσdz : (standardShuffle k (k ^ s * t) ^ (s + 1)) z =
          (standardShuffle k (k ^ s * t) ^ m) x := by
        dsimp only [z, h0]
        have heq : standardShuffle k (k ^ s * t) ^ (s + 1) *
            ((standardShuffle k (k ^ s * t))⁻¹ ^ (s + 1) * standardShuffle k (k ^ s * t) ^ m) =
            standardShuffle k (k ^ s * t) ^ m := by group
        rw [← Equiv.Perm.mul_apply, heq]
      have hres := standardShuffle_pow_residual hk1 ht1 (le_refl (s + 1)) z
      simp only [Nat.sub_self, pow_zero, Nat.mod_one, zero_mul, Nat.div_one, zero_add] at hres
      have hq_lt : z.val / t < k ^ (s + 1) :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq z.isLt (by ring))
      rw [baseKRev_eq_mod, Nat.mod_eq_of_lt hq_lt, hσdz] at hres
      have hdecomp : k ^ (s + 1) * (z.val % t) + z.val / t =
          k ^ s * coordM k s t z + coordB k s t z := by
        dsimp only [coordM, coordB]
        have hq_split : z.val / t = ((z.val / t) / k ^ s) * k ^ s + (z.val / t) % k ^ s :=
          (Nat.div_add_mod' (z.val / t) (k ^ s)).symm
        conv_lhs => rw [hq_split, pow_succ]
        ring
      have hB_lt : coordB k s t z < k ^ s := coordB_lt hk1 z
      rw [hdecomp] at hres
      by_contra hlt
      have hle : coordM k s t z + 1 ≤ t := by omega
      have : k ^ s * coordM k s t z + coordB k s t z < k ^ s * t := by
        calc k ^ s * coordM k s t z + coordB k s t z
            < k ^ s * coordM k s t z + k ^ s := Nat.add_lt_add_left hB_lt _
          _ = k ^ s * (coordM k s t z + 1) := by rw [Nat.mul_succ]
          _ ≤ k ^ s * t := Nat.mul_le_mul_left _ hle
      omega
    -- Step 2: `s` iterations of (`K_0`-align to `kt - 1`, then apply `σ`) set all `s` digits of `B` to `k - 1`.
    have hiter : ∀ j : ℕ, j ≤ s →
        ∃ h ∈ stabZeroH k s t hk1 P,
          t ≤ coordM k s t (h x) ∧ coordB k s t (h x) % k ^ j = k ^ j - 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨h0, hh0_mem, hzM, by rw [pow_zero, Nat.mod_one, Nat.sub_self]⟩
      | succ j ih =>
        intro hjs
        obtain ⟨h, hh_mem, hM, hBmod⟩ := ih (by omega)
        let w := h x
        have hB_lt : coordB k s t w < k ^ s := coordB_lt hk1 w
        have hM_lt : coordM k s t w < k * t := coordM_lt hk1 ht1 w
        obtain ⟨g, hg_mem, hg_eq⟩ := K0_orbit_connected_on_slice hk ht hkt h2P hB_lt
          hM hM_lt ht_le_kt1 hkt_sub
        rw [mkBM_coordB_coordM hk1 ht1 w] at hg_eq
        let w' := (standardShuffle k (k ^ s * t) * g * h) x
        have hmem' : standardShuffle k (k ^ s * t) * g * h ∈ stabZeroH k s t hk1 P :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hσ_mem (stabZeroK0_le_H k s t hk1 P hg_mem)) hh_mem
        refine ⟨standardShuffle k (k ^ s * t) * g * h, hmem', ?_, ?_⟩
        -- Compute `w' = σ (mkBM (coordB w) (k * t - 1))`:
        · have hw'_eq : w' = standardShuffle k (k ^ s * t)
              (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub) := by
            dsimp only [w', w]; simp only [Equiv.Perm.mul_apply]; exact congrArg _ hg_eq
          have hkt1_mod : (k * t - 1) % k = k - 1 := by
            have : k * t - 1 = (t - 1) * k + (k - 1) := by
              calc k * t - 1 = (t - 1 + 1) * k - 1 := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
                _ = (t - 1) * k + k - 1 := by rw [Nat.succ_mul]
                _ = (t - 1) * k + (k - 1) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hkt1_div : (k * t - 1) / k = t - 1 := by
            have : k * t - 1 = (t - 1) * k + (k - 1) := by
              calc k * t - 1 = (t - 1 + 1) * k - 1 := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
                _ = (t - 1) * k + k - 1 := by rw [Nat.succ_mul]
                _ = (t - 1) * k + (k - 1) := by omega
            rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hk1,
              Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
          have hσ_res := standardShuffle_apply_residual hk1 ht1
            (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub)
          dsimp only at hσ_res
          have hw_tilde_div : (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub).val / t =
              (k - 1) * k ^ s + coordB k s t w := by
            dsimp only [mkBM]
            rw [hkt1_mod, hkt1_div, Nat.add_comm, Nat.add_mul_div_right _ _ ht1,
              Nat.div_eq_of_lt (by omega : t - 1 < t), Nat.zero_add]
          have hw_tilde_mod : (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub).val % t =
              t - 1 := by
            dsimp only [mkBM]
            rw [hkt1_div, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : t - 1 < t)]
          rw [hw_tilde_div, hw_tilde_mod, ← hw'_eq] at hσ_res
          have hM_val : k * (t - 1) + ((k - 1) * k ^ s + coordB k s t w) / k ^ s = k * t - 1 := by
            rw [Nat.add_comm ((k - 1) * k ^ s), Nat.add_mul_div_right _ _ hpow_pos,
              Nat.div_eq_of_lt hB_lt, Nat.zero_add]
            calc k * (t - 1) + (k - 1) = k * (t - 1 + 1) - 1 := by rw [Nat.mul_succ]; omega
              _ = k * t - 1 := by rw [Nat.sub_add_cancel ht1]
          have hkt1_mod_t : (k * t - 1) % t = t - 1 := by
            have : k * t - 1 = (k - 1) * t + (t - 1) := by
              calc k * t - 1 = (k - 1 + 1) * t - 1 := by rw [Nat.sub_add_cancel hk1]
                _ = (k - 1) * t + t - 1 := by rw [Nat.succ_mul]
                _ = (k - 1) * t + (t - 1) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hM_val, hkt1_mod_t] at hσ_res
          have hw'_mod : w'.val % t = t - 1 := by
            rw [hσ_res, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : t - 1 < t)]
          change t ≤ k * (w'.val % t) + (w'.val / t) / k ^ s
          rw [hw'_mod]
          have hkt_ge : t ≤ k * (t - 1) := by
            calc t ≤ 2 * (t - 1) := by omega
              _ ≤ k * (t - 1) := Nat.mul_le_mul_right _ (by omega)
          exact le_trans hkt_ge (Nat.le_add_right _ _)
        · -- Check `coordB k s t w' % k ^ (j + 1) = k ^ (j + 1) - 1`:
          have hw'_eq : w' = standardShuffle k (k ^ s * t)
              (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub) := by
            dsimp only [w', w]; simp only [Equiv.Perm.mul_apply]; exact congrArg _ hg_eq
          have hkt1_mod : (k * t - 1) % k = k - 1 := by
            have : k * t - 1 = (t - 1) * k + (k - 1) := by
              calc k * t - 1 = (t - 1 + 1) * k - 1 := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
                _ = (t - 1) * k + k - 1 := by rw [Nat.succ_mul]
                _ = (t - 1) * k + (k - 1) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hkt1_div : (k * t - 1) / k = t - 1 := by
            have : k * t - 1 = (t - 1) * k + (k - 1) := by
              calc k * t - 1 = (t - 1 + 1) * k - 1 := by rw [Nat.sub_add_cancel ht1, Nat.mul_comm]
                _ = (t - 1) * k + k - 1 := by rw [Nat.succ_mul]
                _ = (t - 1) * k + (k - 1) := by omega
            rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hk1,
              Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
          have hσ_res := standardShuffle_apply_residual hk1 ht1
            (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub)
          dsimp only at hσ_res
          have hw_tilde_div : (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub).val / t =
              (k - 1) * k ^ s + coordB k s t w := by
            dsimp only [mkBM]
            rw [hkt1_mod, hkt1_div, Nat.add_comm, Nat.add_mul_div_right _ _ ht1,
              Nat.div_eq_of_lt (by omega : t - 1 < t), Nat.zero_add]
          have hw_tilde_mod : (mkBM hk1 ht1 (coordB k s t w) (k * t - 1) hB_lt hkt_sub).val % t =
              t - 1 := by
            dsimp only [mkBM]
            rw [hkt1_div, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : t - 1 < t)]
          rw [hw_tilde_div, hw_tilde_mod, ← hw'_eq] at hσ_res
          have hM_val : k * (t - 1) + ((k - 1) * k ^ s + coordB k s t w) / k ^ s = k * t - 1 := by
            rw [Nat.add_comm ((k - 1) * k ^ s), Nat.add_mul_div_right _ _ hpow_pos,
              Nat.div_eq_of_lt hB_lt, Nat.zero_add]
            calc k * (t - 1) + (k - 1) = k * (t - 1 + 1) - 1 := by rw [Nat.mul_succ]; omega
              _ = k * t - 1 := by rw [Nat.sub_add_cancel ht1]
          have hkt1_div_t : (k * t - 1) / t = k - 1 := by
            have : k * t - 1 = (k - 1) * t + (t - 1) := by
              calc k * t - 1 = (k - 1 + 1) * t - 1 := by rw [Nat.sub_add_cancel hk1]
                _ = (k - 1) * t + t - 1 := by rw [Nat.succ_mul]
                _ = (k - 1) * t + (t - 1) := by omega
            rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ ht1,
              Nat.div_eq_of_lt (by omega : t - 1 < t), Nat.zero_add]
          have hkt1_mod_t : (k * t - 1) % t = t - 1 := by
            have : k * t - 1 = (k - 1) * t + (t - 1) := by
              calc k * t - 1 = (k - 1 + 1) * t - 1 := by rw [Nat.sub_add_cancel hk1]
                _ = (k - 1) * t + t - 1 := by rw [Nat.succ_mul]
                _ = (k - 1) * t + (t - 1) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hB_mod_ks : ((k - 1) * k ^ s + coordB k s t w) % k ^ s = coordB k s t w := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB_lt]
          rw [hM_val, hkt1_div_t, hkt1_mod_t, hB_mod_ks] at hσ_res
          have hw'_div : w'.val / t = coordB k s t w * k + (k - 1) := by
            rw [hσ_res, Nat.add_comm, Nat.add_mul_div_right _ _ ht1,
              Nat.div_eq_of_lt (by omega : t - 1 < t), Nat.zero_add]
          change (w'.val / t) % k ^ s % k ^ (j + 1) = k ^ (j + 1) - 1
          have hdvd : k ^ (j + 1) ∣ k ^ s := Nat.pow_dvd_pow k hjs
          rw [Nat.mod_mod_of_dvd _ hdvd, hw'_div]
          have hkj_pos : 1 ≤ k ^ j := Nat.one_le_pow j k hk1
          have hB_split : coordB k s t w = (coordB k s t w / k ^ j) * k ^ j + (k ^ j - 1) := by
            have := Nat.div_add_mod' (coordB k s t w) (k ^ j)
            rw [hBmod] at this
            exact this.symm
          have hmul_eq : coordB k s t w * k + (k - 1) =
              (coordB k s t w / k ^ j) * k ^ (j + 1) + (k ^ (j + 1) - 1) := by
            conv_lhs => rw [hB_split]
            rw [pow_succ]
            have h1 : (k ^ j - 1) * k + (k - 1) = k ^ j * k - 1 := by
              calc (k ^ j - 1) * k + (k - 1)
                  = (k ^ j - 1 + 1) * k - 1 := by rw [Nat.succ_mul]; omega
                _ = k ^ j * k - 1 := by rw [Nat.sub_add_cancel hkj_pos]
            calc ((coordB k s t w / k ^ j) * k ^ j + (k ^ j - 1)) * k + (k - 1)
                = (coordB k s t w / k ^ j) * (k ^ j * k) + ((k ^ j - 1) * k + (k - 1)) := by ring
              _ = (coordB k s t w / k ^ j) * (k ^ j * k) + (k ^ j * k - 1) := by rw [h1]
          rw [hmul_eq, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (Nat.sub_lt (pow_pos hk1 (j + 1)) Nat.one_pos)]
    -- Step 3: at `j = s`, `coordB (h x) = k^s - 1`, so one final `K_0` move reaches `zStar`.
    obtain ⟨h, hh_mem, hM, hBmod⟩ := hiter s (le_refl s)
    let w := h x
    have hB_lt : coordB k s t w < k ^ s := coordB_lt hk1 w
    have hB_eq : coordB k s t w = k ^ s - 1 := by
      rwa [Nat.mod_eq_of_lt hB_lt] at hBmod
    have hM_lt : coordM k s t w < k * t := coordM_lt hk1 ht1 w
    obtain ⟨g, hg_mem, hg_eq⟩ := K0_orbit_connected_on_slice hk ht hkt h2P hB_lt
      hM hM_lt ht_le_kt1 hkt_sub
    rw [mkBM_coordB_coordM hk1 ht1 w] at hg_eq
    refine ⟨g * h, Subgroup.mul_mem _ (stabZeroK0_le_H k s t hk1 P hg_mem) hh_mem, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    change g w = zStar
    rw [hg_eq]
    apply Fin.ext
    dsimp only [zStar, mkBM]
    rw [hB_eq]
  -- Step 4: apply `isTwoTrans_of_pointStab_transitive` (`0` moved by `ρ_τ` with `τ 0 = 1`).
  apply isTwoTrans_of_pointStab_transitive (stabZeroH_le_generalisedShuffleGroup k s t hk1 P)
    p0 zStar hzStar_ne (stabZeroH_fixes_zero hk1 ht1 P) htrans
  obtain ⟨τ, hτP, hτ0, _⟩ := h2P ⟨0, hk1⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, hk1⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  refine ⟨pilePerm k (k ^ s * t) τ, pilePerm_mem_generalisedShuffleGroup hτP, ?_⟩
  intro hfix
  have hv := congrArg Fin.val hfix
  have h0_eq : p0 = ⟨0 + 0 * (k ^ s * t), add_mul_lt_deck hn1 hk1⟩ := Fin.ext (by simp [p0])
  rw [h0_eq, pilePerm_apply_coord k (k ^ s * t) τ hn1 hk1, hτ0] at hv
  dsimp only [p0] at hv
  simp at hv
  omega

/-- Corollary of Theorem 4.2 for `P = A_k`: for every `k ≥ 4` and `n = k^s * t` (`t ≥ 2`, `k ∤ t`),
`Sh(A_k, n)` is 2-transitive on `Fin (k * n)`. -/
theorem altShuffleGroup_isTwoTrans_ge4 {k s t : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (hkt : ¬ (k ∣ t)) :
    IsTwoTrans (altShuffleGroup k (k ^ s * t)) :=
  generalisedShuffleGroup_isTwoTrans_ge4 hk ht hkt (alternatingGroup_isTwoTrans hk)

/-- **Unified 2-Transitivity Theorem** (Theorems 4.2 and 6.2): for all `k ≥ 3` and `n ≥ 1` not a
power of `k`, `Sh(A_k, n)` is 2-transitive on `Fin (k * n)`. -/
theorem altShuffleGroup_isTwoTrans {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hnpow : ¬ ∃ r : ℕ, n = k ^ r) :
    IsTwoTrans (altShuffleGroup k n) := by
  obtain ⟨s, t, ht1, hkt, rfl⟩ := exists_pow_mul_not_dvd (by omega : 2 ≤ k) hn
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq1 : t = 1 := by omega
    subst ht_eq1
    exact hnpow ⟨s, by simp⟩
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact altShuffleGroup_isTwoTrans_k3 ht2 hkt
  · exact altShuffleGroup_isTwoTrans_ge4 hk4 ht2 hkt

end UniversalGe4

end XiaZhang2304
