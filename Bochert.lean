module

public import Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# Bochert: Elementary Zero-CFSG `N/4` Support Bound and Slice-Lifting

Provides the elementary, zero-CFSG permutation-group recognition engine used in the Lean
formalization to deduce `A_{kn} ≤ Sh(A_k, n)` from 2-transitivity (replacing the CFSG-dependent
Burness–Guralnick criterion of Lemma 5.1 in the paper):
1. **Jordan 2/3-cycle & Bochert `N/4` theorem** (`alt_le_of_twoTrans_of_support_bound`): any
   2-transitive subgroup of `Sym(α)` containing a non-identity element of small support contains
   `Alternating(α)`.
2. **Slice-lifting theorems** (`WordK` from `s = 0` and `WordS1` from `s = 1`): lift small-support
   commutator words across all `k`-power exponents `s`.
-/

/-! ## 1. 2-Transitivity, Jordan 2/3-cycle theorem, and Elementary Bochert `N/4` Bound -/

/-- A subgroup `G ≤ Sym(α)` is 2-transitive if it acts transitively on ordered pairs of distinct
points. -/
def IsTwoTrans {α : Type*} (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ a b c d : α, a ≠ b → c ≠ d → ∃ g ∈ G, g a = c ∧ g b = d

private lemma perm_apply_inv_self {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_self {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = g a
  · subst h1; simp [Equiv.swap_apply_left, perm_inv_apply_self]
  · by_cases h2 : x = g b
    · subst h2; simp [Equiv.swap_apply_right, perm_inv_apply_self]
    · have h1' : g⁻¹ x ≠ a := fun h => h1 (by rw [← h, perm_apply_inv_self])
      have h2' : g⁻¹ x ≠ b := fun h => h2 (by rw [← h, perm_apply_inv_self])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
        perm_apply_inv_self]

private lemma perm_conj_threeCycle {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b c : α) :
    g * (Equiv.swap a c * Equiv.swap a b) * g⁻¹ =
      Equiv.swap (g a) (g c) * Equiv.swap (g a) (g b) := by
  have : g * (Equiv.swap a c * Equiv.swap a b) * g⁻¹ =
      (g * Equiv.swap a c * g⁻¹) * (g * Equiv.swap a b * g⁻¹) := by group
  rw [this, perm_conj_swap, perm_conj_swap]

lemma alt_le_of_twoTrans_of_swap {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (h2 : IsTwoTrans G)
    {a b : α} (hab : a ≠ b) (hmem : Equiv.swap a b ∈ G) :
    alternatingGroup α ≤ G := by
  have htop : G = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨c, d, hcd, rfl⟩
    obtain ⟨g, hg, hga, hgb⟩ := h2 a b c d hab hcd
    have hconj : g * Equiv.swap a b * g⁻¹ = Equiv.swap c d := by
      rw [perm_conj_swap, hga, hgb]
    rw [← hconj]
    exact G.mul_mem (G.mul_mem hg hmem) (G.inv_mem hg)
  rw [htop]; exact le_top

lemma alt_le_of_twoTrans_of_threeCycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (h2 : IsTwoTrans G)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmem : Equiv.swap a c * Equiv.swap a b ∈ G) :
    alternatingGroup α ≤ G := by
  -- Step 1: Show `Equiv.swap a d * Equiv.swap a b ∈ G` for EVERY `d ∉ {a, b}`!
  have hall_d : ∀ d : α, d ≠ a → d ≠ b → Equiv.swap a d * Equiv.swap a b ∈ G := by
    intro d hda hdb
    by_cases hdc : d = c
    · subst hdc; exact hmem
    · obtain ⟨g, hg, hga, hgb⟩ := h2 a b a d hab hda.symm
      set e := g c
      have hea : e ≠ a := by rw [← hga]; exact g.injective.ne hac.symm
      have hed : e ≠ d := by rw [← hgb]; exact g.injective.ne hbc.symm
      have hmade : Equiv.swap a e * Equiv.swap a d ∈ G := by
        have hconj : g * (Equiv.swap a c * Equiv.swap a b) * g⁻¹ =
            Equiv.swap a e * Equiv.swap a d := by
          rw [perm_conj_threeCycle, hga, hgb]
        rw [← hconj]
        exact G.mul_mem (G.mul_mem hg hmem) (G.inv_mem hg)
      by_cases heb : e = b
      · rw [heb] at hmade
        -- `(a, d, b)⁻¹ = (a, b, d)`:
        have hinv : (Equiv.swap a b * Equiv.swap a d)⁻¹ = Equiv.swap a d * Equiv.swap a b := by
          rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
        rw [← hinv]
        exact G.inv_mem hmade
      · by_cases hec : e = c
        · rw [hec] at hmade
          have hdc' : d ≠ c := hdc
          have heq : (Equiv.swap a c * Equiv.swap a b) * (Equiv.swap a c * Equiv.swap a d) *
              (Equiv.swap a c * Equiv.swap a b)⁻¹ = Equiv.swap a d * Equiv.swap a b := by
            ext x
            simp only [Equiv.Perm.mul_apply, mul_inv_rev, Equiv.swap_inv]
            by_cases hxa : x = a
            · subst hxa
              simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm]
            · by_cases hxb : x = b
              · subst hxb
                simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                  hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm]
              · by_cases hxc : x = c
                · subst hxc
                  simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                    hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm]
                · by_cases hxd : x = d
                  · subst hxd
                    simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                      hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm]
                  · simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd]
          rw [← heq]
          exact G.mul_mem (G.mul_mem hmem hmade) (G.inv_mem hmem)
        · -- Now `a, b, c, d, e` are 5 pairwise distinct elements!
          have hdc' : d ≠ c := hdc
          have heb' : e ≠ b := heb
          have hec' : e ≠ c := hec
          have heq : (Equiv.swap a c * Equiv.swap a b) * (Equiv.swap a e * Equiv.swap a d) *
              (Equiv.swap a c * Equiv.swap a b)⁻¹ * (Equiv.swap a e * Equiv.swap a d)⁻¹ =
              Equiv.swap a d * Equiv.swap a b := by
            ext x
            simp only [Equiv.Perm.mul_apply, mul_inv_rev, Equiv.swap_inv]
            by_cases hxa : x = a
            · subst hxa
              simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm, hea, hea.symm, heb', heb'.symm,
                hec', hec'.symm, hed, hed.symm]
            · by_cases hxb : x = b
              · subst hxb
                simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                  hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm, hea, hea.symm, heb', heb'.symm,
                  hec', hec'.symm, hed, hed.symm]
              · by_cases hxc : x = c
                · subst hxc
                  simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                    hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm, hea, hea.symm, heb', heb'.symm,
                    hec', hec'.symm, hed, hed.symm]
                · by_cases hxd : x = d
                  · subst hxd
                    simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                      hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm, hea, hea.symm, heb', heb'.symm,
                      hec', hec'.symm, hed, hed.symm]
                  · by_cases hxe : x = e
                    · subst hxe
                      simp [Equiv.swap_apply_def, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
                        hda, hda.symm, hdb, hdb.symm, hdc', hdc'.symm, hea, hea.symm, heb', heb'.symm,
                        hec', hec'.symm, hed, hed.symm]
                    · simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd, hxe]
          rw [← heq]
          exact G.mul_mem (G.mul_mem (G.mul_mem hmem hmade) (G.inv_mem hmem)) (G.inv_mem hmade)
  -- Step 2: Every 3-cycle in `Sym(α)` lies in `G`:
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  -- Extract `(x, y, z)` from `σ.IsThreeCycle` (`σ.support.card = 3`):
  have hcard : σ.support.card = 3 := hσ.card_support
  have hne : σ.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hxy : σ x ≠ x := Equiv.Perm.mem_support.mp hx
  set y := σ x
  set z := σ y
  have hy_mem : y ∈ σ.support := Equiv.Perm.mem_support.mpr fun h => hxy (σ.injective h)
  have hzx : z ≠ x := by
    intro h
    -- If `σ (σ x) = x`, then `{x, y}` is closed under `σ`, so `σ` is not a 3-cycle!
    have hcyc := hσ.isCycle
    -- Every `w ∈ σ.support` is in `{x, y}`, contradicting `σ.support.card = 3`!
    have hsub : σ.support ⊆ {x, y} := by
      intro w hw
      obtain ⟨n, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hw)
      have hpow : ∀ m : ℤ, (σ ^ m) x = x ∨ (σ ^ m) x = y := by
        intro m
        have hstep : ∀ k : ℕ, (σ ^ k) x = x ∨ (σ ^ k) x = y := by
          intro k; induction k with
          | zero => left; rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h1 | h2
            · right; rw [h1]
            · left; rw [h2]; exact h
        rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
        · simpa using hstep k
        · have hinv_x : σ⁻¹ x = y := by
            apply σ.injective; rw [perm_apply_inv_self]; exact h.symm
          have hinv_y : σ⁻¹ y = x := by
            apply σ.injective; rw [perm_apply_inv_self]
          have hstep' : ∀ k : ℕ, (σ⁻¹ ^ k) x = x ∨ (σ⁻¹ ^ k) x = y := by
            intro k; induction k with
            | zero => left; rfl
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              rcases ih with h1 | h2
              · right; rw [h1, hinv_x]
              · left; rw [h2, hinv_y]
          simpa [zpow_neg, inv_pow] using hstep' k
      rcases hpow n with h1 | h2
      · simp [h1]
      · simp [h2]
    have hle := Finset.card_le_card hsub
    have h2le : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  have hzy : z ≠ y := fun h => hxy (σ.injective h)
  have hz_mem : z ∈ σ.support := Equiv.Perm.mem_support.mpr fun h => hzy (σ.injective h)
  have hsupp_eq : σ.support = {x, y, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy_mem
      · exact hz_mem
    · rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hxy.symm, hzx.symm]
  have hσz : σ z = x := by
    have hmem : σ z ∈ σ.support := Equiv.Perm.mem_support.mpr fun h =>
      (Equiv.Perm.mem_support.mp hz_mem) (σ.injective h)
    rw [hsupp_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact h1
    · exact absurd (σ.injective h2) hzx
    · exact absurd h3 (Equiv.Perm.mem_support.mp hz_mem)
  have hσ_eq : σ = Equiv.swap x z * Equiv.swap x y := by
    ext w
    by_cases hwx : w = x
    · subst hwx
      simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hzy.symm, y]
    · by_cases hwy : w = y
      · subst hwy
        simp [Equiv.swap_apply_right, Equiv.swap_apply_left, z]
      · by_cases hwz : w = z
        · subst hwz
          simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_right, hσz]
        · have hwnot : w ∉ σ.support := by
            rw [hsupp_eq]; simp [hwx, hwy, hwz]
          rw [Equiv.Perm.notMem_support.mp hwnot]
          simp [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_of_ne_of_ne hwx hwz]
  -- Now conjugate `(a, b, d)` to `(x, y, z)` using 2-transitivity!
  obtain ⟨g, hg, hga, hgb⟩ := h2 a b x y hab hxy.symm
  let d := g⁻¹ z
  have hda : d ≠ a := fun h => hzx (by rw [← hga, ← h, perm_apply_inv_self])
  have hdb : d ≠ b := fun h => hzy (by rw [← hgb, ← h, perm_apply_inv_self])
  have hgd : g d = z := perm_apply_inv_self g z
  have hconj : g * (Equiv.swap a d * Equiv.swap a b) * g⁻¹ = Equiv.swap x z * Equiv.swap x y := by
    rw [perm_conj_threeCycle, hga, hgb, hgd]
  rw [hσ_eq, ← hconj]
  exact G.mul_mem (G.mul_mem hg (hall_d d hda hdb)) (G.inv_mem hg)

lemma alt_le_of_twoTrans_of_card_support_le_three {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (h2 : IsTwoTrans G)
    {a : Equiv.Perm α} (ha : a ∈ G) (hne : a ≠ 1) (hcard : a.support.card ≤ 3) :
    alternatingGroup α ≤ G := by
  have hne0 : a.support.card ≠ 0 := by
    intro h0
    exact hne (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
  have hne1 : a.support.card ≠ 1 := Equiv.Perm.card_support_ne_one a
  rcases (by omega : a.support.card = 2 ∨ a.support.card = 3) with h2c | h3c
  · -- Support has size 2 ⇒ `a` is a swap!
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a.support.card)
    have hxy : a x ≠ x := Equiv.Perm.mem_support.mp hx
    set y := a x
    have hy : y ∈ a.support := Equiv.Perm.mem_support.mpr fun h => hxy (a.injective h)
    have hsupp : a.support = {x, y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hx; exact hy
      · rw [h2c, Finset.card_insert_of_notMem (by simp [hxy.symm]), Finset.card_singleton]
    have hay : a y = x := by
      have hm : a y ∈ a.support := Equiv.Perm.mem_support.mpr fun h =>
        (Equiv.Perm.mem_support.mp hy) (a.injective h)
      rw [hsupp] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact h1
      · exact absurd h2 (Equiv.Perm.mem_support.mp hy)
    have ha_eq : a = Equiv.swap x y := by
      ext w
      by_cases hwx : w = x
      · subst hwx; simp [y]
      · by_cases hwy : w = y
        · subst hwy; simp [hay]
        · have hwnot : w ∉ a.support := by rw [hsupp]; simp [hwx, hwy]
          rw [Equiv.Perm.notMem_support.mp hwnot, Equiv.swap_apply_of_ne_of_ne hwx hwy]
    exact alt_le_of_twoTrans_of_swap h2 hxy.symm (ha_eq ▸ ha)
  · -- Support has size 3 ⇒ `a` is a 3-cycle!
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a.support.card)
    have hxy : a x ≠ x := Equiv.Perm.mem_support.mp hx
    set y := a x
    have hy : y ∈ a.support := Equiv.Perm.mem_support.mpr fun h => hxy (a.injective h)
    set z := a y
    have hzy : z ≠ y := fun h => hxy (a.injective h)
    have hzx : z ≠ x := by
      intro h
      -- If `a y = x`, then the third element `w ∈ a.support \ {x, y}` has `a w ∈ {x, y, w}`, impossible!
      have hsub : ({x, y} : Finset α) ⊂ a.support := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact hx; exact hy
        · have h2le : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
          rw [heq, h3c] at h2le; omega
      obtain ⟨w, hw, hwnot⟩ := Finset.exists_of_ssubset hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
      have haw_mem : a w ∈ a.support := Equiv.Perm.mem_support.mpr fun h0 =>
        (Equiv.Perm.mem_support.mp hw) (a.injective h0)
      have hsupp : a.support = {x, y, w} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl; exact hx; exact hy; exact hw
        · rw [h3c, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hwnot.2]
          · simp [hxy.symm, Ne.symm hwnot.1]
      rw [hsupp] at haw_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at haw_mem
      rcases haw_mem with h1 | h2 | h3
      · exact hwnot.2 (a.injective (h1.trans h.symm))
      · exact hwnot.1 (a.injective h2)
      · exact (Equiv.Perm.mem_support.mp hw) h3
    have hz : z ∈ a.support := Equiv.Perm.mem_support.mpr fun h => hzy (a.injective h)
    have hsupp : a.support = {x, y, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl; exact hx; exact hy; exact hz
      · rw [h3c, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzy.symm]
        · simp [hxy.symm, hzx.symm]
    have haz : a z = x := by
      have hm : a z ∈ a.support := Equiv.Perm.mem_support.mpr fun h =>
        (Equiv.Perm.mem_support.mp hz) (a.injective h)
      rw [hsupp] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact h1
      · exact absurd (a.injective h2) hzx
      · exact absurd h3 (Equiv.Perm.mem_support.mp hz)
    have ha_eq : a = Equiv.swap x z * Equiv.swap x y := by
      ext w
      by_cases hwx : w = x
      · subst hwx; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hzy.symm, y]
      · by_cases hwy : w = y
        · subst hwy; simp [Equiv.swap_apply_right, Equiv.swap_apply_left, z]
        · by_cases hwz : w = z
          · subst hwz; simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_right, haz]
          · have hwnot : w ∉ a.support := by rw [hsupp]; simp [hwx, hwy, hwz]
            rw [Equiv.Perm.notMem_support.mp hwnot]
            simp [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_of_ne_of_ne hwx hwz]
    exact alt_le_of_twoTrans_of_threeCycle h2 hxy.symm hzx.symm hzy.symm (ha_eq ▸ ha)

private lemma comm_support_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (a b : Equiv.Perm α) :
    (a⁻¹ * b⁻¹ * a * b).support.card ≤ 3 * (a.support ∩ b.support).card := by
  let I := a.support ∩ b.support
  have hsub : (a⁻¹ * b⁻¹ * a * b).support ⊆ I ∪ I.image (a⁻¹ : Equiv.Perm α) ∪ I.image (b⁻¹ : Equiv.Perm α) := by
    intro x hx
    have hne : a (b x) ≠ b (a x) := by
      intro heq
      have : (a⁻¹ * b⁻¹ * a * b) x = x := by
        simp only [Equiv.Perm.mul_apply]
        rw [heq, perm_inv_apply_self, perm_inv_apply_self]
      exact (Equiv.Perm.mem_support.mp hx) this
    by_cases hxa : x ∈ a.support
    · by_cases hxb : x ∈ b.support
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxa, hxb⟩))
      · have hbx : b x = x := Equiv.Perm.notMem_support.mp hxb
        rw [hbx] at hne
        have hax_b : a x ∈ b.support := Equiv.Perm.mem_support.mpr hne.symm
        have hax_a : a x ∈ a.support := Equiv.Perm.mem_support.mpr fun h =>
          (Equiv.Perm.mem_support.mp hxa) (a.injective h)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a x, Finset.mem_inter.mpr ⟨hax_a, hax_b⟩, perm_inv_apply_self a x⟩))
    · have hax : a x = x := Equiv.Perm.notMem_support.mp hxa
      by_cases hxb : x ∈ b.support
      · rw [hax] at hne
        have hbx_a : b x ∈ a.support := Equiv.Perm.mem_support.mpr hne
        have hbx_b : b x ∈ b.support := Equiv.Perm.mem_support.mpr fun h =>
          (Equiv.Perm.mem_support.mp hxb) (b.injective h)
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b x, Finset.mem_inter.mpr ⟨hbx_a, hbx_b⟩, perm_inv_apply_self b x⟩)
      · have hbx : b x = x := Equiv.Perm.notMem_support.mp hxb
        simp only [hax, hbx] at hne
        exact absurd rfl hne
  calc (a⁻¹ * b⁻¹ * a * b).support.card
      ≤ (I ∪ I.image (a⁻¹ : Equiv.Perm α) ∪ I.image (b⁻¹ : Equiv.Perm α)).card := Finset.card_le_card hsub
    _ ≤ (I ∪ I.image (a⁻¹ : Equiv.Perm α)).card + (I.image (b⁻¹ : Equiv.Perm α)).card := Finset.card_union_le _ _
    _ ≤ I.card + (I.image (a⁻¹ : Equiv.Perm α)).card + (I.image (b⁻¹ : Equiv.Perm α)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ I.card + I.card + I.card := by
          have h1 := Finset.card_image_le (f := (a⁻¹ : Equiv.Perm α)) (s := I)
          have h2 := Finset.card_image_le (f := (b⁻¹ : Equiv.Perm α)) (s := I)
          omega
    _ = 3 * I.card := by ring

/-- **Elementary Bochert `N/4` Theorem** (zero CFSG): if a 2-transitive permutation group
`G ≤ Sym(α)` on `N = |α|` points contains a non-identity element `a` of support size `m` with
either `m ≤ 3` or `(m - 3) * N > 4 * m^2 - 12 * m + 6`, then `alternatingGroup α ≤ G`. -/
theorem alt_le_of_twoTrans_of_support_bound {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (h2 : IsTwoTrans G)
    {a : Equiv.Perm α} (ha : a ∈ G) (hne : a ≠ 1)
    (hbound : a.support.card ≤ 3 ∨
      (4 ≤ a.support.card ∧
        4 * a.support.card * a.support.card + 6 <
          (a.support.card - 3) * Fintype.card α + 12 * a.support.card)) :
    alternatingGroup α ≤ G := by
  classical
  -- Choose a non-identity element `a₀ ∈ G` of minimal support cardinality `m₀`:
  let nonid : Finset G := Finset.univ.filter (fun g : G => (g : Equiv.Perm α) ≠ 1)
  have hnonid_ne : nonid.Nonempty := ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := nonid.exists_min_image (fun g : G => (g : Equiv.Perm α).support.card) hnonid_ne
  let a₀ : Equiv.Perm α := g₀.1
  have ha₀_mem : a₀ ∈ G := g₀.2
  have ha₀_ne : a₀ ≠ 1 := (Finset.mem_filter.mp hg₀_mem).2
  set m := a₀.support.card
  have hm_le : m ≤ a.support.card :=
    hg₀_min ⟨a, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  by_cases hm3 : m ≤ 3
  · exact alt_le_of_twoTrans_of_card_support_le_three h2 ha₀_mem ha₀_ne hm3
  · -- Now `4 ≤ m ≤ a.support.card`, so `4 * m^2 + 6 < (m - 3) * N + 12 * m`!
    have hm4 : 4 ≤ m := by omega
    set N := Fintype.card α
    have hstrict : 4 * m * m + 6 < (m - 3) * N + 12 * m := by
      rcases hbound with hle3 | ⟨h4a, hstrict_a⟩
      · omega
      · set M := a.support.card
        rcases eq_or_lt_of_le hm_le with heq | hm_lt
        · rw [heq]; exact hstrict_a
        · have hM5 : 5 ≤ M := by omega
          have h12m : 12 * m ≤ 4 * m * m + 6 := by nlinarith
          have h12M : 12 * M ≤ 4 * M * M + 6 := by nlinarith
          have hmono : (4 * m * m + 6 - 12 * m) * (M - 3) ≤ (4 * M * M + 6 - 12 * M) * (m - 3) := by
            zify [h12m, h12M, show 3 ≤ m by omega, show 3 ≤ M by omega]
            have hfact : ((4 * (M : ℤ) * M + 6 - 12 * M) * (m - 3)) -
                ((4 * m * m + 6 - 12 * m) * (M - 3)) =
                ((M : ℤ) - m) * (4 * (M - 3) * (m - 3) - 6) := by ring
            have h1 : (0 : ℤ) ≤ (M : ℤ) - m := by omega
            have h2' : (0 : ℤ) ≤ 4 * ((M : ℤ) - 3) * ((m : ℤ) - 3) - 6 := by
              have : (2 : ℤ) ≤ (M : ℤ) - 3 := by omega
              have : (1 : ℤ) ≤ (m : ℤ) - 3 := by omega
              nlinarith
            nlinarith
          have hstep1 : (4 * M * M + 6 - 12 * M) < (M - 3) * N := by omega
          have hstep2 : (4 * M * M + 6 - 12 * M) * (m - 3) < (M - 3) * N * (m - 3) :=
            Nat.mul_lt_mul_of_pos_right hstep1 (by omega)
          have hstep3 : (4 * m * m + 6 - 12 * m) * (M - 3) < ((m - 3) * N) * (M - 3) := by
            calc (4 * m * m + 6 - 12 * m) * (M - 3)
                ≤ (4 * M * M + 6 - 12 * M) * (m - 3) := hmono
              _ < (M - 3) * N * (m - 3) := hstep2
              _ = ((m - 3) * N) * (M - 3) := by ring
          have hstep4 : 4 * m * m + 6 - 12 * m < (m - 3) * N :=
            Nat.lt_of_mul_lt_mul_right hstep3
          omega
    -- Now prove `(m - 3) * N + 12 * m ≤ 4 * m * m + 6` via stabilizer averaging over `G_x`, contradiction!
    let A := a₀.support
    have hA_card : A.card = m := rfl
    have hm_le_N : m ≤ N := Finset.card_le_univ A
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hxy : a₀ x ≠ x := Equiv.Perm.mem_support.mp hx
    let y := a₀ x
    have hy : y ∈ A := Equiv.Perm.mem_support.mpr fun h => hxy (a₀.injective h)
    let Gx : Finset G := Finset.univ.filter (fun g : G => (g : Equiv.Perm α) x = x)
    let F : α → α → Finset G := fun u v => Gx.filter (fun g : G => (g : Equiv.Perm α) u = v)
    let K := (F y y).card
    have hK_pos : 0 < K := by
      apply Finset.card_pos.mpr
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    have hF_card : ∀ u v : α, u ≠ x → v ≠ x → (F u v).card = K := by
      intro u v hux hvx
      obtain ⟨h₁, hh₁, hh₁x, hh₁y⟩ := h2 x y x u hxy.symm hux.symm
      obtain ⟨h₂, hh₂, hh₂x, hh₂y⟩ := h2 x y x v hxy.symm hvx.symm
      let g₁ : G := ⟨h₁, hh₁⟩
      let g₂ : G := ⟨h₂, hh₂⟩
      refine Finset.card_bij (fun g _ => g₂⁻¹ * g * g₁) ?_ ?_ ?_
      · intro g hg
        simp only [F, Gx, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rcases hg with ⟨hgx, hgu⟩
        constructor
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, g₁, g₂,
            Subgroup.coe_mk]
          rw [hh₁x, hgx]
          exact h₂.injective (by rw [perm_apply_inv_self, hh₂x])
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, g₁, g₂,
            Subgroup.coe_mk]
          rw [hh₁y, hgu, ← hh₂y, perm_inv_apply_self]
      · intro g₁' _ g₂' _ heq
        have h1 := congrArg (fun z => g₂ * z * g₁⁻¹) heq
        simpa [mul_assoc] using h1
      · intro g hg
        refine ⟨g₂ * g * g₁⁻¹, ?_, by group⟩
        simp only [F, Gx, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rcases hg with ⟨hgx, hgy⟩
        constructor
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, g₁, g₂,
            Subgroup.coe_mk]
          have : h₁⁻¹ x = x := h₁.injective (by rw [perm_apply_inv_self, hh₁x])
          rw [this, hgx, hh₂x]
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, g₁, g₂,
            Subgroup.coe_mk]
          have : h₁⁻¹ u = y := by rw [← hh₁y, perm_inv_apply_self]
          rw [this, hgy, hh₂y]
    -- `S = {g ∈ Gx | g y ∉ A}` has cardinality `(N - m) * K`:
    let S : Finset G := Gx.filter (fun g : G => (g : Equiv.Perm α) y ∉ A)
    have hS_card : S.card = (N - m) * K := by
      have hbi : S = (Finset.univ \ A).biUnion (fun v => F y v) := by
        ext g
        simp only [S, F, Gx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨hgx, hgy⟩; exact ⟨g.1 y, hgy, hgx, rfl⟩
        · rintro ⟨v, hv, hgx, hgy⟩; exact ⟨hgx, hgy ▸ hv⟩
      rw [hbi, Finset.card_biUnion]
      · have hsum : ∀ v ∈ Finset.univ \ A, (F y v).card = K := by
          intro v hv
          have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hx)
          exact hF_card y v hxy hvx
        rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, hA_card]
      · intro v₁ _ v₂ _ hne
        change Disjoint (F y v₁) (F y v₂)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        simp only [F, Finset.mem_filter] at hg1 hg2
        exact hne (hg1.2.symm.trans hg2.2)
    -- Double counting on `u ∈ (A.erase x).erase y` and `v ∈ A.erase x`:
    let Axy := (A.erase x).erase y
    let Ax := A.erase x
    have hAxy_card : Axy.card = m - 2 := by
      have hy_Ax : y ∈ Ax := Finset.mem_erase.mpr ⟨hxy, hy⟩
      rw [Finset.card_erase_of_mem hy_Ax, Finset.card_erase_of_mem hx, hA_card]
      omega
    have hAx_card : Ax.card = m - 1 := by
      rw [Finset.card_erase_of_mem hx, hA_card]
    have hdouble :
        ∑ g ∈ S, (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card ≤
          (m - 2) * (m - 1) * K := by
      calc ∑ g ∈ S, (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card
          ≤ ∑ g ∈ Gx, (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ g ∈ Gx, ∑ u ∈ Axy, if (g : Equiv.Perm α) u ∈ Ax then 1 else 0 := by
            congr 1; ext g; rw [Finset.card_filter]
        _ = ∑ u ∈ Axy, ∑ g ∈ Gx, if (g : Equiv.Perm α) u ∈ Ax then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ Axy, ∑ v ∈ Ax, (F u v).card := by
            congr 1; ext u
            rw [← Finset.card_filter]
            have hbi : Gx.filter (fun g : G => (g : Equiv.Perm α) u ∈ Ax) =
                Ax.biUnion (fun v => F u v) := by
              ext g
              simp only [F, Finset.mem_filter, Finset.mem_biUnion]
              constructor
              · rintro ⟨hgx, hgu⟩; exact ⟨g.1 u, hgu, hgx, rfl⟩
              · rintro ⟨v, hv, hgx, hgu⟩; exact ⟨hgx, hgu ▸ hv⟩
            rw [hbi, Finset.card_biUnion]
            intro v₁ _ v₂ _ hne
            change Disjoint (F u v₁) (F u v₂)
            rw [Finset.disjoint_left]
            intro g hg1 hg2
            simp only [F, Finset.mem_filter] at hg1 hg2
            exact hne (hg1.2.symm.trans hg2.2)
        _ = ∑ u ∈ Axy, ∑ v ∈ Ax, K := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
            exact hF_card u v hux hvx
        _ = (m - 2) * (m - 1) * K := by
            simp [hAxy_card, hAx_card, mul_assoc]
    -- For every `g ∈ S`, `m ≤ 3 * (1 + count g)`:
    have hpoint : ∀ g ∈ S,
        m ≤ 3 + 3 * (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card := by
      intro g hg
      simp only [S, Gx, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨hgx, hgy_notA⟩
      let b : Equiv.Perm α := g.1 * a₀ * g.1⁻¹
      have hb_mem : b ∈ G := G.mul_mem (G.mul_mem g.2 ha₀_mem) (G.inv_mem g.2)
      let c : Equiv.Perm α := a₀⁻¹ * b⁻¹ * a₀ * b
      have hc_mem : c ∈ G :=
        G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem ha₀_mem) (G.inv_mem hb_mem)) ha₀_mem) hb_mem
      have hbx : b x = g.1 y := by
        change g.1 (a₀ (g.1⁻¹ x)) = g.1 (a₀ x)
        have hinv : g.1⁻¹ x = x := by
          conv_lhs => rw [← hgx]
          exact perm_inv_apply_self g.1 x
        rw [hinv]
      have hc_ne : c ≠ 1 := by
        intro hc1
        have hcomm : a₀ (b x) = b (a₀ x) := by
          have h1 := congrArg (fun p : Equiv.Perm α => (b * a₀ * p) x) hc1
          simp only [c, mul_one, Equiv.Perm.mul_apply] at h1
          have h2 : b (a₀ (a₀⁻¹ (b⁻¹ (a₀ (b x))))) = a₀ (b x) := by
            rw [perm_apply_inv_self, perm_apply_inv_self]
          rw [h2] at h1
          exact h1
        have habx : a₀ (b x) = b x := Equiv.Perm.notMem_support.mp (hbx ▸ hgy_notA)
        rw [habx] at hcomm
        exact hxy (b.injective hcomm.symm)
      have hm_le_c : m ≤ c.support.card :=
        hg₀_min ⟨c, hc_mem⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩)
      have hc_le : c.support.card ≤ 3 * (A ∩ b.support).card := comm_support_card_le a₀ b
      -- Compute `(A ∩ b.support).card = 1 + (Axy.filter (g · ∈ Ax)).card`:
      have hb_supp : b.support = A.image g.1 := by
        ext w
        simp only [b, A, Equiv.Perm.mem_support, Finset.mem_image, Equiv.Perm.mul_apply]
        constructor
        · intro hne
          refine ⟨g.1⁻¹ w, ?_, perm_apply_inv_self g.1 w⟩
          intro heq
          exact hne (by rw [heq, perm_apply_inv_self])
        · rintro ⟨u, hu, rfl⟩
          rw [perm_inv_apply_self]
          exact fun h => hu (g.1.injective h)
      have hI_card : (A ∩ b.support).card ≤ 1 + (Axy.filter (fun u => g.1 u ∈ Ax)).card := by
        rw [hb_supp]
        have hsub : A ∩ A.image g.1 ⊆ insert x ((Axy.filter (fun u => g.1 u ∈ Ax)).image g.1) := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwA, hwim⟩
          obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hwim
          by_cases hux : u = x
          · subst hux; rw [hgx]; exact Finset.mem_insert_self _ _
          · by_cases huy : u = y
            · subst huy; exact absurd hwA hgy_notA
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
              · exact Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huA⟩⟩
              · exact Finset.mem_erase.mpr ⟨fun h => hux (g.1.injective (h.trans hgx.symm)), hwA⟩
        calc (A ∩ A.image g.1).card
            ≤ (insert x ((Axy.filter (fun u => g.1 u ∈ Ax)).image g.1)).card := Finset.card_le_card hsub
          _ ≤ 1 + ((Axy.filter (fun u => g.1 u ∈ Ax)).image g.1).card := by
                have := Finset.card_insert_le x ((Axy.filter (fun u => g.1 u ∈ Ax)).image g.1); omega
          _ ≤ 1 + (Axy.filter (fun u => g.1 u ∈ Ax)).card :=
                Nat.add_le_add_left Finset.card_image_le 1
      omega
    -- Sum `hpoint` over `g ∈ S`:
    have hsum_le : m * S.card ≤ 3 * S.card + 3 * ((m - 2) * (m - 1) * K) := by
      calc m * S.card = ∑ _g ∈ S, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ g ∈ S, (3 + 3 * (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card) :=
              Finset.sum_le_sum hpoint
        _ = 3 * S.card + 3 * ∑ g ∈ S, (Axy.filter (fun u => (g : Equiv.Perm α) u ∈ Ax)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card 3,
                ← Finset.mul_sum]
        _ ≤ 3 * S.card + 3 * ((m - 2) * (m - 1) * K) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 3 hdouble) _
    rw [hS_card] at hsum_le
    have hcancel : m * (N - m) ≤ 3 * (N - m) + 3 * ((m - 2) * (m - 1)) := by
      have hfactor : (m * (N - m)) * K ≤ (3 * (N - m) + 3 * ((m - 2) * (m - 1))) * K := by
        calc (m * (N - m)) * K = m * ((N - m) * K) := by ring
          _ ≤ 3 * ((N - m) * K) + 3 * ((m - 2) * (m - 1) * K) := hsum_le
          _ = (3 * (N - m) + 3 * ((m - 2) * (m - 1))) * K := by ring
      exact Nat.le_of_mul_le_mul_right hfactor hK_pos
    -- Expand `hcancel` in `ℤ` to contradict `hstrict`!
    have hcontra : (m - 3) * N + 12 * m ≤ 4 * m * m + 6 := by
      zify [hm_le_N, show 3 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ m by omega] at hcancel ⊢
      nlinarith
    omega

/-! ## 2. Slice-Lifting Theorems (`WordK` from `s = 0` and `WordS1` from `s = 1`) -/

/-- Words in `{ρ_τ, u_d(τ) | τ ∈ Sym(Fin k)}` that act identically on every `B ∈ [k^s]` slice! -/
inductive WordK (k : ℕ) where
  | rho (τ : Equiv.Perm (Fin k))
  | ud (τ : Equiv.Perm (Fin k))
  | mul (w₁ w₂ : WordK k)
  | inv (w : WordK k)

def WordK.AllAlt {k : ℕ} : WordK k → Prop
  | .rho τ => τ ∈ alternatingGroup (Fin k)
  | .ud τ => τ ∈ alternatingGroup (Fin k)
  | .mul w₁ w₂ => w₁.AllAlt ∧ w₂.AllAlt
  | .inv w => w.AllAlt

def WordK.eval {k : ℕ} (s t : ℕ) : WordK k → Equiv.Perm (Fin (k * (k ^ s * t)))
  | .rho τ => pilePerm k (k ^ s * t) τ
  | .ud τ => uPowPerm k (k ^ s * t) (s + 1) τ
  | .mul w₁ w₂ => w₁.eval s t * w₂.eval s t
  | .inv w => (w.eval s t)⁻¹

lemma WordK.eval_mem_altShuffleGroup {k s t : ℕ} {w : WordK k} (hw : w.AllAlt) :
    w.eval s t ∈ altShuffleGroup k (k ^ s * t) := by
  induction w with
  | rho τ => exact pilePerm_mem_altShuffleGroup hw
  | ud τ => exact uPowPerm_mem_altShuffleGroup hw
  | mul w₁ w₂ ih₁ ih₂ => exact Subgroup.mul_mem _ (ih₁ hw.1) (ih₂ hw.2)
  | inv w ih => exact Subgroup.inv_mem _ (ih hw)

/-- Bijection `Fin (k ^ s) × Fin (k * t) ≃ Fin (k * (k ^ s * t))` splitting off `B = (x / t) % k^s`. -/
def sliceEquivS0 (k s t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Fin (k ^ s) × Fin (k * t) ≃ Fin (k * (k ^ s * t)) where
  toFun p :=
    ⟨((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t, by
      have ha : p.2.val / t < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (Nat.mul_comm k t))
      have hX : p.2.val % t < t := Nat.mod_lt _ ht
      have hq : (p.2.val / t) * k ^ s + p.1.val < k * k ^ s := by
        calc (p.2.val / t) * k ^ s + p.1.val
            < (p.2.val / t) * k ^ s + k ^ s := Nat.add_lt_add_left p.1.isLt _
          _ = (p.2.val / t + 1) * k ^ s := by rw [Nat.succ_mul]
          _ ≤ k * k ^ s := Nat.mul_le_mul_right _ ha
      calc ((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t
          < ((p.2.val / t) * k ^ s + p.1.val) * t + t := Nat.add_lt_add_left hX _
        _ = ((p.2.val / t) * k ^ s + p.1.val + 1) * t := by rw [Nat.succ_mul]
        _ ≤ (k * k ^ s) * t := Nat.mul_le_mul_right t hq
        _ = k * (k ^ s * t) := by ring⟩
  invFun x :=
    (⟨(x.val / t) % k ^ s, Nat.mod_lt _ (pow_pos hk s)⟩,
     ⟨((x.val / t) / k ^ s) * t + x.val % t, by
      have hq : x.val / t < k * k ^ s :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
      have ha : (x.val / t) / k ^ s < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
      have hX : x.val % t < t := Nat.mod_lt _ ht
      calc ((x.val / t) / k ^ s) * t + x.val % t
          < ((x.val / t) / k ^ s) * t + t := Nat.add_lt_add_left hX _
        _ = ((x.val / t) / k ^ s + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t ha⟩)
  left_inv p := by
    have hX : p.2.val % t < t := Nat.mod_lt _ ht
    have hdiv : (((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t) / t =
        (p.2.val / t) * k ^ s + p.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hmod : (((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t) % t = p.2.val % t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    ext
    · change ((((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t) / t) % k ^ s = p.1.val
      rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · change (((((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t) / t) / k ^ s) * t +
        ((((p.2.val / t) * k ^ s + p.1.val) * t + p.2.val % t) % t) = p.2.val
      rw [hdiv, hmod, Nat.add_comm ((p.2.val / t) * _), Nat.add_mul_div_right _ _ (pow_pos hk s),
        Nat.div_eq_of_lt p.1.isLt, Nat.zero_add, Nat.div_add_mod']
  right_inv x := by
    apply Fin.ext
    have hX : x.val % t < t := Nat.mod_lt _ ht
    have hdiv : (((x.val / t) / k ^ s) * t + x.val % t) / t = (x.val / t) / k ^ s := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hmod : (((x.val / t) / k ^ s) * t + x.val % t) % t = x.val % t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    change (((((x.val / t) / k ^ s) * t + x.val % t) / t) * k ^ s + (x.val / t) % k ^ s) * t +
      ((((x.val / t) / k ^ s) * t + x.val % t) % t) = x.val
    rw [hdiv, hmod, Nat.div_add_mod', Nat.div_add_mod']

/-- **Slice-Lifting Theorem (Level `s = 0`)**: every word `w : WordK k` acts identically on all
`k^s` slices `B ∈ [k^s]`, so its support size at `(k, s, t)` is exactly `k^s` times its support
size at `(k, 0, t)`! -/
lemma WordK.eval_slice_action {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : WordK k) :
    let e := sliceEquivS0 k s t hk ht
    let e0 : Fin (k * t) ≃ Fin (k * (k ^ 0 * t)) := finCongr (by simp)
    ∀ (B : Fin (k ^ s)) (y : Fin (k * t)),
      w.eval s t (e (B, y)) = e (B, e0.symm (w.eval 0 t (e0 y))) := by
  intro e e0
  induction w with
  | rho τ =>
    intro B y
    apply Fin.ext
    have hX : y.val % t < t := Nat.mod_lt _ ht
    have ha : y.val / t < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm k t))
    have hval_e : (e (B, y)).val = (B.val * t + y.val % t) + (y.val / t) * (k ^ s * t) := by
      change ((y.val / t) * k ^ s + B.val) * t + y.val % t = _; ring
    have hrem : B.val * t + y.val % t < k ^ s * t := by
      calc B.val * t + y.val % t < B.val * t + t := Nat.add_lt_add_left hX _
        _ = (B.val + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k ^ s * t := Nat.mul_le_mul_right t B.isLt
    have hfin : e (B, y) = ⟨(B.val * t + y.val % t) + (y.val / t) * (k ^ s * t),
        add_mul_lt_deck hrem ha⟩ := Fin.ext hval_e
    have hlhs : (pilePerm k (k ^ s * t) τ (e (B, y))).val =
        (B.val * t + y.val % t) + (τ ⟨y.val / t, ha⟩).val * (k ^ s * t) := by
      rw [hfin]; exact pilePerm_apply_coord k (k ^ s * t) τ hrem ha
    have hy0_val : (e0 y).val = y.val % t + (y.val / t) * (k ^ 0 * t) := by
      change y.val = _; simp only [pow_zero, one_mul]; rw [Nat.add_comm, Nat.div_add_mod']
    have hfin0 : e0 y = ⟨y.val % t + (y.val / t) * (k ^ 0 * t),
        add_mul_lt_deck (by simpa using hX) ha⟩ := Fin.ext hy0_val
    have hrhs0 : (e0.symm (pilePerm k (k ^ 0 * t) τ (e0 y))).val =
        y.val % t + (τ ⟨y.val / t, ha⟩).val * t := by
      change (pilePerm k (k ^ 0 * t) τ (e0 y)).val = _
      rw [hfin0, pilePerm_apply_coord k (k ^ 0 * t) τ (by simpa using hX) ha]
      simp
    have hrhs_div : (e0.symm (pilePerm k (k ^ 0 * t) τ (e0 y))).val / t = (τ ⟨y.val / t, ha⟩).val := by
      rw [hrhs0, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hrhs_mod : (e0.symm (pilePerm k (k ^ 0 * t) τ (e0 y))).val % t = y.val % t := by
      rw [hrhs0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    change (pilePerm k (k ^ s * t) τ (e (B, y))).val =
      (((e0.symm (pilePerm k (k ^ 0 * t) τ (e0 y))).val / t) * k ^ s + B.val) * t +
        (e0.symm (pilePerm k (k ^ 0 * t) τ (e0 y))).val % t
    rw [hlhs, hrhs_div, hrhs_mod]
    ring
  | ud τ =>
    intro B y
    apply Fin.ext
    have hX : y.val % t < t := Nat.mod_lt _ ht
    have ha : y.val / t < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm k t))
    have hlhs := uDPerm_apply hk ht τ (e (B, y))
    have hrhs0 := uDPerm_apply (s := 0) hk ht τ (e0 y)
    -- Compute `q, X, xs, B` for `e (B, y)` and `e0 y`:
    have he_div : (e (B, y)).val / t = (y.val / t) * k ^ s + B.val := by
      change (((y.val / t) * k ^ s + B.val) * t + y.val % t) / t = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have he_mod : (e (B, y)).val % t = y.val % t := by
      change (((y.val / t) * k ^ s + B.val) * t + y.val % t) % t = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have he_xs : ((e (B, y)).val / t) / k ^ s = y.val / t := by
      rw [he_div, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk s),
        Nat.div_eq_of_lt B.isLt, Nat.zero_add]
    have he_B : ((e (B, y)).val / t) % k ^ s = B.val := by
      rw [he_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt B.isLt]
    have he0_val : (e0 y).val = y.val := rfl
    have he0_xs : ((e0 y).val / t) / k ^ 0 = y.val / t := by rw [he0_val, pow_zero, Nat.div_one]
    have he0_B : ((e0 y).val / t) % k ^ 0 = 0 := by rw [he0_val, pow_zero, Nat.mod_one]
    have he0_mod : (e0 y).val % t = y.val % t := rfl
    -- Both `uDPerm_apply` yield the exact same `M`, `q0`, `M'`, `X'`, `xs'`!
    dsimp only at hlhs hrhs0
    simp only [he_xs, he_B, he_mod] at hlhs
    simp only [he0_xs, he0_B, he0_mod] at hrhs0
    simp only [pow_zero, mul_one, add_zero] at hrhs0
    -- Extract `X'` and `xs'` from `hrhs0`:
    set M := k * (y.val % t) + y.val / t
    set q0 : Fin k := ⟨M / t, by
      have hM : M < t * k := by
        calc k * (y.val % t) + y.val / t < k * (y.val % t) + k := Nat.add_lt_add_left ha _
          _ = k * (y.val % t + 1) := by rw [Nat.mul_succ]
          _ ≤ k * t := Nat.mul_le_mul_left k hX
          _ = t * k := Nat.mul_comm k t
      exact Nat.div_lt_of_lt_mul hM⟩
    set M' := (τ q0).val * t + M % t
    have hM'_lt : M' < k * t := by
      have hrm : M % t < t := Nat.mod_lt _ ht
      calc (τ q0).val * t + M % t < (τ q0).val * t + t := Nat.add_lt_add_left hrm _
        _ = ((τ q0).val + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t (τ q0).isLt
    have hX'_lt : M' / k < t := Nat.div_lt_of_lt_mul hM'_lt
    have hrhs_val : (e0.symm (uPowPerm k (k ^ 0 * t) 1 τ (e0 y))).val = (M' % k) * t + M' / k := hrhs0
    have hrhs_div : (e0.symm (uPowPerm k (k ^ 0 * t) 1 τ (e0 y))).val / t = M' % k := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX'_lt, Nat.zero_add]
    have hrhs_mod : (e0.symm (uPowPerm k (k ^ 0 * t) 1 τ (e0 y))).val % t = M' / k := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX'_lt]
    change (uPowPerm k (k ^ s * t) (s + 1) τ (e (B, y))).val =
      (((e0.symm (uPowPerm k (k ^ 0 * t) 1 τ (e0 y))).val / t) * k ^ s + B.val) * t +
        (e0.symm (uPowPerm k (k ^ 0 * t) 1 τ (e0 y))).val % t
    rw [hlhs, hrhs_div, hrhs_mod]
  | mul w₁ w₂ ih₁ ih₂ =>
    intro B y
    simp only [WordK.eval, Equiv.Perm.mul_apply, ih₂, ih₁, Equiv.apply_symm_apply]
  | inv w ih =>
    intro B y
    apply (w.eval s t).injective
    simp only [WordK.eval, perm_apply_inv_self, ih, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem WordK.eval_support_card {k s t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : WordK k) :
    (w.eval s t).support.card = k ^ s * (w.eval 0 t).support.card := by
  let e := sliceEquivS0 k s t hk ht
  let e0 : Fin (k * t) ≃ Fin (k * (k ^ 0 * t)) := finCongr (by simp)
  have hact := w.eval_slice_action (s := s) hk ht
  have hcard : (w.eval s t).support.card =
      ((Finset.univ : Finset (Fin (k ^ s))) ×ˢ (w.eval 0 t).support).card := by
    refine Finset.card_bij (fun x _ => ( (e.symm x).1, e0 (e.symm x).2 )) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Equiv.Perm.mem_support] at hx ⊢
      intro hfix
      have h1 := hact (e.symm x).1 (e.symm x).2
      dsimp only [e, e0] at h1 ⊢
      rw [Equiv.apply_symm_apply, hfix, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
      exact hx h1
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      apply e.symm.injective
      ext
      · exact congrArg Fin.val heq.1
      · exact congrArg Fin.val (e0.injective heq.2)
    · rintro ⟨B, y0⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Equiv.Perm.mem_support] at hmem
      refine ⟨e (B, e0.symm y0), ?_, ?_⟩
      · rw [Equiv.Perm.mem_support]
        intro hfix
        rw [hact] at hfix
        have h2 := congrArg (fun z => e0 (e.symm z).2) hfix
        dsimp only [e, e0] at h2
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h2
        exact hmem h2
      · simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Words in `{ρ_τ, u_d(τ), β_τ, u_s(τ) | τ ∈ Sym(Fin k)}` that act identically on all `k^{s-1}`
middle slices `(x_{s-1}, ..., x_1)` for every `s ≥ 1`! -/
inductive WordS1 (k : ℕ) where
  | rho (τ : Equiv.Perm (Fin k))
  | ud (τ : Equiv.Perm (Fin k))
  | beta (τ : Equiv.Perm (Fin k))
  | us (τ : Equiv.Perm (Fin k))
  | mul (w₁ w₂ : WordS1 k)
  | inv (w : WordS1 k)

def WordS1.AllAlt {k : ℕ} : WordS1 k → Prop
  | .rho τ => τ ∈ alternatingGroup (Fin k)
  | .ud τ => τ ∈ alternatingGroup (Fin k)
  | .beta τ => τ ∈ alternatingGroup (Fin k)
  | .us τ => τ ∈ alternatingGroup (Fin k)
  | .mul w₁ w₂ => w₁.AllAlt ∧ w₂.AllAlt
  | .inv w => w.AllAlt

def WordS1.eval {k : ℕ} (s' t : ℕ) : WordS1 k → Equiv.Perm (Fin (k * (k ^ (s' + 1) * t)))
  | .rho τ => pilePerm k (k ^ (s' + 1) * t) τ
  | .ud τ => uPowPerm k (k ^ (s' + 1) * t) (s' + 2) τ
  | .beta τ => betaPerm k (k ^ (s' + 1) * t) τ
  | .us τ => uPowPerm k (k ^ (s' + 1) * t) (s' + 1) τ
  | .mul w₁ w₂ => w₁.eval s' t * w₂.eval s' t
  | .inv w => (w.eval s' t)⁻¹

lemma WordS1.eval_mem_altShuffleGroup {k s' t : ℕ} {w : WordS1 k} (hw : w.AllAlt) :
    w.eval s' t ∈ altShuffleGroup k (k ^ (s' + 1) * t) := by
  induction w with
  | rho τ => exact pilePerm_mem_altShuffleGroup hw
  | ud τ => exact uPowPerm_mem_altShuffleGroup hw
  | beta τ => exact betaPerm_mem_altShuffleGroup hw
  | us τ => exact uPowPerm_mem_altShuffleGroup hw
  | mul w₁ w₂ ih₁ ih₂ => exact Subgroup.mul_mem _ (ih₁ hw.1) (ih₂ hw.2)
  | inv w ih => exact Subgroup.inv_mem _ (ih hw)

/-- Bijection `Fin (k ^ s') × Fin (k * (k * t)) ≃ Fin (k * (k ^ (s' + 1) * t))` splitting off
the middle digits `mid = ((x / t) % k^(s'+1)) / k ∈ [k^s']` from `(xs, x0, X)`. -/
def sliceEquivS1 (k s' t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Fin (k ^ s') × Fin (k * (k * t)) ≃ Fin (k * (k ^ (s' + 1) * t)) where
  toFun p :=
    let q := p.2.val / t
    let X := p.2.val % t
    let xs := q / k
    let x0 := q % k
    ⟨(xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X, by
      have hq : q < k * k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (by ring))
      have hxs : xs < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
      have hx0 : x0 < k := Nat.mod_lt _ hk
      have hX : X < t := Nat.mod_lt _ ht
      have hB : p.1.val * k + x0 < k ^ (s' + 1) := by
        calc p.1.val * k + x0 < p.1.val * k + k := Nat.add_lt_add_left hx0 _
          _ = (p.1.val + 1) * k := by rw [Nat.succ_mul]
          _ ≤ k ^ s' * k := Nat.mul_le_mul_right k p.1.isLt
          _ = k ^ (s' + 1) := by rw [pow_succ]
      have htot : xs * k ^ (s' + 1) + p.1.val * k + x0 < k * k ^ (s' + 1) := by
        calc xs * k ^ (s' + 1) + p.1.val * k + x0
            = xs * k ^ (s' + 1) + (p.1.val * k + x0) := by ring
          _ < xs * k ^ (s' + 1) + k ^ (s' + 1) := Nat.add_lt_add_left hB _
          _ = (xs + 1) * k ^ (s' + 1) := by rw [Nat.succ_mul]
          _ ≤ k * k ^ (s' + 1) := Nat.mul_le_mul_right _ hxs
      calc (xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X
          < (xs * k ^ (s' + 1) + p.1.val * k + x0) * t + t := Nat.add_lt_add_left hX _
        _ = (xs * k ^ (s' + 1) + p.1.val * k + x0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ (k * k ^ (s' + 1)) * t := Nat.mul_le_mul_right t htot
        _ = k * (k ^ (s' + 1) * t) := by ring⟩
  invFun x :=
    let q := x.val / t
    let X := x.val % t
    let xs := q / k ^ (s' + 1)
    let B := q % k ^ (s' + 1)
    let mid := B / k
    let x0 := B % k
    (⟨mid, by
      have hB : B < k ^ (s' + 1) := Nat.mod_lt _ (pow_pos hk _)
      rw [pow_succ, Nat.mul_comm] at hB
      exact Nat.div_lt_of_lt_mul hB⟩,
     ⟨(xs * k + x0) * t + X, by
      have hq : q < k * k ^ (s' + 1) :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by ring))
      have hxs : xs < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
      have hx0 : x0 < k := Nat.mod_lt _ hk
      have hX : X < t := Nat.mod_lt _ ht
      have h1 : xs * k + x0 < k * k := by
        calc xs * k + x0 < xs * k + k := Nat.add_lt_add_left hx0 _
          _ = (xs + 1) * k := by rw [Nat.succ_mul]
          _ ≤ k * k := Nat.mul_le_mul_right k hxs
      calc (xs * k + x0) * t + X < (xs * k + x0) * t + t := Nat.add_lt_add_left hX _
        _ = (xs * k + x0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ (k * k) * t := Nat.mul_le_mul_right t h1
        _ = k * (k * t) := by ring⟩)
  left_inv p := by
    set q := p.2.val / t
    set X := p.2.val % t
    set xs := q / k
    set x0 := q % k
    have hX : X < t := Nat.mod_lt _ ht
    have hx0 : x0 < k := Nat.mod_lt _ hk
    have hB : p.1.val * k + x0 < k ^ (s' + 1) := by
      calc p.1.val * k + x0 < p.1.val * k + k := Nat.add_lt_add_left hx0 _
        _ = (p.1.val + 1) * k := by rw [Nat.succ_mul]
        _ ≤ k ^ s' * k := Nat.mul_le_mul_right k p.1.isLt
        _ = k ^ (s' + 1) := by rw [pow_succ]
    have hdiv : ((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) / t =
        xs * k ^ (s' + 1) + (p.1.val * k + x0) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]; ring
    have hmod : ((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) % t = X := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have hBmod : (xs * k ^ (s' + 1) + (p.1.val * k + x0)) % k ^ (s' + 1) = p.1.val * k + x0 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB]
    have hxsdiv : (xs * k ^ (s' + 1) + (p.1.val * k + x0)) / k ^ (s' + 1) = xs := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk _), Nat.div_eq_of_lt hB, Nat.zero_add]
    ext
    · change (((((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) / t) % k ^ (s' + 1)) / k) = p.1.val
      rw [hdiv, hBmod, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hx0, Nat.zero_add]
    · change (((((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) / t) / k ^ (s' + 1)) * k +
        ((((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) / t) % k ^ (s' + 1)) % k) * t +
        (((xs * k ^ (s' + 1) + p.1.val * k + x0) * t + X) % t) = p.2.val
      rw [hdiv, hxsdiv, hBmod, hmod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx0,
        Nat.div_add_mod', Nat.div_add_mod']
  right_inv x := by
    apply Fin.ext
    set q := x.val / t
    set X := x.val % t
    set xs := q / k ^ (s' + 1)
    set B := q % k ^ (s' + 1)
    have hX : X < t := Nat.mod_lt _ ht
    have hx0 : B % k < k := Nat.mod_lt _ hk
    have hdiv : ((xs * k + B % k) * t + X) / t = xs * k + B % k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hmod : ((xs * k + B % k) * t + X) % t = X := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    change (((((xs * k + B % k) * t + X) / t) / k) * k ^ (s' + 1) + (B / k) * k +
      ((((xs * k + B % k) * t + X) / t) % k)) * t + (((xs * k + B % k) * t + X) % t) = x.val
    rw [hdiv, hmod, Nat.add_comm (xs * k), Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hx0,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx0]
    have hB_eq : (B / k) * k + B % k = B := Nat.div_add_mod' B k
    have hq_eq : xs * k ^ (s' + 1) + B = q := Nat.div_add_mod' q (k ^ (s' + 1))
    calc (xs * k ^ (s' + 1) + (B / k) * k + B % k) * t + X
        = (xs * k ^ (s' + 1) + ((B / k) * k + B % k)) * t + X := by ring
      _ = (xs * k ^ (s' + 1) + B) * t + X := by rw [hB_eq]
      _ = q * t + X := by rw [hq_eq]
      _ = x.val := Nat.div_add_mod' x.val t

lemma WordS1.eval_slice_action {k s' t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : WordS1 k) :
    let e := sliceEquivS1 k s' t hk ht
    let e1 : Fin (k * (k * t)) ≃ Fin (k * (k ^ 1 * t)) := finCongr (by simp)
    ∀ (mid : Fin (k ^ s')) (y : Fin (k * (k * t))),
      w.eval s' t (e (mid, y)) = e (mid, e1.symm (w.eval 0 t (e1 y))) := by
  intro e e1
  induction w with
  | rho τ =>
    intro mid y
    apply Fin.ext
    set q := y.val / t
    set X := y.val % t
    set xs := q / k
    set x0 := q % k
    have hX : X < t := Nat.mod_lt _ ht
    have hq : q < k * k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by ring))
    have hxs : xs < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    have hx0 : x0 < k := Nat.mod_lt _ hk
    have hB : mid.val * k + x0 < k ^ (s' + 1) := by
      calc mid.val * k + x0 < mid.val * k + k := Nat.add_lt_add_left hx0 _
        _ = (mid.val + 1) * k := by rw [Nat.succ_mul]
        _ ≤ k ^ s' * k := Nat.mul_le_mul_right k mid.isLt
        _ = k ^ (s' + 1) := by rw [pow_succ]
    have hrem : (mid.val * k + x0) * t + X < k ^ (s' + 1) * t := by
      calc (mid.val * k + x0) * t + X < (mid.val * k + x0) * t + t := Nat.add_lt_add_left hX _
        _ = (mid.val * k + x0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k ^ (s' + 1) * t := Nat.mul_le_mul_right t hB
    have hfin : e (mid, y) = ⟨((mid.val * k + x0) * t + X) + xs * (k ^ (s' + 1) * t),
        add_mul_lt_deck hrem hxs⟩ := Fin.ext (by change (xs * k ^ (s' + 1) + mid.val * k + x0) * t + X = _; ring)
    have hlhs : (pilePerm k (k ^ (s' + 1) * t) τ (e (mid, y))).val =
        ((mid.val * k + x0) * t + X) + (τ ⟨xs, hxs⟩).val * (k ^ (s' + 1) * t) := by
      rw [hfin]; exact pilePerm_apply_coord k (k ^ (s' + 1) * t) τ hrem hxs
    have hrem1 : x0 * t + X < k ^ 1 * t := by
      simp only [pow_one]
      calc x0 * t + X < x0 * t + t := Nat.add_lt_add_left hX _
        _ = (x0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t hx0
    have hy1_eq : (e1 y).val = (x0 * t + X) + xs * (k ^ 1 * t) := by
      change y.val = _
      have : y.val = q * t + X := (Nat.div_add_mod' y.val t).symm
      have hq' : q = xs * k + x0 := (Nat.div_add_mod' q k).symm
      rw [this, hq']; simp only [pow_one]; ring
    have hfin1 : e1 y = ⟨(x0 * t + X) + xs * (k ^ 1 * t), add_mul_lt_deck hrem1 hxs⟩ := Fin.ext hy1_eq
    have hrhs1 : (e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val =
        ((τ ⟨xs, hxs⟩).val * k + x0) * t + X := by
      change (pilePerm k (k ^ 1 * t) τ (e1 y)).val = _
      rw [hfin1, pilePerm_apply_coord k (k ^ 1 * t) τ hrem1 hxs]
      simp only [pow_one]; ring
    have hrhs_div : (e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val / t = (τ ⟨xs, hxs⟩).val * k + x0 := by
      rw [hrhs1, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hrhs_mod : (e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val % t = X := by
      rw [hrhs1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have hrhs_xs : ((e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val / t) / k = (τ ⟨xs, hxs⟩).val := by
      rw [hrhs_div, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hx0, Nat.zero_add]
    have hrhs_x0 : ((e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val / t) % k = x0 := by
      rw [hrhs_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx0]
    change (pilePerm k (k ^ (s' + 1) * t) τ (e (mid, y))).val =
      ((((e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val / t) / k) * k ^ (s' + 1) + mid.val * k +
        (((e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val / t) % k)) * t +
        (e1.symm (pilePerm k (k ^ 1 * t) τ (e1 y))).val % t
    rw [hlhs, hrhs_xs, hrhs_x0, hrhs_mod]; ring
  | ud τ =>
    intro mid y
    apply Fin.ext
    set q := y.val / t
    set X := y.val % t
    set xs := q / k
    set x0 := q % k
    have hX : X < t := Nat.mod_lt _ ht
    have hq : q < k * k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by ring))
    have hxs : xs < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    have hx0 : x0 < k := Nat.mod_lt _ hk
    have hB : mid.val * k + x0 < k ^ (s' + 1) := by
      calc mid.val * k + x0 < mid.val * k + k := Nat.add_lt_add_left hx0 _
        _ = (mid.val + 1) * k := by rw [Nat.succ_mul]
        _ ≤ k ^ s' * k := Nat.mul_le_mul_right k mid.isLt
        _ = k ^ (s' + 1) := by rw [pow_succ]
    have hlhs := uDPerm_apply (s := s' + 1) hk ht τ (e (mid, y))
    have hrhs1 := uDPerm_apply (s := 1) hk ht τ (e1 y)
    have he_div : (e (mid, y)).val / t = xs * k ^ (s' + 1) + (mid.val * k + x0) := by
      change ((xs * k ^ (s' + 1) + mid.val * k + x0) * t + X) / t = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]; ring
    have he_mod : (e (mid, y)).val % t = X := by
      change ((xs * k ^ (s' + 1) + mid.val * k + x0) * t + X) % t = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have he_xs : ((e (mid, y)).val / t) / k ^ (s' + 1) = xs := by
      rw [he_div, Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk _),
        Nat.div_eq_of_lt hB, Nat.zero_add]
    have he_B : ((e (mid, y)).val / t) % k ^ (s' + 1) = mid.val * k + x0 := by
      rw [he_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB]
    have he1_val : (e1 y).val = y.val := rfl
    have he1_xs : ((e1 y).val / t) / k ^ 1 = xs := by simp [he1_val, xs, q]
    have he1_B : ((e1 y).val / t) % k ^ 1 = x0 := by simp [he1_val, x0, q]
    have he1_mod : (e1 y).val % t = X := rfl
    dsimp only at hlhs hrhs1
    simp only [he_xs, he_B, he_mod] at hlhs
    simp only [he1_xs, he1_B, he1_mod] at hrhs1
    simp only [pow_one] at hrhs1
    set M := k * X + xs
    set q0 : Fin k := ⟨M / t, by
      have hM : M < t * k := by
        calc k * X + xs < k * X + k := Nat.add_lt_add_left hxs _
          _ = k * (X + 1) := by rw [Nat.mul_succ]
          _ ≤ k * t := Nat.mul_le_mul_left k hX
          _ = t * k := Nat.mul_comm k t
      exact Nat.div_lt_of_lt_mul hM⟩
    set M' := (τ q0).val * t + M % t
    have hM'_lt : M' < k * t := by
      have hrm : M % t < t := Nat.mod_lt _ ht
      calc (τ q0).val * t + M % t < (τ q0).val * t + t := Nat.add_lt_add_left hrm _
        _ = ((τ q0).val + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t (τ q0).isLt
    have hX'_lt : M' / k < t := Nat.div_lt_of_lt_mul hM'_lt
    have hrhs_val : (e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val =
        ((M' % k) * k + x0) * t + M' / k := hrhs1
    have hrhs_div : (e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val / t = (M' % k) * k + x0 := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX'_lt, Nat.zero_add]
    have hrhs_mod : (e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val % t = M' / k := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX'_lt]
    have hrhs_xs : ((e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val / t) / k = M' % k := by
      rw [hrhs_div, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hx0, Nat.zero_add]
    have hrhs_x0 : ((e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val / t) % k = x0 := by
      rw [hrhs_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx0]
    change (uPowPerm k (k ^ (s' + 1) * t) (s' + 2) τ (e (mid, y))).val =
      ((((e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val / t) / k) * k ^ (s' + 1) + mid.val * k +
        (((e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val / t) % k)) * t +
        (e1.symm (uPowPerm k (k ^ 1 * t) 2 τ (e1 y))).val % t
    rw [hlhs, hrhs_xs, hrhs_x0, hrhs_mod]; ring
  | us τ =>
    intro mid y
    apply Fin.ext
    set q := y.val / t
    set X := y.val % t
    set xs := q / k
    set x0 := q % k
    have hX : X < t := Nat.mod_lt _ ht
    have hq : q < k * k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (by ring))
    have hxs : xs < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    have hx0 : x0 < k := Nat.mod_lt _ hk
    have hlhs := uPowPerm_apply_digit (s := s' + 1) (i := s' + 1) hk ht (le_refl _) τ (e (mid, y))
    have hrhs1 := uPowPerm_apply_digit (s := 1) (i := 1) hk ht (le_refl _) τ (e1 y)
    simp only [Nat.sub_self, zero_add, pow_zero, Nat.div_one, Nat.mod_one, mul_one, add_zero,
      pow_one] at hlhs hrhs1
    have he_div : (e (mid, y)).val / t = (xs * k ^ s' + mid.val) * k + x0 := by
      change ((xs * k ^ (s' + 1) + mid.val * k + x0) * t + X) / t = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add, pow_succ]
      ring
    have he_mod : (e (mid, y)).val % t = X := by
      change ((xs * k ^ (s' + 1) + mid.val * k + x0) * t + X) % t = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have he_d : ((e (mid, y)).val / t) % k = x0 := by
      rw [he_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx0]
    have he_hi : ((e (mid, y)).val / t) / k = xs * k ^ s' + mid.val := by
      rw [he_div, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hx0, Nat.zero_add]
    have he1_val : (e1 y).val = y.val := rfl
    have he1_d : ((e1 y).val / t) % k = x0 := rfl
    have he1_hi : ((e1 y).val / t) / k = xs := rfl
    have he1_mod : (e1 y).val % t = X := rfl
    simp only [he_d, he_hi, he_mod] at hlhs
    simp only [he1_d, he1_hi, he1_mod] at hrhs1
    have hτx0 : (τ ⟨x0, hx0⟩).val < k := (τ _).isLt
    have hrhs_val : (e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val =
        (xs * k + (τ ⟨x0, hx0⟩).val) * t + X := hrhs1
    have hrhs_div : (e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val / t =
        xs * k + (τ ⟨x0, hx0⟩).val := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hX, Nat.zero_add]
    have hrhs_mod : (e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val % t = X := by
      rw [hrhs_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hX]
    have hrhs_xs : ((e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val / t) / k = xs := by
      rw [hrhs_div, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hτx0, Nat.zero_add]
    have hrhs_x0 : ((e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val / t) % k = (τ ⟨x0, hx0⟩).val := by
      rw [hrhs_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hτx0]
    change (uPowPerm k (k ^ (s' + 1) * t) (s' + 1) τ (e (mid, y))).val =
      ((((e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val / t) / k) * k ^ (s' + 1) + mid.val * k +
        (((e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val / t) % k)) * t +
        (e1.symm (uPowPerm k (k ^ 1 * t) 1 τ (e1 y))).val % t
    rw [hlhs, hrhs_xs, hrhs_x0, hrhs_mod]
    have hpow : (xs * k ^ s' + mid.val) * k = xs * k ^ (s' + 1) + mid.val * k := by
      rw [pow_succ]; ring
    rw [hpow]
  | beta τ =>
    intro mid y
    apply Fin.ext
    set q := y.val / t
    set X := y.val % t
    set xs := q / k
    set x0 := q % k
    have hX : X < t := Nat.mod_lt _ ht
    have hx0 : x0 < k := Nat.mod_lt _ hk
    -- Notice: `(e (mid, y)).val = (xs * k^(s'+1) + mid * k) * t + (x0 * t + X)`
    -- and `y.val = (xs * k) * t + (x0 * t + X)`!
    -- Both `(xs * k^(s'+1) + mid * k) * t` and `(xs * k) * t` are multiples of `k` (AND multiples of `k * t`!)!
    -- Even better: `x0 * t + X < k * t`! Since `k ∣ k * t`, `betaPerm` preserves `xs` AND `mid`,
    -- and transforms `x0 * t + X` identically!!
    have hblock : x0 * t + X < k * t := by
      calc x0 * t + X < x0 * t + t := Nat.add_lt_add_left hX _
        _ = (x0 + 1) * t := by rw [Nat.succ_mul]
        _ ≤ k * t := Nat.mul_le_mul_right t hx0
    have hy_split : y.val = xs * (k * t) + (x0 * t + X) := by
      have h1 : y.val = q * t + X := (Nat.div_add_mod' y.val t).symm
      have h2 : q = xs * k + x0 := (Nat.div_add_mod' q k).symm
      rw [h1, h2]; ring
    have he_split : (e (mid, y)).val = (xs * k ^ s' + mid.val) * (k * t) + (x0 * t + X) := by
      change (xs * k ^ (s' + 1) + mid.val * k + x0) * t + X = _
      rw [pow_succ]; ring
    set z := x0 * t + X
    set z' := (z / k) * k + (τ ⟨z % k, Nat.mod_lt _ hk⟩).val
    have hz'_lt : z' < k * t := by
      have hzdiv : z / k < t := Nat.div_lt_of_lt_mul hblock
      have hτz : (τ ⟨z % k, Nat.mod_lt _ hk⟩).val < k := (τ _).isLt
      calc (z / k) * k + (τ ⟨z % k, Nat.mod_lt _ hk⟩).val
          < (z / k) * k + k := Nat.add_lt_add_left hτz _
        _ = (z / k + 1) * k := by rw [Nat.succ_mul]
        _ ≤ t * k := Nat.mul_le_mul_right k hzdiv
        _ = k * t := Nat.mul_comm t k
    have hlhs : (betaPerm k (k ^ (s' + 1) * t) τ (e (mid, y))).val =
        (xs * k ^ s' + mid.val) * (k * t) + z' := by
      rw [betaPerm_apply_val]
      have hdiv : (e (mid, y)).val / k = (xs * k ^ s' + mid.val) * t + z / k := by
        rw [he_split, show (xs * k ^ s' + mid.val) * (k * t) = ((xs * k ^ s' + mid.val) * t) * k by ring,
          Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.add_comm]
      have hmod : (e (mid, y)).val % k = z % k := by
        rw [he_split, show (xs * k ^ s' + mid.val) * (k * t) = ((xs * k ^ s' + mid.val) * t) * k by ring,
          Nat.mul_add_mod_self_right]
      rw [hdiv]
      have hfin : (⟨(e (mid, y)).val % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨z % k, Nat.mod_lt _ hk⟩ := Fin.ext hmod
      rw [hfin]; dsimp only [z']; ring
    have hrhs1 : (e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val = xs * (k * t) + z' := by
      change (betaPerm k (k ^ 1 * t) τ (e1 y)).val = _
      rw [betaPerm_apply_val]
      have hval1 : (e1 y).val = xs * (k * t) + z := hy_split
      have hdiv : (e1 y).val / k = xs * t + z / k := by
        rw [hval1, show xs * (k * t) = (xs * t) * k by ring, Nat.add_comm,
          Nat.add_mul_div_right _ _ hk, Nat.add_comm]
      have hmod : (e1 y).val % k = z % k := by
        rw [hval1, show xs * (k * t) = (xs * t) * k by ring, Nat.mul_add_mod_self_right]
      rw [hdiv]
      have hfin : (⟨(e1 y).val % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨z % k, Nat.mod_lt _ hk⟩ := Fin.ext hmod
      rw [hfin]; dsimp only [z']; ring
    have hz'_div : z' / t < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hz'_lt (Nat.mul_comm k t))
    have hrhs_div : (e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val / t = xs * k + z' / t := by
      rw [hrhs1, show xs * (k * t) = (xs * k) * t by ring, Nat.add_comm,
        Nat.add_mul_div_right _ _ ht, Nat.add_comm]
    have hrhs_mod : (e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val % t = z' % t := by
      rw [hrhs1, show xs * (k * t) = (xs * k) * t by ring, Nat.mul_add_mod_self_right]
    have hrhs_xs : ((e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val / t) / k = xs := by
      rw [hrhs_div, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hz'_div, Nat.zero_add]
    have hrhs_x0 : ((e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val / t) % k = z' / t := by
      rw [hrhs_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz'_div]
    change (betaPerm k (k ^ (s' + 1) * t) τ (e (mid, y))).val =
      ((((e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val / t) / k) * k ^ (s' + 1) + mid.val * k +
        (((e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val / t) % k)) * t +
        (e1.symm (betaPerm k (k ^ 1 * t) τ (e1 y))).val % t
    rw [hlhs, hrhs_xs, hrhs_x0, hrhs_mod, pow_succ]
    have hz'_eq : (z' / t) * t + z' % t = z' := Nat.div_add_mod' z' t
    calc (xs * k ^ s' + mid.val) * (k * t) + z'
        = (xs * (k ^ s' * k) + mid.val * k) * t + ((z' / t) * t + z' % t) := by rw [hz'_eq]; ring
      _ = (xs * (k ^ s' * k) + mid.val * k + z' / t) * t + z' % t := by ring
  | mul w₁ w₂ ih₁ ih₂ =>
    intro mid y
    simp only [WordS1.eval, Equiv.Perm.mul_apply, ih₂, ih₁, Equiv.apply_symm_apply]
  | inv w ih =>
    intro mid y
    apply (w.eval s' t).injective
    simp only [WordS1.eval, perm_apply_inv_self, ih, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- **Slice-Lifting Theorem (Level `s = 1`)**: every word `w : WordS1 k` acts identically on all
`k^{s'}` middle slices, so its support size at `(k, s' + 1, t)` is `k^{s'}` times its support size
at `(k, 1, t)`! -/
theorem WordS1.eval_support_card {k s' t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : WordS1 k) :
    (w.eval s' t).support.card = k ^ s' * (w.eval 0 t).support.card := by
  let e := sliceEquivS1 k s' t hk ht
  let e1 : Fin (k * (k * t)) ≃ Fin (k * (k ^ 1 * t)) := finCongr (by simp)
  have hact := w.eval_slice_action (s' := s') hk ht
  have hcard : (w.eval s' t).support.card =
      ((Finset.univ : Finset (Fin (k ^ s'))) ×ˢ (w.eval 0 t).support).card := by
    refine Finset.card_bij (fun x _ => ( (e.symm x).1, e1 (e.symm x).2 )) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Equiv.Perm.mem_support] at hx ⊢
      intro hfix
      have h1 := hact (e.symm x).1 (e.symm x).2
      dsimp only [e, e1] at h1 ⊢
      rw [Equiv.apply_symm_apply, hfix, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
      exact hx h1
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      apply e.symm.injective
      ext
      · exact congrArg Fin.val heq.1
      · exact congrArg Fin.val (e1.injective heq.2)
    · rintro ⟨mid, y1⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Equiv.Perm.mem_support] at hmem
      refine ⟨e (mid, e1.symm y1), ?_, ?_⟩
      · rw [Equiv.Perm.mem_support]
        intro hfix
        rw [hact] at hfix
        have h2 := congrArg (fun z => e1 (e.symm z).2) hfix
        dsimp only [e, e1] at h2
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h2
        exact hmem h2
      · simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

end XiaZhang2304
