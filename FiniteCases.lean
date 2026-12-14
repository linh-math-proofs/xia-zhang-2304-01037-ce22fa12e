module

public import SmallSupport
import Mathlib.Tactic

@[expose] public section

namespace XiaZhang2304

/-!
# FiniteCases: Kernel-Verified Finite-Slice Certificates and Generic Assembly

Closes all remaining small `(k, t)` regimes below the asymptotic Bochert thresholds of
`SmallSupport` using computable `Bool` word evaluators (`FastWordK`, `FastWordS1`, `CertK`,
`CertS1`), proved Lean soundness theorems, and kernel evaluation (`decide`), and assembles
`alt_le_altShuffleGroup_of_generic` (`A_{kn} ≤ Sh(A_k, n)` for all generic pairs `(k, n)`).
-/

section FiniteCases

/-! ## 1. Fast 16-way ground table (`Tab16`) & chunked support counter -/

private structure Vec16 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ
  v9 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v13 : ℕ
  v14 : ℕ
  v15 : ℕ

private def Vec16.get (v : Vec16) : ℕ → ℕ
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | 12 => v.v12 | 13 => v.v13 | 14 => v.v14 | _ => v.v15

private def tabGetChunk : List Vec16 → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | v :: _, 0, lo => v.get lo
  | _ :: vs, q + 1, lo => tabGetChunk vs q lo

private def tabGet (t : List Vec16) (x : ℕ) : ℕ :=
  tabGetChunk t (x / 16) (x % 16)

private def Vec16.checkEq (N base : ℕ) (f : ℕ → ℕ) (v : Vec16) : Bool :=
  (Nat.ble N base || (f base == v.v0)) &&
  (Nat.ble N (base + 1) || (f (base + 1) == v.v1)) &&
  (Nat.ble N (base + 2) || (f (base + 2) == v.v2)) &&
  (Nat.ble N (base + 3) || (f (base + 3) == v.v3)) &&
  (Nat.ble N (base + 4) || (f (base + 4) == v.v4)) &&
  (Nat.ble N (base + 5) || (f (base + 5) == v.v5)) &&
  (Nat.ble N (base + 6) || (f (base + 6) == v.v6)) &&
  (Nat.ble N (base + 7) || (f (base + 7) == v.v7)) &&
  (Nat.ble N (base + 8) || (f (base + 8) == v.v8)) &&
  (Nat.ble N (base + 9) || (f (base + 9) == v.v9)) &&
  (Nat.ble N (base + 10) || (f (base + 10) == v.v10)) &&
  (Nat.ble N (base + 11) || (f (base + 11) == v.v11)) &&
  (Nat.ble N (base + 12) || (f (base + 12) == v.v12)) &&
  (Nat.ble N (base + 13) || (f (base + 13) == v.v13)) &&
  (Nat.ble N (base + 14) || (f (base + 14) == v.v14)) &&
  (Nat.ble N (base + 15) || (f (base + 15) == v.v15))

private def tabCheckEqAux (N base : ℕ) (f : ℕ → ℕ) : List Vec16 → Bool
  | [] => Nat.ble N base
  | v :: vs => v.checkEq N base f && tabCheckEqAux N (base + 16) f vs

private def tabCheckEq (N : ℕ) (f : ℕ → ℕ) (t : List Vec16) : Bool :=
  tabCheckEqAux N 0 f t

private def checkIdChunk (N base : ℕ) (f : ℕ → ℕ) : Bool :=
  (Nat.ble N base || (f base == base)) &&
  (Nat.ble N (base + 1) || (f (base + 1) == base + 1)) &&
  (Nat.ble N (base + 2) || (f (base + 2) == base + 2)) &&
  (Nat.ble N (base + 3) || (f (base + 3) == base + 3)) &&
  (Nat.ble N (base + 4) || (f (base + 4) == base + 4)) &&
  (Nat.ble N (base + 5) || (f (base + 5) == base + 5)) &&
  (Nat.ble N (base + 6) || (f (base + 6) == base + 6)) &&
  (Nat.ble N (base + 7) || (f (base + 7) == base + 7)) &&
  (Nat.ble N (base + 8) || (f (base + 8) == base + 8)) &&
  (Nat.ble N (base + 9) || (f (base + 9) == base + 9)) &&
  (Nat.ble N (base + 10) || (f (base + 10) == base + 10)) &&
  (Nat.ble N (base + 11) || (f (base + 11) == base + 11)) &&
  (Nat.ble N (base + 12) || (f (base + 12) == base + 12)) &&
  (Nat.ble N (base + 13) || (f (base + 13) == base + 13)) &&
  (Nat.ble N (base + 14) || (f (base + 14) == base + 14)) &&
  (Nat.ble N (base + 15) || (f (base + 15) == base + 15))

private def checkIdBlocks (N base : ℕ) (f : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.ble N base
  | b + 1 => if Nat.ble N base then true else checkIdChunk N base f && checkIdBlocks N (base + 16) f b

private def checkId16 (N : ℕ) (f : ℕ → ℕ) : Bool :=
  checkIdBlocks N 0 f 16

private def moved1 (N x : ℕ) (f : ℕ → ℕ) : ℕ :=
  if Nat.blt x N then (if f x == x then 0 else 1) else 0

private def countMovedChunk (N base : ℕ) (f : ℕ → ℕ) : ℕ :=
  moved1 N base f + moved1 N (base + 1) f + moved1 N (base + 2) f + moved1 N (base + 3) f +
  moved1 N (base + 4) f + moved1 N (base + 5) f + moved1 N (base + 6) f + moved1 N (base + 7) f +
  moved1 N (base + 8) f + moved1 N (base + 9) f + moved1 N (base + 10) f + moved1 N (base + 11) f +
  moved1 N (base + 12) f + moved1 N (base + 13) f + moved1 N (base + 14) f + moved1 N (base + 15) f

private def countMovedBlocks (N base : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if Nat.ble N base then 0 else countMovedChunk N base f + countMovedBlocks N (base + 16) f b

private def countMoved16 (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  countMovedBlocks N 0 f 16

private lemma eq_of_ble_or_beq {N x a b : ℕ}
    (h : (Nat.ble N x || (a == b)) = true) (hlt : x < N) : b = a := by
  simp only [Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with hle | heq
  · omega
  · exact heq.symm

private lemma Vec16.eq_of_checkEq {N base : ℕ} {f : ℕ → ℕ} {v : Vec16}
    (h : v.checkEq N base f = true) {r : ℕ} (hr : r < 16) (hlt : base + r < N) :
    v.get r = f (base + r) := by
  simp only [Vec16.checkEq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  interval_cases r
  · exact eq_of_ble_or_beq h0 hlt
  · exact eq_of_ble_or_beq h1 hlt
  · exact eq_of_ble_or_beq h2 hlt
  · exact eq_of_ble_or_beq h3 hlt
  · exact eq_of_ble_or_beq h4 hlt
  · exact eq_of_ble_or_beq h5 hlt
  · exact eq_of_ble_or_beq h6 hlt
  · exact eq_of_ble_or_beq h7 hlt
  · exact eq_of_ble_or_beq h8 hlt
  · exact eq_of_ble_or_beq h9 hlt
  · exact eq_of_ble_or_beq h10 hlt
  · exact eq_of_ble_or_beq h11 hlt
  · exact eq_of_ble_or_beq h12 hlt
  · exact eq_of_ble_or_beq h13 hlt
  · exact eq_of_ble_or_beq h14 hlt
  · exact eq_of_ble_or_beq h15 hlt

private lemma tabCheckEqAux_spec {N : ℕ} {f : ℕ → ℕ} :
    ∀ (t : List Vec16) (base q r : ℕ), tabCheckEqAux N base f t = true →
      r < 16 → base + 16 * q + r < N → tabGetChunk t q r = f (base + 16 * q + r)
  | [], base, q, r, h, _, hlt => by
      simp only [tabCheckEqAux, Nat.ble_eq] at h; omega
  | v :: vs, base, 0, r, h, hr, hlt => by
      simp only [tabCheckEqAux, Bool.and_eq_true] at h
      simp only [Nat.mul_zero, Nat.add_zero] at hlt ⊢
      exact v.eq_of_checkEq h.1 hr hlt
  | v :: vs, base, q + 1, r, h, hr, hlt => by
      simp only [tabCheckEqAux, Bool.and_eq_true] at h
      have heq : base + 16 + 16 * q + r = base + 16 * (q + 1) + r := by omega
      have hrec := tabCheckEqAux_spec vs (base + 16) q r h.2 hr (by omega)
      simpa only [tabGetChunk, heq] using hrec

private lemma tabGet_of_checkEq {N : ℕ} {f : ℕ → ℕ} {t : List Vec16}
    (h : tabCheckEq N f t = true) {x : ℕ} (hx : x < N) :
    tabGet t x = f x := by
  have hdiv : 0 + 16 * (x / 16) + x % 16 = x := by omega
  have hspec := tabCheckEqAux_spec t 0 (x / 16) (x % 16) h (Nat.mod_lt _ (by decide)) (by omega)
  simpa only [tabGet, hdiv] using hspec

private lemma checkIdChunk_spec {N base : ℕ} {f : ℕ → ℕ}
    (h : checkIdChunk N base f = true) {r : ℕ} (hr : r < 16) (hlt : base + r < N) :
    f (base + r) = base + r := by
  simp only [checkIdChunk, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  interval_cases r
  · exact (eq_of_ble_or_beq h0 hlt).symm
  · exact (eq_of_ble_or_beq h1 hlt).symm
  · exact (eq_of_ble_or_beq h2 hlt).symm
  · exact (eq_of_ble_or_beq h3 hlt).symm
  · exact (eq_of_ble_or_beq h4 hlt).symm
  · exact (eq_of_ble_or_beq h5 hlt).symm
  · exact (eq_of_ble_or_beq h6 hlt).symm
  · exact (eq_of_ble_or_beq h7 hlt).symm
  · exact (eq_of_ble_or_beq h8 hlt).symm
  · exact (eq_of_ble_or_beq h9 hlt).symm
  · exact (eq_of_ble_or_beq h10 hlt).symm
  · exact (eq_of_ble_or_beq h11 hlt).symm
  · exact (eq_of_ble_or_beq h12 hlt).symm
  · exact (eq_of_ble_or_beq h13 hlt).symm
  · exact (eq_of_ble_or_beq h14 hlt).symm
  · exact (eq_of_ble_or_beq h15 hlt).symm

private lemma checkIdBlocks_spec {N : ℕ} {f : ℕ → ℕ} :
    ∀ (b base x : ℕ), checkIdBlocks N base f b = true → base ≤ x → x < N → f x = x
  | 0, base, x, h, hle, hlt => by
      simp only [checkIdBlocks, Nat.ble_eq] at h; omega
  | b + 1, base, x, h, hle, hlt => by
      simp only [checkIdBlocks] at h
      by_cases hnb : Nat.ble N base = true
      · have : N ≤ base := Nat.ble_eq.mp hnb; omega
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hxr : x < base + 16
        · have hspec := checkIdChunk_spec h.1 (r := x - base) (by omega) (by omega)
          simpa only [show base + (x - base) = x by omega] using hspec
        · exact checkIdBlocks_spec b (base + 16) x h.2 (by omega) hlt

private lemma eq_self_of_checkId16 {N : ℕ} {f : ℕ → ℕ}
    (h : checkId16 N f = true) {x : ℕ} (hx : x < N) : f x = x :=
  checkIdBlocks_spec 16 0 x h (Nat.zero_le _) hx

private lemma card_filter_Ico_succ (N a b : ℕ) (hab : a ≤ b) (f : ℕ → ℕ) :
    ((Finset.Ico a (b + 1)).filter (fun x => x < N ∧ f x ≠ x)).card =
      ((Finset.Ico a b).filter (fun x => x < N ∧ f x ≠ x)).card + moved1 N b f := by
  rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
  have hnotmem : b ∉ (Finset.Ico a b).filter (fun x => x < N ∧ f x ≠ x) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  simp only [moved1, Nat.blt_eq, beq_iff_eq]
  by_cases hlt : b < N
  · by_cases hne : f b ≠ b
    · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hlt, hne⟩ hn),
        Finset.card_insert_of_notMem hnotmem,
        ite_eq_left_iff.mpr (fun hn => absurd hlt hn),
        ite_eq_right_iff.mpr (fun heq => absurd heq hne)]
    · push Not at hne
      rw [ite_eq_right_iff.mpr (fun h => absurd hne h.2),
        ite_eq_left_iff.mpr (fun hn => absurd hlt hn),
        ite_eq_left_iff.mpr (fun hn => absurd hne hn), Nat.add_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hlt),
      ite_eq_right_iff.mpr (fun h => absurd h hlt), Nat.add_zero]

private lemma countMovedChunk_eq (N base : ℕ) (f : ℕ → ℕ) :
    countMovedChunk N base f =
      ((Finset.Ico base (base + 16)).filter (fun x => x < N ∧ f x ≠ x)).card := by
  have hstep : ∀ j : ℕ, ((Finset.Ico base (base + (j + 1))).filter (fun x => x < N ∧ f x ≠ x)).card =
      ((Finset.Ico base (base + j)).filter (fun x => x < N ∧ f x ≠ x)).card + moved1 N (base + j) f := fun j => by
    rw [show base + (j + 1) = (base + j) + 1 by omega]
    exact card_filter_Ico_succ N base (base + j) (by omega) f
  rw [hstep 15, hstep 14, hstep 13, hstep 12, hstep 11, hstep 10, hstep 9, hstep 8,
    hstep 7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0]
  simp only [Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.zero_add]
  rfl

private lemma countMovedBlocks_eq (N : ℕ) (f : ℕ → ℕ) :
    ∀ (b base : ℕ), countMovedBlocks N base f b =
      ((Finset.Ico base (base + 16 * b)).filter (fun x => x < N ∧ f x ≠ x)).card
  | 0, base => by simp [countMovedBlocks]
  | b + 1, base => by
      simp only [countMovedBlocks]
      by_cases hnb : Nat.ble N base = true
      · have hle : N ≤ base := Nat.ble_eq.mp hnb
        rw [ite_eq_left_iff.mpr (fun hn => absurd hnb hn), eq_comm, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x hx; simp only [Finset.mem_Ico] at hx; omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hnb), countMovedChunk_eq,
          countMovedBlocks_eq N f b (base + 16)]
        have hadd : base + 16 * (b + 1) = (base + 16) + 16 * b := by omega
        rw [hadd, ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right base 16) (Nat.le_add_right (base + 16) (16 * b)),
          Finset.filter_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega

private lemma support_card_eq_countMoved16 {N : ℕ} (hN : N ≤ 256) (g : Equiv.Perm (Fin N))
    (f : ℕ → ℕ) (hf : ∀ x : Fin N, (g x).val = f x.val) :
    g.support.card = countMoved16 N f := by
  have himg : g.support.image Fin.val = (Finset.range N).filter (fun x => f x ≠ x) := by
    ext y
    simp only [Finset.mem_image, Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.isLt, fun heq => hx (Fin.ext ?_)⟩
      rw [hf x, heq]
    · rintro ⟨hy, hne⟩
      refine ⟨⟨y, hy⟩, fun heq => hne ?_, rfl⟩
      rw [← hf ⟨y, hy⟩, heq]
  have hinj : Set.InjOn Fin.val (g.support : Set (Fin N)) := fun _ _ _ _ h => Fin.ext h
  rw [← Finset.card_image_of_injOn hinj, himg, countMoved16, countMovedBlocks_eq]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, zero_add]
  constructor
  · rintro ⟨hy, hne⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, hy, hne⟩
  · rintro ⟨_, hy, hne⟩; exact ⟨hy, hne⟩

private def cyc3Nat (a b c : ℕ) (rev : Bool) (x : ℕ) : ℕ :=
  if !rev then
    if x = a then b else if x = b then c else if x = c then a else x
  else
    if x = a then c else if x = c then b else if x = b then a else x

private def swap2Nat (a b c d : ℕ) (x : ℕ) : ℕ :=
  if x = a then b else if x = b then a else if x = c then d else if x = d then c else x

private lemma cyc3_apply_nat {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (rev : Bool) (x : Fin k) :
    ((if rev then (cyc3 (⟨a, ha⟩ : Fin k) ⟨b, hb⟩ ⟨c, hc⟩)⁻¹
      else cyc3 (⟨a, ha⟩ : Fin k) ⟨b, hb⟩ ⟨c, hc⟩) x).val = cyc3Nat a b c rev x.val := by
  let fa : Fin k := ⟨a, ha⟩; let fb : Fin k := ⟨b, hb⟩; let fc : Fin k := ⟨c, hc⟩
  have hfab : fa ≠ fb := fun h => hab (congrArg Fin.val h)
  have hfac : fa ≠ fc := fun h => hac (congrArg Fin.val h)
  have hfbc : fb ≠ fc := fun h => hbc (congrArg Fin.val h)
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, cyc3Nat, Bool.not_false]
    by_cases hxa : x.val = a
    · rw [if_pos hxa]; have hx : x = fa := Fin.ext hxa; rw [hx]
      change (cyc3 fa fb fc fa).val = b; rw [cyc3_apply_left hfbc hfab]
    · by_cases hxb : x.val = b
      · rw [if_neg hxa, if_pos hxb]; have hx : x = fb := Fin.ext hxb; rw [hx]
        change (cyc3 fa fb fc fb).val = c; rw [cyc3_apply_mid]
      · by_cases hxc : x.val = c
        · rw [if_neg hxa, if_neg hxb, if_pos hxc]; have hx : x = fc := Fin.ext hxc; rw [hx]
          change (cyc3 fa fb fc fc).val = a; rw [cyc3_apply_right hfac hfbc]
        · simp only [hxa, hxb, hxc, ↓reduceIte]
          rw [cyc3_apply_other (fun h => hxa (congrArg Fin.val h))
            (fun h => hxb (congrArg Fin.val h)) (fun h => hxc (congrArg Fin.val h))]
  · simp only [↓reduceIte, cyc3Nat, Bool.not_true, Bool.false_eq_true]
    by_cases hxa : x.val = a
    · rw [if_pos hxa]; have hx : x = fa := Fin.ext hxa; rw [hx]
      have : (cyc3 fa fb fc)⁻¹ fa = fc := by
        apply (cyc3 fa fb fc).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_right hfac hfbc]
      change ((cyc3 fa fb fc)⁻¹ fa).val = c; rw [this]
    · by_cases hxc : x.val = c
      · rw [if_neg hxa, if_pos hxc]; have hx : x = fc := Fin.ext hxc; rw [hx]
        have : (cyc3 fa fb fc)⁻¹ fc = fb := by
          apply (cyc3 fa fb fc).injective
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_mid]
        change ((cyc3 fa fb fc)⁻¹ fc).val = b; rw [this]
      · by_cases hxb : x.val = b
        · rw [if_neg hxa, if_neg hxc, if_pos hxb]; have hx : x = fb := Fin.ext hxb; rw [hx]
          have : (cyc3 fa fb fc)⁻¹ fb = fa := by
            apply (cyc3 fa fb fc).injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, cyc3_apply_left hfbc hfab]
          change ((cyc3 fa fb fc)⁻¹ fb).val = a; rw [this]
        · simp only [hxa, hxc, hxb, ↓reduceIte]
          have : (cyc3 fa fb fc)⁻¹ x = x := by
            apply (cyc3 fa fb fc).injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              cyc3_apply_other (fun h => hxa (congrArg Fin.val h))
                (fun h => hxb (congrArg Fin.val h)) (fun h => hxc (congrArg Fin.val h))]
          change ((cyc3 fa fb fc)⁻¹ x).val = x.val; rw [this]

private lemma swap2_apply_nat {k a b c d : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) (hd : d < k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (rev : Bool) (x : Fin k) :
    let π : Equiv.Perm (Fin k) :=
      Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩ * Equiv.swap ⟨c, hc⟩ ⟨d, hd⟩
    ((if rev then π⁻¹ else π) x).val = swap2Nat a b c d x.val := by
  intro π
  have hinv : π⁻¹ = π := by
    apply inv_eq_of_mul_eq_one_right
    apply Equiv.Perm.ext; intro y
    simp only [π, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
    by_cases h1 : y = ⟨a, ha⟩
    · subst h1; simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
    · by_cases h2 : y = ⟨b, hb⟩
      · subst h2; simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      · by_cases h3 : y = ⟨c, hc⟩
        · subst h3; simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
        · by_cases h4 : y = ⟨d, hd⟩
          · subst h4; simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          · simp [h1, h2, h3, h4]
  have hboth : (if rev then π⁻¹ else π) = π := by cases rev <;> simp [hinv]
  rw [hboth]
  simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def, swap2Nat]
  by_cases h1 : x.val = a
  · have : x = ⟨a, ha⟩ := Fin.ext h1; subst this
    simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  · by_cases h2 : x.val = b
    · have : x = ⟨b, hb⟩ := Fin.ext h2; subst this
      simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
    · by_cases h3 : x.val = c
      · have : x = ⟨c, hc⟩ := Fin.ext h3; subst this
        simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      · by_cases h4 : x.val = d
        · have : x = ⟨d, hd⟩ := Fin.ext h4; subst this
          simp [Fin.ext_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
        · simp [Fin.ext_iff, h1, h2, h3, h4]

private def iterNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | e + 1, x => f (iterNat f e x)

private lemma iterNat_add (f : ℕ → ℕ) (a b x : ℕ) :
    iterNat f (a + b) x = iterNat f a (iterNat f b x) := by
  induction a with
  | zero => simp [iterNat]
  | succ a ih => simp only [Nat.succ_add, iterNat, ih]

private lemma iterNat_lt {N : ℕ} {f : ℕ → ℕ} (hf : ∀ x < N, f x < N) (e : ℕ) :
    ∀ x < N, iterNat f e x < N := by
  induction e with
  | zero => intro x hx; exact hx
  | succ e ih => intro x hx; exact hf _ (ih x hx)

private lemma perm_pow_apply_iterNat {N : ℕ} (g : Equiv.Perm (Fin N)) (f : ℕ → ℕ)
    (hf : ∀ x : Fin N, (g x).val = f x.val) (e : ℕ) (x : Fin N) :
    ((g ^ e) x).val = iterNat f e x.val := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]; rfl

/-! ### 1. Fast evaluator for `WordK` (`s = 0` lifting to ALL `s ≥ 0`) -/

private inductive FastWordK where
  | r3 (a b c : ℕ)
  | u3 (a b c : ℕ)
  | r22 (a b c d : ℕ)
  | u22 (a b c d : ℕ)
  | mul (w₁ w₂ : FastWordK)
  | inv (w : FastWordK)
  | comm (w₁ w₂ : FastWordK)
  | pow (w : FastWordK) (e : ℕ)

private def FastWordK.valid (k : ℕ) : FastWordK → Bool
  | .r3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .u3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .r22 a b c d => decide (a < k ∧ b < k ∧ c < k ∧ d < k ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
  | .u22 a b c d => decide (a < k ∧ b < k ∧ c < k ∧ d < k ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
  | .mul w₁ w₂ => w₁.valid k && w₂.valid k
  | .inv w => w.valid k
  | .comm w₁ w₂ => w₁.valid k && w₂.valid k
  | .pow w e => w.valid k && decide (e < 64)

private def WordK.pow {k : ℕ} (w : WordK k) : ℕ → WordK k
  | 0 => .rho 1
  | e + 1 => .mul w (w.pow e)

private lemma WordK.pow_allAlt {k : ℕ} {w : WordK k} (hw : w.AllAlt) (e : ℕ) :
    (w.pow e).AllAlt := by
  induction e with
  | zero => exact (alternatingGroup (Fin k)).one_mem
  | succ e ih => exact ⟨hw, ih⟩

private lemma WordK.eval_pow {k s t : ℕ} (w : WordK k) (e : ℕ) :
    (w.pow e).eval s t = (w.eval s t) ^ e := by
  induction e with
  | zero => exact pilePerm_one _ _
  | succ e ih => change w.eval s t * (w.pow e).eval s t = _; rw [ih, pow_succ']

private def FastWordK.toWordK {k : ℕ} : (w : FastWordK) → w.valid k = true → WordK k
  | .r3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .rho (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .u3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .ud (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .r22 a b c d, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
      .rho (Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap (⟨c, h.2.2.1⟩ : Fin k) ⟨d, h.2.2.2.1⟩)
  | .u22 a b c d, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
      .ud (Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap (⟨c, h.2.2.1⟩ : Fin k) ⟨d, h.2.2.2.1⟩)
  | .mul w₁ w₂, hv =>
      .mul (w₁.toWordK (Bool.and_elim_left hv)) (w₂.toWordK (Bool.and_elim_right hv))
  | .inv w, hv => .inv (w.toWordK hv)
  | .comm w₁ w₂, hv =>
      let a := w₁.toWordK (Bool.and_elim_left hv)
      let b := w₂.toWordK (Bool.and_elim_right hv)
      .mul (.mul (.mul a b) (.inv a)) (.inv b)
  | .pow w e, hv => (w.toWordK (Bool.and_elim_left hv)).pow e

private lemma FastWordK.toWordK_allAlt {k : ℕ} (w : FastWordK) (hv : w.valid k = true) :
    (w.toWordK hv).AllAlt := by
  induction w with
  | r3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | u3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | r22 a b c d =>
    have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
    show Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap (⟨c, h.2.2.1⟩ : Fin k) ⟨d, h.2.2.2.1⟩ ∈
      alternatingGroup (Fin k)
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (fun e => h.2.2.2.2.1 (congrArg Fin.val e)),
      Equiv.Perm.sign_swap (fun e => h.2.2.2.2.2.2.2.2.2 (congrArg Fin.val e))]
    decide
  | u22 a b c d =>
    have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
    show Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap (⟨c, h.2.2.1⟩ : Fin k) ⟨d, h.2.2.2.1⟩ ∈
      alternatingGroup (Fin k)
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (fun e => h.2.2.2.2.1 (congrArg Fin.val e)),
      Equiv.Perm.sign_swap (fun e => h.2.2.2.2.2.2.2.2.2 (congrArg Fin.val e))]
    decide
  | mul w₁ w₂ ih₁ ih₂ =>
    exact ⟨ih₁ (Bool.and_elim_left hv), ih₂ (Bool.and_elim_right hv)⟩
  | inv w ih => exact ih hv
  | comm w₁ w₂ ih₁ ih₂ =>
    exact ⟨⟨⟨ih₁ (Bool.and_elim_left hv), ih₂ (Bool.and_elim_right hv)⟩, ih₁ (Bool.and_elim_left hv)⟩,
      ih₂ (Bool.and_elim_right hv)⟩
  | pow w e ih => exact WordK.pow_allAlt (ih (Bool.and_elim_left hv)) e

private def evalFastWordK (k t : ℕ) (rev : Bool) : FastWordK → ℕ → ℕ
  | .r3 a b c, x => x % t + cyc3Nat a b c rev (x / t) * t
  | .u3 a b c, x =>
      let xs := x / t; let X := x % t
      let M := k * X + xs
      let M' := cyc3Nat a b c rev (M / t) * t + M % t
      (M' % k) * t + M' / k
  | .r22 a b c d, x => x % t + swap2Nat a b c d (x / t) * t
  | .u22 a b c d, x =>
      let xs := x / t; let X := x % t
      let M := k * X + xs
      let M' := swap2Nat a b c d (M / t) * t + M % t
      (M' % k) * t + M' / k
  | .mul w₁ w₂, x =>
      if !rev then evalFastWordK k t false w₁ (evalFastWordK k t false w₂ x)
      else evalFastWordK k t true w₂ (evalFastWordK k t true w₁ x)
  | .inv w, x => evalFastWordK k t (!rev) w x
  | .comm w₁ w₂, x =>
      if !rev then
        evalFastWordK k t false w₁ (evalFastWordK k t false w₂
          (evalFastWordK k t true w₁ (evalFastWordK k t true w₂ x)))
      else
        evalFastWordK k t false w₂ (evalFastWordK k t false w₁
          (evalFastWordK k t true w₂ (evalFastWordK k t true w₁ x)))
  | .pow w e, x => iterNat (evalFastWordK k t rev w) e x

private lemma evalFastWordK_eq {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (w : FastWordK) (hv : w.valid k = true) (rev : Bool) (x : Fin (k * (k ^ 0 * t))) :
    ((if rev then ((w.toWordK hv).eval 0 t)⁻¹ else (w.toWordK hv).eval 0 t) x).val =
      evalFastWordK k t rev w x.val := by
  have h1t : k ^ 0 * t = t := by simp
  induction w generalizing rev x with
  | r3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (pilePerm k (k ^ 0 * t) τ)⁻¹ = pilePerm k (k ^ 0 * t) τ⁻¹ := (pilePerm_inv _ _ _).symm
    have hrew : (if rev then (pilePerm k (k ^ 0 * t) τ)⁻¹ else pilePerm k (k ^ 0 * t) τ) =
        pilePerm k (k ^ 0 * t) (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (pilePerm k (k ^ 0 * t) τ)⁻¹ else pilePerm k (k ^ 0 * t) τ) x).val = _
    rw [hrew, pilePerm_apply_val]
    simp only [h1t, evalFastWordK]
    congr 1; congr 1
    exact cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev _
  | u3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ = uPowPerm k (k ^ 0 * t) 1 τ⁻¹ := uPowPerm_inv _ _ _ _
    have hrew : (if rev then (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 0 * t) 1 τ) =
        uPowPerm k (k ^ 0 * t) 1 (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 0 * t) 1 τ) x).val = _
    rw [hrew]
    have hact := uDPerm_apply hk ht (if rev then τ⁻¹ else τ) x
    dsimp only at hact
    rw [hact]
    simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, evalFastWordK]
    have hcyc := cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev
      ⟨(k * (x.val % t) + x.val / t) / t, by
        have hX : x.val % t < t := Nat.mod_lt _ ht
        have hxs : x.val / t < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by simp [Nat.mul_comm]))
        have : k * (x.val % t) + x.val / t < t * k := by
          calc k * (x.val % t) + x.val / t < k * (x.val % t) + k := Nat.add_lt_add_left hxs _
            _ = k * (x.val % t + 1) := by rw [Nat.mul_succ]
            _ ≤ k * t := Nat.mul_le_mul_left k hX
            _ = t * k := Nat.mul_comm k t
        exact Nat.div_lt_of_lt_mul this⟩
    dsimp only at hcyc
    rw [hcyc]
  | r22 a b c d =>
    have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
    let τ := Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2.1⟩
    have hinv : (pilePerm k (k ^ 0 * t) τ)⁻¹ = pilePerm k (k ^ 0 * t) τ⁻¹ := (pilePerm_inv _ _ _).symm
    have hrew : (if rev then (pilePerm k (k ^ 0 * t) τ)⁻¹ else pilePerm k (k ^ 0 * t) τ) =
        pilePerm k (k ^ 0 * t) (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (pilePerm k (k ^ 0 * t) τ)⁻¹ else pilePerm k (k ^ 0 * t) τ) x).val = _
    rw [hrew, pilePerm_apply_val]
    simp only [h1t, evalFastWordK]
    congr 1; congr 1
    exact swap2_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 rev _
  | u22 a b c d =>
    have h : a < k ∧ b < k ∧ c < k ∧ d < k ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := of_decide_eq_true hv
    let τ := Equiv.swap (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ * Equiv.swap ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2.1⟩
    have hinv : (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ = uPowPerm k (k ^ 0 * t) 1 τ⁻¹ := uPowPerm_inv _ _ _ _
    have hrew : (if rev then (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 0 * t) 1 τ) =
        uPowPerm k (k ^ 0 * t) 1 (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (uPowPerm k (k ^ 0 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 0 * t) 1 τ) x).val = _
    rw [hrew]
    have hact := uDPerm_apply hk ht (if rev then τ⁻¹ else τ) x
    dsimp only at hact
    rw [hact]
    simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, evalFastWordK]
    have hsw := swap2_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 rev
      ⟨(k * (x.val % t) + x.val / t) / t, by
        have hX : x.val % t < t := Nat.mod_lt _ ht
        have hxs : x.val / t < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by simp [Nat.mul_comm]))
        have : k * (x.val % t) + x.val / t < t * k := by
          calc k * (x.val % t) + x.val / t < k * (x.val % t) + k := Nat.add_lt_add_left hxs _
            _ = k * (x.val % t + 1) := by rw [Nat.mul_succ]
            _ ≤ k * t := Nat.mul_le_mul_left k hX
            _ = t * k := Nat.mul_comm k t
        exact Nat.div_lt_of_lt_mul this⟩
    dsimp only at hsw
    rw [hsw]
  | mul w₁ w₂ ih₁ ih₂ =>
    have hv1 := Bool.and_elim_left hv; have hv2 := Bool.and_elim_right hv
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordK.toWordK, WordK.eval,
        Equiv.Perm.mul_apply, evalFastWordK, Bool.not_false]
      have h1 : ∀ y, ((w₁.toWordK hv1).eval 0 t y).val = evalFastWordK k t false w₁ y.val := fun y => by
        have := ih₁ hv1 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      have h2 : ∀ y, ((w₂.toWordK hv2).eval 0 t y).val = evalFastWordK k t false w₂ y.val := fun y => by
        have := ih₂ hv2 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      rw [h1, h2]
    · simp only [↓reduceIte, FastWordK.toWordK, WordK.eval, mul_inv_rev,
        Equiv.Perm.mul_apply, evalFastWordK, Bool.not_true, Bool.false_eq_true]
      have h1 : ∀ y, (((w₁.toWordK hv1).eval 0 t)⁻¹ y).val = evalFastWordK k t true w₁ y.val := fun y => by
        have := ih₁ hv1 true y; simp only [↓reduceIte] at this; exact this
      have h2 : ∀ y, (((w₂.toWordK hv2).eval 0 t)⁻¹ y).val = evalFastWordK k t true w₂ y.val := fun y => by
        have := ih₂ hv2 true y; simp only [↓reduceIte] at this; exact this
      rw [h2, h1]
  | inv w ih =>
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordK.toWordK, WordK.eval,
        evalFastWordK, Bool.not_false]
      have := ih hv true x; simp only [↓reduceIte] at this; exact this
    · simp only [↓reduceIte, FastWordK.toWordK, WordK.eval, inv_inv,
        evalFastWordK, Bool.not_true]
      have := ih hv false x; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
  | comm w₁ w₂ ih₁ ih₂ =>
    have hv1 := Bool.and_elim_left hv; have hv2 := Bool.and_elim_right hv
    have h1f : ∀ y, ((w₁.toWordK hv1).eval 0 t y).val = evalFastWordK k t false w₁ y.val := fun y => by
      have := ih₁ hv1 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h2f : ∀ y, ((w₂.toWordK hv2).eval 0 t y).val = evalFastWordK k t false w₂ y.val := fun y => by
      have := ih₂ hv2 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h1t : ∀ y, (((w₁.toWordK hv1).eval 0 t)⁻¹ y).val = evalFastWordK k t true w₁ y.val := fun y => by
      have := ih₁ hv1 true y; simp only [↓reduceIte] at this; exact this
    have h2t : ∀ y, (((w₂.toWordK hv2).eval 0 t)⁻¹ y).val = evalFastWordK k t true w₂ y.val := fun y => by
      have := ih₂ hv2 true y; simp only [↓reduceIte] at this; exact this
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordK.toWordK, WordK.eval,
        Equiv.Perm.mul_apply, evalFastWordK, Bool.not_false]
      rw [h1f, h2f, h1t, h2t]
    · simp only [↓reduceIte, FastWordK.toWordK, WordK.eval, mul_inv_rev, inv_inv,
        Equiv.Perm.mul_apply, evalFastWordK, Bool.not_true, Bool.false_eq_true]
      rw [h2f, h1f, h2t, h1t]
  | pow w e ih =>
    have hvw := Bool.and_elim_left hv
    have hpow_eval : ((FastWordK.pow w e).toWordK hv).eval 0 t = ((w.toWordK hvw).eval 0 t) ^ e :=
      WordK.eval_pow (w.toWordK hvw) e
    have hrew : (if rev then (((FastWordK.pow w e).toWordK hv).eval 0 t)⁻¹
        else ((FastWordK.pow w e).toWordK hv).eval 0 t) =
        (if rev then ((w.toWordK hvw).eval 0 t)⁻¹ else (w.toWordK hvw).eval 0 t) ^ e := by
      rw [hpow_eval]; cases rev <;> [rfl; exact (inv_pow _ _).symm]
    rw [hrew]
    exact perm_pow_apply_iterNat _ _ (fun y => ih hvw rev y) e x


private inductive CertK where
  | raw (w : FastWordK)
  | tab (c : CertK) (fwd inv : List Vec16)
  | mul (c₁ c₂ : CertK)
  | inv (c : CertK)
  | comm (c₁ c₂ : CertK)
  | pow (c : CertK) (e : ℕ)

private def CertK.toFast : CertK → FastWordK
  | .raw w => w
  | .tab c _ _ => c.toFast
  | .mul c₁ c₂ => .mul c₁.toFast c₂.toFast
  | .inv c => .inv c.toFast
  | .comm c₁ c₂ => .comm c₁.toFast c₂.toFast
  | .pow c e => .pow c.toFast e

private def CertK.eval (k t : ℕ) (rev : Bool) : CertK → ℕ → ℕ
  | .raw w, x => evalFastWordK k t rev w x
  | .tab _ fwd tinv, x => if !rev then tabGet fwd x else tabGet tinv x
  | .mul c₁ c₂, x =>
      if !rev then c₁.eval k t false (c₂.eval k t false x)
      else c₂.eval k t true (c₁.eval k t true x)
  | .inv c, x => c.eval k t (!rev) x
  | .comm c₁ c₂, x =>
      if !rev then c₁.eval k t false (c₂.eval k t false (c₁.eval k t true (c₂.eval k t true x)))
      else c₂.eval k t false (c₁.eval k t false (c₂.eval k t true (c₁.eval k t true x)))
  | .pow c e, x => iterNat (c.eval k t rev) e x

private def CertK.evalFwd (k t : ℕ) (c : CertK) (x : ℕ) : ℕ := c.eval k t false x

private def CertK.check (k t : ℕ) : CertK → Bool
  | .raw _ => true
  | .tab c fwd tinv =>
      c.check k t && tabCheckEq (k * t) (c.eval k t false) fwd &&
        checkId16 (k * t) (fun x => tabGet tinv (tabGet fwd x))
  | .mul c₁ c₂ => c₁.check k t && c₂.check k t
  | .inv c => c.check k t
  | .comm c₁ c₂ => c₁.check k t && c₂.check k t
  | .pow c _ => c.check k t

private lemma CertK.eval_eq {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (c : CertK) (hv : c.toFast.valid k = true) (hchk : c.check k t = true) :
    (∀ x : Fin (k * (k ^ 0 * t)), ((c.toFast.toWordK hv).eval 0 t x).val = c.eval k t false x.val) ∧
    (∀ x : Fin (k * (k ^ 0 * t)), (((c.toFast.toWordK hv).eval 0 t)⁻¹ x).val = c.eval k t true x.val) := by
  have h1t : k * (k ^ 0 * t) = k * t := by simp
  induction c with
  | raw w =>
    constructor
    · intro x; have h := evalFastWordK_eq hk ht w hv false x
      simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    · intro x; have h := evalFastWordK_eq hk ht w hv true x
      simp only [↓reduceIte] at h; exact h
  | tab c fwd tinv ih =>
    simp only [CertK.check, Bool.and_eq_true] at hchk
    obtain ⟨hf, _⟩ := ih hv hchk.1.1
    have hfwd : ∀ x : Fin (k * (k ^ 0 * t)), ((c.toFast.toWordK hv).eval 0 t x).val = tabGet fwd x.val := fun x => by
      rw [hf x]
      exact (tabGet_of_checkEq hchk.1.2 (Nat.lt_of_lt_of_eq x.isLt h1t)).symm
    refine ⟨hfwd, fun y => ?_⟩
    let g := (c.toFast.toWordK hv).eval 0 t
    have hgy : (g (g⁻¹ y)).val = y.val := by
      have : g (g⁻¹ y) = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [this]
    have h1 : tabGet fwd (g⁻¹ y).val = y.val := by rw [← hfwd (g⁻¹ y), hgy]
    have h2 := eq_self_of_checkId16 hchk.2 (Nat.lt_of_lt_of_eq (g⁻¹ y).isLt h1t)
    rw [h1] at h2
    exact h2.symm
  | mul c₁ c₂ ih₁ ih₂ =>
    simp only [CertK.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ (Bool.and_elim_left hv) hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ (Bool.and_elim_right hv) hchk.2
    constructor
    · intro x; simp only [CertK.toFast, FastWordK.toWordK, WordK.eval, Equiv.Perm.mul_apply, CertK.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f]
    · intro x; simp only [CertK.toFast, FastWordK.toWordK, WordK.eval, mul_inv_rev, Equiv.Perm.mul_apply, CertK.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2i, h1i]
  | inv c ih =>
    obtain ⟨hf, hi⟩ := ih hv hchk
    constructor
    · intro x; exact hi x
    · intro x; simp only [CertK.toFast, FastWordK.toWordK, WordK.eval, inv_inv, CertK.eval, Bool.not_true]; exact hf x
  | comm c₁ c₂ ih₁ ih₂ =>
    simp only [CertK.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ (Bool.and_elim_left hv) hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ (Bool.and_elim_right hv) hchk.2
    constructor
    · intro x; simp only [CertK.toFast, FastWordK.toWordK, WordK.eval, Equiv.Perm.mul_apply, CertK.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f, h1i, h2i]
    · intro x; simp only [CertK.toFast, FastWordK.toWordK, WordK.eval, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, CertK.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2f, h1f, h2i, h1i]
  | pow c e ih =>
    have hvw := Bool.and_elim_left hv
    obtain ⟨hf, hi⟩ := ih hvw hchk
    have hpe : ((CertK.pow c e).toFast.toWordK hv).eval 0 t = ((c.toFast.toWordK hvw).eval 0 t) ^ e :=
      WordK.eval_pow (c.toFast.toWordK hvw) e
    constructor
    · intro x; rw [hpe]; exact perm_pow_apply_iterNat _ _ hf e x
    · intro x; rw [hpe, ← inv_pow]; exact perm_pow_apply_iterNat _ _ hi e x

private lemma alt_le_of_certK_allS {k t s : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ s * t)))
    (c : CertK) (hv : c.toFast.valid k = true)
    (hcheck :
      let m := countMoved16 (k * t) (c.evalFwd k t)
      (c.check k t &&
        decide (k * t ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * t) + 12 * m)) ∧
          4 * m * k + 7 ≤ k * t * k)) = true) :
    alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) := by
  have hchk : c.check k t = true := Bool.and_elim_left hcheck
  have hc := of_decide_eq_true (Bool.and_elim_right hcheck)
  have hN : k * t ≤ 256 := hc.1
  have hc' := hc.2
  set m0 := countMoved16 (k * t) (c.evalFwd k t)
  have hmem : (c.toFast.toWordK hv).eval s t ∈ altShuffleGroup k (k ^ s * t) :=
    WordK.eval_mem_altShuffleGroup (c.toFast.toWordK_allAlt hv)
  have hsupp0 : ((c.toFast.toWordK hv).eval 0 t).support.card = m0 := by
    have h1t : k * (k ^ 0 * t) = k * t := by simp
    have hcard_eq : ((c.toFast.toWordK hv).eval 0 t).support.card =
        countMoved16 (k * (k ^ 0 * t)) (c.evalFwd k t) :=
      support_card_eq_countMoved16 (by rw [h1t]; exact hN) _ _
        (CertK.eval_eq (by omega) (by omega) c hv hchk).1
    rw [hcard_eq, h1t]
  have hsupp : ((c.toFast.toWordK hv).eval s t).support.card = k ^ s * m0 := by
    rw [WordK.eval_support_card (by omega) (by omega), hsupp0]
  have hks1 : 1 ≤ k ^ s := Nat.one_le_pow s k (by omega)
  have hne : (c.toFast.toWordK hv).eval s t ≠ 1 := by
    intro h1
    have : ((c.toFast.toWordK hv).eval s t).support.card = 0 := by rw [h1, Equiv.Perm.support_one, Finset.card_empty]
    have hm0 : 0 < m0 := hc'.1
    nlinarith
  cases s with
  | zero =>
    apply alt_le_of_twoTrans_of_support_bound h2 hmem hne
    rw [hsupp, pow_zero, one_mul, Fintype.card_fin, one_mul]
    exact hc'.2.1
  | succ s' =>
    refine alt_le_of_twoTrans_of_support_le h2 hmem hne (le_of_eq hsupp) ?_
    rw [Fintype.card_fin]
    have hks' : 1 ≤ k ^ s' := Nat.one_le_pow s' k (by omega)
    have hstep : (4 * m0 * k + 7) * k ^ s' ≤ (k * t * k) * k ^ s' :=
      Nat.mul_le_mul_right _ hc'.2.2
    have h1 : 4 * (k ^ (s' + 1) * m0) + 7 ≤ (4 * m0 * k + 7) * k ^ s' := by
      rw [pow_succ']; nlinarith
    have h2' : (k * t * k) * k ^ s' = k * (k ^ (s' + 1) * t) := by rw [pow_succ']; ring
    omega

private lemma alt_le_of_fastWordK_allS {k t s : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ s * t)))
    (w : FastWordK) (hv : w.valid k = true)
    (hcheck :
      let m := countMoved16 (k * t) (evalFastWordK k t false w)
      decide (k * t ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * t) + 12 * m)) ∧
        4 * m * k + 7 ≤ k * t * k) = true) :
    alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) :=
  alt_le_of_certK_allS hk ht h2 (.raw w) hv hcheck

private lemma alt_le_of_certK_s0 {k t : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ 0 * t)))
    (c : CertK) (hv : c.toFast.valid k = true)
    (hcheck :
      let m := countMoved16 (k * t) (c.evalFwd k t)
      (c.check k t &&
        decide (k * t ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * t) + 12 * m)))) = true) :
    alternatingGroup (Fin (k * (k ^ 0 * t))) ≤ altShuffleGroup k (k ^ 0 * t) := by
  have hchk : c.check k t = true := Bool.and_elim_left hcheck
  have hc := of_decide_eq_true (Bool.and_elim_right hcheck)
  have hN : k * t ≤ 256 := hc.1
  have hc' := hc.2
  set m0 := countMoved16 (k * t) (c.evalFwd k t)
  have hmem : (c.toFast.toWordK hv).eval 0 t ∈ altShuffleGroup k (k ^ 0 * t) :=
    WordK.eval_mem_altShuffleGroup (c.toFast.toWordK_allAlt hv)
  have h1t : k * (k ^ 0 * t) = k * t := by simp
  have hsupp : ((c.toFast.toWordK hv).eval 0 t).support.card = m0 := by
    have hcard_eq : ((c.toFast.toWordK hv).eval 0 t).support.card =
        countMoved16 (k * (k ^ 0 * t)) (c.evalFwd k t) :=
      support_card_eq_countMoved16 (by rw [h1t]; exact hN) _ _
        (CertK.eval_eq (by omega) (by omega) c hv hchk).1
    rw [hcard_eq, h1t]
  have hne : (c.toFast.toWordK hv).eval 0 t ≠ 1 := by
    intro h1; have : ((c.toFast.toWordK hv).eval 0 t).support.card = 0 := by rw [h1, Equiv.Perm.support_one, Finset.card_empty]
    have hm0 : 0 < m0 := hc'.1
    omega
  apply alt_le_of_twoTrans_of_support_bound h2 hmem hne
  rw [hsupp, Fintype.card_fin, h1t]
  exact hc'.2

private lemma alt_le_of_fastWordK_s0 {k t : ℕ} (hk : 4 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ 0 * t)))
    (w : FastWordK) (hv : w.valid k = true)
    (hcheck :
      let m := countMoved16 (k * t) (evalFastWordK k t false w)
      decide (k * t ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * t) + 12 * m))) = true) :
    alternatingGroup (Fin (k * (k ^ 0 * t))) ≤ altShuffleGroup k (k ^ 0 * t) :=
  alt_le_of_certK_s0 hk ht h2 (.raw w) hv hcheck

/-! ### 2. Fast evaluator for `WordS1` (`s = 1` lifting to ALL `s ≥ 1`) -/

private inductive FastWordS1 where
  | r3 (a b c : ℕ)
  | u3 (a b c : ℕ)
  | b3 (a b c : ℕ)
  | s3 (a b c : ℕ)
  | mul (w₁ w₂ : FastWordS1)
  | inv (w : FastWordS1)
  | comm (w₁ w₂ : FastWordS1)
  | pow (w : FastWordS1) (e : ℕ)

private def FastWordS1.valid (k : ℕ) : FastWordS1 → Bool
  | .r3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .u3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .b3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .s3 a b c => decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .mul w₁ w₂ => w₁.valid k && w₂.valid k
  | .inv w => w.valid k
  | .comm w₁ w₂ => w₁.valid k && w₂.valid k
  | .pow w e => w.valid k && decide (e < 64)

private def WordS1.pow {k : ℕ} (w : WordS1 k) : ℕ → WordS1 k
  | 0 => .rho 1
  | e + 1 => .mul w (w.pow e)

private lemma WordS1.pow_allAlt {k : ℕ} {w : WordS1 k} (hw : w.AllAlt) (e : ℕ) :
    (w.pow e).AllAlt := by
  induction e with
  | zero => exact (alternatingGroup (Fin k)).one_mem
  | succ e ih => exact ⟨hw, ih⟩

private lemma WordS1.eval_pow {k s' t : ℕ} (w : WordS1 k) (e : ℕ) :
    (w.pow e).eval s' t = (w.eval s' t) ^ e := by
  induction e with
  | zero => exact pilePerm_one _ _
  | succ e ih => change w.eval s' t * (w.pow e).eval s' t = _; rw [ih, pow_succ' (w.eval s' t) e]

private def FastWordS1.toWordS1 {k : ℕ} : (w : FastWordS1) → w.valid k = true → WordS1 k
  | .r3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .rho (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .u3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .ud (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .b3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .beta (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .s3 a b c, hv =>
      have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
      .us (cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩)
  | .mul w₁ w₂, hv =>
      .mul (w₁.toWordS1 (Bool.and_elim_left hv)) (w₂.toWordS1 (Bool.and_elim_right hv))
  | .inv w, hv => .inv (w.toWordS1 hv)
  | .comm w₁ w₂, hv =>
      let a := w₁.toWordS1 (Bool.and_elim_left hv)
      let b := w₂.toWordS1 (Bool.and_elim_right hv)
      .mul (.mul (.mul a b) (.inv a)) (.inv b)
  | .pow w e, hv => (w.toWordS1 (Bool.and_elim_left hv)).pow e

private lemma FastWordS1.toWordS1_allAlt {k : ℕ} (w : FastWordS1) (hv : w.valid k = true) :
    (w.toWordS1 hv).AllAlt := by
  induction w with
  | r3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | u3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | b3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | s3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    exact cyc3_mem_alt (fun e => h.2.2.2.1 (congrArg Fin.val e)) (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  | mul w₁ w₂ ih₁ ih₂ => exact ⟨ih₁ (Bool.and_elim_left hv), ih₂ (Bool.and_elim_right hv)⟩
  | inv w ih => exact ih hv
  | comm w₁ w₂ ih₁ ih₂ =>
    exact ⟨⟨⟨ih₁ (Bool.and_elim_left hv), ih₂ (Bool.and_elim_right hv)⟩, ih₁ (Bool.and_elim_left hv)⟩,
      ih₂ (Bool.and_elim_right hv)⟩
  | pow w e ih => exact WordS1.pow_allAlt (ih (Bool.and_elim_left hv)) e

private def evalFastWordS1 (k t : ℕ) (rev : Bool) : FastWordS1 → ℕ → ℕ
  | .r3 a b c, x =>
      let n := k * t
      x % n + cyc3Nat a b c rev (x / n) * n
  | .u3 a b c, x =>
      let q := x / t; let X := x % t
      let xs := q / k; let B := q % k
      let M := k * X + xs
      let M' := cyc3Nat a b c rev (M / t) * t + M % t
      ((M' % k) * k + B) * t + M' / k
  | .b3 a b c, x => (x / k) * k + cyc3Nat a b c rev (x % k)
  | .s3 a b c, x =>
      let q := x / t; let X := x % t
      ((q / k) * k + cyc3Nat a b c rev (q % k)) * t + X
  | .mul w₁ w₂, x =>
      if !rev then evalFastWordS1 k t false w₁ (evalFastWordS1 k t false w₂ x)
      else evalFastWordS1 k t true w₂ (evalFastWordS1 k t true w₁ x)
  | .inv w, x => evalFastWordS1 k t (!rev) w x
  | .comm w₁ w₂, x =>
      if !rev then
        evalFastWordS1 k t false w₁ (evalFastWordS1 k t false w₂
          (evalFastWordS1 k t true w₁ (evalFastWordS1 k t true w₂ x)))
      else
        evalFastWordS1 k t false w₂ (evalFastWordS1 k t false w₁
          (evalFastWordS1 k t true w₂ (evalFastWordS1 k t true w₁ x)))
  | .pow w e, x => iterNat (evalFastWordS1 k t rev w) e x

private lemma evalFastWordS1_eq {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (w : FastWordS1) (hv : w.valid k = true) (rev : Bool) (x : Fin (k * (k ^ 1 * t))) :
    ((if rev then ((w.toWordS1 hv).eval 0 t)⁻¹ else (w.toWordS1 hv).eval 0 t) x).val =
      evalFastWordS1 k t rev w x.val := by
  have h1 : k ^ 1 = k := pow_one k
  induction w generalizing rev x with
  | r3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (pilePerm k (k ^ 1 * t) τ)⁻¹ = pilePerm k (k ^ 1 * t) τ⁻¹ := (pilePerm_inv _ _ _).symm
    have hrew : (if rev then (pilePerm k (k ^ 1 * t) τ)⁻¹ else pilePerm k (k ^ 1 * t) τ) =
        pilePerm k (k ^ 1 * t) (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (pilePerm k (k ^ 1 * t) τ)⁻¹ else pilePerm k (k ^ 1 * t) τ) x).val = _
    rw [hrew, pilePerm_apply_val]
    simp only [h1, evalFastWordS1]
    congr 1; congr 1
    exact cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev _
  | u3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (uPowPerm k (k ^ 1 * t) 2 τ)⁻¹ = uPowPerm k (k ^ 1 * t) 2 τ⁻¹ := uPowPerm_inv _ _ _ _
    have hrew : (if rev then (uPowPerm k (k ^ 1 * t) 2 τ)⁻¹ else uPowPerm k (k ^ 1 * t) 2 τ) =
        uPowPerm k (k ^ 1 * t) 2 (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (uPowPerm k (k ^ 1 * t) 2 τ)⁻¹ else uPowPerm k (k ^ 1 * t) 2 τ) x).val = _
    rw [hrew]
    have hact := uDPerm_apply (s := 1) hk ht (if rev then τ⁻¹ else τ) x
    dsimp only at hact
    rw [hact]
    simp only [h1, evalFastWordS1]
    have hcyc := cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev
      ⟨(k * (x.val % t) + x.val / t / k) / t, by
        have hX : x.val % t < t := Nat.mod_lt _ ht
        have hq : x.val / t < k * k :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (by rw [pow_one]; ring))
        have hxs : x.val / t / k < k := Nat.div_lt_of_lt_mul hq
        have : k * (x.val % t) + x.val / t / k < t * k := by
          calc k * (x.val % t) + x.val / t / k < k * (x.val % t) + k := Nat.add_lt_add_left hxs _
            _ = k * (x.val % t + 1) := by rw [Nat.mul_succ]
            _ ≤ k * t := Nat.mul_le_mul_left k hX
            _ = t * k := Nat.mul_comm k t
        exact Nat.div_lt_of_lt_mul this⟩
    dsimp only at hcyc
    rw [hcyc]
  | b3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (betaPerm k (k ^ 1 * t) τ)⁻¹ = betaPerm k (k ^ 1 * t) τ⁻¹ := by
      simp only [betaPerm, pilePerm_inv, mul_inv_rev, inv_inv, mul_assoc]
    have hrew : (if rev then (betaPerm k (k ^ 1 * t) τ)⁻¹ else betaPerm k (k ^ 1 * t) τ) =
        betaPerm k (k ^ 1 * t) (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (betaPerm k (k ^ 1 * t) τ)⁻¹ else betaPerm k (k ^ 1 * t) τ) x).val = _
    rw [hrew, betaPerm_apply_val]
    simp only [evalFastWordS1]
    congr 1
    exact cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev _
  | s3 a b c =>
    have h : a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := of_decide_eq_true hv
    let τ := cyc3 (⟨a, h.1⟩ : Fin k) ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
    have hinv : (uPowPerm k (k ^ 1 * t) 1 τ)⁻¹ = uPowPerm k (k ^ 1 * t) 1 τ⁻¹ := uPowPerm_inv _ _ _ _
    have hrew : (if rev then (uPowPerm k (k ^ 1 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 1 * t) 1 τ) =
        uPowPerm k (k ^ 1 * t) 1 (if rev then τ⁻¹ else τ) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (uPowPerm k (k ^ 1 * t) 1 τ)⁻¹ else uPowPerm k (k ^ 1 * t) 1 τ) x).val = _
    rw [hrew]
    have hact := uPowPerm_apply_digit (s := 1) (i := 1) hk ht (le_refl 1) (if rev then τ⁻¹ else τ) x
    dsimp only at hact
    rw [hact]
    simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero,
      Nat.zero_add, pow_one, evalFastWordS1]
    have hcyc := cyc3_apply_nat h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rev
      ⟨x.val / t % k, Nat.mod_lt _ hk⟩
    dsimp only at hcyc
    rw [hcyc]
  | mul w₁ w₂ ih₁ ih₂ =>
    have hv1 := Bool.and_elim_left hv; have hv2 := Bool.and_elim_right hv
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordS1.toWordS1, WordS1.eval,
        Equiv.Perm.mul_apply, evalFastWordS1, Bool.not_false]
      have h1 : ∀ y, ((w₁.toWordS1 hv1).eval 0 t y).val = evalFastWordS1 k t false w₁ y.val := fun y => by
        have := ih₁ hv1 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      have h2 : ∀ y, ((w₂.toWordS1 hv2).eval 0 t y).val = evalFastWordS1 k t false w₂ y.val := fun y => by
        have := ih₂ hv2 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      rw [h1, h2]
    · simp only [↓reduceIte, FastWordS1.toWordS1, WordS1.eval, mul_inv_rev,
        Equiv.Perm.mul_apply, evalFastWordS1, Bool.not_true, Bool.false_eq_true]
      have h1 : ∀ y, (((w₁.toWordS1 hv1).eval 0 t)⁻¹ y).val = evalFastWordS1 k t true w₁ y.val := fun y => by
        have := ih₁ hv1 true y; simp only [↓reduceIte] at this; exact this
      have h2 : ∀ y, (((w₂.toWordS1 hv2).eval 0 t)⁻¹ y).val = evalFastWordS1 k t true w₂ y.val := fun y => by
        have := ih₂ hv2 true y; simp only [↓reduceIte] at this; exact this
      rw [h2, h1]
  | inv w ih =>
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordS1.toWordS1, WordS1.eval,
        evalFastWordS1, Bool.not_false]
      have := ih hv true x; simp only [↓reduceIte] at this; exact this
    · simp only [↓reduceIte, FastWordS1.toWordS1, WordS1.eval, inv_inv,
        evalFastWordS1, Bool.not_true]
      have := ih hv false x; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
  | comm w₁ w₂ ih₁ ih₂ =>
    have hv1 := Bool.and_elim_left hv; have hv2 := Bool.and_elim_right hv
    have h1f : ∀ y, ((w₁.toWordS1 hv1).eval 0 t y).val = evalFastWordS1 k t false w₁ y.val := fun y => by
      have := ih₁ hv1 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h2f : ∀ y, ((w₂.toWordS1 hv2).eval 0 t y).val = evalFastWordS1 k t false w₂ y.val := fun y => by
      have := ih₂ hv2 false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h1t : ∀ y, (((w₁.toWordS1 hv1).eval 0 t)⁻¹ y).val = evalFastWordS1 k t true w₁ y.val := fun y => by
      have := ih₁ hv1 true y; simp only [↓reduceIte] at this; exact this
    have h2t : ∀ y, (((w₂.toWordS1 hv2).eval 0 t)⁻¹ y).val = evalFastWordS1 k t true w₂ y.val := fun y => by
      have := ih₂ hv2 true y; simp only [↓reduceIte] at this; exact this
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordS1.toWordS1, WordS1.eval,
        Equiv.Perm.mul_apply, evalFastWordS1, Bool.not_false]
      rw [h1f, h2f, h1t, h2t]
    · simp only [↓reduceIte, FastWordS1.toWordS1, WordS1.eval, mul_inv_rev, inv_inv,
        Equiv.Perm.mul_apply, evalFastWordS1, Bool.not_true, Bool.false_eq_true]
      rw [h2f, h1f, h2t, h1t]
  | pow w e ih =>
    have hvw := Bool.and_elim_left hv
    have hpow_eval : ((FastWordS1.pow w e).toWordS1 hv).eval 0 t = ((w.toWordS1 hvw).eval 0 t) ^ e :=
      WordS1.eval_pow (w.toWordS1 hvw) e
    have hrew : (if rev then (((FastWordS1.pow w e).toWordS1 hv).eval 0 t)⁻¹
        else ((FastWordS1.pow w e).toWordS1 hv).eval 0 t) =
        (if rev then ((w.toWordS1 hvw).eval 0 t)⁻¹ else (w.toWordS1 hvw).eval 0 t) ^ e := by
      rw [hpow_eval]; cases rev <;> [rfl; exact (inv_pow _ _).symm]
    rw [hrew]
    exact perm_pow_apply_iterNat _ _ (fun y => ih hvw rev y) e x


private inductive CertS1 where
  | raw (w : FastWordS1)
  | tab (c : CertS1) (fwd inv : List Vec16)
  | mul (c₁ c₂ : CertS1)
  | inv (c : CertS1)
  | comm (c₁ c₂ : CertS1)
  | pow (c : CertS1) (e : ℕ)

private def CertS1.toFast : CertS1 → FastWordS1
  | .raw w => w
  | .tab c _ _ => c.toFast
  | .mul c₁ c₂ => .mul c₁.toFast c₂.toFast
  | .inv c => .inv c.toFast
  | .comm c₁ c₂ => .comm c₁.toFast c₂.toFast
  | .pow c e => .pow c.toFast e

private def CertS1.eval (k t : ℕ) (rev : Bool) : CertS1 → ℕ → ℕ
  | .raw w, x => evalFastWordS1 k t rev w x
  | .tab _ fwd tinv, x => if !rev then tabGet fwd x else tabGet tinv x
  | .mul c₁ c₂, x =>
      if !rev then c₁.eval k t false (c₂.eval k t false x)
      else c₂.eval k t true (c₁.eval k t true x)
  | .inv c, x => c.eval k t (!rev) x
  | .comm c₁ c₂, x =>
      if !rev then c₁.eval k t false (c₂.eval k t false (c₁.eval k t true (c₂.eval k t true x)))
      else c₂.eval k t false (c₁.eval k t false (c₂.eval k t true (c₁.eval k t true x)))
  | .pow c e, x => iterNat (c.eval k t rev) e x

private def CertS1.evalFwd (k t : ℕ) (c : CertS1) (x : ℕ) : ℕ := c.eval k t false x

private def CertS1.check (k t : ℕ) : CertS1 → Bool
  | .raw _ => true
  | .tab c fwd tinv =>
      c.check k t && tabCheckEq (k * (k * t)) (c.eval k t false) fwd &&
        checkId16 (k * (k * t)) (fun x => tabGet tinv (tabGet fwd x))
  | .mul c₁ c₂ => c₁.check k t && c₂.check k t
  | .inv c => c.check k t
  | .comm c₁ c₂ => c₁.check k t && c₂.check k t
  | .pow c _ => c.check k t

private lemma CertS1.eval_eq {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (c : CertS1) (hv : c.toFast.valid k = true) (hchk : c.check k t = true) :
    (∀ x : Fin (k * (k ^ 1 * t)), ((c.toFast.toWordS1 hv).eval 0 t x).val = c.eval k t false x.val) ∧
    (∀ x : Fin (k * (k ^ 1 * t)), (((c.toFast.toWordS1 hv).eval 0 t)⁻¹ x).val = c.eval k t true x.val) := by
  have h1 : k * (k ^ 1 * t) = k * (k * t) := by rw [pow_one]
  induction c with
  | raw w =>
    constructor
    · intro x; have h := evalFastWordS1_eq hk ht w hv false x
      simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    · intro x; have h := evalFastWordS1_eq hk ht w hv true x
      simp only [↓reduceIte] at h; exact h
  | tab c fwd tinv ih =>
    simp only [CertS1.check, Bool.and_eq_true] at hchk
    obtain ⟨hf, _⟩ := ih hv hchk.1.1
    have hfwd : ∀ x : Fin (k * (k ^ 1 * t)), ((c.toFast.toWordS1 hv).eval 0 t x).val = tabGet fwd x.val := fun x => by
      rw [hf x]
      exact (tabGet_of_checkEq hchk.1.2 (Nat.lt_of_lt_of_eq x.isLt h1)).symm
    refine ⟨hfwd, fun y => ?_⟩
    let g := (c.toFast.toWordS1 hv).eval 0 t
    have hgy : (g (g⁻¹ y)).val = y.val := by
      have : g (g⁻¹ y) = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [this]
    have h1' : tabGet fwd (g⁻¹ y).val = y.val := by rw [← hfwd (g⁻¹ y), hgy]
    have h2 := eq_self_of_checkId16 hchk.2 (Nat.lt_of_lt_of_eq (g⁻¹ y).isLt h1)
    rw [h1'] at h2
    exact h2.symm
  | mul c₁ c₂ ih₁ ih₂ =>
    simp only [CertS1.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ (Bool.and_elim_left hv) hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ (Bool.and_elim_right hv) hchk.2
    constructor
    · intro x; simp only [CertS1.toFast, FastWordS1.toWordS1, WordS1.eval, Equiv.Perm.mul_apply, CertS1.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f]
    · intro x; simp only [CertS1.toFast, FastWordS1.toWordS1, WordS1.eval, mul_inv_rev, Equiv.Perm.mul_apply, CertS1.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2i, h1i]
  | inv c ih =>
    obtain ⟨hf, hi⟩ := ih hv hchk
    constructor
    · intro x; exact hi x
    · intro x; simp only [CertS1.toFast, FastWordS1.toWordS1, WordS1.eval, inv_inv, CertS1.eval, Bool.not_true]; exact hf x
  | comm c₁ c₂ ih₁ ih₂ =>
    simp only [CertS1.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ (Bool.and_elim_left hv) hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ (Bool.and_elim_right hv) hchk.2
    constructor
    · intro x; simp only [CertS1.toFast, FastWordS1.toWordS1, WordS1.eval, Equiv.Perm.mul_apply, CertS1.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f, h1i, h2i]
    · intro x; simp only [CertS1.toFast, FastWordS1.toWordS1, WordS1.eval, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, CertS1.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2f, h1f, h2i, h1i]
  | pow c e ih =>
    have hvw := Bool.and_elim_left hv
    obtain ⟨hf, hi⟩ := ih hvw hchk
    have hpe : ((CertS1.pow c e).toFast.toWordS1 hv).eval 0 t = ((c.toFast.toWordS1 hvw).eval 0 t) ^ e :=
      WordS1.eval_pow (c.toFast.toWordS1 hvw) e
    constructor
    · intro x; rw [hpe]; exact perm_pow_apply_iterNat _ _ hf e x
    · intro x; rw [hpe, ← inv_pow]; exact perm_pow_apply_iterNat _ _ hi e x

private lemma alt_le_of_certS1_allS {k t s' : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ (s' + 1) * t)))
    (c : CertS1) (hv : c.toFast.valid k = true)
    (hcheck :
      let m := countMoved16 (k * (k * t)) (c.evalFwd k t)
      (c.check k t &&
        decide (k * (k * t) ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * (k * t)) + 12 * m)) ∧
          4 * m * k + 7 ≤ k * (k * t) * k)) = true) :
    alternatingGroup (Fin (k * (k ^ (s' + 1) * t))) ≤ altShuffleGroup k (k ^ (s' + 1) * t) := by
  have hchk : c.check k t = true := Bool.and_elim_left hcheck
  have hc := of_decide_eq_true (Bool.and_elim_right hcheck)
  have hN : k * (k * t) ≤ 256 := hc.1
  have hc' := hc.2
  set m1 := countMoved16 (k * (k * t)) (c.evalFwd k t)
  have hmem : (c.toFast.toWordS1 hv).eval s' t ∈ altShuffleGroup k (k ^ (s' + 1) * t) :=
    WordS1.eval_mem_altShuffleGroup (c.toFast.toWordS1_allAlt hv)
  have h1 : k * (k ^ 1 * t) = k * (k * t) := by rw [pow_one]
  have hsupp1 : ((c.toFast.toWordS1 hv).eval 0 t).support.card = m1 := by
    have hcard_eq := support_card_eq_countMoved16 (by rw [h1]; exact hN) ((c.toFast.toWordS1 hv).eval 0 t)
      (c.evalFwd k t) (CertS1.eval_eq (by omega) (by omega) c hv hchk).1
    rw [hcard_eq, h1]
  have hsupp : ((c.toFast.toWordS1 hv).eval s' t).support.card = k ^ s' * m1 := by
    rw [WordS1.eval_support_card (by omega) (by omega), hsupp1]
  have hks' : 1 ≤ k ^ s' := Nat.one_le_pow s' k (by omega)
  have hne : (c.toFast.toWordS1 hv).eval s' t ≠ 1 := by
    intro h1'; have : ((c.toFast.toWordS1 hv).eval s' t).support.card = 0 := by rw [h1', Equiv.Perm.support_one, Finset.card_empty]
    have hm1 : 0 < m1 := hc'.1
    nlinarith
  cases s' with
  | zero =>
    apply alt_le_of_twoTrans_of_support_bound h2 hmem hne
    rw [hsupp, pow_zero, one_mul, Fintype.card_fin, pow_one]
    exact hc'.2.1
  | succ s'' =>
    refine alt_le_of_twoTrans_of_support_le h2 hmem hne (le_of_eq hsupp) ?_
    rw [Fintype.card_fin]
    have hks'' : 1 ≤ k ^ s'' := Nat.one_le_pow s'' k (by omega)
    have hstep : (4 * m1 * k + 7) * k ^ s'' ≤ (k * (k * t) * k) * k ^ s'' :=
      Nat.mul_le_mul_right _ hc'.2.2
    have h1' : 4 * (k ^ (s'' + 1) * m1) + 7 ≤ (4 * m1 * k + 7) * k ^ s'' := by
      rw [pow_succ']; nlinarith
    have h2' : (k * (k * t) * k) * k ^ s'' = k * (k ^ (s'' + 1 + 1) * t) := by
      rw [pow_succ', pow_succ']; ring
    omega

private lemma alt_le_of_fastWordS1_allS {k t s' : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (h2 : IsTwoTrans (altShuffleGroup k (k ^ (s' + 1) * t)))
    (w : FastWordS1) (hv : w.valid k = true)
    (hcheck :
      let m := countMoved16 (k * (k * t)) (evalFastWordS1 k t false w)
      decide (k * (k * t) ≤ 256 ∧ 0 < m ∧ (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (k * (k * t)) + 12 * m)) ∧
        4 * m * k + 7 ≤ k * (k * t) * k) = true) :
    alternatingGroup (Fin (k * (k ^ (s' + 1) * t))) ≤ altShuffleGroup k (k ^ (s' + 1) * t) :=
  alt_le_of_certS1_allS hk ht h2 (.raw w) hv hcheck

/-! ### 3. Fast evaluator for `k = 3` finite decks (`⟨σ, ρ⟩`) -/

private inductive FastWordSig where
  | sig
  | rho
  | beta
  | ud
  | mul (w₁ w₂ : FastWordSig)
  | inv (w : FastWordSig)
  | comm (w₁ w₂ : FastWordSig)
  | pow (w : FastWordSig) (e : ℕ)

private def FastWordSig.eval (n : ℕ) : FastWordSig → Equiv.Perm (Fin (3 * n))
  | .sig => standardShuffle 3 n
  | .rho => pilePerm 3 n (cyc3 0 1 2)
  | .beta => betaPerm 3 n (cyc3 0 1 2)
  | .ud => (standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n
  | .mul w₁ w₂ => w₁.eval n * w₂.eval n
  | .inv w => (w.eval n)⁻¹
  | .comm w₁ w₂ => w₁.eval n * w₂.eval n * (w₁.eval n)⁻¹ * (w₂.eval n)⁻¹
  | .pow w e => (w.eval n) ^ e

private lemma FastWordSig.eval_mem (n : ℕ) (w : FastWordSig) :
    w.eval n ∈ altShuffleGroup 3 n := by
  have hcyc : cyc3 (0 : Fin 3) 1 2 ∈ alternatingGroup (Fin 3) := cyc3_mem_alt (by decide) (by decide)
  induction w with
  | sig => exact standardShuffle_mem_altShuffleGroup 3 n
  | rho => exact pilePerm_mem_altShuffleGroup hcyc
  | beta => exact betaPerm_mem_altShuffleGroup hcyc
  | ud =>
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (standardShuffle_mem_altShuffleGroup 3 n))
      (pilePerm_mem_altShuffleGroup hcyc)) (standardShuffle_mem_altShuffleGroup 3 n)
  | mul _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
  | inv _ ih => exact Subgroup.inv_mem _ ih
  | comm _ _ ih₁ ih₂ =>
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ih₁ ih₂)
      (Subgroup.inv_mem _ ih₁)) (Subgroup.inv_mem _ ih₂)
  | pow _ e ih => exact Subgroup.pow_mem _ ih e

private def evalFastWordSig (n : ℕ) (rev : Bool) : FastWordSig → ℕ → ℕ
  | .sig, x => if !rev then (x % n) * 3 + x / n else (x % 3) * n + x / 3
  | .rho, x => x % n + cyc3Nat 0 1 2 rev (x / n) * n
  | .beta, x => (x / 3) * 3 + cyc3Nat 0 1 2 rev (x % 3)
  | .ud, x =>
      let y := (x % n) * 3 + x / n
      let z := y % n + cyc3Nat 0 1 2 rev (y / n) * n
      (z % 3) * n + z / 3
  | .mul w₁ w₂, x =>
      if !rev then evalFastWordSig n false w₁ (evalFastWordSig n false w₂ x)
      else evalFastWordSig n true w₂ (evalFastWordSig n true w₁ x)
  | .inv w, x => evalFastWordSig n (!rev) w x
  | .comm w₁ w₂, x =>
      if !rev then
        evalFastWordSig n false w₁ (evalFastWordSig n false w₂
          (evalFastWordSig n true w₁ (evalFastWordSig n true w₂ x)))
      else
        evalFastWordSig n false w₂ (evalFastWordSig n false w₁
          (evalFastWordSig n true w₂ (evalFastWordSig n true w₁ x)))
  | .pow w e, x => iterNat (evalFastWordSig n rev w) e x

private lemma evalFastWordSig_eq {n : ℕ} (hn : 1 ≤ n) (w : FastWordSig) (rev : Bool) (x : Fin (3 * n)) :
    ((if rev then (w.eval n)⁻¹ else w.eval n) x).val = evalFastWordSig n rev w x.val := by
  induction w generalizing rev x with
  | sig =>
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordSig.eval, evalFastWordSig, Bool.not_false]
      exact standardShuffle_apply_val 3 n x
    · simp only [↓reduceIte, FastWordSig.eval, evalFastWordSig, Bool.not_true, Bool.false_eq_true]
      rw [standardShuffle_symm_apply_val 3 n x]; ring
  | rho =>
    have hinv : (pilePerm 3 n (cyc3 0 1 2))⁻¹ = pilePerm 3 n (cyc3 0 1 2)⁻¹ := (pilePerm_inv _ _ _).symm
    have hrew : (if rev then (pilePerm 3 n (cyc3 0 1 2))⁻¹ else pilePerm 3 n (cyc3 0 1 2)) =
        pilePerm 3 n (if rev then (cyc3 0 1 2)⁻¹ else cyc3 0 1 2) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (pilePerm 3 n (cyc3 0 1 2))⁻¹ else pilePerm 3 n (cyc3 0 1 2)) x).val = _
    rw [hrew, pilePerm_apply_val]
    simp only [evalFastWordSig]
    congr 1; congr 1
    exact cyc3_apply_nat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rev _
  | beta =>
    have hinv : (betaPerm 3 n (cyc3 0 1 2))⁻¹ = betaPerm 3 n (cyc3 0 1 2)⁻¹ := by
      simp only [betaPerm, pilePerm_inv, mul_inv_rev, inv_inv, mul_assoc]
    have hrew : (if rev then (betaPerm 3 n (cyc3 0 1 2))⁻¹ else betaPerm 3 n (cyc3 0 1 2)) =
        betaPerm 3 n (if rev then (cyc3 0 1 2)⁻¹ else cyc3 0 1 2) := by cases rev <;> [rfl; exact hinv]
    change ((if rev then (betaPerm 3 n (cyc3 0 1 2))⁻¹ else betaPerm 3 n (cyc3 0 1 2)) x).val = _
    rw [hrew, betaPerm_apply_val]
    simp only [evalFastWordSig]
    congr 1
    exact cyc3_apply_nat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rev _
  | ud =>
    have hinv : ((standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n)⁻¹ =
        (standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2)⁻¹ * standardShuffle 3 n := by
      simp only [pilePerm_inv, mul_inv_rev, inv_inv, mul_assoc]
    have hrew : (if rev then ((standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n)⁻¹
        else (standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n) =
        (standardShuffle 3 n)⁻¹ * pilePerm 3 n (if rev then (cyc3 0 1 2)⁻¹ else cyc3 0 1 2) *
          standardShuffle 3 n := by cases rev <;> [rfl; exact hinv]
    change ((if rev then ((standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n)⁻¹
        else (standardShuffle 3 n)⁻¹ * pilePerm 3 n (cyc3 0 1 2) * standardShuffle 3 n) x).val = _
    rw [hrew]
    simp only [Equiv.Perm.mul_apply, evalFastWordSig]
    have hsymm : ∀ z : Fin (3 * n), ((standardShuffle 3 n)⁻¹ z).val = (z.val % 3) * n + z.val / 3 := fun z => by
      rw [standardShuffle_symm_apply_val]; ring
    rw [hsymm, pilePerm_apply_val]
    set y := standardShuffle 3 n x
    have hy : y.val = x.val % n * 3 + x.val / n := standardShuffle_apply_val 3 n x
    have hcyc := cyc3_apply_nat (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rev
      ⟨y.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm 3 n))⟩
    change ((if rev then (cyc3 (0 : Fin 3) 1 2)⁻¹ else cyc3 0 1 2) ⟨y.val / n, _⟩).val =
      cyc3Nat 0 1 2 rev (y.val / n) at hcyc
    rw [hcyc, hy]
  | mul w₁ w₂ ih₁ ih₂ =>
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordSig.eval, Equiv.Perm.mul_apply,
        evalFastWordSig, Bool.not_false]
      have h1 : ∀ y, (w₁.eval n y).val = evalFastWordSig n false w₁ y.val := fun y => by
        have := ih₁ false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      have h2 : ∀ y, (w₂.eval n y).val = evalFastWordSig n false w₂ y.val := fun y => by
        have := ih₂ false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
      rw [h1, h2]
    · simp only [↓reduceIte, FastWordSig.eval, mul_inv_rev, Equiv.Perm.mul_apply,
        evalFastWordSig, Bool.not_true, Bool.false_eq_true]
      have h1 : ∀ y, ((w₁.eval n)⁻¹ y).val = evalFastWordSig n true w₁ y.val := fun y => by
        have := ih₁ true y; simp only [↓reduceIte] at this; exact this
      have h2 : ∀ y, ((w₂.eval n)⁻¹ y).val = evalFastWordSig n true w₂ y.val := fun y => by
        have := ih₂ true y; simp only [↓reduceIte] at this; exact this
      rw [h2, h1]
  | inv w ih =>
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordSig.eval, evalFastWordSig, Bool.not_false]
      have := ih true x; simp only [↓reduceIte] at this; exact this
    · simp only [↓reduceIte, FastWordSig.eval, inv_inv, evalFastWordSig, Bool.not_true]
      have := ih false x; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
  | comm w₁ w₂ ih₁ ih₂ =>
    have h1f : ∀ y, (w₁.eval n y).val = evalFastWordSig n false w₁ y.val := fun y => by
      have := ih₁ false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h2f : ∀ y, (w₂.eval n y).val = evalFastWordSig n false w₂ y.val := fun y => by
      have := ih₂ false y; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have h1t : ∀ y, ((w₁.eval n)⁻¹ y).val = evalFastWordSig n true w₁ y.val := fun y => by
      have := ih₁ true y; simp only [↓reduceIte] at this; exact this
    have h2t : ∀ y, ((w₂.eval n)⁻¹ y).val = evalFastWordSig n true w₂ y.val := fun y => by
      have := ih₂ true y; simp only [↓reduceIte] at this; exact this
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, FastWordSig.eval, Equiv.Perm.mul_apply,
        evalFastWordSig, Bool.not_false]
      rw [h1f, h2f, h1t, h2t]
    · simp only [↓reduceIte, FastWordSig.eval, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
        evalFastWordSig, Bool.not_true, Bool.false_eq_true]
      rw [h2f, h1f, h2t, h1t]
  | pow w e ih =>
    have hrew : (if rev then ((w.eval n) ^ e)⁻¹ else (w.eval n) ^ e) =
        (if rev then (w.eval n)⁻¹ else w.eval n) ^ e := by cases rev <;> [rfl; exact (inv_pow _ _).symm]
    change ((if rev then ((w.eval n) ^ e)⁻¹ else (w.eval n) ^ e) x).val = _
    rw [hrew]
    exact perm_pow_apply_iterNat _ _ (fun y => ih rev y) e x


private inductive CertSig where
  | raw (w : FastWordSig)
  | tab (c : CertSig) (fwd inv : List Vec16)
  | mul (c₁ c₂ : CertSig)
  | inv (c : CertSig)
  | comm (c₁ c₂ : CertSig)
  | pow (c : CertSig) (e : ℕ)

private def CertSig.toFast : CertSig → FastWordSig
  | .raw w => w
  | .tab c _ _ => c.toFast
  | .mul c₁ c₂ => .mul c₁.toFast c₂.toFast
  | .inv c => .inv c.toFast
  | .comm c₁ c₂ => .comm c₁.toFast c₂.toFast
  | .pow c e => .pow c.toFast e

private def CertSig.eval (n : ℕ) (rev : Bool) : CertSig → ℕ → ℕ
  | .raw w, x => evalFastWordSig n rev w x
  | .tab _ fwd tinv, x => if !rev then tabGet fwd x else tabGet tinv x
  | .mul c₁ c₂, x =>
      if !rev then c₁.eval n false (c₂.eval n false x)
      else c₂.eval n true (c₁.eval n true x)
  | .inv c, x => c.eval n (!rev) x
  | .comm c₁ c₂, x =>
      if !rev then c₁.eval n false (c₂.eval n false (c₁.eval n true (c₂.eval n true x)))
      else c₂.eval n false (c₁.eval n false (c₂.eval n true (c₁.eval n true x)))
  | .pow c e, x => iterNat (c.eval n rev) e x

private def CertSig.evalFwd (n : ℕ) (c : CertSig) (x : ℕ) : ℕ := c.eval n false x

private def CertSig.check (n : ℕ) : CertSig → Bool
  | .raw _ => true
  | .tab c fwd tinv =>
      c.check n && tabCheckEq (3 * n) (c.eval n false) fwd &&
        checkId16 (3 * n) (fun x => tabGet tinv (tabGet fwd x))
  | .mul c₁ c₂ => c₁.check n && c₂.check n
  | .inv c => c.check n
  | .comm c₁ c₂ => c₁.check n && c₂.check n
  | .pow c _ => c.check n

private lemma CertSig.eval_eq {n : ℕ} (hn : 1 ≤ n)
    (c : CertSig) (hchk : c.check n = true) :
    (∀ x : Fin (3 * n), (c.toFast.eval n x).val = c.eval n false x.val) ∧
    (∀ x : Fin (3 * n), ((c.toFast.eval n)⁻¹ x).val = c.eval n true x.val) := by
  induction c with
  | raw w =>
    constructor
    · intro x; have h := evalFastWordSig_eq hn w false x
      simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    · intro x; have h := evalFastWordSig_eq hn w true x
      simp only [↓reduceIte] at h; exact h
  | tab c fwd tinv ih =>
    simp only [CertSig.check, Bool.and_eq_true] at hchk
    obtain ⟨hf, _⟩ := ih hchk.1.1
    have hfwd : ∀ x : Fin (3 * n), (c.toFast.eval n x).val = tabGet fwd x.val := fun x => by
      rw [hf x]
      exact (tabGet_of_checkEq hchk.1.2 x.isLt).symm
    refine ⟨hfwd, fun y => ?_⟩
    let g := c.toFast.eval n
    have hgy : (g (g⁻¹ y)).val = y.val := by
      have : g (g⁻¹ y) = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [this]
    have h1 : tabGet fwd (g⁻¹ y).val = y.val := by rw [← hfwd (g⁻¹ y), hgy]
    have h2 := eq_self_of_checkId16 hchk.2 (g⁻¹ y).isLt
    rw [h1] at h2
    exact h2.symm
  | mul c₁ c₂ ih₁ ih₂ =>
    simp only [CertSig.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ hchk.2
    constructor
    · intro x; simp only [CertSig.toFast, FastWordSig.eval, Equiv.Perm.mul_apply, CertSig.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f]
    · intro x; simp only [CertSig.toFast, FastWordSig.eval, mul_inv_rev, Equiv.Perm.mul_apply, CertSig.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2i, h1i]
  | inv c ih =>
    obtain ⟨hf, hi⟩ := ih hchk
    constructor
    · intro x; exact hi x
    · intro x; simp only [CertSig.toFast, FastWordSig.eval, inv_inv, CertSig.eval, Bool.not_true]; exact hf x
  | comm c₁ c₂ ih₁ ih₂ =>
    simp only [CertSig.check, Bool.and_eq_true] at hchk
    obtain ⟨h1f, h1i⟩ := ih₁ hchk.1
    obtain ⟨h2f, h2i⟩ := ih₂ hchk.2
    constructor
    · intro x; simp only [CertSig.toFast, FastWordSig.eval, Equiv.Perm.mul_apply, CertSig.eval, Bool.not_false, ↓reduceIte]
      rw [h1f, h2f, h1i, h2i]
    · intro x; simp only [CertSig.toFast, FastWordSig.eval, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, CertSig.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h2f, h1f, h2i, h1i]
  | pow c e ih =>
    obtain ⟨hf, hi⟩ := ih hchk
    constructor
    · intro x; exact perm_pow_apply_iterNat _ _ hf e x
    · intro x; simp only [CertSig.toFast, FastWordSig.eval]; rw [← inv_pow]
      exact perm_pow_apply_iterNat _ _ hi e x

private lemma alt_le_of_certSig {n : ℕ} (hn : 2 ≤ n)
    (h2 : IsTwoTrans (altShuffleGroup 3 n))
    (c : CertSig)
    (hcheck :
      let m := countMoved16 (3 * n) (c.evalFwd n)
      (c.check n &&
        decide (3 * n ≤ 256 ∧ 0 < m ∧
          (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (3 * n) + 12 * m)))) = true) :
    alternatingGroup (Fin (3 * n)) ≤ altShuffleGroup 3 n := by
  have hchk : c.check n = true := Bool.and_elim_left hcheck
  have hc := of_decide_eq_true (Bool.and_elim_right hcheck)
  have hN : 3 * n ≤ 256 := hc.1
  have hc' := hc.2
  have hsupp : (c.toFast.eval n).support.card = countMoved16 (3 * n) (c.evalFwd n) :=
    support_card_eq_countMoved16 hN _ _ (CertSig.eval_eq (by omega) c hchk).1
  have hne : c.toFast.eval n ≠ 1 := by
    intro h1; have : (c.toFast.eval n).support.card = 0 := by rw [h1, Equiv.Perm.support_one, Finset.card_empty]
    have hm : 0 < countMoved16 (3 * n) (c.evalFwd n) := hc'.1
    omega
  apply alt_le_of_twoTrans_of_support_bound h2 (c.toFast.eval_mem n) hne
  rw [hsupp, Fintype.card_fin]
  exact hc'.2

private lemma alt_le_of_fastWordSig {n : ℕ} (hn : 2 ≤ n)
    (h2 : IsTwoTrans (altShuffleGroup 3 n))
    (w : FastWordSig)
    (hcheck :
      let m := countMoved16 (3 * n) (evalFastWordSig n false w)
      decide (3 * n ≤ 256 ∧ 0 < m ∧
        (m ≤ 3 ∨ (4 ≤ m ∧ 4 * m * m + 6 < (m - 3) * (3 * n) + 12 * m))) = true) :
    alternatingGroup (Fin (3 * n)) ≤ altShuffleGroup 3 n :=
  alt_le_of_certSig hn h2 (.raw w) hcheck

/-! ### 4. Explicit verified residual cases -/

/-! #### 4a. Residual `k ≥ 4` cases via `WordK` -/

private lemma fin_wordK_9_2 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 9 (9 ^ s * 2))) :
    alternatingGroup (Fin (9 * (9 ^ s * 2))) ≤ altShuffleGroup 9 (9 ^ s * 2) :=
  alt_le_of_fastWordK_allS (k := 9) (t := 2) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3))
    (by decide) (by decide)

private lemma fin_wordK_10_2 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 10 (10 ^ s * 2))) :
    alternatingGroup (Fin (10 * (10 ^ s * 2))) ≤ altShuffleGroup 10 (10 ^ s * 2) :=
  alt_le_of_fastWordK_allS (k := 10) (t := 2) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3))
    (by decide) (by decide)

private lemma fin_wordK_11_2 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 11 (11 ^ s * 2))) :
    alternatingGroup (Fin (11 * (11 ^ s * 2))) ≤ altShuffleGroup 11 (11 ^ s * 2) :=
  alt_le_of_fastWordK_allS (k := 11) (t := 2) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3))
    (by decide) (by decide)

private lemma fin_wordK_8_2 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 2))) :
    alternatingGroup (Fin (8 * (8 ^ s * 2))) ≤ altShuffleGroup 8 (8 ^ s * 2) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 2) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3))
    (by decide) (by decide)

private lemma fin_wordK_8_3 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 3))) :
    alternatingGroup (Fin (8 * (8 ^ s * 3))) ≤ altShuffleGroup 8 (8 ^ s * 3) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 3) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 3) (FastWordK.u3 0 1 4))
    (by decide) (by decide)

private lemma fin_wordK_8_5 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 5))) :
    alternatingGroup (Fin (8 * (8 ^ s * 5))) ≤ altShuffleGroup 8 (8 ^ s * 5) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 5) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 5))
    (by decide) (by decide)

private lemma fin_wordK_8_6 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 6))) :
    alternatingGroup (Fin (8 * (8 ^ s * 6))) ≤ altShuffleGroup 8 (8 ^ s * 6) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 6) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3))
    (by decide) (by decide)

private lemma fin_wordK_8_7 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 7))) :
    alternatingGroup (Fin (8 * (8 ^ s * 7))) ≤ altShuffleGroup 8 (8 ^ s * 7) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 7) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_8_9 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 9))) :
    alternatingGroup (Fin (8 * (8 ^ s * 9))) ≤ altShuffleGroup 8 (8 ^ s * 9) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 9) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_8_10 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 10))) :
    alternatingGroup (Fin (8 * (8 ^ s * 10))) ≤ altShuffleGroup 8 (8 ^ s * 10) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 10) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3))
    (by decide) (by decide)

private lemma fin_wordK_8_11 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 11))) :
    alternatingGroup (Fin (8 * (8 ^ s * 11))) ≤ altShuffleGroup 8 (8 ^ s * 11) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 11) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 4))
    (by decide) (by decide)

private lemma fin_wordK_8_13 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 13))) :
    alternatingGroup (Fin (8 * (8 ^ s * 13))) ≤ altShuffleGroup 8 (8 ^ s * 13) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 13) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3))
    (by decide) (by decide)

private lemma fin_wordK_8_14 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 14))) :
    alternatingGroup (Fin (8 * (8 ^ s * 14))) ≤ altShuffleGroup 8 (8 ^ s * 14) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 14) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3))
    (by decide) (by decide)

private lemma fin_wordK_7_2 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 2))) :
    alternatingGroup (Fin (7 * (7 ^ s * 2))) ≤ altShuffleGroup 7 (7 ^ s * 2) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 2) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_3 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 3))) :
    alternatingGroup (Fin (7 * (7 ^ s * 3))) ≤ altShuffleGroup 7 (7 ^ s * 3) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 3) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 2 5) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_4 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 4))) :
    alternatingGroup (Fin (7 * (7 ^ s * 4))) ≤ altShuffleGroup 7 (7 ^ s * 4) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 4) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 2 3 4))
    (by decide) (by decide)

private lemma fin_wordK_7_5 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 5))) :
    alternatingGroup (Fin (7 * (7 ^ s * 5))) ≤ altShuffleGroup 7 (7 ^ s * 5) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 5) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 4) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_6 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 6))) :
    alternatingGroup (Fin (7 * (7 ^ s * 6))) ≤ altShuffleGroup 7 (7 ^ s * 6) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 6) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 2 3 4))
    (by decide) (by decide)

private lemma fin_wordK_7_8 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 8))) :
    alternatingGroup (Fin (7 * (7 ^ s * 8))) ≤ altShuffleGroup 7 (7 ^ s * 8) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 8) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_7_9 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 9))) :
    alternatingGroup (Fin (7 * (7 ^ s * 9))) ≤ altShuffleGroup 7 (7 ^ s * 9) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 9) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 4) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_10 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 10))) :
    alternatingGroup (Fin (7 * (7 ^ s * 10))) ≤ altShuffleGroup 7 (7 ^ s * 10) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 10) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 2 5) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_11 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 11))) :
    alternatingGroup (Fin (7 * (7 ^ s * 11))) ≤ altShuffleGroup 7 (7 ^ s * 11) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 11) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 2 5) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_7_12 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 12))) :
    alternatingGroup (Fin (7 * (7 ^ s * 12))) ≤ altShuffleGroup 7 (7 ^ s * 12) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 12) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 4) (FastWordK.r3 2 3 4))
    (by decide) (by decide)

private lemma fin_wordK_7_13 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 13))) :
    alternatingGroup (Fin (7 * (7 ^ s * 13))) ≤ altShuffleGroup 7 (7 ^ s * 13) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 13) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_7_15 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 7 (7 ^ s * 15))) :
    alternatingGroup (Fin (7 * (7 ^ s * 15))) ≤ altShuffleGroup 7 (7 ^ s * 15) :=
  alt_le_of_fastWordK_allS (k := 7) (t := 15) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_s0_6_2
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ 0 * 2))) :
    alternatingGroup (Fin (6 * (6 ^ 0 * 2))) ≤ altShuffleGroup 6 (6 ^ 0 * 2) :=
  alt_le_of_fastWordK_s0 (k := 6) (t := 2) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_6_4 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 4))) :
    alternatingGroup (Fin (6 * (6 ^ s * 4))) ≤ altShuffleGroup 6 (6 ^ s * 4) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 4) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 0 1 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_5 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 5))) :
    alternatingGroup (Fin (6 * (6 ^ s * 5))) ≤ altShuffleGroup 6 (6 ^ s * 5) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 5) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 2 5) (FastWordK.u3 3 4 5)) 5)
    (by decide) (by decide)

private lemma fin_wordK_6_7 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 7))) :
    alternatingGroup (Fin (6 * (6 ^ s * 7))) ≤ altShuffleGroup 6 (6 ^ s * 7) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 7) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_8 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 8))) :
    alternatingGroup (Fin (6 * (6 ^ s * 8))) ≤ altShuffleGroup 6 (6 ^ s * 8) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 8) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 3 4 5)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_10 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 10))) :
    alternatingGroup (Fin (6 * (6 ^ s * 10))) ≤ altShuffleGroup 6 (6 ^ s * 10) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 10) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) (FastWordK.r3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_6_11 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 11))) :
    alternatingGroup (Fin (6 * (6 ^ s * 11))) ≤ altShuffleGroup 6 (6 ^ s * 11) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 11) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_13 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 13))) :
    alternatingGroup (Fin (6 * (6 ^ s * 13))) ≤ altShuffleGroup 6 (6 ^ s * 13) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 13) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_14 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 14))) :
    alternatingGroup (Fin (6 * (6 ^ s * 14))) ≤ altShuffleGroup 6 (6 ^ s * 14) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 14) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 1 3) (FastWordK.r3 3 4 5)) 3)
    (by decide) (by decide)

private lemma fin_wordK_6_16 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 16))) :
    alternatingGroup (Fin (6 * (6 ^ s * 16))) ≤ altShuffleGroup 6 (6 ^ s * 16) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 16) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) (FastWordK.r3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_6_17 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 17))) :
    alternatingGroup (Fin (6 * (6 ^ s * 17))) ≤ altShuffleGroup 6 (6 ^ s * 17) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 17) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2)) 3)
    (by decide) (by decide)

private lemma fin_wordK_s0_5_2
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ 0 * 2))) :
    alternatingGroup (Fin (5 * (5 ^ 0 * 2))) ≤ altShuffleGroup 5 (5 ^ 0 * 2) :=
  alt_le_of_fastWordK_s0 (k := 5) (t := 2) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 3) (FastWordK.u3 2 3 4)) 4)
    (by decide) (by decide)

private lemma fin_wordK_5_3 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 3))) :
    alternatingGroup (Fin (5 * (5 ^ s * 3))) ≤ altShuffleGroup 5 (5 ^ s * 3) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 3) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) 4)
    (by decide) (by decide)

private lemma fin_wordK_5_4 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 4))) :
    alternatingGroup (Fin (5 * (5 ^ s * 4))) ≤ altShuffleGroup 5 (5 ^ s * 4) :=
  alt_le_of_certK_allS (k := 5) (t := 4) (s := s) (by decide) (by decide) h2
    (CertK.pow (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 4)) (CertK.raw (FastWordK.u3 2 3 4))) [⟨0,14,6,2,4,5,13,19,8,9,10,11,12,3,17,7⟩,⟨16,1,15,18,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,17,3,13,4,5,2,15,8,9,10,11,12,6,1,18⟩,⟨16,14,19,7,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 4)
    (by decide) (by decide)

private lemma fin_wordK_5_6 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 6))) :
    alternatingGroup (Fin (5 * (5 ^ s * 6))) ≤ altShuffleGroup 5 (5 ^ s * 6) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 6) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 2 3 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_7 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 7))) :
    alternatingGroup (Fin (5 * (5 ^ s * 7))) ≤ altShuffleGroup 5 (5 ^ s * 7) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 7) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 2 3) (FastWordK.r3 2 3 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_8 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 8))) :
    alternatingGroup (Fin (5 * (5 ^ s * 8))) ≤ altShuffleGroup 5 (5 ^ s * 8) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 8) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) 6)
    (by decide) (by decide)

private lemma fin_wordK_5_9 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 9))) :
    alternatingGroup (Fin (5 * (5 ^ s * 9))) ≤ altShuffleGroup 5 (5 ^ s * 9) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 9) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 2 3 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_11 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 11))) :
    alternatingGroup (Fin (5 * (5 ^ s * 11))) ≤ altShuffleGroup 5 (5 ^ s * 11) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 11) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3)) 6)
    (by decide) (by decide)

private lemma fin_wordK_5_12 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 12))) :
    alternatingGroup (Fin (5 * (5 ^ s * 12))) ≤ altShuffleGroup 5 (5 ^ s * 12) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 12) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 2 3) (FastWordK.r3 2 3 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_13 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 13))) :
    alternatingGroup (Fin (5 * (5 ^ s * 13))) ≤ altShuffleGroup 5 (5 ^ s * 13) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 13) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) 6)
    (by decide) (by decide)

private lemma fin_wordK_5_14 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 14))) :
    alternatingGroup (Fin (5 * (5 ^ s * 14))) ≤ altShuffleGroup 5 (5 ^ s * 14) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 14) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_16 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 16))) :
    alternatingGroup (Fin (5 * (5 ^ s * 16))) ≤ altShuffleGroup 5 (5 ^ s * 16) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 16) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 1 2 3)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_17 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 17))) :
    alternatingGroup (Fin (5 * (5 ^ s * 17))) ≤ altShuffleGroup 5 (5 ^ s * 17) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 17) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.comm (FastWordK.u3 0 2 3) (FastWordK.r3 2 3 4)) 3)
    (by decide) (by decide)

private lemma fin_wordK_5_18 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ s * 18))) :
    alternatingGroup (Fin (5 * (5 ^ s * 18))) ≤ altShuffleGroup 5 (5 ^ s * 18) :=
  alt_le_of_fastWordK_allS (k := 5) (t := 18) (s := s) (by decide) (by decide) h2
    (FastWordK.pow (FastWordK.mul (FastWordK.r3 0 1 2) (FastWordK.u3 0 2 3)) 6)
    (by decide) (by decide)

private lemma fin_wordK_s0_4_3
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ 0 * 3))) :
    alternatingGroup (Fin (4 * (4 ^ 0 * 3))) ≤ altShuffleGroup 4 (4 ^ 0 * 3) :=
  alt_le_of_certK_s0 (k := 4) (t := 3) (by decide) (by decide) h2
    (CertK.pow (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 0 1 2))) [⟨5,9,10,6,4,0,2,1,8,7,3,11,0,0,0,0⟩] [⟨5,7,6,10,4,0,3,9,8,1,2,11,0,0,0,0⟩]) 4)
    (by decide) (by decide)

private lemma fin_wordK_4_5 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 5))) :
    alternatingGroup (Fin (4 * (4 ^ s * 5))) ≤ altShuffleGroup 4 (4 ^ s * 5) :=
  alt_le_of_certK_allS (k := 4) (t := 5) (s := s) (by decide) (by decide) h2
    (CertK.pow (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 0 2 3))) [⟨5,6,18,17,9,15,3,7,13,19,10,11,8,1,14,0⟩,⟨16,2,12,4,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨15,13,17,6,19,0,1,7,12,4,10,11,18,8,14,5⟩,⟨16,3,2,9,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 1 2 3))) [⟨15,12,7,11,19,10,3,17,18,14,5,6,8,2,9,0⟩,⟨16,13,1,4,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨15,18,13,6,19,10,11,2,12,14,5,3,1,17,9,0⟩,⟨16,7,8,4,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 4)
    (by decide) (by decide)

private lemma fin_wordK_4_7 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 7))) :
    alternatingGroup (Fin (4 * (4 ^ s * 7))) ≤ altShuffleGroup 4 (4 ^ s * 7) :=
  alt_le_of_certK_allS (k := 4) (t := 7) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.u3 0 1 2)) (CertK.raw (FastWordK.r3 1 2 3))) [⟨7,8,9,10,11,0,6,1,22,23,24,25,12,13,5,21⟩,⟨16,17,18,19,20,14,15,2,3,4,26,27,0,0,0,0⟩] [⟨5,7,23,24,25,14,6,0,1,2,3,4,12,13,21,22⟩,⟨16,17,18,19,20,15,8,9,10,11,26,27,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨21,15,2,3,4,0,6,12,14,9,10,11,5,13,7,8⟩,⟨16,17,18,19,20,1,22,23,24,25,26,27,0,0,0,0⟩] [⟨5,21,2,3,4,12,6,14,15,9,10,11,7,13,8,1⟩,⟨16,17,18,19,20,0,22,23,24,25,26,27,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 1 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_9 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 9))) :
    alternatingGroup (Fin (4 * (4 ^ s * 9))) ≤ altShuffleGroup 4 (4 ^ s * 9) :=
  alt_le_of_certK_allS (k := 4) (t := 9) (s := s) (by decide) (by decide) h2
    (CertK.pow (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 0 1 3))) [⟨9,10,11,12,13,5,6,33,34,27,28,29,30,16,14,15⟩,⟨25,26,18,19,20,21,35,23,24,17,4,0,1,2,3,31⟩,⟨32,22,7,8,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨27,28,29,30,26,5,6,34,35,0,1,2,3,4,14,15⟩,⟨13,25,18,19,20,21,33,23,24,16,17,9,10,11,12,31⟩,⟨32,7,8,22,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,13,5,25,26,35,9,10,11,12,4,14,15⟩,⟨33,34,18,19,20,21,6,23,24,7,8,27,28,29,30,16⟩,⟨32,22,31,17,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,13,5,22,25,26,9,10,11,12,4,14,15⟩,⟨31,35,18,19,20,21,33,23,24,6,7,27,28,29,30,34⟩,⟨32,16,17,8,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨22,1,2,3,13,5,25,7,8,31,10,11,12,4,14,24⟩,⟨9,17,18,0,20,21,6,23,15,19,26,27,28,29,30,16⟩,⟨32,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨19,1,2,3,13,5,22,7,8,16,10,11,12,4,14,24⟩,⟨31,17,18,25,20,21,0,23,15,6,26,27,28,29,30,9⟩,⟨32,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordK_4_11 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 11))) :
    alternatingGroup (Fin (4 * (4 ^ s * 11))) ≤ altShuffleGroup 4 (4 ^ s * 11) :=
  alt_le_of_certK_allS (k := 4) (t := 11) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.u3 0 1 2)) (CertK.raw (FastWordK.r3 1 2 3))) [⟨11,12,13,14,15,16,17,18,0,9,10,1,2,35,36,37⟩,⟨38,39,40,19,20,21,8,33,34,25,26,27,28,29,30,31⟩,⟨32,22,23,24,3,4,5,6,7,41,42,43,0,0,0,0⟩] [⟨8,11,12,36,37,38,39,40,22,9,10,0,1,2,3,4⟩,⟨5,6,7,19,20,21,33,34,35,25,26,27,28,29,30,31⟩,⟨32,23,24,13,14,15,16,17,18,41,42,43,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨33,34,24,3,4,5,6,7,0,9,10,19,22,23,14,15⟩,⟨16,17,18,8,20,21,11,12,13,25,26,27,28,29,30,31⟩,⟨32,1,2,35,36,37,38,39,40,41,42,43,0,0,0,0⟩] [⟨8,33,34,3,4,5,6,7,19,9,10,22,23,24,14,15⟩,⟨16,17,18,11,20,21,12,13,2,25,26,27,28,29,30,31⟩,⟨32,0,1,35,36,37,38,39,40,41,42,43,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 1 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_13 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 13))) :
    alternatingGroup (Fin (4 * (4 ^ s * 13))) ≤ altShuffleGroup 4 (4 ^ s * 13) :=
  alt_le_of_certK_allS (k := 4) (t := 13) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 1 2 3))) [⟨0,1,2,45,42,43,44,20,21,22,23,24,25,13,14,15⟩,⟨29,30,31,32,46,47,48,49,50,51,26,27,28,17,18,19⟩,⟨16,33,34,35,36,37,38,39,40,41,3,4,5,6,7,8⟩,⟨9,10,11,12,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,42,43,44,45,46,47,48,49,50,51,13,14,15⟩,⟨32,29,30,31,7,8,9,10,11,12,26,27,28,16,17,18⟩,⟨19,33,34,35,36,37,38,39,40,41,4,5,6,3,20,21⟩,⟨22,23,24,25,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,30,31,32,29,7,8,9,10,11,12,13,14,15⟩,⟨45,42,43,44,20,21,22,23,24,25,26,27,28,3,4,5⟩,⟨6,33,34,35,36,37,38,39,40,41,16,17,18,19,46,47⟩,⟨48,49,50,51,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,29,30,31,32,7,8,9,10,11,12,13,14,15⟩,⟨42,43,44,45,20,21,22,23,24,25,26,27,28,6,3,4⟩,⟨5,33,34,35,36,37,38,39,40,41,17,18,19,16,46,47⟩,⟨48,49,50,51,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_15 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 15))) :
    alternatingGroup (Fin (4 * (4 ^ s * 15))) ≤ altShuffleGroup 4 (4 ^ s * 15) :=
  alt_le_of_certK_allS (k := 4) (t := 15) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.u3 0 1 2)) (CertK.raw (FastWordK.r3 1 2 3))) [⟨15,16,17,18,19,20,21,22,23,24,25,0,12,13,14,1⟩,⟨2,3,48,49,50,51,52,53,54,55,26,27,28,29,11,45⟩,⟨46,47,34,35,36,37,38,39,40,41,42,43,44,30,31,32⟩,⟨33,4,5,6,7,8,9,10,56,57,58,59,0,0,0,0⟩] [⟨11,15,16,17,49,50,51,52,53,54,55,30,12,13,14,0⟩,⟨1,2,3,4,5,6,7,8,9,10,26,27,28,29,45,46⟩,⟨47,48,34,35,36,37,38,39,40,41,42,43,44,31,32,33⟩,⟨18,19,20,21,22,23,24,25,56,57,58,59,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨45,46,47,33,4,5,6,7,8,9,10,0,12,13,14,26⟩,⟨30,31,32,19,20,21,22,23,24,25,11,27,28,29,15,16⟩,⟨17,18,34,35,36,37,38,39,40,41,42,43,44,1,2,3⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,0,0,0,0⟩] [⟨11,45,46,47,4,5,6,7,8,9,10,26,12,13,14,30⟩,⟨31,32,33,19,20,21,22,23,24,25,15,27,28,29,16,17⟩,⟨18,3,34,35,36,37,38,39,40,41,42,43,44,0,1,2⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 1 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_17 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 17))) :
    alternatingGroup (Fin (4 * (4 ^ s * 17))) ≤ altShuffleGroup 4 (4 ^ s * 17) :=
  alt_le_of_certK_allS (k := 4) (t := 17) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 1 2 3))) [⟨0,1,2,3,59,55,56,57,58,26,27,28,29,30,31,32⟩,⟨33,17,18,19,20,38,39,40,41,42,60,61,62,63,64,65⟩,⟨66,67,34,35,36,37,22,23,24,25,21,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,4,5,6,7,8,9,10,11,12⟩,⟨13,14,15,16,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,55,56,57,58,59,60,61,62,63,64,65,66⟩,⟨67,17,18,19,20,42,38,39,40,41,9,10,11,12,13,14⟩,⟨15,16,34,35,36,37,21,22,23,24,25,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,5,6,7,8,4,26,27,28,29⟩,⟨30,31,32,33,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,39,40,41,42,38,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,59,55,56,57,58,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,4,5,6,7,8,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,21,22,23,24,25,60,61,62,63⟩,⟨64,65,66,67,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,38,39,40,41,42,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,55,56,57,58,59,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,8,4,5,6,7,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,22,23,24,25,21,60,61,62,63⟩,⟨64,65,66,67,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_19 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 19))) :
    alternatingGroup (Fin (4 * (4 ^ s * 19))) ≤ altShuffleGroup 4 (4 ^ s * 19) :=
  alt_le_of_certK_allS (k := 4) (t := 19) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.u3 0 1 2)) (CertK.raw (FastWordK.r3 1 2 3))) [⟨19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,15⟩,⟨16,17,18,1,2,3,4,61,62,63,64,65,66,67,68,69⟩,⟨70,33,34,35,36,37,14,57,58,59,60,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,38,39,40,41,42,5,6⟩,⟨7,8,9,10,11,12,13,71,72,73,74,75,0,0,0,0⟩] [⟨14,19,20,21,22,62,63,64,65,66,67,68,69,70,38,15⟩,⟨16,17,18,0,1,2,3,4,5,6,7,8,9,10,11,12⟩,⟨13,33,34,35,36,37,57,58,59,60,61,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,39,40,41,42,23,24,25⟩,⟨26,27,28,29,30,31,32,71,72,73,74,75,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨57,58,59,60,42,5,6,7,8,9,10,11,12,13,0,15⟩,⟨16,17,18,33,38,39,40,41,24,25,26,27,28,29,30,31⟩,⟨32,14,34,35,36,37,19,20,21,22,23,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,1,2,3,4,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,0,0,0,0⟩] [⟨14,57,58,59,60,5,6,7,8,9,10,11,12,13,33,15⟩,⟨16,17,18,38,39,40,41,42,24,25,26,27,28,29,30,31⟩,⟨32,19,34,35,36,37,20,21,22,23,4,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,1,2,3,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 1 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_4_21 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 21))) :
    alternatingGroup (Fin (4 * (4 ^ s * 21))) ≤ altShuffleGroup 4 (4 ^ s * 21) :=
  alt_le_of_certK_allS (k := 4) (t := 21) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 1 2 3))) [⟨0,1,2,3,4,73,68,69,70,71,72,32,33,34,35,36⟩,⟨37,38,39,40,41,21,22,23,24,25,47,48,49,50,51,52⟩,⟨74,75,76,77,78,79,80,81,82,83,42,43,44,45,46,27⟩,⟨28,29,30,31,26,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,5,6,7,8,9,10,11,12,13,14,15,16⟩,⟨17,18,19,20,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,68,69,70,71,72,73,74,75,76,77,78⟩,⟨79,80,81,82,83,21,22,23,24,25,52,47,48,49,50,51⟩,⟨11,12,13,14,15,16,17,18,19,20,42,43,44,45,46,26⟩,⟨27,28,29,30,31,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,6,7,8,9,10,5,32,33,34,35,36,37⟩,⟨38,39,40,41,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,48,49,50,51,52,47,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,73,68,69,70,71,72⟩,⟨32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,5⟩,⟨6,7,8,9,10,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,26,27,28,29,30,31,74,75,76,77,78,79⟩,⟨80,81,82,83,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,47,48,49,50,51,52,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,68,69,70,71,72,73⟩,⟨32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,10⟩,⟨5,6,7,8,9,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,27,28,29,30,31,26,74,75,76,77,78,79⟩,⟨80,81,82,83,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 2 3)))
    (by decide) (by decide)

private lemma fin_wordK_6_3 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ s * 3))) :
    alternatingGroup (Fin (6 * (6 ^ s * 3))) ≤ altShuffleGroup 6 (6 ^ s * 3) :=
  alt_le_of_fastWordK_allS (k := 6) (t := 3) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.comm (FastWordK.u3 0 1 2) (FastWordK.r3 0 1 3)) (FastWordK.u3 3 4 5))
    (by decide) (by decide)

private lemma fin_wordK_8_4 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 8 (8 ^ s * 4))) :
    alternatingGroup (Fin (8 * (8 ^ s * 4))) ≤ altShuffleGroup 8 (8 ^ s * 4) :=
  alt_le_of_fastWordK_allS (k := 8) (t := 4) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_10_5 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 10 (10 ^ s * 5))) :
    alternatingGroup (Fin (10 * (10 ^ s * 5))) ≤ altShuffleGroup 10 (10 ^ s * 5) :=
  alt_le_of_fastWordK_allS (k := 10) (t := 5) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_12_6 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 12 (12 ^ s * 6))) :
    alternatingGroup (Fin (12 * (12 ^ s * 6))) ≤ altShuffleGroup 12 (12 ^ s * 6) :=
  alt_le_of_fastWordK_allS (k := 12) (t := 6) (s := s) (by decide) (by decide) h2
    (FastWordK.comm (FastWordK.r3 0 1 2) (FastWordK.u3 0 1 2))
    (by decide) (by decide)

private lemma fin_wordK_14_7 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 14 (14 ^ s * 7))) :
    alternatingGroup (Fin (14 * (14 ^ s * 7))) ≤ altShuffleGroup 14 (14 ^ s * 7) :=
  alt_le_of_fastWordK_allS (k := 14) (t := 7) (s := s) (by decide) (by decide) h2
    (FastWordK.r3 0 1 2)
    (by decide) (by decide)

private lemma fin_wordK_4_6 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 6))) :
    alternatingGroup (Fin (4 * (4 ^ s * 6))) ≤ altShuffleGroup 4 (4 ^ s * 6) :=
  alt_le_of_certK_allS (k := 4) (t := 6) (s := s) (by decide) (by decide) h2
    (CertK.pow (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 2)) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,4,19,20,21,5,6,7,14,15,16,11,12,8,9,10⟩,⟨13,17,18,1,2,3,22,23,0,0,0,0,0,0,0,0⟩] [⟨0,19,20,21,1,5,6,7,13,14,15,11,12,16,8,9⟩,⟨10,17,18,2,3,4,22,23,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.r3 0 1 3)) (CertK.raw (FastWordK.u3 0 1 3))) [⟨6,7,8,3,18,5,22,0,1,9,10,11,19,20,4,15⟩,⟨16,17,12,13,14,21,2,23,0,0,0,0,0,0,0,0⟩] [⟨7,8,22,3,14,5,0,1,2,9,10,11,18,19,20,15⟩,⟨16,17,4,12,13,21,6,23,0,0,0,0,0,0,0,0⟩])) [⟨0,2,19,3,4,5,6,8,9,21,10,11,12,14,20,15⟩,⟨16,17,7,1,13,18,22,23,0,0,0,0,0,0,0,0⟩] [⟨0,19,1,3,4,5,6,18,7,8,10,11,12,20,13,15⟩,⟨16,17,21,2,14,9,22,23,0,0,0,0,0,0,0,0⟩]) 3)
    (by decide) (by decide)

private lemma fin_wordK_4_10 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 10))) :
    alternatingGroup (Fin (4 * (4 ^ s * 10))) ≤ altShuffleGroup 4 (4 ^ s * 10) :=
  alt_le_of_certK_allS (k := 4) (t := 10) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,11,12,13,14,10,16⟩,⟨17,18,19,15,24,20,21,22,23,29,25,26,27,28,30,31⟩,⟨32,33,34,35,36,37,38,39,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,14,10,11,12,13,19⟩,⟨15,16,17,18,21,22,23,24,20,26,27,28,29,25,30,31⟩,⟨32,33,34,35,36,37,38,39,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,4,5,6,7,3,8,9,15,11,12,14,10,16⟩,⟨17,18,13,19,20,26,21,22,23,29,25,27,28,24,30,31⟩,⟨36,32,33,34,35,37,38,39,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,7,3,4,5,6,8,9,14,11,12,18,13,10⟩,⟨15,16,17,19,20,22,23,24,29,26,21,27,28,25,30,31⟩,⟨33,34,35,36,32,37,38,39,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,4,5,6,7,2,3,8,9,15,11,12,18,14,10⟩,⟨16,17,13,19,20,21,22,23,24,25,26,27,28,29,33,31⟩,⟨36,38,32,30,34,35,37,39,0,0,0,0,0,0,0,0⟩] [⟨0,1,6,7,2,3,4,5,8,9,15,11,12,18,14,10⟩,⟨16,17,13,19,20,21,22,23,24,25,26,27,28,29,35,31⟩,⟨34,30,36,37,32,38,33,39,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,11,12,13,14,10,16⟩,⟨17,18,19,15,24,20,21,22,23,29,25,26,27,28,30,31⟩,⟨32,33,34,35,36,37,38,39,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,14,10,11,12,13,19⟩,⟨15,16,17,18,21,22,23,24,20,26,27,28,29,25,30,31⟩,⟨32,33,34,35,36,37,38,39,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_14 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 14))) :
    alternatingGroup (Fin (4 * (4 ^ s * 14))) ≤ altShuffleGroup 4 (4 ^ s * 14) :=
  alt_le_of_certK_allS (k := 4) (t := 14) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16⟩,⟨17,18,19,20,14,22,23,24,25,26,27,21,34,28,29,30⟩,⟨31,32,33,41,35,36,37,38,39,40,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,14⟩,⟨15,16,17,18,19,27,21,22,23,24,25,26,29,30,31,32⟩,⟨33,34,28,36,37,38,39,40,41,35,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,5,6,7,8,9,10,4,11,12,13,21,15⟩,⟨16,17,19,20,14,22,23,24,25,18,26,27,28,29,37,30⟩,⟨31,32,33,41,35,36,38,39,40,34,42,43,44,51,45,46⟩,⟨47,48,49,50,52,53,54,55,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,10,4,5,6,7,8,9,11,12,13,20,15⟩,⟨16,17,25,18,19,14,21,22,23,24,26,27,28,29,31,32⟩,⟨33,34,41,36,37,30,38,39,40,35,42,43,44,46,47,48⟩,⟨49,50,51,45,52,53,54,55,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,5,6,7,8,9,10,3,4,11,12,13,21,15⟩,⟨16,17,25,19,20,14,22,23,24,18,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,38,39,40,41,47,43,44,51,53,45⟩,⟨46,42,48,49,50,52,54,55,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,9,10,3,4,5,6,7,8,11,12,13,21,15⟩,⟨16,17,25,19,20,14,22,23,24,18,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,38,39,40,41,49,43,44,47,48,42⟩,⟨50,51,52,45,53,46,54,55,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16⟩,⟨17,18,19,20,14,22,23,24,25,26,27,21,34,28,29,30⟩,⟨31,32,33,41,35,36,37,38,39,40,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,14⟩,⟨15,16,17,18,19,27,21,22,23,24,25,26,29,30,31,32⟩,⟨33,34,28,36,37,38,39,40,41,35,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_18 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 18))) :
    alternatingGroup (Fin (4 * (4 ^ s * 18))) ≤ altShuffleGroup 4 (4 ^ s * 18) :=
  alt_le_of_certK_allS (k := 4) (t := 18) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,19,20,21,22,23,24,25,26,18,28,29,30,31,32⟩,⟨33,34,35,27,44,36,37,38,39,40,41,42,43,53,45,46⟩,⟨47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,26,18,19,20,21,22,23,24,25,35,27,28,29,30⟩,⟨31,32,33,34,37,38,39,40,41,42,43,44,36,46,47,48⟩,⟨49,50,51,52,53,45,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,6,7,8,9,10,11,12,13,5,14,15⟩,⟨16,17,27,19,20,21,22,24,25,26,18,28,29,30,31,32⟩,⟨23,33,34,35,36,37,38,48,39,40,41,42,43,53,45,46⟩,⟨47,49,50,51,52,44,54,55,56,57,66,58,59,60,61,62⟩,⟨63,64,65,67,68,69,70,71,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,13,5,6,7,8,9,10,11,12,14,15⟩,⟨16,17,26,19,20,21,22,32,23,24,25,18,27,28,29,30⟩,⟨31,33,34,35,36,37,38,40,41,42,43,44,53,46,47,48⟩,⟨39,49,50,51,52,45,54,55,56,57,59,60,61,62,63,64⟩,⟨65,66,58,67,68,69,70,71,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,6,7,8,9,10,11,12,13,4,5,14,15⟩,⟨16,17,27,19,20,21,22,32,24,25,26,18,28,29,30,31⟩,⟨23,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,61,55,56,57,66,68,58,59,60,54⟩,⟨62,63,64,65,67,69,70,71,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,12,13,4,5,6,7,8,9,10,11,14,15⟩,⟨16,17,27,19,20,21,22,32,24,25,26,18,28,29,30,31⟩,⟨23,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,63,55,56,57,60,61,62,54,64,65⟩,⟨66,67,58,68,59,69,70,71,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,19,20,21,22,23,24,25,26,18,28,29,30,31,32⟩,⟨33,34,35,27,44,36,37,38,39,40,41,42,43,53,45,46⟩,⟨47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,26,18,19,20,21,22,23,24,25,35,27,28,29,30⟩,⟨31,32,33,34,37,38,39,40,41,42,43,44,36,46,47,48⟩,⟨49,50,51,52,53,45,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_22 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 22))) :
    alternatingGroup (Fin (4 * (4 ^ s * 22))) ≤ altShuffleGroup 4 (4 ^ s * 22) :=
  alt_le_of_certK_allS (k := 4) (t := 22) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32⟩,⟨22,34,35,36,37,38,39,40,41,42,43,33,54,44,45,46⟩,⟨47,48,49,50,51,52,53,65,55,56,57,58,59,60,61,62⟩,⟨63,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,32,22,23,24,25,26,27,28,29,30⟩,⟨31,43,33,34,35,36,37,38,39,40,41,42,45,46,47,48⟩,⟨49,50,51,52,53,54,44,56,57,58,59,60,61,62,63,64⟩,⟨65,55,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16⟩,⟨6,17,18,19,20,21,33,23,24,25,26,27,29,30,31,32⟩,⟨22,34,35,36,37,38,39,28,40,41,42,43,44,45,46,47⟩,⟨59,48,49,50,51,52,53,65,55,56,57,58,60,61,62,63⟩,⟨64,54,66,67,68,69,70,81,71,72,73,74,75,76,77,78⟩,⟨79,80,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,16,6,7,8,9,10,11,12,13,14⟩,⟨15,17,18,19,20,21,32,23,24,25,26,27,39,28,29,30⟩,⟨31,22,33,34,35,36,37,38,40,41,42,43,44,45,46,47⟩,⟨49,50,51,52,53,54,65,56,57,58,59,48,60,61,62,63⟩,⟨64,55,66,67,68,69,70,72,73,74,75,76,77,78,79,80⟩,⟨81,71,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,5⟩,⟨6,17,18,19,20,21,33,23,24,25,26,27,39,29,30,31⟩,⟨32,22,34,35,36,37,38,28,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,75,67,68,69,70,81,83,71,72,73,74,66,76,77⟩,⟨78,79,80,82,84,85,86,87,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,15,16,5,6,7,8,9,10,11,12,13⟩,⟨14,17,18,19,20,21,33,23,24,25,26,27,39,29,30,31⟩,⟨32,22,34,35,36,37,38,28,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,77,67,68,69,70,73,74,75,76,66,78,79,80,81⟩,⟨82,71,83,72,84,85,86,87,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32⟩,⟨22,34,35,36,37,38,39,40,41,42,43,33,54,44,45,46⟩,⟨47,48,49,50,51,52,53,65,55,56,57,58,59,60,61,62⟩,⟨63,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,32,22,23,24,25,26,27,28,29,30⟩,⟨31,43,33,34,35,36,37,38,39,40,41,42,45,46,47,48⟩,⟨49,50,51,52,53,54,44,56,57,58,59,60,61,62,63,64⟩,⟨65,55,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_26 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 26))) :
    alternatingGroup (Fin (4 * (4 ^ s * 26))) ≤ altShuffleGroup 4 (4 ^ s * 26) :=
  alt_le_of_certK_allS (k := 4) (t := 26) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32⟩,⟨33,34,35,36,37,38,26,40,41,42,43,44,45,46,47,48⟩,⟨49,50,51,39,64,52,53,54,55,56,57,58,59,60,61,62⟩,⟨63,77,65,66,67,68,69,70,71,72,73,74,75,76,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,38,26,27,28,29,30⟩,⟨31,32,33,34,35,36,37,51,39,40,41,42,43,44,45,46⟩,⟨47,48,49,50,53,54,55,56,57,58,59,60,61,62,63,64⟩,⟨52,66,67,68,69,70,71,72,73,74,75,76,77,65,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16⟩,⟨17,18,19,7,20,21,22,23,24,25,39,27,28,29,30,31⟩,⟨32,34,35,36,37,38,26,40,41,42,43,44,45,46,33,47⟩,⟨48,49,50,51,52,53,54,55,56,70,57,58,59,60,61,62⟩,⟨63,77,65,66,67,68,69,71,72,73,74,75,76,64,78,79⟩,⟨80,81,82,83,96,84,85,86,87,88,89,90,91,92,93,94⟩,⟨95,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,19,7,8,9,10,11,12,13,14⟩,⟨15,16,17,18,20,21,22,23,24,25,38,27,28,29,30,31⟩,⟨32,46,33,34,35,36,37,26,39,40,41,42,43,44,45,47⟩,⟨48,49,50,51,52,53,54,55,56,58,59,60,61,62,63,64⟩,⟨77,66,67,68,69,70,57,71,72,73,74,75,76,65,78,79⟩,⟨80,81,82,83,85,86,87,88,89,90,91,92,93,94,95,96⟩,⟨84,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17⟩,⟨18,19,6,7,20,21,22,23,24,25,39,27,28,29,30,31⟩,⟨32,46,34,35,36,37,38,26,40,41,42,43,44,45,33,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,89,79⟩,⟨80,81,82,83,96,98,84,85,86,87,88,78,90,91,92,93⟩,⟨94,95,97,99,100,101,102,103,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,18,19,6,7,8,9,10,11,12,13⟩,⟨14,15,16,17,20,21,22,23,24,25,39,27,28,29,30,31⟩,⟨32,46,34,35,36,37,38,26,40,41,42,43,44,45,33,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,91,79⟩,⟨80,81,82,83,86,87,88,89,90,78,92,93,94,95,96,97⟩,⟨84,98,85,99,100,101,102,103,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32⟩,⟨33,34,35,36,37,38,26,40,41,42,43,44,45,46,47,48⟩,⟨49,50,51,39,64,52,53,54,55,56,57,58,59,60,61,62⟩,⟨63,77,65,66,67,68,69,70,71,72,73,74,75,76,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,38,26,27,28,29,30⟩,⟨31,32,33,34,35,36,37,51,39,40,41,42,43,44,45,46⟩,⟨47,48,49,50,53,54,55,56,57,58,59,60,61,62,63,64⟩,⟨52,66,67,68,69,70,71,72,73,74,75,76,77,65,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_30 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 30))) :
    alternatingGroup (Fin (4 * (4 ^ s * 30))) ≤ altShuffleGroup 4 (4 ^ s * 30) :=
  alt_le_of_certK_allS (k := 4) (t := 30) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32⟩,⟨33,34,35,36,37,38,39,40,41,42,43,44,30,46,47,48⟩,⟨49,50,51,52,53,54,55,56,57,58,59,45,74,60,61,62⟩,⟨63,64,65,66,67,68,69,70,71,72,73,89,75,76,77,78⟩,⟨79,80,81,82,83,84,85,86,87,88,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,44,30⟩,⟨31,32,33,34,35,36,37,38,39,40,41,42,43,59,45,46⟩,⟨47,48,49,50,51,52,53,54,55,56,57,58,61,62,63,64⟩,⟨65,66,67,68,69,70,71,72,73,74,60,76,77,78,79,80⟩,⟨81,82,83,84,85,86,87,88,89,75,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16⟩,⟨17,18,19,20,21,22,8,23,24,25,26,27,28,29,45,31⟩,⟨32,33,34,35,36,37,39,40,41,42,43,44,30,46,47,48⟩,⟨49,50,51,52,53,38,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,81,66,67,68,69,70,71,72,73,89,75,76,77,78⟩,⟨79,80,82,83,84,85,86,87,88,74,90,91,92,93,94,95⟩,⟨96,111,97,98,99,100,101,102,103,104,105,106,107,108,109,110⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,22,8,9,10,11,12,13,14⟩,⟨15,16,17,18,19,20,21,23,24,25,26,27,28,29,44,31⟩,⟨32,33,34,35,36,37,53,38,39,40,41,42,43,30,45,46⟩,⟨47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,67,68,69,70,71,72,73,74,89,76,77,78,79,80⟩,⟨81,66,82,83,84,85,86,87,88,75,90,91,92,93,94,95⟩,⟨96,98,99,100,101,102,103,104,105,106,107,108,109,110,111,97⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17⟩,⟨18,19,20,21,22,7,8,23,24,25,26,27,28,29,45,31⟩,⟨32,33,34,35,36,37,53,39,40,41,42,43,44,30,46,47⟩,⟨48,49,50,51,52,38,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,103,91,92,93,94,95⟩,⟨96,111,113,97,98,99,100,101,102,90,104,105,106,107,108,109⟩,⟨110,112,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,21,22,7,8,9,10,11,12,13⟩,⟨14,15,16,17,18,19,20,23,24,25,26,27,28,29,45,31⟩,⟨32,33,34,35,36,37,53,39,40,41,42,43,44,30,46,47⟩,⟨48,49,50,51,52,38,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,105,91,92,93,94,95⟩,⟨96,99,100,101,102,103,104,90,106,107,108,109,110,111,112,97⟩,⟨113,98,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32⟩,⟨33,34,35,36,37,38,39,40,41,42,43,44,30,46,47,48⟩,⟨49,50,51,52,53,54,55,56,57,58,59,45,74,60,61,62⟩,⟨63,64,65,66,67,68,69,70,71,72,73,89,75,76,77,78⟩,⟨79,80,81,82,83,84,85,86,87,88,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,44,30⟩,⟨31,32,33,34,35,36,37,38,39,40,41,42,43,59,45,46⟩,⟨47,48,49,50,51,52,53,54,55,56,57,58,61,62,63,64⟩,⟨65,66,67,68,69,70,71,72,73,74,60,76,77,78,79,80⟩,⟨81,82,83,84,85,86,87,88,89,75,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_34 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 34))) :
    alternatingGroup (Fin (4 * (4 ^ s * 34))) ≤ altShuffleGroup 4 (4 ^ s * 34) :=
  alt_le_of_certK_allS (k := 4) (t := 34) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48⟩,⟨49,50,34,52,53,54,55,56,57,58,59,60,61,62,63,64⟩,⟨65,66,67,51,84,68,69,70,71,72,73,74,75,76,77,78⟩,⟨79,80,81,82,83,101,85,86,87,88,89,90,91,92,93,94⟩,⟨95,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,50,34,35,36,37,38,39,40,41,42,43,44,45,46⟩,⟨47,48,49,67,51,52,53,54,55,56,57,58,59,60,61,62⟩,⟨63,64,65,66,69,70,71,72,73,74,75,76,77,78,79,80⟩,⟨81,82,83,84,68,86,87,88,89,90,91,92,93,94,95,96⟩,⟨97,98,99,100,101,85,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16⟩,⟨17,18,19,20,21,22,23,24,25,9,26,27,28,29,30,31⟩,⟨32,33,51,35,36,37,38,39,40,41,42,44,45,46,47,48⟩,⟨49,50,34,52,53,54,55,56,57,58,59,60,43,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,92,75,76,77,78⟩,⟨79,80,81,82,83,101,85,86,87,88,89,90,91,93,94,95⟩,⟨96,97,98,99,100,84,102,103,104,105,106,107,108,109,126,110⟩,⟨111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,25,9,10,11,12,13,14⟩,⟨15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31⟩,⟨32,33,50,35,36,37,38,39,40,41,42,60,43,44,45,46⟩,⟨47,48,49,34,51,52,53,54,55,56,57,58,59,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,76,77,78,79,80⟩,⟨81,82,83,84,101,86,87,88,89,90,91,92,75,93,94,95⟩,⟨96,97,98,99,100,85,102,103,104,105,106,107,108,109,111,112⟩,⟨113,114,115,116,117,118,119,120,121,122,123,124,125,126,110,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17⟩,⟨18,19,20,21,22,23,24,25,8,9,26,27,28,29,30,31⟩,⟨32,33,51,35,36,37,38,39,40,41,42,60,44,45,46,47⟩,⟨48,49,50,34,52,53,54,55,56,57,58,59,43,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,117,103,104,105,106,107,108,109,126,128⟩,⟨110,111,112,113,114,115,116,102,118,119,120,121,122,123,124,125⟩,⟨127,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,24,25,8,9,10,11,12,13⟩,⟨14,15,16,17,18,19,20,21,22,23,26,27,28,29,30,31⟩,⟨32,33,51,35,36,37,38,39,40,41,42,60,44,45,46,47⟩,⟨48,49,50,34,52,53,54,55,56,57,58,59,43,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,119,103,104,105,106,107,108,109,112,113⟩,⟨114,115,116,117,118,102,120,121,122,123,124,125,126,127,110,128⟩,⟨111,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48⟩,⟨49,50,34,52,53,54,55,56,57,58,59,60,61,62,63,64⟩,⟨65,66,67,51,84,68,69,70,71,72,73,74,75,76,77,78⟩,⟨79,80,81,82,83,101,85,86,87,88,89,90,91,92,93,94⟩,⟨95,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,50,34,35,36,37,38,39,40,41,42,43,44,45,46⟩,⟨47,48,49,67,51,52,53,54,55,56,57,58,59,60,61,62⟩,⟨63,64,65,66,69,70,71,72,73,74,75,76,77,78,79,80⟩,⟨81,82,83,84,68,86,87,88,89,90,91,92,93,94,95,96⟩,⟨97,98,99,100,101,85,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)

private lemma fin_wordK_4_38 (s : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ s * 38))) :
    alternatingGroup (Fin (4 * (4 ^ s * 38))) ≤ altShuffleGroup 4 (4 ^ s * 38) :=
  alt_le_of_certK_allS (k := 4) (t := 38) (s := s) (by decide) (by decide) h2
    (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48⟩,⟨49,50,51,52,53,54,55,56,38,58,59,60,61,62,63,64⟩,⟨65,66,67,68,69,70,71,72,73,74,75,57,94,76,77,78⟩,⟨79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,113⟩,⟨95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110⟩,⟨111,112,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,56,38,39,40,41,42,43,44,45,46⟩,⟨47,48,49,50,51,52,53,54,55,75,57,58,59,60,61,62⟩,⟨63,64,65,66,67,68,69,70,71,72,73,74,77,78,79,80⟩,⟨81,82,83,84,85,86,87,88,89,90,91,92,93,94,76,96⟩,⟨97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112⟩,⟨113,95,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.u3 0 1 2))) [⟨0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16⟩,⟨17,18,19,20,21,22,23,24,25,26,27,28,10,29,30,31⟩,⟨32,33,34,35,36,37,57,39,40,41,42,43,44,45,46,47⟩,⟨49,50,51,52,53,54,55,56,38,58,59,60,61,62,63,64⟩,⟨65,66,67,48,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,103,84,85,86,87,88,89,90,91,92,93,113⟩,⟨95,96,97,98,99,100,101,102,104,105,106,107,108,109,110,111⟩,⟨112,94,114,115,116,117,118,119,120,121,122,141,123,124,125,126⟩,⟨127,128,129,130,131,132,133,134,135,136,137,138,139,140,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,28,10,11,12,13,14⟩,⟨15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31⟩,⟨32,33,34,35,36,37,56,39,40,41,42,43,44,45,46,47⟩,⟨67,48,49,50,51,52,53,54,55,38,57,58,59,60,61,62⟩,⟨63,64,65,66,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,85,86,87,88,89,90,91,92,93,94,113,96⟩,⟨97,98,99,100,101,102,103,84,104,105,106,107,108,109,110,111⟩,⟨112,95,114,115,116,117,118,119,120,121,122,124,125,126,127,128⟩,⟨129,130,131,132,133,134,135,136,137,138,139,140,141,123,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩]) (CertK.raw (FastWordK.r3 0 1 3))) [⟨0,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17⟩,⟨18,19,20,21,22,23,24,25,26,27,28,9,10,29,30,31⟩,⟨32,33,34,35,36,37,57,39,40,41,42,43,44,45,46,47⟩,⟨67,49,50,51,52,53,54,55,56,38,58,59,60,61,62,63⟩,⟨64,65,66,48,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,131,115,116,117,118,119,120,121,122,141,143,123,124,125⟩,⟨126,127,128,129,130,114,132,133,134,135,136,137,138,139,140,142⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,27,28,9,10,11,12,13⟩,⟨14,15,16,17,18,19,20,21,22,23,24,25,26,29,30,31⟩,⟨32,33,34,35,36,37,57,39,40,41,42,43,44,45,46,47⟩,⟨67,49,50,51,52,53,54,55,56,38,58,59,60,61,62,63⟩,⟨64,65,66,48,68,69,70,71,72,73,74,75,76,77,78,79⟩,⟨80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,133,115,116,117,118,119,120,121,122,125,126,127,128,129⟩,⟨130,131,132,114,134,135,136,137,138,139,140,141,142,123,143,124⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩]) (CertK.tab (CertK.comm (CertK.raw (FastWordK.mul (FastWordK.u22 0 1 2 3) (FastWordK.r22 0 2 1 3))) (CertK.raw (FastWordK.r3 0 2 1))) [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48⟩,⟨49,50,51,52,53,54,55,56,38,58,59,60,61,62,63,64⟩,⟨65,66,67,68,69,70,71,72,73,74,75,57,94,76,77,78⟩,⟨79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,113⟩,⟨95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110⟩,⟨111,112,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31⟩,⟨32,33,34,35,36,37,56,38,39,40,41,42,43,44,45,46⟩,⟨47,48,49,50,51,52,53,54,55,75,57,58,59,60,61,62⟩,⟨63,64,65,66,67,68,69,70,71,72,73,74,77,78,79,80⟩,⟨81,82,83,84,85,86,87,88,89,90,91,92,93,94,76,96⟩,⟨97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112⟩,⟨113,95,114,115,116,117,118,119,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143⟩,⟨144,145,146,147,148,149,150,151,0,0,0,0,0,0,0,0⟩]))
    (by decide) (by decide)


/-! #### 4b. Residual `s ≥ 1` cases via `WordS1` -/

private lemma fin_wordS1_3_2_ge2 (s'' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s'' + 2) * 2))) :
    alternatingGroup (Fin (3 * (3 ^ (s'' + 2) * 2))) ≤ altShuffleGroup 3 (3 ^ (s'' + 2) * 2) := by
  let c : CertS1 := (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨5,3,0,4,1,2,11,9,6,10,7,8,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨2,4,5,1,3,0,8,10,11,7,9,6,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨4,5,2,3,0,1,10,11,8,9,6,7,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨4,5,2,3,0,1,10,11,8,9,6,7,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.u3 0 1 2))) [⟨0,1,2,3,4,5,10,11,8,9,6,7,16,17,14,15⟩,⟨12,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,10,11,8,9,6,7,16,17,14,15⟩,⟨12,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨5,3,0,4,1,2,11,9,6,10,7,8,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨2,4,5,1,3,0,8,10,11,7,9,6,12,13,14,15⟩,⟨16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]))
  have hv : c.toFast.valid 3 = true := by decide
  have hchk : c.check 3 2 = true := by decide
  have hm : countMoved16 18 (c.evalFwd 3 2) = 4 := by decide
  have hmem : (c.toFast.toWordS1 hv).eval (s'' + 1) 2 ∈ altShuffleGroup 3 (3 ^ (s'' + 2) * 2) :=
    WordS1.eval_mem_altShuffleGroup (c.toFast.toWordS1_allAlt hv)
  have hsupp1 : ((c.toFast.toWordS1 hv).eval 0 2).support.card = 4 := by
    have hcard := support_card_eq_countMoved16 (by decide) ((c.toFast.toWordS1 hv).eval 0 2)
      (c.evalFwd 3 2) (CertS1.eval_eq (by decide) (by decide) c hv hchk).1
    exact hcard.trans hm
  have hsupp : ((c.toFast.toWordS1 hv).eval (s'' + 1) 2).support.card = 3 ^ (s'' + 1) * 4 := by
    rw [WordS1.eval_support_card (by decide) (by decide), hsupp1]
  have hne : (c.toFast.toWordS1 hv).eval (s'' + 1) 2 ≠ 1 := by
    intro h1; have : ((c.toFast.toWordS1 hv).eval (s'' + 1) 2).support.card = 0 := by rw [h1, Equiv.Perm.support_one, Finset.card_empty]
    have : 1 ≤ 3 ^ (s'' + 1) := Nat.one_le_pow _ 3 (by decide)
    omega
  apply alt_le_of_twoTrans_of_support_bound h2 hmem hne
  refine Or.inr ⟨?_, ?_⟩
  · rw [hsupp]; have : 3 ≤ 3 ^ (s'' + 1) := by rw [pow_succ']; have := Nat.one_le_pow s'' 3 (by decide); nlinarith
    omega
  · rw [hsupp, Fintype.card_fin]
    set P := 3 ^ (s'' + 1)
    have hP : 3 ≤ P := by dsimp [P]; rw [pow_succ']; have := Nat.one_le_pow s'' 3 (by decide); nlinarith
    have hN : 3 * (3 ^ (s'' + 2) * 2) = 18 * P := by dsimp [P]; rw [pow_succ']; ring
    rw [hN]
    zify [show 3 ≤ P * 4 by omega]
    nlinarith
private lemma fin_wordS1_3_4 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 4))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 4))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 4) :=
  alt_le_of_certS1_allS (k := 3) (t := 4) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,2,6,10,0,5,9,7,1,8,11,4,15,17,14,18⟩,⟨13,21,22,12,16,20,19,23,27,29,26,30,25,33,34,24⟩,⟨28,32,31,35,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨4,8,1,0,11,5,2,7,9,6,3,10,19,16,14,12⟩,⟨20,13,15,22,21,17,18,23,31,28,26,24,32,25,27,34⟩,⟨33,29,30,35,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨6,5,9,10,2,8,11,3,1,4,7,0,15,16,21,14⟩,⟨17,22,19,13,23,20,18,12,27,28,33,26,29,34,31,25⟩,⟨35,32,30,24,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨11,8,4,7,9,1,0,10,5,2,3,6,23,19,15,12⟩,⟨13,16,22,18,21,14,17,20,35,31,27,24,25,28,34,30⟩,⟨33,26,29,32,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨8,4,11,9,1,7,10,5,0,3,6,2,17,20,23,22⟩,⟨16,21,18,12,13,19,15,14,29,32,35,34,28,33,30,24⟩,⟨25,31,27,26,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨8,4,11,9,1,7,10,5,0,3,6,2,19,20,23,22⟩,⟨16,12,18,21,13,17,15,14,31,32,35,34,28,24,30,33⟩,⟨25,29,27,26,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordS1_3_5 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 5))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 5))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 5) :=
  alt_le_of_certS1_allS (k := 3) (t := 5) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.mul (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,1,7,8,4,2,9,12,0,14,5,11,10,13,6,18⟩,⟨16,22,23,19,17,24,27,15,29,20,26,25,28,21,33,36⟩,⟨32,41,31,30,39,34,38,42,37,43,40,35,44,0,0,0⟩] [⟨8,1,5,0,4,10,14,2,3,6,12,11,7,13,9,23⟩,⟨16,20,15,19,25,29,17,18,21,27,26,22,28,24,35,34⟩,⟨32,30,37,43,31,40,38,36,42,33,39,41,44,0,0,0⟩]) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨2,9,12,0,14,5,11,10,13,6,3,1,7,8,4,17⟩,⟨24,27,15,29,20,26,25,28,21,18,16,22,23,19,30,39⟩,⟨34,38,42,37,43,40,35,44,33,36,32,41,31,0,0,0⟩] [⟨3,11,0,10,14,5,9,12,13,1,7,6,2,8,4,18⟩,⟨26,15,25,29,20,24,27,28,16,22,21,17,23,19,30,44⟩,⟨42,40,32,38,41,35,33,31,37,43,34,36,39,0,0,0⟩]) 12)
    (by decide) (by decide)

private lemma fin_wordS1_3_7 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 7))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 7))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 7) :=
  alt_le_of_certS1_allS (k := 3) (t := 7) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.mul (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.r3 0 1 2)) (CertS1.raw (FastWordS1.u3 0 1 2))) [⟨6,0,1,2,3,4,5,13,7,8,9,10,11,12,20,14⟩,⟨15,16,17,18,19,22,23,24,25,26,27,21,29,30,31,32⟩,⟨33,34,28,36,37,38,39,40,41,35,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0⟩] [⟨1,2,3,4,5,6,0,8,9,10,11,12,13,7,15,16⟩,⟨17,18,19,20,14,27,21,22,23,24,25,26,34,28,29,30⟩,⟨31,32,33,41,35,36,37,38,39,40,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0⟩]) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,1,6,13,4,2,9,0,5,12,10,8,15,20,7,18⟩,⟨16,14,11,19,17,24,29,23,27,22,26,30,25,36,33,21⟩,⟨32,40,31,28,39,34,38,35,37,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0⟩] [⟨7,1,5,0,4,8,2,14,11,6,10,18,9,3,17,12⟩,⟨16,20,15,19,13,31,25,23,21,28,26,24,35,22,27,34⟩,⟨32,30,37,39,29,40,38,36,33,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,0⟩]) (CertS1.raw (FastWordS1.inv (FastWordS1.s3 0 1 2)))) [⟨7,18,16,14,11,19,17,3,1,6,13,4,2,9,0,5⟩,⟨12,10,8,15,20,28,39,34,38,35,37,41,24,29,23,27⟩,⟨22,26,30,25,36,33,21,32,40,31,56,57,58,59,60,61⟩,⟨62,42,43,44,45,46,47,48,49,50,51,52,53,54,55,0⟩] [⟨14,8,12,7,11,15,9,0,18,13,17,4,16,10,3,19⟩,⟨2,6,1,5,20,38,32,30,28,35,33,31,21,29,34,41⟩,⟨39,37,23,25,36,26,24,22,40,27,49,50,51,52,53,54⟩,⟨55,56,57,58,59,60,61,62,42,43,44,45,46,47,48,0⟩]) 6)
    (by decide) (by decide)

private lemma fin_wordS1_3_8 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 8))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 8))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 8) :=
  alt_le_of_certS1_allS (k := 3) (t := 8) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨11,6,2,3,4,5,9,7,0,1,15,19,12,13,14,18⟩,⟨8,17,10,16,20,21,22,23,35,30,26,27,28,29,33,31⟩,⟨24,25,39,43,36,37,38,42,32,41,34,40,44,45,46,47⟩,⟨51,49,58,54,52,50,62,55,53,60,66,48,63,61,59,71⟩,⟨56,65,69,67,57,64,70,68,0,0,0,0,0,0,0,0⟩] [⟨8,9,2,3,4,5,1,7,16,6,18,0,12,13,14,10⟩,⟨19,17,15,11,20,21,22,23,32,33,26,27,28,29,25,31⟩,⟨40,30,42,24,36,37,38,34,43,41,39,35,44,45,46,47⟩,⟨59,49,53,48,52,56,51,55,64,68,50,62,57,61,54,60⟩,⟨69,65,58,67,71,66,70,63,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.u3 0 1 2))) [⟨11,4,2,19,12,5,9,7,0,1,13,16,6,21,3,18⟩,⟨8,17,10,22,20,15,14,23,43,33,26,38,28,35,27,31⟩,⟨24,30,42,40,47,29,25,36,45,41,39,32,44,37,46,34⟩,⟨54,49,66,48,52,50,62,55,53,63,69,51,57,58,59,71⟩,⟨56,65,64,67,60,61,70,68,0,0,0,0,0,0,0,0⟩] [⟨8,9,2,14,1,5,12,7,16,6,18,0,4,10,22,21⟩,⟨11,17,15,3,20,13,19,23,32,38,26,30,28,37,33,31⟩,⟨43,25,47,29,39,45,27,42,35,41,34,24,44,40,46,36⟩,⟨51,49,53,59,52,56,48,55,64,60,61,62,68,69,54,57⟩,⟨66,65,50,67,71,58,70,63,0,0,0,0,0,0,0,0⟩]) 5)
    (by decide) (by decide)

private lemma fin_wordS1_3_10 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 10))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 10))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 10) :=
  alt_le_of_certS1_allS (k := 3) (t := 10) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨0,1,2,6,14,5,9,4,8,19,7,11,15,13,24,18⟩,⟨3,17,28,16,10,21,22,23,27,12,26,20,25,29,43,31⟩,⟨39,33,34,35,36,37,38,42,30,48,32,53,44,45,46,47⟩,⟨51,49,40,41,52,50,54,55,56,57,58,59,73,61,69,63⟩,⟨64,65,66,67,68,72,60,78,62,83,74,75,76,77,81,79⟩,⟨70,71,82,80,84,85,86,87,88,89,0,0,0,0,0,0⟩] [⟨0,1,2,16,7,5,3,10,8,6,20,11,25,13,4,12⟩,⟨19,17,15,9,27,21,22,23,14,28,26,24,18,29,40,31⟩,⟨42,33,34,35,36,37,38,32,50,51,39,30,44,45,46,47⟩,⟨41,49,53,48,52,43,54,55,56,57,58,59,70,61,72,63⟩,⟨64,65,66,67,68,62,80,81,69,60,74,75,76,77,71,79⟩,⟨83,78,82,73,84,85,86,87,88,89,0,0,0,0,0,0⟩]) 5)
    (by decide) (by decide)

private lemma fin_wordS1_3_11 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 11))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 11))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 11) :=
  alt_le_of_certS1_allS (k := 3) (t := 11) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.mul (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,1,10,6,15,5,9,4,8,12,7,0,26,13,11,18⟩,⟨2,17,21,16,20,24,19,31,27,25,23,30,14,29,22,28⟩,⟨32,36,34,43,39,48,38,42,37,41,45,40,33,59,46,44⟩,⟨51,35,50,54,49,53,57,52,64,60,58,56,63,47,62,55⟩,⟨61,65,80,75,68,69,70,71,72,73,74,78,76,66,67,87⟩,⟨91,81,82,83,84,85,86,90,77,89,79,88,92,93,94,95⟩,⟨96,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨11,1,16,0,7,5,3,10,8,6,2,14,9,13,28,4⟩,⟨19,17,15,22,20,18,30,26,21,25,12,24,31,29,27,23⟩,⟨32,44,34,49,33,40,38,36,43,41,39,35,47,42,46,61⟩,⟨37,52,50,48,55,53,51,63,59,54,58,45,57,64,62,60⟩,⟨56,65,77,78,68,69,70,71,72,73,74,67,76,88,75,90⟩,⟨66,81,82,83,84,85,86,79,91,89,87,80,92,93,94,95⟩,⟨96,97,98,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.u3 0 1 2))) [⟨69,70,71,72,73,74,78,76,80,75,68,91,81,82,83,84⟩,⟨85,86,90,66,67,87,88,92,93,94,95,96,97,98,77,89⟩,⟨79,15,5,9,4,8,12,7,3,1,10,6,18,2,17,21⟩,⟨16,20,24,0,26,13,11,23,30,14,29,22,28,32,19,31⟩,⟨27,25,48,38,42,37,41,45,40,36,34,43,39,51,35,50⟩,⟨54,49,53,57,33,59,46,44,56,63,47,62,55,61,65,52⟩,⟨64,60,58,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨51,41,45,40,36,34,43,39,37,35,42,54,38,53,57,33⟩,⟨48,46,44,62,49,47,59,55,50,65,52,64,60,58,56,63⟩,⟨61,84,74,78,73,69,67,76,72,70,68,75,87,71,86,90⟩,⟨66,81,79,77,95,82,80,92,88,83,98,85,97,93,91,89⟩,⟨96,94,19,20,10,0,1,2,3,4,5,9,7,30,6,32⟩,⟨8,12,13,14,15,16,17,21,22,31,18,11,23,24,25,26⟩,⟨27,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 6)
    (by decide) (by decide)

private lemma fin_wordS1_3_13 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 13))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 13))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 13) :=
  alt_le_of_certS1_allS (k := 3) (t := 13) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,11,2,6,1,18,9,7,5,12,10,8,15,0,14,31⟩,⟨13,17,21,19,4,24,22,20,27,25,23,30,38,29,33,28⟩,⟨16,36,34,32,26,37,35,39,40,41,45,56,44,48,43,47⟩,⟨51,46,50,64,49,53,57,55,69,60,42,59,63,58,62,76⟩,⟨61,52,66,67,68,72,54,71,75,70,74,65,73,77,78,79⟩,⟨80,84,95,83,87,82,86,90,85,89,103,88,92,96,94,108⟩,⟨99,81,98,102,97,101,115,100,91,105,106,107,111,93,110,114⟩,⟨109,113,104,112,116,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨13,4,2,0,20,8,3,7,11,6,10,1,9,16,14,12⟩,⟨32,17,5,19,23,18,22,26,21,25,36,24,31,29,27,15⟩,⟨35,30,34,38,33,37,28,39,40,41,58,46,44,42,49,47⟩,⟨45,52,50,48,65,53,70,55,43,54,61,59,57,64,62,60⟩,⟨51,75,66,67,68,56,73,71,69,76,74,72,63,77,78,79⟩,⟨80,97,85,83,81,88,86,84,91,89,87,104,92,109,94,82⟩,⟨93,100,98,96,103,101,99,90,114,105,106,107,95,112,110,108⟩,⟨115,113,111,102,116,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨36,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,1,38,75,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,58,56,54,61,59,57,64,62,60⟩,⟨67,65,63,70,68,66,73,71,69,76,74,72,40,77,114,82⟩,⟨80,78,85,83,81,88,86,84,91,89,87,94,92,90,97,95⟩,⟨93,100,98,96,103,101,99,106,104,102,109,107,105,112,110,108⟩,⟨115,113,111,79,116,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨3,37,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,0,34,38,42,76,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,57,52,56,60,55,59,63,58,62,66⟩,⟨61,65,69,64,68,72,67,71,75,70,74,39,73,77,81,115⟩,⟨80,84,79,83,87,82,86,90,85,89,93,88,92,96,91,95⟩,⟨99,94,98,102,97,101,105,100,104,108,103,107,111,106,110,114⟩,⟨109,113,78,112,116,0,0,0,0,0,0,0,0,0,0,0⟩])) [⟨26,11,2,3,7,5,6,4,8,9,10,1,12,0,14,18⟩,⟨19,17,31,16,20,21,22,23,24,25,36,27,38,29,30,34⟩,⟨32,33,15,35,13,37,28,58,63,41,39,56,44,45,46,47⟩,⟨48,49,50,70,55,53,64,52,43,57,42,59,60,61,62,76⟩,⟨67,75,69,51,68,66,54,71,72,73,74,65,40,77,97,102⟩,⟨80,78,95,83,84,85,86,87,88,89,109,94,92,103,91,82⟩,⟨96,81,98,99,100,101,115,106,114,108,90,107,105,93,110,111⟩,⟨112,113,104,79,116,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨13,11,2,3,7,5,6,4,8,9,10,1,12,36,14,34⟩,⟨19,17,15,16,20,21,22,23,24,25,0,27,38,29,30,18⟩,⟨32,33,31,35,26,37,28,42,76,41,58,56,44,45,46,47⟩,⟨48,49,50,67,55,53,70,52,43,57,39,59,60,61,62,40⟩,⟨54,75,69,64,68,66,51,71,72,73,74,65,63,77,81,115⟩,⟨80,97,95,83,84,85,86,87,88,89,106,94,92,109,91,82⟩,⟨96,78,98,99,100,101,79,93,114,108,103,107,105,90,110,111⟩,⟨112,113,104,102,116,0,0,0,0,0,0,0,0,0,0,0⟩]) 4)
    (by decide) (by decide)

private lemma fin_wordS1_3_14 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 14))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 14))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 14) :=
  alt_le_of_certS1_allS (k := 3) (t := 14) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨0,1,2,6,4,19,9,7,5,12,10,8,26,13,11,15⟩,⟨16,17,21,33,3,24,22,20,27,25,23,41,14,29,30,31⟩,⟨32,36,34,18,39,37,35,28,40,38,42,43,44,48,46,61⟩,⟨51,49,47,54,52,50,68,55,53,57,58,59,63,75,45,66⟩,⟨64,62,69,67,65,83,56,71,72,73,74,78,76,60,81,79⟩,⟨77,70,82,80,87,85,97,90,102,89,93,88,92,96,91,95⟩,⟨99,94,84,116,100,98,105,86,104,108,103,107,111,106,110,114⟩,⟨109,124,117,115,113,120,101,119,123,118,122,112,121,125,0,0⟩] [⟨0,1,2,20,4,8,3,7,11,6,10,14,9,13,28,15⟩,⟨16,17,35,5,23,18,22,26,21,25,12,24,39,29,30,31⟩,⟨32,19,34,38,33,37,41,36,40,27,42,43,44,62,46,50⟩,⟨45,49,53,48,52,56,51,55,70,57,58,59,77,47,65,60⟩,⟨64,68,63,67,54,66,81,71,72,73,74,61,76,80,75,79⟩,⟨83,78,82,69,98,85,103,84,91,89,87,94,92,90,97,95⟩,⟨93,86,101,96,100,118,88,106,104,102,109,107,105,112,110,108⟩,⟨123,116,111,115,99,114,121,119,117,124,122,120,113,125,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨39,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,2,81,43,47,42,46,50⟩,⟨45,49,53,48,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,68,63,67,71,66,70,74,69,73,77,72,76,80,75,79⟩,⟨83,78,82,44,123,85,89,84,88,92,87,91,95,90,94,98⟩,⟨93,97,101,96,100,104,99,103,107,102,106,110,105,109,113,108⟩,⟨112,116,111,115,119,114,118,122,117,121,125,120,124,86,0,0⟩] [⟨3,1,41,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,0,40,38,45,43,83,48,46,44⟩,⟨51,49,47,54,52,50,57,55,53,60,58,56,63,61,59,66⟩,⟨64,62,69,67,65,72,70,68,75,73,71,78,76,74,81,79⟩,⟨77,42,82,80,87,85,125,90,88,86,93,91,89,96,94,92⟩,⟨99,97,95,102,100,98,105,103,101,108,106,104,111,109,107,114⟩,⟨112,110,117,115,113,120,118,116,123,121,119,84,124,122,0,0⟩])) [⟨20,1,27,0,4,19,6,7,8,9,10,11,26,13,17,35⟩,⟨16,14,15,5,3,21,22,23,24,25,29,41,39,12,33,31⟩,⟨32,30,34,18,36,37,38,28,40,2,62,43,69,42,46,61⟩,⟨48,49,50,51,52,53,68,55,59,77,58,56,57,47,45,63⟩,⟨64,65,66,67,71,83,81,54,75,73,74,72,76,60,78,79⟩,⟨80,70,82,44,112,85,97,87,88,86,90,91,92,93,94,95⟩,⟨96,89,84,102,100,104,116,103,101,105,106,107,108,109,110,111⟩,⟨123,124,114,115,119,117,118,99,120,121,122,98,113,125,0,0⟩] [⟨3,1,41,20,4,19,6,7,8,9,10,11,29,13,17,18⟩,⟨16,14,35,5,0,21,22,23,24,25,12,2,39,26,33,31⟩,⟨32,30,34,15,36,37,38,28,40,27,45,43,83,62,46,61⟩,⟨48,49,50,51,52,53,71,55,59,60,58,56,77,47,42,63⟩,⟨64,65,66,67,54,44,81,68,75,73,74,72,76,57,78,79⟩,⟨80,70,82,69,98,85,89,87,88,97,90,91,92,93,94,95⟩,⟨96,86,123,119,100,104,99,103,101,105,106,107,108,109,110,111⟩,⟨84,124,114,115,102,117,118,116,120,121,122,112,113,125,0,0⟩]) 3)
    (by decide) (by decide)

private lemma fin_wordS1_3_16 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 16))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 16))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 16) :=
  alt_le_of_certS1_allS (k := 3) (t := 16) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,1,15,22,4,2,6,7,8,9,10,11,12,13,14,18⟩,⟨0,30,21,19,17,5,38,23,24,25,26,27,28,29,33,31⟩,⟨16,36,34,32,20,37,35,39,40,41,42,43,44,45,46,47⟩,⟨51,62,50,54,49,69,57,55,53,60,58,56,63,61,59,66⟩,⟨48,65,85,64,68,72,70,52,75,73,71,78,76,74,81,79⟩,⟨77,84,95,83,87,82,67,90,88,86,93,91,89,80,94,92⟩,⟨99,110,98,102,97,117,105,103,101,108,106,104,111,109,107,114⟩,⟨96,113,133,112,116,120,118,100,123,121,119,126,124,122,129,127⟩,⟨125,132,143,131,135,130,115,138,136,134,141,139,137,128,142,140⟩] [⟨16,1,5,0,4,21,6,7,8,9,10,11,12,13,14,2⟩,⟨32,20,15,19,36,18,3,23,24,25,26,27,28,29,17,31⟩,⟨35,30,34,38,33,37,22,39,40,41,42,43,44,45,46,47⟩,⟨64,52,50,48,71,56,51,55,59,54,58,62,57,61,49,60⟩,⟨67,65,63,86,68,53,70,74,69,73,77,72,76,80,75,79⟩,⟨93,78,85,83,81,66,89,84,88,92,87,91,95,90,94,82⟩,⟨112,100,98,96,119,104,99,103,107,102,106,110,105,109,97,108⟩,⟨115,113,111,134,116,101,118,122,117,121,125,120,124,128,123,127⟩,⟨141,126,133,131,129,114,137,132,136,140,135,139,143,138,142,130⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨45,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,1,47⟩,⟨93,52,50,48,55,53,51,58,56,54,61,59,57,64,62,60⟩,⟨67,65,63,70,68,66,73,71,69,76,74,72,79,77,75,82⟩,⟨80,78,85,83,81,88,86,84,91,89,87,94,92,90,49,95⟩,⟨141,100,98,96,103,101,99,106,104,102,109,107,105,112,110,108⟩,⟨115,113,111,118,116,114,121,119,117,124,122,120,127,125,123,130⟩,⟨128,126,133,131,129,136,134,132,139,137,135,142,140,138,97,143⟩] [⟨3,46,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,0,43,47⟩,⟨51,94,50,54,49,53,57,52,56,60,55,59,63,58,62,66⟩,⟨61,65,69,64,68,72,67,71,75,70,74,78,73,77,81,76⟩,⟨80,84,79,83,87,82,86,90,85,89,93,88,92,48,91,95⟩,⟨99,142,98,102,97,101,105,100,104,108,103,107,111,106,110,114⟩,⟨109,113,117,112,116,120,115,119,123,118,122,126,121,125,129,124⟩,⟨128,132,127,131,135,130,134,138,133,137,141,136,140,96,139,143⟩])) [⟨45,1,2,22,4,21,6,7,8,9,10,11,15,13,14,12⟩,⟨0,17,18,16,36,5,38,23,24,3,26,30,28,29,27,31⟩,⟨32,33,34,35,20,37,25,39,40,41,42,43,44,19,46,47⟩,⟨80,62,50,51,55,53,54,52,56,57,58,59,60,61,49,63⟩,⟨48,65,69,70,68,85,67,71,72,73,74,75,76,77,78,79⟩,⟨93,81,95,83,84,88,86,87,66,89,90,91,92,64,94,82⟩,⟨128,110,98,99,103,101,102,100,104,105,106,107,108,109,97,111⟩,⟨96,113,117,118,116,133,115,119,120,121,122,123,124,125,126,127⟩,⟨141,129,143,131,132,136,134,135,114,137,138,139,140,112,142,130⟩] [⟨16,1,2,25,4,21,6,7,8,9,10,11,15,13,14,12⟩,⟨19,17,18,45,36,5,3,23,24,38,26,30,28,29,27,31⟩,⟨32,33,34,35,20,37,22,39,40,41,42,43,44,0,46,47⟩,⟨64,62,50,51,55,53,54,52,56,57,58,59,60,61,49,63⟩,⟨93,65,88,70,68,66,67,71,72,73,74,75,76,77,78,79⟩,⟨48,81,95,83,84,69,86,87,85,89,90,91,92,80,94,82⟩,⟨112,110,98,99,103,101,102,100,104,105,106,107,108,109,97,111⟩,⟨141,113,136,118,116,114,115,119,120,121,122,123,124,125,126,127⟩,⟨96,129,143,131,132,117,134,135,133,137,138,139,140,128,142,130⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordS1_3_17 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 17))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 17))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 17) :=
  alt_le_of_certS1_allS (k := 3) (t := 17) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,15,2,23,1,5,6,7,8,9,10,11,12,13,14,18⟩,⟨16,0,21,33,20,4,19,40,24,25,26,27,28,29,30,31⟩,⟨32,36,17,35,39,34,38,22,37,41,42,43,44,45,46,47⟩,⟨48,49,50,54,66,53,74,52,56,57,58,59,60,61,62,63⟩,⟨64,65,69,67,51,72,84,71,55,70,91,75,76,77,78,79⟩,⟨80,81,82,83,87,68,86,90,85,89,73,88,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,108,106,124,111,109,107,114⟩,⟨112,110,117,115,113,134,118,116,120,121,122,126,141,105,129,127⟩,⟨125,132,130,128,135,133,131,152,119,137,138,139,140,144,142,123⟩,⟨147,145,143,150,148,146,136,151,149,0,0,0,0,0,0,0⟩] [⟨17,4,2,0,21,5,6,7,8,9,10,11,12,13,14,1⟩,⟨16,34,15,22,20,18,39,3,24,25,26,27,28,29,30,31⟩,⟨32,19,37,35,33,40,38,36,23,41,42,43,44,45,46,47⟩,⟨48,49,50,68,55,53,51,72,56,57,58,59,60,61,62,63⟩,⟨64,65,52,67,85,66,73,71,69,90,54,75,76,77,78,79⟩,⟨80,81,82,83,70,88,86,84,91,89,87,74,92,93,94,95⟩,⟨96,97,98,99,100,101,102,103,104,125,106,110,105,109,113,108⟩,⟨112,116,111,115,119,114,118,136,120,121,122,143,107,128,123,127⟩,⟨131,126,130,134,129,133,117,132,150,137,138,139,140,124,142,146⟩,⟨141,145,149,144,148,152,147,151,135,0,0,0,0,0,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨48,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,2,99,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,68,63,67,71,66,70,74,69,73,77,72,76,80,75,79⟩,⟨83,78,82,86,81,85,89,84,88,92,87,91,95,90,94,98⟩,⟨93,97,101,96,100,53,150,103,107,102,106,110,105,109,113,108⟩,⟨112,116,111,115,119,114,118,122,117,121,125,120,124,128,123,127⟩,⟨131,126,130,134,129,133,137,132,136,140,135,139,143,138,142,146⟩,⟨141,145,149,144,148,152,147,151,104,0,0,0,0,0,0,0⟩] [⟨3,1,50,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨0,49,47,54,52,101,57,55,53,60,58,56,63,61,59,66⟩,⟨64,62,69,67,65,72,70,68,75,73,71,78,76,74,81,79⟩,⟨77,84,82,80,87,85,83,90,88,86,93,91,89,96,94,92⟩,⟨99,97,95,51,100,98,105,103,152,108,106,104,111,109,107,114⟩,⟨112,110,117,115,113,120,118,116,123,121,119,126,124,122,129,127⟩,⟨125,132,130,128,135,133,131,138,136,134,141,139,137,144,142,140⟩,⟨147,145,143,150,148,146,102,151,149,0,0,0,0,0,0,0⟩])) [⟨48,1,2,23,21,5,6,7,8,9,10,11,15,13,14,12⟩,⟨16,0,18,19,17,4,39,40,24,25,3,27,28,29,33,31⟩,⟨32,30,34,35,36,37,38,22,26,41,42,43,44,45,46,47⟩,⟨20,49,50,99,52,53,74,72,56,57,58,59,60,61,62,66⟩,⟨64,65,63,67,51,69,70,68,55,90,91,75,76,54,78,79⟩,⟨80,84,82,83,81,85,86,87,88,89,73,77,92,93,94,95⟩,⟨96,97,98,71,100,101,125,103,135,102,106,124,108,109,110,111⟩,⟨112,113,114,115,116,134,118,122,143,121,119,120,107,105,126,127⟩,⟨128,129,130,131,132,133,137,152,150,117,141,139,140,138,142,123⟩,⟨144,145,146,147,148,149,136,151,104,0,0,0,0,0,0,0⟩] [⟨17,1,2,26,21,5,6,7,8,9,10,11,15,13,14,12⟩,⟨16,20,18,19,48,4,39,3,24,25,40,27,28,29,33,31⟩,⟨32,30,34,35,36,37,38,22,23,41,42,43,44,45,46,47⟩,⟨0,49,50,68,52,53,77,72,56,57,58,59,60,61,62,66⟩,⟨64,65,63,67,71,69,70,99,55,90,54,75,76,91,78,79⟩,⟨80,84,82,83,81,85,86,87,88,89,73,74,92,93,94,95⟩,⟨96,97,98,51,100,101,105,103,152,125,106,124,108,109,110,111⟩,⟨112,113,114,115,116,137,118,122,123,121,119,143,107,102,126,127⟩,⟨128,129,130,131,132,133,117,104,150,134,141,139,140,138,142,120⟩,⟨144,145,146,147,148,149,136,151,135,0,0,0,0,0,0,0⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordS1_3_19 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 19))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 19))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 19) :=
  alt_le_of_certS1_allS (k := 3) (t := 19) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨0,1,2,3,4,5,9,26,8,12,7,11,15,10,14,18⟩,⟨13,17,37,16,20,21,22,23,27,25,45,30,6,29,33,28⟩,⟨32,36,31,35,55,34,19,39,40,41,42,43,44,48,24,47⟩,⟨51,46,50,54,49,53,38,52,56,60,58,75,82,61,59,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,78,57,93,81,79⟩,⟨77,62,101,83,84,85,86,87,88,89,90,91,92,96,94,76⟩,⟨99,97,95,80,100,98,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,117,115,132,139,118,116,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,135,114,150,138,136,134,119,158,140,141,142,143⟩,⟨144,145,146,147,148,149,153,151,133,156,154,152,137,157,155,159⟩,⟨160,161,162,163,164,165,166,167,168,169,170,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,28,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,38,20,21,22,23,46,25,7,24,31,29,27,34⟩,⟨32,30,37,35,33,18,54,39,40,41,42,43,44,26,49,47⟩,⟨45,52,50,48,55,53,51,36,56,76,58,62,57,61,81,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,59,95,80,75,79⟩,⟨99,78,60,83,84,85,86,87,88,89,90,91,92,77,94,98⟩,⟨93,97,101,96,100,82,102,103,104,105,106,107,108,109,110,111⟩,⟨112,113,133,115,119,114,118,138,120,121,122,123,124,125,126,127⟩,⟨128,129,130,131,116,152,137,132,136,156,135,117,140,141,142,143⟩,⟨144,145,146,147,148,149,134,151,155,150,154,158,153,157,139,159⟩,⟨160,161,162,163,164,165,166,167,168,169,170,0,0,0,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨54,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,1,56,111,61,59,57,64,62,60⟩,⟨67,65,63,70,68,66,73,71,69,76,74,72,79,77,75,82⟩,⟨80,78,85,83,81,88,86,84,91,89,87,94,92,90,97,95⟩,⟨93,100,98,96,103,101,99,106,104,102,109,107,105,112,110,108⟩,⟨58,113,168,118,116,114,121,119,117,124,122,120,127,125,123,130⟩,⟨128,126,133,131,129,136,134,132,139,137,135,142,140,138,145,143⟩,⟨141,148,146,144,151,149,147,154,152,150,157,155,153,160,158,156⟩,⟨163,161,159,166,164,162,169,167,165,115,170,0,0,0,0,0⟩] [⟨3,55,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,0,52,56,60,112,59,63,58,62,66⟩,⟨61,65,69,64,68,72,67,71,75,70,74,78,73,77,81,76⟩,⟨80,84,79,83,87,82,86,90,85,89,93,88,92,96,91,95⟩,⟨99,94,98,102,97,101,105,100,104,108,103,107,111,106,110,57⟩,⟨109,113,117,169,116,120,115,119,123,118,122,126,121,125,129,124⟩,⟨128,132,127,131,135,130,134,138,133,137,141,136,140,144,139,143⟩,⟨147,142,146,150,145,149,153,148,152,156,151,155,159,154,158,162⟩,⟨157,161,165,160,164,168,163,167,114,166,170,0,0,0,0,0⟩])) [⟨0,36,2,28,4,5,3,26,8,9,10,11,12,13,14,15⟩,⟨16,17,37,22,20,46,19,23,21,25,7,27,6,29,30,31⟩,⟨32,33,34,35,55,40,54,39,18,41,45,43,44,42,24,47⟩,⟨48,49,50,51,52,53,38,1,56,111,58,59,82,61,81,63⟩,⟨64,65,66,67,68,69,70,71,75,73,74,72,57,77,78,76⟩,⟨99,62,101,83,84,60,86,87,88,89,93,91,92,90,94,95⟩,⟨96,97,98,80,100,85,102,103,104,105,106,107,108,109,110,79⟩,⟨112,113,168,115,116,139,118,138,120,121,122,123,124,125,126,127⟩,⟨128,132,130,131,129,114,134,135,133,156,119,158,140,141,117,143⟩,⟨144,145,146,150,148,149,147,151,152,153,154,155,137,157,142,159⟩,⟨160,161,162,163,164,165,166,167,136,169,170,0,0,0,0,0⟩] [⟨0,55,2,6,4,5,28,26,8,9,10,11,12,13,14,15⟩,⟨16,17,40,22,20,24,19,23,46,25,7,27,3,29,30,31⟩,⟨32,33,34,35,1,18,54,39,37,41,45,43,44,42,21,47⟩,⟨48,49,50,51,52,53,38,36,56,76,58,59,85,61,81,63⟩,⟨64,65,66,67,68,69,70,71,75,73,74,72,79,77,78,111⟩,⟨99,62,60,83,84,101,86,87,88,89,93,91,92,90,94,95⟩,⟨96,97,98,80,100,82,102,103,104,105,106,107,108,109,110,57⟩,⟨112,113,133,115,116,142,118,138,120,121,122,123,124,125,126,127⟩,⟨128,132,130,131,129,136,134,135,168,156,119,117,140,141,158,143⟩,⟨144,145,146,150,148,149,147,151,152,153,154,155,137,157,139,159⟩,⟨160,161,162,163,164,165,166,167,114,169,170,0,0,0,0,0⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordS1_3_20 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 3 (3 ^ (s' + 1) * 20))) :
    alternatingGroup (Fin (3 * (3 ^ (s' + 1) * 20))) ≤ altShuffleGroup 3 (3 ^ (s' + 1) * 20) :=
  alt_le_of_certS1_allS (k := 3) (t := 20) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.u3 0 1 2)) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨3,1,19,6,4,2,9,27,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,0,24,22,20,47,25,23,30,5,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,58,45,43,41,48,46,44⟩,⟨51,26,50,54,49,53,57,52,56,40,55,59,63,61,79,66⟩,⟨64,62,69,87,68,72,67,71,75,70,74,78,73,77,81,76⟩,⟨60,84,82,80,107,85,83,90,65,89,93,88,92,96,91,95⟩,⟨99,94,98,102,97,118,105,103,101,108,106,104,111,86,110,114⟩,⟨109,113,117,112,116,100,115,119,123,138,122,146,121,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,141,139,120,144,159,143⟩,⟨124,142,166,147,148,149,150,151,152,153,154,155,156,157,158,162⟩,⟨140,161,165,160,164,145,163,167,168,169,170,171,172,173,174,175⟩,⟨176,177,178,179,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨20,1,5,0,4,28,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,2,23,18,22,26,21,25,49,7,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,57,44,39,43,47,42,46,24⟩,⟨45,52,50,48,55,53,51,58,56,54,41,59,80,61,65,60⟩,⟨64,88,63,70,68,66,73,71,69,76,74,72,79,77,75,62⟩,⟨83,78,82,86,81,85,109,67,91,89,87,94,92,90,97,95⟩,⟨93,100,98,96,117,104,99,103,107,102,106,84,105,112,110,108⟩,⟨115,113,111,118,116,114,101,119,140,124,122,120,144,125,126,127⟩,⟨128,129,130,131,132,133,134,135,136,137,121,139,160,138,145,143⟩,⟨141,165,123,147,148,149,150,151,152,153,154,155,156,157,158,142⟩,⟨163,161,159,166,164,162,146,167,168,169,170,171,172,173,174,175⟩,⟨176,177,178,179,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨57,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,53,48,52,56,51,55,59,54,58,2,117,61,65,60⟩,⟨64,68,63,67,71,66,70,74,69,73,77,72,76,80,75,79⟩,⟨83,78,82,86,81,85,89,84,88,92,87,91,95,90,94,98⟩,⟨93,97,101,96,100,104,99,103,107,102,106,110,105,109,113,108⟩,⟨112,116,111,115,119,114,118,62,177,121,125,120,124,128,123,127⟩,⟨131,126,130,134,129,133,137,132,136,140,135,139,143,138,142,146⟩,⟨141,145,149,144,148,152,147,151,155,150,154,158,153,157,161,156⟩,⟨160,164,159,163,167,162,166,170,165,169,173,168,172,176,171,175⟩,⟨179,174,178,122,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨3,1,59,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨51,49,47,54,52,50,57,55,53,0,58,56,63,61,119,66⟩,⟨64,62,69,67,65,72,70,68,75,73,71,78,76,74,81,79⟩,⟨77,84,82,80,87,85,83,90,88,86,93,91,89,96,94,92⟩,⟨99,97,95,102,100,98,105,103,101,108,106,104,111,109,107,114⟩,⟨112,110,117,115,113,60,118,116,123,121,179,126,124,122,129,127⟩,⟨125,132,130,128,135,133,131,138,136,134,141,139,137,144,142,140⟩,⟨147,145,143,150,148,146,153,151,149,156,154,152,159,157,155,162⟩,⟨160,158,165,163,161,168,166,164,171,169,167,174,172,170,177,175⟩,⟨173,120,178,176,0,0,0,0,0,0,0,0,0,0,0,0⟩])) [⟨40,1,19,3,4,8,6,7,5,9,10,11,12,13,14,15⟩,⟨16,17,18,2,0,21,22,23,27,25,29,47,28,26,30,31⟩,⟨32,33,34,35,36,37,38,39,57,58,42,43,44,45,46,50⟩,⟨48,49,24,51,52,53,54,55,56,20,41,59,100,61,79,63⟩,⟨64,68,66,67,65,69,70,71,72,73,74,75,76,77,78,62⟩,⟨60,81,82,83,87,85,89,107,88,86,90,91,92,93,94,95⟩,⟨96,97,98,99,117,118,102,103,104,105,106,110,108,109,84,111⟩,⟨112,113,114,115,116,80,101,119,177,121,122,146,144,125,126,127⟩,⟨128,129,130,131,132,133,134,138,136,137,135,139,120,141,142,140⟩,⟨124,165,166,147,148,123,150,151,152,153,154,155,159,157,158,156⟩,⟨160,161,162,163,164,145,149,167,168,169,170,171,172,173,174,175⟩,⟨176,143,178,179,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨20,1,19,3,4,8,6,7,5,9,10,11,12,13,14,15⟩,⟨16,17,18,2,57,21,22,23,50,25,29,24,28,26,30,31⟩,⟨32,33,34,35,36,37,38,39,0,58,42,43,44,45,46,27⟩,⟨48,49,47,51,52,53,54,55,56,40,41,59,80,61,79,63⟩,⟨64,68,66,67,65,69,70,71,72,73,74,75,76,77,78,62⟩,⟨117,81,82,83,110,85,89,84,88,86,90,91,92,93,94,95⟩,⟨96,97,98,99,60,118,102,103,104,105,106,87,108,109,107,111⟩,⟨112,113,114,115,116,100,101,119,140,121,122,149,144,125,126,127⟩,⟨128,129,130,131,132,133,134,138,136,137,135,139,143,141,142,177⟩,⟨124,165,123,147,148,166,150,151,152,153,154,155,159,157,158,156⟩,⟨160,161,162,163,164,145,146,167,168,169,170,171,172,173,174,175⟩,⟨176,120,178,179,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 2)
    (by decide) (by decide)

private lemma fin_wordS1_4_3 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 4 (4 ^ (s' + 1) * 3))) :
    alternatingGroup (Fin (4 * (4 ^ (s' + 1) * 3))) ≤ altShuffleGroup 4 (4 ^ (s' + 1) * 3) :=
  alt_le_of_certS1_allS (k := 4) (t := 3) (s' := s') (by decide) (by decide) h2
    (CertS1.pow (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.b3 0 1 2)) (CertS1.raw (FastWordS1.s3 0 1 2))) [⟨9,2,8,6,3,5,4,1,7,0,10,11,21,14,20,18⟩,⟨15,17,16,13,19,12,22,23,33,26,32,30,27,29,28,25⟩,⟨31,24,34,35,45,38,44,42,39,41,40,37,43,36,46,47⟩] [⟨9,7,1,4,6,5,3,8,2,0,10,11,21,19,13,16⟩,⟨18,17,15,20,14,12,22,23,33,31,25,28,30,29,27,32⟩,⟨26,24,34,35,45,43,37,40,42,41,39,44,38,36,46,47⟩]) (CertS1.raw (FastWordS1.u3 0 1 2))) [⟨4,10,7,13,5,1,31,3,19,0,2,11,16,22,8,25⟩,⟨6,17,43,15,20,12,14,23,38,34,9,30,18,29,33,27⟩,⟨32,24,26,35,36,37,21,39,40,41,42,28,44,45,46,47⟩] [⟨9,5,10,7,0,4,16,2,14,26,1,11,21,3,22,19⟩,⟨12,17,28,8,20,38,13,23,33,15,34,31,43,29,27,6⟩,⟨32,30,25,35,36,37,24,39,40,41,42,18,44,45,46,47⟩]) (CertS1.raw (FastWordS1.r3 0 1 2))) [⟨0,30,2,3,28,1,13,43,19,31,10,11,12,17,14,15⟩,⟨16,6,18,8,9,7,22,23,24,25,26,27,38,29,5,20⟩,⟨32,21,34,35,36,37,4,39,40,41,42,33,44,45,46,47⟩] [⟨0,5,2,3,38,30,17,21,19,20,10,11,12,6,14,15⟩,⟨16,13,18,8,31,33,22,23,24,25,26,27,4,29,1,9⟩,⟨32,43,34,35,36,37,28,39,40,41,42,7,44,45,46,47⟩]) 3)
    (by decide) (by decide)

private lemma fin_wordS1_5_2 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 5 (5 ^ (s' + 1) * 2))) :
    alternatingGroup (Fin (5 * (5 ^ (s' + 1) * 2))) ≤ altShuffleGroup 5 (5 ^ (s' + 1) * 2) :=
  alt_le_of_certS1_allS (k := 5) (t := 2) (s' := s') (by decide) (by decide) h2
    (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.tab (CertS1.comm (CertS1.raw (FastWordS1.r3 0 1 2)) (CertS1.raw (FastWordS1.u3 0 1 4))) [⟨10,1,12,3,14,5,16,7,18,9,20,11,22,13,24,15⟩,⟨26,17,28,19,31,21,33,23,35,25,37,27,39,29,0,30⟩,⟨2,32,4,34,6,36,8,38,40,41,42,43,44,45,46,47⟩,⟨48,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨30,1,32,3,34,5,36,7,38,9,0,11,2,13,4,15⟩,⟨6,17,8,19,10,21,12,23,14,25,16,27,18,29,31,20⟩,⟨33,22,35,24,37,26,39,28,40,41,42,43,44,45,46,47⟩,⟨48,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.b3 0 1 2))) [⟨0,30,12,3,4,5,16,36,8,9,10,1,22,13,14,15⟩,⟨26,7,18,19,20,11,33,23,24,25,37,17,28,29,32,2⟩,⟨21,31,6,27,35,34,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,11,31,3,4,5,34,17,8,9,10,21,2,13,14,15⟩,⟨6,27,18,19,20,32,12,23,24,25,16,35,28,29,1,33⟩,⟨30,22,37,36,7,26,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertS1.raw (FastWordS1.r3 0 1 2)))
    (by decide) (by decide)

private lemma fin_wordS1_6_2 (s' : ℕ)
    (h2 : IsTwoTrans (altShuffleGroup 6 (6 ^ (s' + 1) * 2))) :
    alternatingGroup (Fin (6 * (6 ^ (s' + 1) * 2))) ≤ altShuffleGroup 6 (6 ^ (s' + 1) * 2) :=
  alt_le_of_fastWordS1_allS (k := 6) (t := 2) (s' := s') (by decide) (by decide) h2
    (FastWordS1.pow (FastWordS1.mul (FastWordS1.b3 0 1 2) (FastWordS1.u3 0 1 3)) 6)
    (by decide) (by decide)


/-! #### 4c. Residual `k = 3` finite decks (`s = 0` and `(3, 6)`) -/

private lemma fin_k3_2
    (h2 : IsTwoTrans (altShuffleGroup 3 2)) :
    alternatingGroup (Fin (3 * 2)) ≤ altShuffleGroup 3 2 :=
  alt_le_of_fastWordSig (n := 2) (by decide) h2
    (FastWordSig.pow (FastWordSig.mul FastWordSig.sig FastWordSig.rho) 2)
    (by decide)

private lemma fin_k3_4
    (h2 : IsTwoTrans (altShuffleGroup 3 4)) :
    alternatingGroup (Fin (3 * 4)) ≤ altShuffleGroup 3 4 :=
  alt_le_of_certSig (n := 4) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.mul (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.ud)) [⟨2,3,0,1,7,4,5,6,11,8,9,10,0,0,0,0⟩] [⟨2,3,0,1,5,6,7,4,9,10,11,8,0,0,0,0⟩]) (CertSig.raw FastWordSig.rho)) [⟨3,0,1,2,5,6,7,4,8,9,10,11,0,0,0,0⟩] [⟨1,2,3,0,7,4,5,6,8,9,10,11,0,0,0,0⟩]) (CertSig.tab (CertSig.inv (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.rho)) [⟨6,10,11,9,1,2,0,4,5,3,7,8,0,0,0,0⟩] [⟨6,4,5,9,7,8,0,10,11,3,1,2,0,0,0,0⟩])) [⟨6,4,5,9,7,8,0,10,11,3,1,2,0,0,0,0⟩] [⟨6,10,11,9,1,2,0,4,5,3,7,8,0,0,0,0⟩])) [⟨7,5,6,9,4,8,3,10,11,2,0,1,0,0,0,0⟩] [⟨10,11,9,6,4,1,2,0,5,3,7,8,0,0,0,0⟩]) 4)
    (by decide)

private lemma fin_k3_5
    (h2 : IsTwoTrans (altShuffleGroup 3 5)) :
    alternatingGroup (Fin (3 * 5)) ≤ altShuffleGroup 3 5 :=
  alt_le_of_certSig (n := 5) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.beta)) [⟨5,3,9,13,6,7,11,0,10,14,12,4,8,1,2,0⟩] [⟨7,13,14,1,11,0,4,5,12,2,8,6,10,3,9,0⟩]) (CertSig.raw FastWordSig.ud)) [⟨14,1,4,12,9,2,3,5,13,0,10,6,7,11,8,0⟩] [⟨9,1,5,6,2,7,11,12,14,4,10,13,3,8,0,0⟩]) (CertSig.raw FastWordSig.sig)) [⟨11,5,4,12,2,6,1,13,0,9,8,10,3,7,14,0⟩] [⟨8,6,4,12,2,1,5,13,10,9,11,0,3,7,14,0⟩]) 4)
    (by decide)

private lemma fin_k3_6
    (h2 : IsTwoTrans (altShuffleGroup 3 6)) :
    alternatingGroup (Fin (3 * 6)) ≤ altShuffleGroup 3 6 :=
  alt_le_of_certSig (n := 6) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.mul (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.beta)) [⟨5,3,4,8,6,7,2,0,1,14,12,13,17,15,16,11⟩,⟨9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨7,8,6,1,2,0,4,5,3,16,17,15,10,11,9,13⟩,⟨14,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.ud)) [⟨6,4,14,12,1,8,15,10,5,3,7,17,9,16,2,0⟩,⟨13,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨15,4,14,9,1,8,0,10,5,12,7,17,3,16,2,6⟩,⟨13,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.inv (CertSig.tab (CertSig.mul (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.ud)) [⟨10,11,6,7,8,9,16,17,12,13,14,15,4,5,0,1⟩,⟨2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨14,15,16,17,12,13,2,3,4,5,0,1,8,9,10,11⟩,⟨6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.raw (FastWordSig.inv FastWordSig.sig))) [⟨10,16,4,11,17,5,6,12,0,7,13,1,8,14,2,9⟩,⟨15,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨8,11,14,17,2,5,6,9,12,15,0,3,7,10,13,16⟩,⟨1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩])) [⟨8,11,14,17,2,5,6,9,12,15,0,3,7,10,13,16⟩,⟨1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨10,16,4,11,17,5,6,12,0,7,13,1,8,14,2,9⟩,⟨15,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩])) [⟨5,17,2,11,14,8,15,3,9,0,6,12,10,7,16,13⟩,⟨4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨9,17,2,7,16,0,10,13,5,8,12,3,11,15,4,6⟩,⟨14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 8)
    (by decide)

private lemma fin_k3_7
    (h2 : IsTwoTrans (altShuffleGroup 3 7)) :
    alternatingGroup (Fin (3 * 7)) ≤ altShuffleGroup 3 7 :=
  alt_le_of_certSig (n := 7) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,19,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,0,16,20,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨18,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,1,20,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.ud)) [⟨1,7,2,6,14,19,9,4,15,3,10,11,12,13,0,5⟩,⟨16,17,8,18,20,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨14,0,2,9,7,15,3,1,18,6,10,11,12,13,4,8⟩,⟨16,17,19,5,20,0,0,0,0,0,0,0,0,0,0,0⟩]) 5)
    (by decide)

private lemma fin_k3_8
    (h2 : IsTwoTrans (altShuffleGroup 3 8)) :
    alternatingGroup (Fin (3 * 8)) ≤ altShuffleGroup 3 8 :=
  alt_le_of_certSig (n := 8) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨8,1,13,15,7,5,3,2,11,6,10,0,9,16,14,12⟩,⟨4,17,18,19,20,21,22,23,0,0,0,0,0,0,0,0⟩] [⟨11,1,7,6,16,5,9,4,0,12,10,8,15,2,14,3⟩,⟨13,17,18,19,20,21,22,23,0,0,0,0,0,0,0,0⟩]) 5)
    (by decide)

private lemma fin_k3_10
    (h2 : IsTwoTrans (altShuffleGroup 3 10)) :
    alternatingGroup (Fin (3 * 10)) ≤ altShuffleGroup 3 10 :=
  alt_le_of_certSig (n := 10) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.ud)) [⟨6,7,8,9,0,1,2,3,4,5,17,18,19,10,11,12⟩,⟨13,14,15,16,27,28,29,20,21,22,23,24,25,26,0,0⟩] [⟨4,5,6,7,8,9,0,1,2,3,13,14,15,16,17,18⟩,⟨19,10,11,12,23,24,25,26,27,28,29,20,21,22,0,0⟩]) (CertSig.raw FastWordSig.beta)) [⟨3,1,9,17,4,2,6,7,8,19,0,11,12,13,14,18⟩,⟨16,27,28,5,10,21,22,23,24,25,26,20,15,29,0,0⟩] [⟨10,1,5,0,4,19,6,7,8,2,20,11,12,13,14,28⟩,⟨16,3,15,9,27,21,22,23,24,25,26,17,18,29,0,0⟩]) 6)
    (by decide)

private lemma fin_k3_11
    (h2 : IsTwoTrans (altShuffleGroup 3 11)) :
    alternatingGroup (Fin (3 * 11)) ≤ altShuffleGroup 3 11 :=
  alt_le_of_certSig (n := 11) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.ud)) [⟨29,30,31,32,22,23,24,25,26,27,28,7,8,9,10,0⟩,⟨1,2,3,4,5,6,19,20,21,11,12,13,14,15,16,17⟩,⟨18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨15,16,17,18,19,20,21,11,12,13,14,25,26,27,28,29⟩,⟨30,31,32,22,23,24,4,5,6,7,8,9,10,0,1,2⟩,⟨3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.beta)) [⟨0,1,2,3,4,5,9,19,27,12,10,8,15,21,14,18⟩,⟨13,17,6,16,20,32,11,23,24,25,26,30,28,7,22,31⟩,⟨29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,18,29,11,6,10,22,9,16,14,12⟩,⟨19,17,15,7,20,13,30,23,24,25,26,8,28,32,27,31⟩,⟨21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) 5)
    (by decide)

private lemma fin_k3_13
    (h2 : IsTwoTrans (altShuffleGroup 3 13)) :
    alternatingGroup (Fin (3 * 13)) ≤ altShuffleGroup 3 13 :=
  alt_le_of_certSig (n := 13) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨13,1,5,0,4,27,6,7,8,9,10,11,2,16,14,12⟩,⟨32,20,15,19,23,18,22,26,21,25,36,24,3,29,17,31⟩,⟨35,30,34,38,33,37,28,0,0,0,0,0,0,0,0,0⟩] [⟨3,1,12,28,4,2,6,7,8,9,10,11,15,0,14,18⟩,⟨13,30,21,19,17,24,22,20,27,25,23,5,38,29,33,31⟩,⟨16,36,34,32,26,37,35,0,0,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.rho)) [⟨33,15,2,0,7,27,29,10,8,6,13,11,9,32,14,25⟩,⟨5,20,12,19,23,18,22,26,21,3,16,24,31,36,4,34⟩,⟨35,17,37,38,30,1,28,0,0,0,0,0,0,0,0,0⟩] [⟨3,37,2,25,30,16,9,4,8,12,7,11,18,10,14,1⟩,⟨26,33,21,19,17,24,22,20,27,15,23,5,38,6,36,28⟩,⟨13,0,31,32,29,34,35,0,0,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨13,1,5,0,4,27,6,7,8,9,10,11,2,16,14,12⟩,⟨32,20,15,19,23,18,22,26,21,25,36,24,3,29,17,31⟩,⟨35,30,34,38,33,37,28,0,0,0,0,0,0,0,0,0⟩] [⟨3,1,12,28,4,2,6,7,8,9,10,11,15,0,14,18⟩,⟨13,30,21,19,17,24,22,20,27,25,23,5,38,29,33,31⟩,⟨16,36,34,32,26,37,35,0,0,0,0,0,0,0,0,0⟩])) [⟨3,1,25,31,20,27,6,7,8,2,10,11,15,33,14,12⟩,⟨13,17,18,19,4,21,22,23,24,9,26,35,28,29,32,0⟩,⟨30,36,34,5,16,37,38,0,0,0,0,0,0,0,0,0⟩] [⟨31,1,9,0,20,35,6,7,8,25,10,11,15,16,14,12⟩,⟨36,17,18,19,4,21,22,23,24,2,26,5,28,29,32,3⟩,⟨30,13,34,27,33,37,38,0,0,0,0,0,0,0,0,0⟩]) 4)
    (by decide)

private lemma fin_k3_14
    (h2 : IsTwoTrans (altShuffleGroup 3 14)) :
    alternatingGroup (Fin (3 * 14)) ≤ altShuffleGroup 3 14 :=
  alt_le_of_certSig (n := 14) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,1,41,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,0,40,38,0,0,0,0,0,0⟩] [⟨39,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,2,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.ud)) [⟨6,15,41,17,1,5,33,7,8,9,10,3,12,13,11,21⟩,⟨30,14,34,19,20,4,22,23,24,25,18,27,28,2,38,31⟩,⟨16,36,37,29,39,40,32,0,26,35,0,0,0,0,0,0⟩] [⟨39,4,29,11,21,5,0,7,8,9,10,14,12,13,17,1⟩,⟨32,3,26,19,20,15,22,23,24,25,40,27,28,35,16,31⟩,⟨38,6,18,41,33,34,30,36,37,2,0,0,0,0,0,0⟩]) 4)
    (by decide)

private lemma fin_k3_16
    (h2 : IsTwoTrans (altShuffleGroup 3 16)) :
    alternatingGroup (Fin (3 * 16)) ≤ altShuffleGroup 3 16 :=
  alt_le_of_certSig (n := 16) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨0,1,2,3,4,5,37,10,8,6,13,11,9,16,14,12⟩,⟨32,20,15,19,36,21,22,23,24,25,26,27,28,29,17,31⟩,⟨35,30,34,7,33,18,38,39,40,41,42,43,44,45,46,47⟩] [⟨0,1,2,3,4,5,9,35,8,12,7,11,15,10,14,18⟩,⟨13,30,37,19,17,21,22,23,24,25,26,27,28,29,33,31⟩,⟨16,36,34,32,20,6,38,39,40,41,42,43,44,45,46,47⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,46,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,0,43,47⟩] [⟨45,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,1,47⟩])) [⟨0,1,2,3,7,5,37,4,8,9,10,11,12,13,14,15⟩,⟨32,30,21,19,20,34,22,23,24,25,26,27,28,29,17,31⟩,⟨16,33,6,35,39,18,38,36,40,41,42,43,44,45,46,47⟩] [⟨0,1,2,3,7,5,34,4,8,9,10,11,12,13,14,15⟩,⟨32,30,37,19,20,18,22,23,24,25,26,27,28,29,17,31⟩,⟨16,33,21,35,39,6,38,36,40,41,42,43,44,45,46,47⟩]) 2)
    (by decide)

private lemma fin_k3_17
    (h2 : IsTwoTrans (altShuffleGroup 3 17)) :
    alternatingGroup (Fin (3 * 17)) ≤ altShuffleGroup 3 17 :=
  alt_le_of_certSig (n := 17) (by decide) h2
    (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨17,1,5,0,4,25,36,10,8,6,13,11,9,16,14,12⟩,⟨2,20,15,19,23,18,22,3,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,7,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨3,1,16,23,4,2,9,37,8,12,7,11,15,10,14,18⟩,⟨13,0,21,19,17,24,22,20,27,5,26,30,25,29,33,28⟩,⟨32,36,31,35,6,34,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,1,50,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨0,49,47,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨48,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,2,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]))
    (by decide)

private lemma fin_k3_19
    (h2 : IsTwoTrans (altShuffleGroup 3 19)) :
    alternatingGroup (Fin (3 * 19)) ≤ altShuffleGroup 3 19 :=
  alt_le_of_certSig (n := 19) (by decide) h2
    (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.sig) (CertSig.raw FastWordSig.rho)) [⟨36,40,41,39,43,44,42,46,47,45,49,50,48,52,53,51⟩,⟨55,56,54,1,2,0,4,5,3,7,8,6,10,11,9,13⟩,⟨14,12,16,17,15,19,20,18,22,23,21,25,26,24,28,29⟩,⟨27,31,32,30,34,35,33,37,38,0,0,0,0,0,0,0⟩] [⟨21,19,20,24,22,23,27,25,26,30,28,29,33,31,32,36⟩,⟨34,35,39,37,38,42,40,41,45,43,44,48,46,47,51,49⟩,⟨50,54,52,53,0,55,56,3,1,2,6,4,5,9,7,8⟩,⟨12,10,11,15,13,14,18,16,17,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.rho)) [⟨54,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,1,56,0,0,0,0,0,0,0⟩] [⟨3,55,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,0,52,56,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.ud)) [⟨18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14⟩,⟨15,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32⟩,⟨33,34,35,36,37,19,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,0,0,0,0,0,0⟩] [⟨1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16⟩,⟨17,18,0,37,19,20,21,22,23,24,25,26,27,28,29,30⟩,⟨31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,0,0,0,0,0,0⟩]) (CertSig.raw FastWordSig.beta)) [⟨3,1,18,6,4,2,9,7,5,12,10,8,15,13,11,20⟩,⟨16,14,21,0,38,24,17,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,37,34,19,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,0,0,0,0,0,0⟩] [⟨19,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,22,2,38,15,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,36,20,39,40,41,42,43,44,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,0,0,0,0,0,0⟩]))
    (by decide)

private lemma fin_k3_20
    (h2 : IsTwoTrans (altShuffleGroup 3 20)) :
    alternatingGroup (Fin (3 * 20)) ≤ altShuffleGroup 3 20 :=
  alt_le_of_certSig (n := 20) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨0,1,2,3,4,5,29,46,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,40,21,22,23,24,25,26,7,28,32,27,31⟩,⟨35,30,34,38,33,37,18,36,57,44,39,43,8,42,49,47⟩,⟨45,52,50,48,55,53,51,58,56,54,41,59,0,0,0,0⟩] [⟨0,1,2,3,4,5,9,27,44,12,10,8,15,13,11,18⟩,⟨16,14,38,19,17,21,22,23,24,25,26,30,28,6,33,31⟩,⟨29,36,34,32,39,37,35,42,20,58,45,43,41,48,7,47⟩,⟨51,46,50,54,49,53,57,52,56,40,55,59,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,1,59,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨51,49,47,54,52,50,57,55,53,0,58,56,0,0,0,0⟩] [⟨57,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,53,48,52,56,51,55,59,54,58,2,0,0,0,0⟩])) [⟨57,1,2,3,4,44,29,27,5,9,10,11,12,13,14,15⟩,⟨16,17,21,19,40,38,22,23,24,25,6,7,28,26,30,31⟩,⟨32,33,34,35,36,37,41,39,20,18,42,43,8,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,58,59,0,0,0,0⟩] [⟨57,1,2,3,4,8,26,27,44,9,10,11,12,13,14,15⟩,⟨16,17,41,19,40,18,22,23,24,25,29,7,28,6,30,31⟩,⟨32,33,34,35,36,37,21,39,20,38,42,43,5,45,46,47⟩,⟨48,49,50,51,52,53,54,55,56,0,58,59,0,0,0,0⟩]) 2)
    (by decide)

private lemma fin_k3_22
    (h2 : IsTwoTrans (altShuffleGroup 3 22)) :
    alternatingGroup (Fin (3 * 22)) ≤ altShuffleGroup 3 22 :=
  alt_le_of_certSig (n := 22) (by decide) h2
    (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨22,1,5,0,4,8,3,7,48,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,2,25,23,21,28,26,24,53,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,63,42,49,47⟩,⟨45,6,50,29,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨3,1,21,6,4,2,49,7,5,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,24,0,23,27,22,26,30,25,51,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,65,47⟩,⟨8,46,50,54,52,28,57,55,53,60,58,56,63,61,59,44⟩,⟨64,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,64,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,57,52,56,60,55,59,63,58,62,0⟩,⟨61,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨63,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,58,56,54,61,59,57,64,62,60⟩,⟨1,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩]))
    (by decide)

private lemma fin_k3_23
    (h2 : IsTwoTrans (altShuffleGroup 3 23)) :
    alternatingGroup (Fin (3 * 23)) ≤ altShuffleGroup 3 23 :=
  alt_le_of_certSig (n := 23) (by decide) h2
    (CertSig.pow (CertSig.tab (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨23,4,2,0,7,5,3,30,53,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,1,22,46,21,28,26,24,31,29,27,8⟩,⟨32,33,34,35,36,37,38,39,40,41,42,43,44,25,66,47⟩,⟨48,49,50,6,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,68,63,67,45,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨3,21,2,6,1,5,51,4,31,9,10,11,12,13,14,15⟩,⟨16,17,18,19,20,24,22,0,27,45,26,30,25,29,7,28⟩,⟨32,33,34,35,36,37,38,39,40,41,42,43,44,68,23,47⟩,⟨48,49,50,54,52,8,57,55,53,60,58,56,63,61,59,66⟩,⟨64,62,46,67,65,0,0,0,0,0,0,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,1,68,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨51,49,47,54,52,50,57,55,53,60,58,56,63,61,59,66⟩,⟨64,62,0,67,65,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨66,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,53,48,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,68,63,67,2,0,0,0,0,0,0,0,0,0,0,0⟩])) [⟨66,21,2,3,4,8,9,7,53,51,10,11,12,13,14,15⟩,⟨16,17,18,19,0,1,22,46,24,48,26,27,28,29,33,31⟩,⟨32,30,34,35,36,37,38,39,40,41,42,43,44,25,20,47⟩,⟨68,49,5,6,52,50,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,23,67,45,0,0,0,0,0,0,0,0,0,0,0⟩] [⟨20,21,2,3,4,50,51,7,5,6,10,11,12,13,14,15⟩,⟨16,17,18,19,46,1,22,66,24,45,26,27,28,29,33,31⟩,⟨32,30,34,35,36,37,38,39,40,41,42,43,44,68,23,47⟩,⟨25,49,53,9,52,8,54,55,56,57,58,59,60,61,62,63⟩,⟨64,65,0,67,48,0,0,0,0,0,0,0,0,0,0,0⟩]) 2)
    (by decide)

private lemma fin_k3_25
    (h2 : IsTwoTrans (altShuffleGroup 3 25)) :
    alternatingGroup (Fin (3 * 25)) ≤ altShuffleGroup 3 25 :=
  alt_le_of_certSig (n := 25) (by decide) h2
    (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨0,1,2,3,4,5,6,7,8,58,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,50,29,24,28,32,27,31⟩,⟨57,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47⟩,⟨26,49,53,48,52,56,51,55,10,54,30,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,0,0,0,0,0⟩] [⟨0,1,2,3,4,5,6,7,8,12,56,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,48,30,28,26,58,31⟩,⟨29,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47⟩,⟨51,49,25,54,52,50,57,55,53,32,9,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,0,0,0,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,73,2,6,1,5,9,4,8,12,7,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,26,30,25,29,33,28⟩,⟨32,36,31,35,39,34,38,42,37,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,57,52,56,60,55,59,63,58,62,66⟩,⟨61,65,69,64,68,72,67,71,0,70,74,0,0,0,0,0⟩] [⟨72,4,2,0,7,5,3,10,8,6,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,28,26,24,31,29,27,34⟩,⟨32,30,37,35,33,40,38,36,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,58,56,54,61,59,57,64,62,60⟩,⟨67,65,63,70,68,66,73,71,69,1,74,0,0,0,0,0⟩]))
    (by decide)

private lemma fin_k3_26
    (h2 : IsTwoTrans (altShuffleGroup 3 26)) :
    alternatingGroup (Fin (3 * 26)) ≤ altShuffleGroup 3 26 :=
  alt_le_of_certSig (n := 26) (by decide) h2
    (CertSig.comm (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.beta) (CertSig.raw FastWordSig.ud)) [⟨26,1,5,0,4,8,3,7,37,57,13,11,9,16,14,12⟩,⟨19,17,15,22,20,18,25,23,21,2,29,24,28,32,27,31⟩,⟨35,30,34,6,33,40,38,36,43,41,39,46,44,42,49,47⟩,⟨45,52,50,48,55,53,51,58,56,54,10,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,0,0⟩] [⟨3,1,25,6,4,2,35,7,5,12,58,11,15,10,14,18⟩,⟨13,17,21,16,20,24,19,23,27,22,0,30,28,26,33,31⟩,⟨29,36,34,32,39,8,38,42,37,41,45,40,44,48,43,47⟩,⟨51,46,50,54,49,53,57,52,56,9,55,59,60,61,62,63⟩,⟨64,65,66,67,68,69,70,71,72,73,74,75,76,77,0,0⟩]) (CertSig.tab (CertSig.comm (CertSig.raw FastWordSig.rho) (CertSig.raw FastWordSig.beta)) [⟨3,1,77,6,4,2,9,7,5,12,10,8,15,13,11,18⟩,⟨16,14,21,19,17,24,22,20,27,25,23,30,28,26,33,31⟩,⟨29,36,34,32,39,37,35,42,40,38,45,43,41,48,46,44⟩,⟨51,49,47,54,52,50,57,55,53,60,58,56,63,61,59,66⟩,⟨64,62,69,67,65,72,70,68,75,73,71,0,76,74,0,0⟩] [⟨75,1,5,0,4,8,3,7,11,6,10,14,9,13,17,12⟩,⟨16,20,15,19,23,18,22,26,21,25,29,24,28,32,27,31⟩,⟨35,30,34,38,33,37,41,36,40,44,39,43,47,42,46,50⟩,⟨45,49,53,48,52,56,51,55,59,54,58,62,57,61,65,60⟩,⟨64,68,63,67,71,66,70,74,69,73,77,72,76,2,0,0⟩]))
    (by decide)


/-! ### 5. Unified Master Theorem: `A_{kn} ≤ Sh(A_k, n)` for ALL non-power, non-affine `(k, n)` -/

theorem alt_le_altShuffleGroup_of_generic {k s t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hkt : ¬ (k ∣ t)) (hnot42 : ¬ (k = 4 ∧ t = 2)) :
    alternatingGroup (Fin (k * (k ^ s * t))) ≤ altShuffleGroup k (k ^ s * t) := by
  have hn1 : 1 ≤ k ^ s * t := Nat.mul_pos (pow_pos (by omega) s) (by omega)
  have hnpow : ¬ ∃ r : ℕ, k ^ s * t = k ^ r := by
    rintro ⟨r, hr⟩
    by_cases hrs : r ≤ s
    · have hle : k ^ r ≤ k ^ s := Nat.pow_le_pow_right (by omega) hrs
      have : k ^ s * 2 ≤ k ^ s * t := Nat.mul_le_mul_left _ ht
      have : 1 ≤ k ^ s := Nat.one_le_pow s k (by omega)
      nlinarith
    · have hgt : s + 1 ≤ r := by omega
      have hdvd : k ^ (s + 1) ∣ k ^ r := Nat.pow_dvd_pow k hgt
      rw [← hr, pow_succ] at hdvd
      exact hkt ((Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < k) s)).mp hdvd)
  have h2 : IsTwoTrans (altShuffleGroup k (k ^ s * t)) :=
    altShuffleGroup_isTwoTrans hk hn1 hnpow
  by_cases hk16 : 16 ≤ k
  · exact alt_le_of_k_ge_16 hk16 (by have := Nat.one_le_pow s k (by omega); nlinarith) h2
  · by_cases hk9 : 9 ≤ k
    · -- `9 ≤ k ≤ 15`:
      by_cases h2t : k ∣ 2 * t
      · -- `k = 2r` even (`r ∈ {5, 6, 7}`), `t = r * u` with `u` odd:
        have hk_even : 2 ∣ k := by
          obtain ⟨q, hq⟩ := h2t
          by_contra hodd
          have hcop : Nat.Coprime k 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
          exact hkt (hcop.dvd_of_dvd_mul_left ⟨q, hq⟩)
        obtain ⟨r, rfl⟩ := hk_even
        have hr5 : 5 ≤ r := by omega
        have hr7 : r ≤ 7 := by omega
        have hrt : r ∣ t := by
          obtain ⟨q, hq⟩ := h2t
          exact ⟨q, by linarith⟩
        obtain ⟨u, rfl⟩ := hrt
        have hu_odd : Odd u := by
          rw [Nat.odd_iff]
          by_contra hev
          have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
          obtain ⟨v, rfl⟩ := h2u
          exact hkt ⟨v, by ring⟩
        by_cases hu3 : 3 ≤ u
        · exact alt_le_of_even_k_ge_6_dvd_2t (by omega) hu3 hu_odd h2
        · have hu1 : u = 1 := by obtain ⟨j, hj⟩ := hu_odd; omega
          subst hu1; rw [mul_one] at h2 ⊢
          interval_cases r
          · exact fin_wordK_10_5 s h2
          · exact fin_wordK_12_6 s h2
          · exact fin_wordK_14_7 s h2
      · -- `¬ (k ∣ 2 * t)` and `9 ≤ k ≤ 15`:
        by_cases hbig : 3 ≤ k ^ s * t ∨ 12 ≤ k
        · exact alt_le_of_k_ge_9_not_dvd_2t hk9 ht h2t hbig h2
        · push Not at hbig
          have hk12 : k < 12 := hbig.2
          have hs0 : s = 0 := by
            by_contra hs
            have : k ≤ k ^ s := by
              obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
              rw [pow_succ']; have := Nat.one_le_pow s' k (by omega); nlinarith
            nlinarith
          have ht2 : t = 2 := by subst hs0; simp at hbig; omega
          subst hs0; subst ht2
          interval_cases k
          · exact fin_wordK_9_2 0 h2
          · exact fin_wordK_10_2 0 h2
          · exact fin_wordK_11_2 0 h2
    · -- `3 ≤ k ≤ 8`:
      interval_cases k
      · -- `k = 3`:
        have h2t : ¬ (3 ∣ 2 * t) := by
          intro h; exact hkt ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h)
        cases s with
        | zero =>
          by_cases ht27 : 27 ≤ t
          · exact alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t (by simp; omega) h2
          · change alternatingGroup (Fin (3 * (1 * t))) ≤ altShuffleGroup 3 (1 * t)
            rw [one_mul]
            replace h2 : IsTwoTrans (altShuffleGroup 3 t) := by
              change IsTwoTrans (altShuffleGroup 3 (1 * t)) at h2; rwa [one_mul] at h2
            interval_cases t
            · exact fin_k3_2 h2
            · exact absurd (by decide : 3 ∣ 3) hkt
            · exact fin_k3_4 h2
            · exact fin_k3_5 h2
            · exact absurd (by decide : 3 ∣ 6) hkt
            · exact fin_k3_7 h2
            · exact fin_k3_8 h2
            · exact absurd (by decide : 3 ∣ 9) hkt
            · exact fin_k3_10 h2
            · exact fin_k3_11 h2
            · exact absurd (by decide : 3 ∣ 12) hkt
            · exact fin_k3_13 h2
            · exact fin_k3_14 h2
            · exact absurd (by decide : 3 ∣ 15) hkt
            · exact fin_k3_16 h2
            · exact fin_k3_17 h2
            · exact absurd (by decide : 3 ∣ 18) hkt
            · exact fin_k3_19 h2
            · exact fin_k3_20 h2
            · exact absurd (by decide : 3 ∣ 21) hkt
            · exact fin_k3_22 h2
            · exact fin_k3_23 h2
            · exact absurd (by decide : 3 ∣ 24) hkt
            · exact fin_k3_25 h2
            · exact fin_k3_26 h2
        | succ s' =>
          by_cases ht22 : 22 ≤ t
          · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
            have h3p : 3 ≤ 3 ^ (s' + 1) := by
              rw [pow_succ']; have := Nat.one_le_pow s' 3 (by decide); nlinarith
            nlinarith
          · interval_cases t
            · cases s' with
              | zero => simpa using fin_k3_6 (by simpa using h2)
              | succ s'' => exact fin_wordS1_3_2_ge2 s'' h2
            · exact absurd (by decide : 3 ∣ 3) hkt
            · exact fin_wordS1_3_4 s' h2
            · exact fin_wordS1_3_5 s' h2
            · exact absurd (by decide : 3 ∣ 6) hkt
            · exact fin_wordS1_3_7 s' h2
            · exact fin_wordS1_3_8 s' h2
            · exact absurd (by decide : 3 ∣ 9) hkt
            · exact fin_wordS1_3_10 s' h2
            · exact fin_wordS1_3_11 s' h2
            · exact absurd (by decide : 3 ∣ 12) hkt
            · exact fin_wordS1_3_13 s' h2
            · exact fin_wordS1_3_14 s' h2
            · exact absurd (by decide : 3 ∣ 15) hkt
            · exact fin_wordS1_3_16 s' h2
            · exact fin_wordS1_3_17 s' h2
            · exact absurd (by decide : 3 ∣ 18) hkt
            · exact fin_wordS1_3_19 s' h2
            · exact fin_wordS1_3_20 s' h2
            · exact absurd (by decide : 3 ∣ 21) hkt
      · -- `k = 4`:
        by_cases h2t : 4 ∣ 2 * t
        · have h2_dvd : 2 ∣ t := by obtain ⟨q, hq⟩ := h2t; exact ⟨q, by omega⟩
          obtain ⟨u, rfl⟩ := h2_dvd
          have hu_odd : Odd u := by
            rw [Nat.odd_iff]; by_contra hev
            obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0)
            exact hkt ⟨v, by ring⟩
          have hu3 : 3 ≤ u := by
            have hu_ne1 : u ≠ 1 := fun h => hnot42 ⟨rfl, by omega⟩
            obtain ⟨j, hj⟩ := hu_odd; omega
          by_cases hu21 : 21 ≤ u
          · exact alt_le_of_k4_even_large_u hu21 hu_odd h2
          · interval_cases u
            · exact fin_wordK_4_6 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_10 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_14 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_18 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_22 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_26 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_30 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_34 s h2
            · exact absurd hu_odd (by decide)
            · exact fin_wordK_4_38 s h2
            · exact absurd hu_odd (by decide)
        · by_cases ht22 : 22 ≤ t
          · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
            have : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
            nlinarith
          · interval_cases t
            · exact absurd (by decide : 4 ∣ 2 * 2) h2t
            · cases s with
              | zero => exact fin_wordK_s0_4_3 h2
              | succ s' => exact fin_wordS1_4_3 s' h2
            · exact absurd (by decide : 4 ∣ 4) hkt
            · exact fin_wordK_4_5 s h2
            · exact absurd (by decide : 4 ∣ 2 * 6) h2t
            · exact fin_wordK_4_7 s h2
            · exact absurd (by decide : 4 ∣ 8) hkt
            · exact fin_wordK_4_9 s h2
            · exact absurd (by decide : 4 ∣ 2 * 10) h2t
            · exact fin_wordK_4_11 s h2
            · exact absurd (by decide : 4 ∣ 12) hkt
            · exact fin_wordK_4_13 s h2
            · exact absurd (by decide : 4 ∣ 2 * 14) h2t
            · exact fin_wordK_4_15 s h2
            · exact absurd (by decide : 4 ∣ 16) hkt
            · exact fin_wordK_4_17 s h2
            · exact absurd (by decide : 4 ∣ 2 * 18) h2t
            · exact fin_wordK_4_19 s h2
            · exact absurd (by decide : 4 ∣ 20) hkt
            · exact fin_wordK_4_21 s h2
      · -- `k = 5`:
        have h2t : ¬ (5 ∣ 2 * t) := by
          intro h; exact hkt ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h)
        by_cases ht19 : 19 ≤ t
        · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
          have : 1 ≤ 5 ^ s := Nat.one_le_pow s 5 (by decide)
          nlinarith
        · interval_cases t
          · cases s with
            | zero => exact fin_wordK_s0_5_2 h2
            | succ s' => exact fin_wordS1_5_2 s' h2
          · exact fin_wordK_5_3 s h2
          · exact fin_wordK_5_4 s h2
          · exact absurd (by decide : 5 ∣ 5) hkt
          · exact fin_wordK_5_6 s h2
          · exact fin_wordK_5_7 s h2
          · exact fin_wordK_5_8 s h2
          · exact fin_wordK_5_9 s h2
          · exact absurd (by decide : 5 ∣ 10) hkt
          · exact fin_wordK_5_11 s h2
          · exact fin_wordK_5_12 s h2
          · exact fin_wordK_5_13 s h2
          · exact fin_wordK_5_14 s h2
          · exact absurd (by decide : 5 ∣ 15) hkt
          · exact fin_wordK_5_16 s h2
          · exact fin_wordK_5_17 s h2
          · exact fin_wordK_5_18 s h2
      · -- `k = 6`:
        by_cases h2t : 6 ∣ 2 * t
        · have h3_dvd : 3 ∣ t := by obtain ⟨q, hq⟩ := h2t; exact ⟨q, by omega⟩
          obtain ⟨u, rfl⟩ := h3_dvd
          have hu_odd : Odd u := by
            rw [Nat.odd_iff]; by_contra hev
            obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0)
            exact hkt ⟨v, by ring⟩
          by_cases hu3 : 3 ≤ u
          · exact alt_le_of_even_k_ge_6_dvd_2t (r := 3) (by decide) hu3 hu_odd h2
          · have hu1 : u = 1 := by obtain ⟨j, hj⟩ := hu_odd; omega
            subst hu1; exact fin_wordK_6_3 s h2
        · by_cases ht18 : 18 ≤ t
          · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
            have : 1 ≤ 6 ^ s := Nat.one_le_pow s 6 (by decide)
            nlinarith
          · interval_cases t
            · cases s with
              | zero => exact fin_wordK_s0_6_2 h2
              | succ s' => exact fin_wordS1_6_2 s' h2
            · exact absurd (by decide : 6 ∣ 2 * 3) h2t
            · exact fin_wordK_6_4 s h2
            · exact fin_wordK_6_5 s h2
            · exact absurd (by decide : 6 ∣ 6) hkt
            · exact fin_wordK_6_7 s h2
            · exact fin_wordK_6_8 s h2
            · exact absurd (by decide : 6 ∣ 2 * 9) h2t
            · exact fin_wordK_6_10 s h2
            · exact fin_wordK_6_11 s h2
            · exact absurd (by decide : 6 ∣ 12) hkt
            · exact fin_wordK_6_13 s h2
            · exact fin_wordK_6_14 s h2
            · exact absurd (by decide : 6 ∣ 2 * 15) h2t
            · exact fin_wordK_6_16 s h2
            · exact fin_wordK_6_17 s h2
      · -- `k = 7`:
        have h2t : ¬ (7 ∣ 2 * t) := by
          intro h; exact hkt ((by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left h)
        by_cases ht16 : 16 ≤ t
        · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
          have : 1 ≤ 7 ^ s := Nat.one_le_pow s 7 (by decide)
          nlinarith
        · interval_cases t
          · exact fin_wordK_7_2 s h2
          · exact fin_wordK_7_3 s h2
          · exact fin_wordK_7_4 s h2
          · exact fin_wordK_7_5 s h2
          · exact fin_wordK_7_6 s h2
          · exact absurd (by decide : 7 ∣ 7) hkt
          · exact fin_wordK_7_8 s h2
          · exact fin_wordK_7_9 s h2
          · exact fin_wordK_7_10 s h2
          · exact fin_wordK_7_11 s h2
          · exact fin_wordK_7_12 s h2
          · exact fin_wordK_7_13 s h2
          · exact absurd (by decide : 7 ∣ 14) hkt
          · exact fin_wordK_7_15 s h2
      · -- `k = 8`:
        by_cases h2t : 8 ∣ 2 * t
        · have h4_dvd : 4 ∣ t := by obtain ⟨q, hq⟩ := h2t; exact ⟨q, by omega⟩
          obtain ⟨u, rfl⟩ := h4_dvd
          have hu_odd : Odd u := by
            rw [Nat.odd_iff]; by_contra hev
            obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0)
            exact hkt ⟨v, by ring⟩
          by_cases hu3 : 3 ≤ u
          · exact alt_le_of_even_k_ge_6_dvd_2t (r := 4) (by decide) hu3 hu_odd h2
          · have hu1 : u = 1 := by obtain ⟨j, hj⟩ := hu_odd; omega
            subst hu1; exact fin_wordK_8_4 s h2
        · by_cases ht15 : 15 ≤ t
          · refine alt_le_of_not_dvd_2t_large_t (by decide) (by omega) hkt h2t ?_ h2
            have : 1 ≤ 8 ^ s := Nat.one_le_pow s 8 (by decide)
            nlinarith
          · interval_cases t
            · exact fin_wordK_8_2 s h2
            · exact fin_wordK_8_3 s h2
            · exact absurd (by decide : 8 ∣ 2 * 4) h2t
            · exact fin_wordK_8_5 s h2
            · exact fin_wordK_8_6 s h2
            · exact fin_wordK_8_7 s h2
            · exact absurd (by decide : 8 ∣ 8) hkt
            · exact fin_wordK_8_9 s h2
            · exact fin_wordK_8_10 s h2
            · exact fin_wordK_8_11 s h2
            · exact absurd (by decide : 8 ∣ 2 * 12) h2t
            · exact fin_wordK_8_13 s h2
            · exact fin_wordK_8_14 s h2

end FiniteCases

end XiaZhang2304
