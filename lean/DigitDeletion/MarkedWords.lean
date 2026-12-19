import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 2: the arithmetic of the marked-word construction (Lemma 2.1)

We formalize the finite arithmetic on which the proof of Lemma 2.1 rests.

* `pow_slot`: Euler's theorem places every slot of group `i` at a power `≡ p^i (mod r^{j+2})`.
* `slot_pos`, `slot_disjoint`, `slot_end_bounds`: the slot layout and `L ≤ A ≤ (p-1)m(L+e)`.
* `string_value_modEq`: a string with `d_i` slots of group `i` filled by `B` has value
  `≡ B ∑ d_i p^i (mod r^{N+j+2})`.
* `strings_realize`: the strings realize every multiple of `r^N` modulo `r^{N+j+2}`.
* `next_word_tail`: the tail identity for `W_{j+1} = U + p^A W + p^{A+L} V`.
* `next_stage_targets`: the corrections `V` and `U` exist and are multiples of `r^N`.
* `growth`: `L_j ≥ 3^j L_0`, `2(L_j - ℓ_j) = L_j + L_0` (the first two estimates of (2.7)).
* `growth_log`: `max(L_j, r^{j+2}) ≤ (2Kr)^j (j+1)! max(L_0, r^2)` (third estimate of (2.7)).
* `width_ge`: the choice `L_0 = 10(C+1)(d+1)` gives `L_j - ℓ_j ≥ C(N_{j+1} + d)`.
-/

namespace DigitDeletion

open Finset

/-- **Euler's theorem on the slots.** If `pos ≡ i (mod φ(n))` with `pos ≥ i` and `(p, n) = 1`,
then `p^pos ≡ p^i (mod n)`. -/
theorem pow_slot {p n pos i t : ℕ} (hcop : Nat.Coprime p n) (hpos : pos = i + Nat.totient n * t) :
    p ^ pos ≡ p ^ i [MOD n] := by
  subst hpos
  have h := Nat.ModEq.pow_totient hcop
  calc p ^ (i + Nat.totient n * t) = p ^ i * (p ^ Nat.totient n) ^ t := by rw [pow_add, pow_mul]
    _ ≡ p ^ i * 1 ^ t [MOD n] := Nat.ModEq.mul_left _ (Nat.ModEq.pow t h)
    _ = p ^ i := by simp

/-- Slot `k = (p-1) i + v` starts at `k M + ⌊k/(p-1)⌋ = ((p-1) i + v) M + i`. -/
def slotPos (p M k : ℕ) : ℕ := k * M + k / (p - 1)

lemma slot_pos {p M i v : ℕ} (hp : 2 ≤ p) (hv : v < p - 1) :
    slotPos p M ((p - 1) * i + v) = ((p - 1) * i + v) * M + i := by
  unfold slotPos
  congr 1
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]

/-- Slot positions are congruent to their group index modulo `M`, hence modulo `e` when `e ∣ M`. -/
lemma slot_pos_eq {p M e i v : ℕ} (hp : 2 ≤ p) (hv : v < p - 1) (he : M = e * (M / e)) :
    slotPos p M ((p - 1) * i + v) = i + e * (((p - 1) * i + v) * (M / e)) := by
  rw [slot_pos hp hv]; nth_rewrite 1 [he]; ring

/-- Consecutive slots of length `L ≤ M` are disjoint and in increasing order. -/
lemma slot_disjoint {p M L k k' : ℕ} (hp : 2 ≤ p) (hLM : L ≤ M) (hk : k < k') :
    slotPos p M k + L ≤ slotPos p M k' := by
  unfold slotPos
  have h1 : k * M + L ≤ k' * M := by nlinarith
  have h2 : k / (p - 1) ≤ k' / (p - 1) := Nat.div_le_div_right hk.le
  omega

/-- The string length `A = slotPos((p-1)m - 1) + L` satisfies `L ≤ A ≤ (p-1)m(L+e)` when
`M = e ⌈L/e⌉`. -/
theorem slot_end_bounds {p m L e : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (he : 1 ≤ e) :
    let M := e * ((L + e - 1) / e)
    L ≤ slotPos p M ((p - 1) * m - 1) + L ∧
      slotPos p M ((p - 1) * m - 1) + L ≤ (p - 1) * m * (L + e) := by
  intro M
  refine ⟨Nat.le_add_left _ _, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, L + e = E + 1 := ⟨L + e - 1, by omega⟩
  have hM : M ≤ E := by
    have := Nat.div_mul_le_self (L + e - 1) e
    simp only [M]; rw [mul_comm]; omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, p - 1 = P + 1 := ⟨p - 2, by omega⟩
  have hK : (p - 1) * (m' + 1) - 1 = P + (P + 1) * m' := by rw [hP]; ring_nf; omega
  have hdiv : ((p - 1) * (m' + 1) - 1) / (p - 1) = m' := by
    rw [hK, hP, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  unfold slotPos
  rw [hdiv, hK, hP, hE]
  have h1 : (P + (P + 1) * m') * M ≤ (P + (P + 1) * m') * E := Nat.mul_le_mul_left _ hM
  nlinarith

/-- **Value of a string.** If `r^N ∣ B` and every filled slot position `pos` of group `i` satisfies
`p^pos ≡ p^i (mod r^{j+2})`, the value is `≡ B ∑ p^i (mod r^{N+j+2})`. -/
theorem string_value_modEq {p r N j B : ℕ} (hB : r ^ N ∣ B) {ι : Type*} (S : Finset ι)
    (pos grp : ι → ℕ) (hslot : ∀ s ∈ S, p ^ pos s ≡ p ^ grp s [MOD r ^ (j + 2)]) :
    ∑ s ∈ S, B * p ^ pos s ≡ B * ∑ s ∈ S, p ^ grp s [MOD r ^ (N + j + 2)] := by
  obtain ⟨B', rfl⟩ := hB
  rw [mul_sum]
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := S) (f := fun s => r ^ N * B' * p ^ grp s)]
  refine congrArg (· % _) (Finset.sum_congr rfl (fun s hs => ?_))
  have := Nat.ModEq.mul_left' (r ^ N) (Nat.ModEq.mul_left B' (hslot s hs))
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← add_assoc] at this
  exact this

/-- Base-`p` digits: `∑_{i<m} ⌊x/p^i⌋ mod p · p^i = x mod p^m`. -/
lemma sum_digits_eq (p x : ℕ) (m : ℕ) :
    ∑ i ∈ range m, (x / p ^ i % p) * p ^ i = x % p ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- **The strings realize every multiple of `r^N` modulo `r^{N+j+2}`.** If `B = r^N B'` with
`B' ≡ 1 (mod r)`, `(p, r) = 1` and `p^m ≥ r^{j+2}`, then for every `a` there are digits
`d_i ∈ [0, p)` (`i < m`) with `B ∑ d_i p^i ≡ r^N a (mod r^{N+j+2})`. -/
theorem strings_realize {p r N j m B' : ℕ} (hr : 1 < r) (hB' : B' % r = 1)
    (hm : r ^ (j + 2) ≤ p ^ m) (a : ℕ) :
    ∃ d : ℕ → ℕ, (∀ i, d i < p ∨ p = 0) ∧
      r ^ N * B' * ∑ i ∈ range m, d i * p ^ i ≡ r ^ N * a [MOD r ^ (N + j + 2)] := by
  set n := r ^ (j + 2)
  have hcop : Nat.Coprime B' n := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    show Nat.gcd r B' = 1
    rw [Nat.gcd_rec, hB', Nat.gcd_one_left]
  -- `x = a B'^{-1} mod n`
  haveI : NeZero n := ⟨by positivity⟩
  set u := ZMod.unitOfCoprime B' hcop
  set x := ((a : ZMod n) * (u⁻¹ : (ZMod n)ˣ)).val
  have hxlt : x < n := ZMod.val_lt _
  have hx : B' * x ≡ a [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [x, ZMod.natCast_val, ZMod.cast_id', id]
    rw [show (B' : ZMod n) = (u : ZMod n) from rfl]
    rw [mul_comm (a : ZMod n), ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨fun i => x / p ^ i % p, fun i => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos p with h | h
    · right; exact h
    · left; exact Nat.mod_lt _ h
  · rw [sum_digits_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le hxlt hm), mul_assoc, add_assoc, pow_add]
    exact Nat.ModEq.mul_left' _ hx

/-- **Tail identity.** For `U < p^A`, `W < p^L` and `ℓ ≤ L`,
`⌊(U + p^A W + p^{A+L} V) / p^{A+ℓ}⌋ = ⌊W / p^ℓ⌋ + p^{L-ℓ} V`. -/
theorem next_word_tail {p A L ℓ U W V : ℕ} (hp : 0 < p) (hU : U < p ^ A) (hW : W < p ^ L)
    (hℓ : ℓ ≤ L) :
    (U + p ^ A * W + p ^ (A + L) * V) / p ^ (A + ℓ) = W / p ^ ℓ + p ^ (L - ℓ) * V := by
  have hA : 0 < p ^ A := pow_pos hp A
  have hl : 0 < p ^ ℓ := pow_pos hp ℓ
  rw [pow_add p A ℓ, ← Nat.div_div_eq_div_mul,
    show U + p ^ A * W + p ^ (A + L) * V = U + p ^ A * (W + p ^ L * V) by rw [pow_add]; ring,
    Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hU, zero_add,
    show p ^ L = p ^ ℓ * p ^ (L - ℓ) by rw [← pow_add, Nat.add_sub_cancel' hℓ],
    mul_assoc, Nat.add_mul_div_left _ _ hl]

/-- **The next-stage corrections.** Suppose `r^N ∣ W`, `D ≡ t (mod r^N)` and the target `t'`
satisfies `t' ≡ t (mod r^N)`. For `(p, r) = 1` there are `V, U`, both multiples of `r^N`, with
`D + p^{L-ℓ} V ≡ t'` and `U + p^A W + p^{A+L} V ≡ 0 (mod r^{N'})`, for any `N' ≥ N`. -/
theorem next_stage_targets {p r N N' : ℕ} (hNN : N ≤ N') (hcop : Nat.Coprime p r)
    {W D t t' : ℤ} (hW : (r : ℤ) ^ N ∣ W) (hD : D ≡ t [ZMOD (r : ℤ) ^ N])
    (ht : t' ≡ t [ZMOD (r : ℤ) ^ N]) (A L ℓ : ℕ) :
    ∃ V U : ℤ, (r : ℤ) ^ N ∣ V ∧ (r : ℤ) ^ N ∣ U ∧
      D + (p : ℤ) ^ (L - ℓ) * V ≡ t' [ZMOD (r : ℤ) ^ N'] ∧
      U + (p : ℤ) ^ A * W + (p : ℤ) ^ (A + L) * V ≡ 0 [ZMOD (r : ℤ) ^ N'] := by
  -- an inverse `g` of `p^{L-ℓ}` modulo `r^{N'}`
  have hcop' : IsCoprime ((p : ℤ) ^ (L - ℓ)) ((r : ℤ) ^ N') :=
    (Nat.isCoprime_iff_coprime.2 hcop).pow
  obtain ⟨g, k, hg⟩ := hcop'
  set V := g * (t' - D)
  have hdiff : (r : ℤ) ^ N ∣ t' - D := (Int.ModEq.dvd (hD.trans ht.symm))
  have hV : (r : ℤ) ^ N ∣ V := Dvd.dvd.mul_left hdiff g
  refine ⟨V, -((p : ℤ) ^ A * W + (p : ℤ) ^ (A + L) * V), hV, ?_, ?_, ?_⟩
  · exact (Dvd.dvd.add (Dvd.dvd.mul_left hW _) (Dvd.dvd.mul_left hV _)).neg_right
  · -- `p^{L-ℓ} g = 1 - k r^{N'}`
    have : D + (p : ℤ) ^ (L - ℓ) * V = t' - (t' - D) * k * (r : ℤ) ^ N' := by
      simp only [V]; linear_combination (t' - D) * hg
    rw [this]
    exact (Int.modEq_iff_dvd.2 ⟨(t' - D) * k, by ring⟩)
  · rw [show -((p : ℤ) ^ A * W + (p : ℤ) ^ (A + L) * V) + (p : ℤ) ^ A * W +
      (p : ℤ) ^ (A + L) * V = 0 by ring]

/-- **Growth (2.7), first two estimates.** With `L_{j+1} = 2A_j + L_j`, `ℓ_{j+1} = A_j + ℓ_j`,
`ℓ_0 = 0` and `A_j ≥ L_j`: `L_j ≥ 3^j L_0` and `2(L_j - ℓ_j) = L_j + L_0`. -/
theorem growth (A L ℓ : ℕ → ℕ) (hL : ∀ j, L (j + 1) = 2 * A j + L j)
    (hℓ : ∀ j, ℓ (j + 1) = A j + ℓ j) (hℓ0 : ℓ 0 = 0) (hA : ∀ j, L j ≤ A j) (j : ℕ) :
    3 ^ j * L 0 ≤ L j ∧ ℓ j ≤ L j ∧ 2 * (L j - ℓ j) = L j + L 0 := by
  induction j with
  | zero => simp [hℓ0]; ring
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have := hA j
    rw [hL, hℓ, pow_succ]
    refine ⟨by nlinarith, by omega, by omega⟩

/-- **Growth (2.7), third estimate.** If `L_{j+1} ≤ K(j+2)(L_j + r^{j+2})` then
`max(L_j, r^{j+2}) ≤ (2Kr)^j (j+1)! max(L_0, r^2)`; in particular `log L_j = O(1 + j log(j+2))`. -/
theorem growth_log {K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r) (L : ℕ → ℕ)
    (hL : ∀ j, L (j + 1) ≤ K * (j + 2) * (L j + r ^ (j + 2))) (j : ℕ) :
    max (L j) (r ^ (j + 2)) ≤ (2 * K * r) ^ j * (j + 1).factorial * max (L 0) (r ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    set Mj := max (L j) (r ^ (j + 2))
    have hM1 : L j ≤ Mj := le_max_left _ _
    have hM2 : r ^ (j + 2) ≤ Mj := le_max_right _ _
    have hstep : max (L (j + 1)) (r ^ (j + 1 + 2)) ≤ 2 * K * r * (j + 2) * Mj := by
      apply max_le
      · calc L (j + 1) ≤ K * (j + 2) * (L j + r ^ (j + 2)) := hL j
          _ ≤ K * (j + 2) * (2 * Mj) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * K * r * (j + 2) * Mj := by
            have : K * (j + 2) * (2 * Mj) = 2 * K * 1 * (j + 2) * Mj := by ring
            rw [this]; gcongr
      · calc r ^ (j + 1 + 2) = r * r ^ (j + 2) := by ring
          _ ≤ r * Mj := Nat.mul_le_mul_left _ hM2
          _ ≤ 2 * K * r * (j + 2) * Mj := by
            have : r * Mj = 1 * 1 * r * 1 * Mj := by ring
            rw [this]; gcongr <;> omega
    calc max (L (j + 1)) (r ^ (j + 1 + 2)) ≤ 2 * K * r * (j + 2) * Mj := hstep
      _ ≤ 2 * K * r * (j + 2) * ((2 * K * r) ^ j * (j + 1).factorial * max (L 0) (r ^ 2)) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 * K * r) ^ (j + 1) * (j + 1 + 1).factorial * max (L 0) (r ^ 2) := by
          rw [Nat.factorial_succ (j + 1), pow_succ]; ring

lemma tri_le_three_pow (j : ℕ) : (j + 1) * (j + 2) / 2 ≤ 3 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    have h1 : (j + 1 + 1) * (j + 1 + 2) / 2 = (j + 1) * (j + 2) / 2 + (j + 2) := by
      have : (j + 1 + 1) * (j + 1 + 2) = (j + 1) * (j + 2) + 2 * (j + 2) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have h2 : j + 2 ≤ 2 * 3 ^ j := by
      have := Nat.one_le_pow j 3 (by norm_num)
      have : (j + 1) * (j + 2) / 2 ≥ j + 1 - 0 := by
        rcases j with _ | j
        · norm_num
        · have : (j + 1 + 1) * (j + 1 + 2) / 2 ≥ j + 2 := by
            apply (Nat.le_div_iff_mul_le (by norm_num)).2; nlinarith
          omega
      omega
    omega

/-- **The choice of `L_0`.** With `L_0 = 10(C+1)(d+1)`, `L_j ≥ 3^j L_0` and
`2(L_j - ℓ_j) = L_j + L_0`, we get `L_j - ℓ_j ≥ C (N_{j+1} + d)` where `N_{j+1} = (j+1)(j+2)/2`. -/
theorem width_ge {C d j Lj ℓj L0 : ℕ} (hL0 : L0 = 10 * (C + 1) * (d + 1)) (hL : 3 ^ j * L0 ≤ Lj)
    (hw : 2 * (Lj - ℓj) = Lj + L0) : C * ((j + 1) * (j + 2) / 2 + d) ≤ Lj - ℓj := by
  have h3 := tri_le_three_pow j
  have hpos : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have key : 2 * (C * ((j + 1) * (j + 2) / 2 + d)) ≤ Lj + L0 := by
    have e1 : C * ((j + 1) * (j + 2) / 2 + d) ≤ C * (3 ^ j + 3 ^ j * d) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have e2 : 2 * (C * (3 ^ j + 3 ^ j * d)) ≤ 3 ^ j * L0 := by
      rw [hL0]; nlinarith
    omega
  omega

end DigitDeletion
