import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Section 4: bases with common prime factors (Theorem 4.1)

With `q = rs`, `R = pq`, `d = 3L`, `U = r^L`, `V = r^{2L}`, `S = s^d`, `Q = q^d = UVS`:

* `U_add_V_lt`: `U + V < UV`;
* `block_sum_lt`: block sums `x + y + carry` with `x < VS`, `y < US` stay below `Q`, so no further
  carry occurs, and there are at most `(U+V)S - 1` digit sums;
* `y_dim`: `(log(ps) + d⁻¹ log U)/log R = 1 - 2θ/3` (formula (4.4));
* `sum_dim_lt_one`, `sum_dim_le`: the upper bound in (4.2) is `< 1` and exceeds `1 - θ/3` by at
  most `log 2 / (d log R)`;
* `card_class_lt`: exactly `U` members of a residue class modulo `S` lie in `[0, US)`;
* `crt_unique`: each residue class modulo `S` meets each class modulo `r^d` exactly once in
  `[0, S r^d)` (the Chinese remainder step after (4.3)).
-/

namespace DigitDeletion

open Finset

theorem U_add_V_lt {U : ℕ} (hU : 2 ≤ U) : U + U ^ 2 < U * U ^ 2 := by nlinarith

/-- Digit sums of the two block alphabets `[0, VS)` and `[0, US)` plus an incoming carry stay
below `Q = UVS`; there are at most `(U+V)S - 1` possible digit sums before carry. -/
theorem block_sum_lt {U V S x y c : ℕ} (hU : 2 ≤ U) (hV : V = U ^ 2) (hS : 1 ≤ S)
    (hx : x < V * S) (hy : y < U * S) (hc : c ≤ 1) :
    x + y ≤ (U + V) * S - 2 ∧ x + y + c < U * V * S := by
  subst hV
  have h1 : x + y ≤ (U + U ^ 2) * S - 2 := by
    have : x + 1 ≤ U ^ 2 * S := hx
    have : y + 1 ≤ U * S := hy
    have : (U + U ^ 2) * S = U * S + U ^ 2 * S := by ring
    omega
  refine ⟨h1, ?_⟩
  have h2 : (U + U ^ 2) * S < U * U ^ 2 * S := by
    have := U_add_V_lt hU
    nlinarith
  have h3 : 2 ≤ (U + U ^ 2) * S := by nlinarith
  omega

/-- **Formula (4.4).** `(log(ps) + d⁻¹ log U) / log R = 1 - 2θ/3` with `R = prs`, `U = r^L`,
`d = 3L`, `θ = log r / log R`. -/
theorem y_dim {p r s : ℝ} (hp : 1 < p) (hr : 1 < r) (hs : 1 ≤ s) {L : ℕ} (hL : 1 ≤ L) :
    (Real.log (p * s) + (3 * L : ℝ)⁻¹ * Real.log (r ^ L)) / Real.log (p * r * s) =
      1 - 2 * (Real.log r / Real.log (p * r * s)) / 3 := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs
  have hR : Real.log (p * r * s) = Real.log p + Real.log r + Real.log s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), hR]
  have hpos : 0 < Real.log p + Real.log r + Real.log s := by linarith
  field_simp
  ring

/-- The upper bound `(log p + d⁻¹ log((U+V)S - 1)) / log R` in (4.2) is `< 1`. -/
theorem sum_dim_lt_one {p r s : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hs : 1 ≤ s) {L : ℕ} (hL : 1 ≤ L) :
    (Real.log p + (3 * L : ℝ)⁻¹ * Real.log (((r ^ L + r ^ (2 * L)) * s ^ (3 * L) - 1 : ℕ) : ℝ)) /
      Real.log ((p * (r * s) : ℕ) : ℝ) < 1 := by
  set U := r ^ L
  have hU : 2 ≤ U := le_trans hr (Nat.le_self_pow (by omega) r)
  have hV : r ^ (2 * L) = U ^ 2 := by rw [mul_comm, pow_mul]
  have hS : 1 ≤ s ^ (3 * L) := Nat.one_le_pow _ _ (by omega)
  have hlt : (U + U ^ 2) * s ^ (3 * L) - 1 < U * U ^ 2 * s ^ (3 * L) := by
    have := U_add_V_lt hU
    have : (U + U ^ 2) * s ^ (3 * L) < U * U ^ 2 * s ^ (3 * L) := by nlinarith
    omega
  have hpos : 1 ≤ (U + U ^ 2) * s ^ (3 * L) - 1 := by
    have : 2 ≤ (U + U ^ 2) * s ^ (3 * L) := by nlinarith
    omega
  have hUVS : U * U ^ 2 * s ^ (3 * L) = (r * s) ^ (3 * L) := by
    simp only [U]; rw [mul_pow]; ring
  rw [hV]
  have hR1 : (1 : ℝ) < ((p * (r * s) : ℕ) : ℝ) := by
    have : 2 * (2 * 1) ≤ p * (r * s) := Nat.mul_le_mul hp (Nat.mul_le_mul hr hs)
    exact_mod_cast (by omega : 1 < p * (r * s))
  have hlR : 0 < Real.log ((p * (r * s) : ℕ) : ℝ) := Real.log_pos hR1
  rw [div_lt_one hlR]
  have hlog : Real.log (((U + U ^ 2) * s ^ (3 * L) - 1 : ℕ) : ℝ) <
      Real.log (((r * s) ^ (3 * L) : ℕ) : ℝ) := by
    apply Real.log_lt_log (by exact_mod_cast (by omega : 0 < (U + U ^ 2) * s ^ (3 * L) - 1))
    rw [← hUVS]; exact_mod_cast hlt
  rw [Nat.cast_pow, Real.log_pow] at hlog
  have hL' : (0 : ℝ) < 3 * L := by positivity
  have : (3 * L : ℝ)⁻¹ * Real.log (((U + U ^ 2) * s ^ (3 * L) - 1 : ℕ) : ℝ) <
      Real.log (((r * s : ℕ) : ℝ)) := by
    rw [inv_mul_lt_iff₀ hL']; push_cast at hlog ⊢; linarith
  push_cast at this ⊢
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith

/-- The upper bound in (4.2) exceeds `1 - θ/3` by at most `log 2 / (d log R)`. -/
theorem sum_dim_le {p r s : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hs : 1 ≤ s) {L : ℕ} (hL : 1 ≤ L) :
    (Real.log p + (3 * L : ℝ)⁻¹ * Real.log (((r ^ L + r ^ (2 * L)) * s ^ (3 * L) - 1 : ℕ) : ℝ)) /
      Real.log ((p * (r * s) : ℕ) : ℝ) ≤
    1 - Real.log r / Real.log ((p * (r * s) : ℕ) : ℝ) / 3 +
      Real.log 2 / ((3 * L : ℝ) * Real.log ((p * (r * s) : ℕ) : ℝ)) := by
  set U := r ^ L
  have hU : 2 ≤ U := le_trans hr (Nat.le_self_pow (by omega) r)
  have hS : 1 ≤ s ^ (3 * L) := Nat.one_le_pow _ _ (by omega)
  have hle : (U + r ^ (2 * L)) * s ^ (3 * L) - 1 ≤ 2 * r ^ (2 * L) * s ^ (3 * L) := by
    have : U ≤ r ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (U + r ^ (2 * L)) * s ^ (3 * L) ≤ 2 * r ^ (2 * L) * s ^ (3 * L) := by nlinarith
    omega
  have hpos : 1 ≤ (U + r ^ (2 * L)) * s ^ (3 * L) - 1 := by
    have : 2 ≤ (U + r ^ (2 * L)) * s ^ (3 * L) := by
      have : 1 ≤ r ^ (2 * L) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  have hR1 : (1 : ℝ) < ((p * (r * s) : ℕ) : ℝ) := by
    have : 2 * (2 * 1) ≤ p * (r * s) := Nat.mul_le_mul hp (Nat.mul_le_mul hr hs)
    exact_mod_cast (by omega : 1 < p * (r * s))
  have hlR : 0 < Real.log ((p * (r * s) : ℕ) : ℝ) := Real.log_pos hR1
  have hlog : Real.log (((U + r ^ (2 * L)) * s ^ (3 * L) - 1 : ℕ) : ℝ) ≤
      Real.log 2 + (2 * L) * Real.log r + (3 * L) * Real.log s := by
    calc _ ≤ Real.log ((2 * r ^ (2 * L) * s ^ (3 * L) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < (U + r ^ (2 * L)) * s ^ (3 * L) - 1))
            (by exact_mod_cast hle)
      _ = _ := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
  have hlogR : Real.log ((p * (r * s) : ℕ) : ℝ) = Real.log p + Real.log r + Real.log s := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have hL' : (0 : ℝ) < 3 * L := by positivity
  rw [div_le_iff₀ hlR]
  have e : (1 - Real.log r / Real.log ((p * (r * s) : ℕ) : ℝ) / 3 +
      Real.log 2 / ((3 * L : ℝ) * Real.log ((p * (r * s) : ℕ) : ℝ))) *
        Real.log ((p * (r * s) : ℕ) : ℝ) =
      Real.log ((p * (r * s) : ℕ) : ℝ) - Real.log r / 3 + Real.log 2 / (3 * L) := by
    field_simp
  rw [e, hlogR]
  have : (3 * L : ℝ)⁻¹ * Real.log (((U + r ^ (2 * L)) * s ^ (3 * L) - 1 : ℕ) : ℝ) ≤
      (3 * L : ℝ)⁻¹ * (Real.log 2 + (2 * L) * Real.log r + (3 * L) * Real.log s) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have e2 : (3 * L : ℝ)⁻¹ * (Real.log 2 + (2 * L) * Real.log r + (3 * L) * Real.log s) =
      Real.log 2 / (3 * L) + 2 / 3 * Real.log r + Real.log s := by
    field_simp
  linarith

/-- Exactly `U` members of each residue class modulo `S` lie in `[0, US)`. -/
theorem card_class_lt {U S a : ℕ} (ha : a < S) :
    ((range (U * S)).filter (fun z => z % S = a)).card = U := by
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le a) ha
  have : (range (U * S)).filter (fun z => z % S = a) = (range U).image (fun k => a + S * k) := by
    ext z
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hz, rfl⟩
      refine ⟨z / S, ?_, by rw [Nat.mod_add_div]⟩
      exact (Nat.div_lt_iff_lt_mul hS).2 hz
    · rintro ⟨k, hk, rfl⟩
      refine ⟨by nlinarith, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  rw [this, card_image_of_injective _ (fun k k' h => by
    exact Nat.eq_of_mul_eq_mul_left hS (by omega)), card_range]

/-- **Chinese remainder step.** For coprime `S, T`, each pair of classes modulo `S` and `T` has
exactly one representative in `[0, ST)`. -/
theorem crt_unique {S T a b : ℕ} (hcop : Nat.Coprime S T) (hS : 0 < S) (hT : 0 < T) :
    ((range (S * T)).filter (fun z => z % S = a % S ∧ z % T = b % T)).card = 1 := by
  rw [card_eq_one]
  set k := Nat.chineseRemainder hcop a b
  refine ⟨k.1, ?_⟩
  ext z
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hz, h1, h2⟩
    have hz1 : z ≡ k.1 [MOD S] := h1.trans k.2.1.symm
    have hz2 : z ≡ k.1 [MOD T] := h2.trans k.2.2.symm
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hz1, hz2⟩
    exact Nat.ModEq.eq_of_lt_of_lt this hz (Nat.chineseRemainder_lt_mul hcop a b hS.ne' hT.ne')
  · rintro rfl
    exact ⟨Nat.chineseRemainder_lt_mul hcop a b hS.ne' hT.ne', k.2.1, k.2.2⟩

end DigitDeletion
