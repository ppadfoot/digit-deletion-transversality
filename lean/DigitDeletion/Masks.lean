import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Section 3: exact formulas in coprime bases (Theorem 3.1)

* `dims_excess_deficit`: from the dimension formulas (3.1)–(3.2), the excess in (1.1) and the
  deficit in (1.2) both equal `b min(αβ, (1-α)(1-β))`, which is positive for `0 < α, β < 1`.
* `coprime_case`: `α = β = 1/2` gives the coprime assertion of Theorem 1.1.
* `base_six`: `α = 1 - β` gives the formulas (1.3).
* `inactive_piece`: the bounded-carry lemma of Section 3.3 for `D z = E t + F` on a piece where the
  digits of `t` vanish, and `inactive_blocks_card`: at most `2(|E|+|F|+D)+1` blocks of `z`.
* `block_add`: digit blocks of a sum are the sums of the blocks plus a carry in `{0, 1}`.
-/

namespace DigitDeletion

/-! ### The dimension algebra -/

/-- With `a + b = 1`, `x = bα`, `y = a + bβ`, `I = bαβ`, `S = a + b(α+β-αβ)`:
the excess `I - max(x+y-1, 0)` and the deficit `min(x+y, 1) - S` are both
`b min(αβ, (1-α)(1-β))`. -/
theorem dims_excess_deficit {a b α β : ℝ} (hab : a + b = 1) (hb : 0 ≤ b) :
    b * α * β - max (b * α + (a + b * β) - 1) 0 = b * min (α * β) ((1 - α) * (1 - β)) ∧
      min (b * α + (a + b * β)) 1 - (a + b * (α + β - α * β)) =
        b * min (α * β) ((1 - α) * (1 - β)) := by
  obtain rfl : a = 1 - b := by linarith
  have e1 : b * α + (1 - b + b * β) - 1 = b * (α + β - 1) := by ring
  have e2 : b * α + (1 - b + b * β) = 1 + b * (α + β - 1) := by ring
  rw [e1, e2]
  rcases le_total (α + β) 1 with h | h
  · have hm : α * β ≤ (1 - α) * (1 - β) := by nlinarith
    have hneg : b * (α + β - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
    rw [min_eq_left hm, max_eq_right hneg, min_eq_left (by linarith)]
    constructor <;> ring
  · have hm : (1 - α) * (1 - β) ≤ α * β := by nlinarith
    have hpos : 0 ≤ b * (α + β - 1) := mul_nonneg hb (by linarith)
    rw [min_eq_right hm, max_eq_left hpos, min_eq_right (by linarith)]
    constructor <;> ring

lemma excess_pos {b α β : ℝ} (hb : 0 < b) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < b * min (α * β) ((1 - α) * (1 - β)) :=
  mul_pos hb (lt_min (mul_pos hα hβ) (mul_pos (by linarith) (by linarith)))

/-- `a + b = 1` for `a = log_R p`, `b = log_R q`, `R = pq`. -/
lemma logb_add {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Real.log p / Real.log (p * q) + Real.log q / Real.log (p * q) = 1 := by
  have hpq : 0 < Real.log (p * q) := Real.log_pos (by nlinarith)
  rw [← add_div, ← Real.log_mul (by linarith) (by linarith), div_self hpq.ne']

/-- **Coprime case of Theorem 1.1** (`α = β = 1/2`): `x = b/2`, `y = 1 - x`, `I = x/2`,
`S = 1 - x/2`. -/
theorem coprime_case {a b : ℝ} (hab : a + b = 1) :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let x := b * α
    a + b * β = 1 - x ∧ b * α * β = x / 2 ∧ a + b * (α + β - α * β) = 1 - x / 2 := by
  intro α β x
  obtain rfl : a = 1 - b := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [x, α, β] <;> ring

/-- **The base-six formulas (1.3)** (`α = 1 - β`): `x = b(1-β)`, `y = 1 - x`, `I = bβ(1-β)`,
`S = 1 - bβ(1-β)`. -/
theorem base_six {a b β : ℝ} (hab : a + b = 1) :
    let α := 1 - β
    a + b * β = 1 - b * α ∧ b * α * β = b * β * (1 - β) ∧
      a + b * (α + β - α * β) = 1 - b * β * (1 - β) := by
  intro α
  obtain rfl : a = 1 - b := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [α] <;> ring

/-! ### Bounded carries on inactive pieces -/

/-- **Inactive pieces (Section 3.3).** Let `D > 0` and `D z ≡ E t + F (mod q^{i+h})`, where the
digits of `t` on `[i, i+h)` vanish. Put `t_i = t mod q^i`, `z_i = z mod q^i`. Then
`ρ = (E t_i + F - D z_i)/q^i` is an integer with `|ρ| ≤ |E| + |F| + D`, and the block
`⌊(z mod q^{i+h}) / q^i⌋` of `z` satisfies `D · block ≡ ρ (mod q^h)`. -/
theorem inactive_piece {q : ℕ} (hq : 0 < q) {i h : ℕ} {D E F z t : ℤ} (hD : 0 < D)
    (hzt : D * z ≡ E * t + F [ZMOD (q : ℤ) ^ (i + h)])
    (ht : t % (q : ℤ) ^ (i + h) = t % (q : ℤ) ^ i) :
    ∃ ρ : ℤ, E * (t % (q : ℤ) ^ i) + F - D * (z % (q : ℤ) ^ i) = (q : ℤ) ^ i * ρ ∧
      |ρ| ≤ |E| + |F| + D ∧
      D * (z % (q : ℤ) ^ (i + h) / (q : ℤ) ^ i) ≡ ρ [ZMOD (q : ℤ) ^ h] := by
  set Q := (q : ℤ) ^ i
  set Qh := (q : ℤ) ^ h
  have hQ : 0 < Q := by positivity
  have hQh : 0 < Qh := by positivity
  have hQQ : (q : ℤ) ^ (i + h) = Q * Qh := pow_add _ _ _
  rw [hQQ] at ht hzt ⊢
  set zi := z % Q
  set ti := t % Q
  set blk := z % (Q * Qh) / Q
  set Z := z / (Q * Qh)
  set T := t / (Q * Qh)
  have hz1 : z % (Q * Qh) = zi + Q * blk := by
    have := Int.mul_ediv_add_emod (z % (Q * Qh)) Q
    rw [Int.emod_emod_of_dvd _ (Dvd.intro Qh rfl)] at this
    linarith
  have hz' : z = Q * Qh * Z + zi + Q * blk := by
    have := Int.mul_ediv_add_emod z (Q * Qh); linarith
  have ht' : t = Q * Qh * T + ti := by
    have := Int.mul_ediv_add_emod t (Q * Qh); linarith
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd hzt.symm)
  set ρ := D * blk + D * Qh * Z - E * Qh * T - Qh * k
  have key : E * ti + F - D * zi = Q * ρ := by
    simp only [ρ]
    linear_combination (-1 : ℤ) * hk + D * hz' - E * ht'
  refine ⟨ρ, key, ?_, ?_⟩
  · -- `|Q ρ| ≤ (|E| + |F| + D) Q`
    have hti : 0 ≤ ti ∧ ti < Q := ⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩
    have hzi : 0 ≤ zi ∧ zi < Q := ⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩
    have h1 : |E * ti + F - D * zi| ≤ (|E| + |F| + D) * Q := by
      have a1 : |E * ti| ≤ |E| * Q := by
        rw [abs_mul, abs_of_nonneg hti.1]; exact mul_le_mul_of_nonneg_left hti.2.le (abs_nonneg E)
      have a2 : |D * zi| ≤ D * Q := by
        rw [abs_mul, abs_of_pos hD, abs_of_nonneg hzi.1]; exact mul_le_mul_of_nonneg_left hzi.2.le hD.le
      have a3 : |F| ≤ |F| * Q := le_mul_of_one_le_right (abs_nonneg F) (by omega)
      have b1 := abs_le.1 a1
      have b2 := abs_le.1 a2
      have f1 := le_abs_self F
      have f2 := neg_abs_le F
      rw [abs_le]; constructor <;> nlinarith
    rw [key, abs_mul, abs_of_pos hQ] at h1
    nlinarith
  · -- `D blk - ρ` is a multiple of `Qh`
    apply Int.modEq_iff_dvd.2
    exact ⟨D * Z - E * T - k, by simp only [ρ]; ring⟩

/-- **Counting the blocks on an inactive piece.** If `(D, q) = 1`, the block of `z` modulo `q^h`
takes at most `2(|E|+|F|+D)+1` values. -/
theorem inactive_blocks_card {q : ℕ} (hq : 0 < q) {i h : ℕ} {D E F : ℤ} (hD : 0 < D)
    (hcop : IsCoprime D ((q : ℤ) ^ h)) (S : Set (ℤ × ℤ))
    (hS : ∀ zt ∈ S, D * zt.1 ≡ E * zt.2 + F [ZMOD (q : ℤ) ^ (i + h)] ∧
      zt.2 % (q : ℤ) ^ (i + h) = zt.2 % (q : ℤ) ^ i) :
    ((fun zt : ℤ × ℤ => (zt.1 % (q : ℤ) ^ (i + h) / (q : ℤ) ^ i) % (q : ℤ) ^ h) '' S).ncard ≤
      2 * (|E| + |F| + D).toNat + 1 := by
  set K := |E| + |F| + D
  obtain ⟨g, l, hgl⟩ := hcop
  -- the block is `g ρ mod q^h`, with `ρ ∈ [-K, K]`
  have hsub : ((fun zt : ℤ × ℤ => (zt.1 % (q : ℤ) ^ (i + h) / (q : ℤ) ^ i) % (q : ℤ) ^ h) '' S) ⊆
      (fun ρ : ℤ => (g * ρ) % (q : ℤ) ^ h) '' (Set.Icc (-K) K) := by
    rintro _ ⟨⟨z, t⟩, hzt, rfl⟩
    obtain ⟨ρ, -, hρ, hmod⟩ := inactive_piece hq hD (hS _ hzt).1 (hS _ hzt).2
    refine ⟨ρ, ⟨by rw [abs_le] at hρ; exact hρ.1, by rw [abs_le] at hρ; exact hρ.2⟩, ?_⟩
    simp only
    -- `blk ≡ g D blk ≡ g ρ`
    set blk := z % (q : ℤ) ^ (i + h) / (q : ℤ) ^ i
    have h2 := Int.ModEq.mul_left g hmod
    have h3 : g * (D * blk) ≡ blk [ZMOD (q : ℤ) ^ h] := by
      apply Int.modEq_iff_dvd.2
      refine ⟨l * blk, ?_⟩
      linear_combination (-blk) * hgl
    have h1 : blk ≡ g * ρ [ZMOD (q : ℤ) ^ h] := h3.symm.trans h2
    exact h1.symm
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ ((fun ρ : ℤ => (g * ρ) % (q : ℤ) ^ h) '' (Set.Icc (-K) K)).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).image _)
    _ ≤ (Set.Icc (-K) K).ncard := Set.ncard_image_le (Set.finite_Icc _ _)
    _ = 2 * K.toNat + 1 := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Int.card_Icc]
        omega

/-! ### Carries in a sum -/

/-- The digit block on `[i, i+h)` of a sum is the sum of the blocks plus the carry from the lower
digits, and that carry is `0` or `1`. -/
theorem block_add (q i h z w : ℕ) (hq : 0 < q) :
    (z + w) / q ^ i % q ^ h = (z / q ^ i + w / q ^ i + (z % q ^ i + w % q ^ i) / q ^ i) % q ^ h ∧
      (z % q ^ i + w % q ^ i) / q ^ i ≤ 1 := by
  have hQ : 0 < q ^ i := pow_pos hq i
  constructor
  · congr 1
    have e : z + w = (z % q ^ i + w % q ^ i) + q ^ i * (z / q ^ i + w / q ^ i) := by
      have := Nat.mod_add_div z (q ^ i); have := Nat.mod_add_div w (q ^ i); linarith
    rw [e, Nat.add_mul_div_left _ _ hQ]; ring
  · have h1 := Nat.mod_lt z hQ
    have h2 := Nat.mod_lt w hQ
    have : z % q ^ i + w % q ^ i < 2 * q ^ i := by omega
    have := Nat.div_lt_iff_lt_mul hQ |>.2 (by linarith : z % q ^ i + w % q ^ i < 2 * q ^ i)
    omega

end DigitDeletion
