import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Sections 5–7: the finite information-theoretic steps

All probabilities here are on a finite sample space `Ω` with weights `μ ≥ 0`, `∑ μ = 1`.

* `small_atoms`: for `V` with at most `N` values, `P{-log P(V) > log N + t} ≤ e^{-t}`
  (Section 7, used with `N = p^m` and `N = R^m`).
* `ratio_ineq`: inequality (5.2), `P{P(W | 𝒜) > e^t P(W | ℬ)} ≤ e^{-t}` for `𝒜 ⊆ ℬ` generated
  by finite variables `f = φ ∘ g`.
* `bayes`: Bayes' formula for information (Section 7).
* `kl_conditioning`: conditioning on an event of probability `≥ m^{-2}` costs relative entropy
  `-log P(A) ≤ 2 log m` (Section 6.1).
* `walk_signed_sum`, `walk_signed_sum_bound`, `fiber_card`: the alternating walk of Section 6.2;
  the signed sum is `≡ Z_n - Z_0 (mod p^m)`, has absolute value `< n q^L`, and given both
  endpoints there are at most `2n+1` possible values.
* `circle_signed_sum`: the projection to the circle `τ(S_n) = ∑ (-1)^i τ(U_i)` (Section 6.4).
* `crt_convolution`: the Chinese remainder bijection in the proof of Theorem 1.3.
-/

namespace DigitDeletion

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- `P(V = v)`. -/
noncomputable def prob (μ : Ω → ℝ) {β : Type*} [DecidableEq β] (V : Ω → β) (v : β) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => V ω = v), μ ω

lemma prob_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} [DecidableEq β] (V : Ω → β)
    (v : β) : 0 ≤ prob μ V v := sum_nonneg (fun ω _ => hμ ω)

lemma le_prob (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} [DecidableEq β] (V : Ω → β) (ω : Ω) :
    μ ω ≤ prob μ V (V ω) :=
  single_le_sum (f := μ) (fun ω _ => hμ ω) (by simp)

/-- **Small atoms.** If `V` takes at most `N` values and `t ≥ 0`, then
`P{ω : -log P(V = V ω) > log N + t} ≤ e^{-t}`. -/
theorem small_atoms (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} [DecidableEq β] (V : Ω → β)
    {N : ℕ} (hN : (univ.image V).card ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω ∈ univ.filter (fun ω => Real.log N + t < -Real.log (prob μ V (V ω))), μ ω ≤ Real.exp (-t) := by
  classical
  set A := univ.filter (fun ω => Real.log N + t < -Real.log (prob μ V (V ω)))
  -- on `A`, the atom has probability `< e^{-t} / N`
  have hsmall : ∀ ω ∈ A, prob μ V (V ω) < Real.exp (-t) / N := by
    intro ω hω
    simp only [A, mem_filter, mem_univ, true_and] at hω
    have hp := prob_nonneg μ hμ V (V ω)
    rcases hp.lt_or_eq with hp | hp
    · have hN0 : (0 : ℝ) < N := by
        by_contra h
        have : (N : ℝ) = 0 := by push_neg at h; exact le_antisymm h (Nat.cast_nonneg _)
        rw [this, Real.log_zero] at hω
        have : (1 : ℕ) ≤ N := by
          have : 0 < (univ.image V).card := card_pos.2 ⟨V ω, mem_image_of_mem _ (mem_univ _)⟩
          omega
        have : (1 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      rw [lt_div_iff₀ hN0, ← Real.exp_log hp, ← Real.exp_log hN0, ← Real.exp_add]
      apply Real.exp_lt_exp.2
      linarith
    · rw [← hp, Real.log_zero, neg_zero] at hω
      have hN1 : (1 : ℝ) ≤ N ∨ N = 0 := by
        rcases Nat.eq_zero_or_pos N with h | h
        · right; exact h
        · left; exact_mod_cast h
      rcases hN1 with hN1 | hN1
      · have := Real.log_nonneg hN1; linarith
      · subst hN1
        have : 0 < (univ.image V).card := card_pos.2 ⟨V ω, mem_image_of_mem _ (mem_univ _)⟩
        omega
  -- group `A` by the value of `V`
  rw [← sum_fiberwise_of_maps_to (g := V) (t := A.image V) (fun ω hω => mem_image_of_mem V hω)]
  calc ∑ v ∈ A.image V, ∑ ω ∈ A.filter (fun ω => V ω = v), μ ω
      ≤ ∑ v ∈ A.image V, Real.exp (-t) / N := by
        apply sum_le_sum
        intro v hv
        obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.1 hv
        calc ∑ ω ∈ A.filter (fun ω => V ω = V ω₀), μ ω ≤ prob μ V (V ω₀) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hω.2
              · intro ω _ _; exact hμ ω
          _ ≤ Real.exp (-t) / N := (hsmall ω₀ hω₀).le
    _ = (A.image V).card * (Real.exp (-t) / N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (Real.exp (-t) / N) := by
        gcongr
        exact_mod_cast (card_le_card (image_subset_image (subset_univ A))).trans hN
    _ ≤ Real.exp (-t) := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp; positivity
        · rw [mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

/-! ### Inequality (5.2) -/

section Ratio

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- `P(W | σ(h))` at the sampled point: `P(W = W ω, h = h ω) / P(h = h ω)`. -/
noncomputable def condP (μ : Ω → ℝ) (W : Ω → α) (h : Ω → δ) (ω : Ω) : ℝ :=
  prob μ (fun ω' => (W ω', h ω')) (W ω, h ω) / prob μ h (h ω)

lemma condP_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (W : Ω → α) (h : Ω → δ) (ω : Ω) :
    0 ≤ condP μ W h ω := div_nonneg (prob_nonneg μ hμ _ _) (prob_nonneg μ hμ _ _)

lemma sum_prob (μ : Ω → ℝ) (V : Ω → δ) : ∑ v ∈ univ.image V, prob μ V v = ∑ ω, μ ω :=
  sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem V (mem_univ ω)) μ

/-- `∑_w P(W = w, f = b) = P(f = b)`. -/
lemma sum_prob_pair (μ : Ω → ℝ) (W : Ω → α) (f : Ω → β) (b : β) :
    ∑ w ∈ univ.image W, prob μ (fun ω => (W ω, f ω)) (w, b) = prob μ f b := by
  unfold prob
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => f ω = b)) (g := W)
    (t := univ.image W) (fun ω _ => mem_image_of_mem W (mem_univ ω)) μ]
  refine sum_congr rfl (fun w _ => ?_)
  rw [filter_filter]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

/-- `E[P(W | 𝒜) / P(W | ℬ)] ≤ 1` for `𝒜 = σ(φ ∘ g) ⊆ ℬ = σ(g)`. -/
lemma expect_ratio_le (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (W : Ω → α)
    (g : Ω → γ) (φ : γ → β) :
    ∑ ω, μ ω * (condP μ W (φ ∘ g) ω / condP μ W g ω) ≤ 1 := by
  set f := φ ∘ g
  set key : Ω → α × γ := fun ω => (W ω, g ω)
  set A' : α → β → ℝ := fun w b => prob μ (fun ω => (W ω, f ω)) (w, b) / prob μ f b
  set G : α × γ → ℝ := fun k => A' k.1 (φ k.2) * prob μ g k.2
  have hG : ∀ k, 0 ≤ G k := fun k =>
    mul_nonneg (div_nonneg (prob_nonneg μ hμ _ _) (prob_nonneg μ hμ _ _)) (prob_nonneg μ hμ _ _)
  have hterm : ∀ ω, μ ω * (condP μ W f ω / condP μ W g ω) = μ ω * G (key ω) / prob μ key (key ω) := by
    intro ω
    simp only [condP, G, A', key, f, Function.comp]
    rw [div_div_eq_mul_div]; ring
  simp_rw [hterm]
  rw [← sum_fiberwise_of_maps_to (g := key) (t := univ.image key)
    (fun ω _ => mem_image_of_mem key (mem_univ ω))]
  have h1 : ∀ k ∈ univ.image key,
      ∑ ω ∈ univ.filter (fun ω => key ω = k), μ ω * G (key ω) / prob μ key (key ω) ≤ G k := by
    intro k _
    have e : ∑ ω ∈ univ.filter (fun ω => key ω = k), μ ω * G (key ω) / prob μ key (key ω) =
        prob μ key k * (G k / prob μ key k) := by
      have : ∀ ω ∈ univ.filter (fun ω => key ω = k),
          μ ω * G (key ω) / prob μ key (key ω) = μ ω * (G k / prob μ key k) := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        rw [hω]; ring
      rw [sum_congr rfl this, ← sum_mul]
      rfl
    rw [e]
    rcases (prob_nonneg μ hμ key k).lt_or_eq with hp | hp
    · rw [mul_comm, div_mul_cancel₀ _ hp.ne']
    · rw [← hp]; simp [hG k]
  refine (sum_le_sum h1).trans ?_
  -- enlarge to the product of the images
  have hsub : univ.image key ⊆ univ.image W ×ˢ univ.image g := by
    intro k hk
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hk
    exact mem_product.2 ⟨mem_image_of_mem W (mem_univ ω), mem_image_of_mem g (mem_univ ω)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hG k)).trans ?_
  rw [sum_product_right]
  have h2 : ∀ c ∈ univ.image g, ∑ w ∈ univ.image W, G (w, c) ≤ prob μ g c := by
    intro c _
    simp only [G, A']
    rw [← sum_mul, ← sum_div, sum_prob_pair]
    rcases (prob_nonneg μ hμ f (φ c)).lt_or_eq with hp | hp
    · rw [div_self hp.ne', one_mul]
    · rw [← hp]; simp [prob_nonneg μ hμ]
  refine (sum_le_sum h2).trans ?_
  rw [sum_prob, hμ1]

/-- **Inequality (5.2).** For `𝒜 = σ(φ ∘ g) ⊆ ℬ = σ(g)` and `t ∈ ℝ`,
`P{P(W | 𝒜) > e^t P(W | ℬ)} ≤ e^{-t}`. -/
theorem ratio_ineq (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (W : Ω → α)
    (g : Ω → γ) (φ : γ → β) (t : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => Real.exp t * condP μ W g ω < condP μ W (φ ∘ g) ω), μ ω ≤
      Real.exp (-t) := by
  have hpt : ∀ ω ∈ univ.filter (fun ω => Real.exp t * condP μ W g ω < condP μ W (φ ∘ g) ω),
      μ ω ≤ Real.exp (-t) * (μ ω * (condP μ W (φ ∘ g) ω / condP μ W g ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    rcases (hμ ω).lt_or_eq with h | h
    · have hB : 0 < condP μ W g ω := by
        apply div_pos
        · exact lt_of_lt_of_le h (le_prob μ hμ (fun ω' => (W ω', g ω')) ω)
        · exact lt_of_lt_of_le h (le_prob μ hμ g ω)
      have : Real.exp t ≤ condP μ W (φ ∘ g) ω / condP μ W g ω := by
        rw [le_div_iff₀ hB]; exact hω.le
      have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      calc μ ω = μ ω * (Real.exp (-t) * Real.exp t) := by rw [he, mul_one]
        _ ≤ μ ω * (Real.exp (-t) * (condP μ W (φ ∘ g) ω / condP μ W g ω)) := by gcongr
        _ = _ := by ring
    · rw [← h]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg le_rfl
        (div_nonneg (condP_nonneg μ hμ _ _ _) (condP_nonneg μ hμ _ _ _)))
  calc _ ≤ ∑ ω ∈ univ.filter (fun ω => Real.exp t * condP μ W g ω < condP μ W (φ ∘ g) ω),
        Real.exp (-t) * (μ ω * (condP μ W (φ ∘ g) ω / condP μ W g ω)) := sum_le_sum hpt
    _ ≤ ∑ ω, Real.exp (-t) * (μ ω * (condP μ W (φ ∘ g) ω / condP μ W g ω)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hμ ω)
            (div_nonneg (condP_nonneg μ hμ _ _ _) (condP_nonneg μ hμ _ _ _))))
    _ = Real.exp (-t) * ∑ ω, μ ω * (condP μ W (φ ∘ g) ω / condP μ W g ω) := by rw [mul_sum]
    _ ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left (expect_ratio_le μ hμ hμ1 W g φ) (Real.exp_pos _).le
    _ = Real.exp (-t) := mul_one _

end Ratio

/-- **Bayes' formula for information** (Section 7):
`-log P(C | W) = -log P(C) - log P(W | C) + log P(W)`. -/
theorem bayes {pC pW pCW : ℝ} (hC : 0 < pC) (hW : 0 < pW) (hCW : 0 < pCW) :
    -Real.log (pCW / pW) = -Real.log pC - Real.log (pCW / pC) + Real.log pW := by
  rw [Real.log_div hCW.ne' hW.ne', Real.log_div hCW.ne' hC.ne']; ring

/-- **Relative entropy of a conditioning** (Section 6.1): for an event `A` with
`P(A) ≥ m^{-2}`, `D(P(·|A) ‖ P) = -log P(A) ≤ 2 log m`. -/
theorem kl_conditioning (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (A : Finset Ω)
    {m : ℝ} (hm : 1 ≤ m) (hA : m⁻¹ ^ 2 ≤ ∑ ω ∈ A, ρ ω) :
    ∑ ω ∈ A, (ρ ω / ∑ ω ∈ A, ρ ω) * Real.log ((ρ ω / ∑ ω ∈ A, ρ ω) / ρ ω) =
        -Real.log (∑ ω ∈ A, ρ ω) ∧
      -Real.log (∑ ω ∈ A, ρ ω) ≤ 2 * Real.log m := by
  set PA := ∑ ω ∈ A, ρ ω
  have hPA : 0 < PA := lt_of_lt_of_le (by positivity) hA
  constructor
  · have : ∀ ω ∈ A, (ρ ω / PA) * Real.log ((ρ ω / PA) / ρ ω) = (ρ ω / PA) * (-Real.log PA) := by
      intro ω _
      rcases (hρ ω).lt_or_eq with h | h
      · have e : ρ ω / PA / ρ ω = PA⁻¹ := by field_simp
        rw [e, Real.log_inv]
      · rw [← h]; simp
    rw [sum_congr rfl this, ← sum_mul, ← sum_div, div_self hPA.ne', one_mul]
  · have hm0 : 0 < m := by linarith
    have := Real.log_le_log (by positivity) hA
    rw [inv_pow, Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith

/-! ### The alternating walk -/

/-- **Signed sums along the alternating walk.** At odd steps `Z_{2k} ≡ U_{2k+1} + Q Z_{2k+1}`
(left to right) and at even steps `Z_{2k+2} ≡ U_{2k+2} + Q Z_{2k+1}` (right to left), modulo
`P`. Then `-U_1 + U_2 - ⋯ - U_{2K-1} + U_{2K} ≡ Z_{2K} - Z_0 (mod P)`. -/
theorem walk_signed_sum {P Q : ℤ} (Z U : ℕ → ℤ)
    (hodd : ∀ k, Z (2 * k) ≡ U (2 * k + 1) + Q * Z (2 * k + 1) [ZMOD P])
    (heven : ∀ k, Z (2 * k + 2) ≡ U (2 * k + 2) + Q * Z (2 * k + 1) [ZMOD P]) (K : ℕ) :
    ∑ k ∈ range K, (U (2 * k + 2) - U (2 * k + 1)) ≡ Z (2 * K) - Z 0 [ZMOD P] := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h1 := hodd K
    have h2 := heven K
    have : U (2 * K + 2) - U (2 * K + 1) ≡ Z (2 * K + 2) - Z (2 * K) [ZMOD P] := by
      have := Int.ModEq.sub h2 h1
      simpa using this.symm
    calc _ ≡ (Z (2 * K) - Z 0) + (Z (2 * K + 2) - Z (2 * K)) [ZMOD P] := Int.ModEq.add ih this
      _ = Z (2 * (K + 1)) - Z 0 := by ring_nf

/-- The signed sum of `2K` words in `[0, Q)` has absolute value `< 2K Q`. -/
theorem walk_signed_sum_bound {Q : ℤ} (U : ℕ → ℤ) (hU : ∀ i, 0 ≤ U i ∧ U i < Q) (K : ℕ) :
    |∑ k ∈ range K, (U (2 * k + 2) - U (2 * k + 1))| ≤ K * Q := by
  have : ∀ k ∈ range K, |U (2 * k + 2) - U (2 * k + 1)| ≤ Q := by
    intro k _
    have h1 := hU (2 * k + 2); have h2 := hU (2 * k + 1)
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ ∑ k ∈ range K, |U (2 * k + 2) - U (2 * k + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range K, Q := sum_le_sum this
    _ = K * Q := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Given the residue modulo `P > 0`, at most `2n+1` integers `s` with `|s| ≤ nP` remain. -/
theorem fiber_card {P : ℤ} (hP : 0 < P) (n : ℕ) (a : ℤ) :
    ((Finset.Icc (-(n * P)) (n * P)).filter (fun s => s ≡ a [ZMOD P])).card ≤ 2 * n + 1 := by
  set a' := a % P
  have ha' : 0 ≤ a' ∧ a' < P := ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hsub : (Finset.Icc (-(n * P)) (n * P)).filter (fun s => s ≡ a [ZMOD P]) ⊆
      (Finset.Icc (-(n : ℤ)) n).image (fun j => a' + P * j) := by
    intro s hs
    simp only [mem_filter, mem_Icc] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    rw [mem_image]
    refine ⟨s / P, ?_, ?_⟩
    · have e := Int.mul_ediv_add_emod s P
      have hs' : s % P = a' := h3
      rw [hs'] at e
      rw [mem_Icc]
      constructor
      · by_contra hc; push_neg at hc
        have : P * (s / P) ≤ P * (-(n : ℤ) - 1) := by
          apply mul_le_mul_of_nonneg_left (by omega) hP.le
        nlinarith
      · by_contra hc; push_neg at hc
        have : P * ((n : ℤ) + 1) ≤ P * (s / P) := by
          apply mul_le_mul_of_nonneg_left (by omega) hP.le
        nlinarith
    · have e := Int.mul_ediv_add_emod s P
      have hs' : s % P = a' := h3
      linarith
  calc _ ≤ ((Finset.Icc (-(n : ℤ)) n).image (fun j => a' + P * j)).card := card_le_card hsub
    _ ≤ (Finset.Icc (-(n : ℤ)) n).card := card_image_le
    _ = 2 * n + 1 := by rw [Int.card_Icc]; omega

/-- **Projection to the circle** (Section 6.4). If `S ≡ ∑ ε_i U_i (mod Q)` with `Q > 0`, then
`S / Q = ∑ ε_i U_i / Q` in `ℝ/ℤ`. -/
theorem circle_signed_sum {Q : ℕ} (hQ : 0 < Q) {ι : Type*} (I : Finset ι) (ε U : ι → ℤ) (S : ℤ)
    (hS : S ≡ ∑ i ∈ I, ε i * U i [ZMOD Q]) :
    (((S : ℝ) / Q : ℝ) : AddCircle (1 : ℝ)) = ∑ i ∈ I, ε i • (((U i : ℝ) / Q : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨k, hk⟩ := Int.ModEq.dvd hS.symm
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (S : ℝ) / Q = ∑ i ∈ I, (ε i : ℝ) * ((U i : ℝ) / Q) + (k : ℝ) := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) hk
    push_cast at h
    have h2 : ∑ i ∈ I, (ε i : ℝ) * ((U i : ℝ) / Q) = (∑ i ∈ I, (ε i : ℝ) * (U i : ℝ)) / Q := by
      rw [sum_div]; congr 1; funext i; ring
    rw [h2, div_add' _ _ _ hQ', div_left_inj' hQ']
    linarith
  let f : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  have hk0 : f (k : ℝ) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩
  calc (((S : ℝ) / Q : ℝ) : AddCircle (1 : ℝ)) = f ((S : ℝ) / Q) := rfl
    _ = f (∑ i ∈ I, (ε i : ℝ) * ((U i : ℝ) / Q)) + f (k : ℝ) := by rw [e, map_add]
    _ = ∑ i ∈ I, ε i • f ((U i : ℝ) / Q) := by
        rw [hk0, add_zero, map_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← map_zsmul, zsmul_eq_mul]
    _ = _ := rfl

/-- **The Chinese remainder step in Theorem 1.3.** With `u` a unit, the map from the unknown
residues `(A mod q^m, B mod p^m)` to `((A + uB) mod p^m, (A + uB) mod q^m)`, the known residues
`A mod p^m` and `B mod q^m` being fixed, is a bijection. -/
theorem crt_convolution {P Q : ℕ} (aP : ZMod P) (bQ : ZMod Q) {uP : ZMod P} {uQ : ZMod Q}
    (huP : IsUnit uP) (huQ : IsUnit uQ) :
    Function.Bijective (fun x : ZMod Q × ZMod P => (aP + uP * x.2, x.1 + uQ * bQ)) := by
  obtain ⟨vP, rfl⟩ := huP
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq, add_right_inj, add_left_inj] at h
    obtain ⟨h1, h2⟩ := h
    have : b = b' := (Units.mul_right_inj vP).1 h1
    exact Prod.ext h2 this
  · rintro ⟨y1, y2⟩
    refine ⟨(y2 - uQ * bQ, ((vP⁻¹ : (ZMod P)ˣ) : ZMod P) * (y1 - aP)), ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, Units.mul_inv, one_mul]; ring
    · ring

end DigitDeletion
