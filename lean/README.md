# Lean 4 formalization (partial)

This directory contains a Lean 4 / Mathlib formalization of the **arithmetic, combinatorial and
finite-probability layer** of *Transversality for digit deletion on the pq-adic integers:
counterexamples and a positive entropy theorem* (v1.0.0). It also defines the setting: the ring
$\mathbb Z_R$ and the maps $D_c$.

**The main theorems of the paper are not formalized here.** These are Theorems 1.1, 1.2, 1.3, 3.1
and 4.1 and Lemma 2.1, which are statements about Hausdorff, box and packing dimensions and about
exact-dimensional measures. Their proofs use tools that Mathlib does not have, or that would each
need a separate large project:

- Theorem 1.8 of Lindenstrauss, Meiri and Peres, on the entropy of convolutions on the circle;
- the Shannon–McMillan–Breiman theorem, Kolmogorov–Sinai entropy of a process, natural extensions
  and ergodic decomposition;
- the variational principle and measures of maximal entropy for subshifts;
- dimension theory on $\mathbb Z_R$: Frostman measures on prefix trees, product inequalities and
  box dimension of subshifts.

What *is* formalized are the steps of those proofs that reduce to exact arithmetic or finite
counting, stated in general form. Each is a theorem for all parameters, not a finite check. The
proofs contain no `sorry` and use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). `Audit.lean` prints the axioms of every theorem listed below.

## Build

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

Lean `v4.37.1`, Mathlib tag `v4.37.1`.

## Contents

### `Adic.lean`: Section 1, the setting

| Paper | Lean |
| --- | --- |
| $\mathbb Z_R=\varprojlim\mathbb Z/R^n$ | `ZR R`, the subring of compatible sequences in `∏ₙ ZMod (R^n)` |
| $[z]_{c,n}$ for $c\mid R$ | `res hc n z` |
| division by $c^n$ is unique on its image | `pow_mul_eq_zero`, `exists_pow_mul` |
| $D_c^nz=(z-[z]_{c,n})/c^n$ | `Dn hc n z` with `Dn_spec`, `res_Dn_of_eq` |
| $D_c$ extends $j\mapsto\lfloor j/c\rfloor$ | `Dn_natCast`, `res_natCast` |
| $D_c^{m+n}=D_c^n\circ D_c^m$, $D_c^n=(D_c)^{\circ n}$ | `res_Dn_add`, `Dn_iterate` |
| the deleted digits are the base-$c$ digits | `res_one_Dn` |
| second coordinate of (2.1), division by the unit $p^n$ | `resHom_Dn_mul`, `isUnit_pow_of_coprime` |
| $h_c(F)$ exists, by submultiplicativity of prefix counts | `pre_ncard_add_le`, `entropy_exists` |
| proof of Theorem 1.2, multiplying the $p$- and $q$-prefix counts | `v_ncard_inter_le` |
| proof of Theorem 1.2, the count is unchanged by $y\mapsto uy+z$ | `pre_affine_ncard` |

### `MarkedWords.lean`: arithmetic in the proof of Lemma 2.1

| Step | Lean |
| --- | --- |
| slot positions $\equiv i \pmod{\varphi(r^{j+2})}$, Euler's theorem | `pow_slot`, `slot_pos_eq` |
| disjoint slots, $L_j\le A_j\le(p-1)m_j(L_j+e_j)$ | `slot_disjoint`, `slot_end_bounds` |
| value of a string $\equiv B_j\sum d_ip^i \pmod{r^{N_{j+1}+1}}$ | `string_value_modEq` |
| strings realize every multiple of $r^{N_j}$ modulo $r^{N_{j+1}+1}$ | `strings_realize` |
| $D_p^{\ell_{j+1}}W_{j+1}=D_p^{\ell_j}W+p^{L_j-\ell_j}V$ | `next_word_tail` |
| the choices of $V$ and then $U$ | `next_stage_targets` |
| (2.7): $L_j\ge3^jL_0$, $L_j-\ell_j=(L_j+L_0)/2$ | `growth` |
| (2.7): $\log L_j=O(1+j\log(j+2))$ | `growth_log` |
| $L_j-\ell_j\ge C(N_{j+1}+d)$ from $L_0=10(C+1)(d+1)$ | `width_ge` |

### `Masks.lean`: Section 3

| Step | Lean |
| --- | --- |
| the excess in (1.1) and the deficit in (1.2) equal $b\min\{\alpha\beta,(1-\alpha)(1-\beta)\}>0$ | `dims_excess_deficit`, `excess_pos` |
| the coprime assertion of Theorem 1.1 ($\alpha=\beta=1/2$) | `coprime_case` |
| the base-six formulas (1.3) ($\alpha=1-\beta$) | `base_six` |
| $a+b=1$ | `logb_add` |
| inactive pieces have bounded carries, at most $2(\lvert E\rvert+\lvert F\rvert+D)+1$ blocks | `inactive_piece`, `inactive_blocks_card` |
| blocks of a sum are the sums of the blocks plus a carry in $\{0,1\}$ | `block_add` |

These check the algebra that turns the dimension formulas (3.1)–(3.2) into the claims of
Theorem 1.1. The dimension formulas themselves are not formalized.

### `SharedPrimes.lean`: Section 4

| Step | Lean |
| --- | --- |
| $U+V<UV$ | `U_add_V_lt` |
| block sums stay below $Q$, at most $(U+V)S-1$ digit sums | `block_sum_lt` |
| (4.4): $(\log(ps)+d^{-1}\log U)/\log R=1-2\theta/3$ | `y_dim` |
| the upper bound in (4.2) is $<1$ | `sum_dim_lt_one` |
| and exceeds $1-\theta/3$ by at most $\log2/(d\log R)$ | `sum_dim_le` |
| exactly $U$ members of a class modulo $S$ lie in $[0,US)$ | `card_class_lt` |
| the Chinese remainder step after (4.3) | `crt_unique` |

### `Information.lean`: Sections 5–7

Probabilities live on a finite sample space with weights $\mu\ge0$, $\sum\mu=1$.

| Step | Lean |
| --- | --- |
| (5.2): $\mathbb P\{\mathbb P(W\mid\mathcal A)>e^t\,\mathbb P(W\mid\mathcal B)\}\le e^{-t}$ for $\mathcal A\subseteq\mathcal B$ | `ratio_ineq` (via `expect_ratio_le`) |
| Section 6.1: conditioning on $A_m$ costs relative entropy $\le2\log m$ | `kl_conditioning` |
| Section 6.2: the signed sum is $\equiv Z_n-Z_0 \pmod{p^m}$ | `walk_signed_sum` |
| Section 6.2: $\lvert\text{signed sum}\rvert\le nq^L$ | `walk_signed_sum_bound` |
| Section 6.2: at most $2n+1$ values once both endpoints are given | `fiber_card` |
| Section 6.4: $\tau(S_n)=\sum(-1)^i\tau(U_i)$ in $\mathbb R/\mathbb Z$ | `circle_signed_sum` |
| Section 7: the small-atom bound | `small_atoms` |
| Section 7: Bayes' formula | `bayes` |
| Section 7: the Chinese remainder bijection for $A+uB$ | `crt_convolution` |

## Not formalized

| Paper | Missing ingredient |
| --- | --- |
| Theorems 1.1, 3.1, 4.1 and Lemma 2.1 (dimension statements) | Hausdorff, box and packing dimensions of the constructed sets in $\mathbb Z_R$; (2.2), (3.3)–(3.5); the infinite construction of $X(T)$ |
| Theorem 1.2 | the measure of maximal entropy and its lifts (variational principle, ergodic decomposition) |
| Theorem 1.3 and Lemma 5.1 | natural extension, Birkhoff, Shannon–McMillan–Breiman, Borel–Cantelli along the scales |
| Section 6.3 (stationary limit, (6.5)) | weak limits of laws on sequence space, entropy rates |
| Section 6.4 (contradiction) | Theorem 1.8 of Lindenstrauss–Meiri–Peres |

The formalization was produced with Claude (Anthropic).
