# Transversality for digit deletion on the pq-adic integers: counterexamples and a positive entropy theorem

**Timofei Iuzhakov · Preprint v1.0.0 · 19 December 2026 · 14 pages**

[**Read the paper**](https://ppadfoot.github.io/digit-deletion-transversality/digit-deletion-transversality.pdf) · [DOI 10.5281/zenodo.25409979](https://doi.org/10.5281/zenodo.25409979) · [Article page](https://ppadfoot.github.io/digit-deletion-transversality/) · [LaTeX](digit_deletion.tex) · [Source archive](https://ppadfoot.github.io/digit-deletion-transversality/digit-deletion-sources.zip) · [BibTeX](CITATION.bib) · [Verification log](verification.txt)

Glasscock, Moreira and Richter ask in [Question 5.9, §5.7](https://doi.org/10.1112/jlms.12902) whether separate invariance under digit deletion gives the expected Hausdorff dimensions of intersections and sumsets in the $pq$-adic integers. **Both statements fail in general.** A positive entropy hypothesis recovers both conclusions for coprime bases.

## What fails

Write $R=pq$ and let $D_c(z)=(z-(z\bmod c))/c$ delete the least significant base-$c$ digit. Agreement modulo $R^n$ means distance at most $R^{-n}$. Let $x=\dim_H X$ and $y=\dim_H Y$.

For every pair of integer bases $p,q>1$ with different sets of prime divisors, Theorem 1.1 constructs compact sets with $D_p X=X$, $D_q Y=Y$ and $x+y=1$ such that

$$
\dim_H(X\cap Y)>0,\qquad \dim_H(X+Y)<1.
$$

This includes $(2,3)$, $(2,6)$ and $(6,15)$. The paper leaves aside multiplicatively independent bases with the same prime divisors, such as $(6,12)$. The intersection question is attributed by Glasscock, Moreira and Richter to Furstenberg's Conjecture 3. Here each set has its own deletion map.

## Exact dimensions in base six

Take $p=2$, $q=3$, $b=\log_6 3$. In the 3-adic coordinate retain arbitrary ternary digits on the even positions and zero elsewhere, or interchange even and odd. In the 2-adic coordinate allow all digits. This defines $Y$. Theorem 3.1 constructs a family $X$ indexed by $0<\alpha<1$.

![The intersection dimension is above the proposed bound for every interior parameter](intersection.svg)

The solid line is $b\alpha/2$. The dashed line is the proposed upper bound $b\max(0,\alpha-1/2)$. At $\alpha=1/2$ the two set dimensions add to one. The intersection has dimension $b/4$ and the sumset has dimension $1-b/4$. Formula (1.3) gives a separate example with the ordinary ternary digit restriction to zero and one.

## What positive entropy recovers

Let $h_p(X)$ and $h_q(Y)$ denote the entropy rates of the respective deleted digit languages. Suppose $p,q$ are coprime, $X,Y$ are nonempty compact sets invariant in the forward direction, and both rates are positive. For every unit $u$ and every translate $z$, Theorem 1.2 gives

$$
\overline{\dim}_{\mathrm B}(X\cap(uY+z))\le x+y-1,\qquad \dim_H(X+uY)=1.
$$

Theorem 1.3 gives an almost sure conditional information formula and exact dimensionality for convolutions. An alternating walk between the two ends of a digit word produces a joining of full entropy on the circle. The proof uses [Theorem 1.8 of Lindenstrauss, Meiri and Peres](https://doi.org/10.2307/121075).

| Paper | Proof or construction | Supplementary check |
| --- | --- | --- |
| §2 | Prescribing a compact projection with zero deleted digit entropy | [Marked words](checks/marked_words.py) |
| §3 | Dimensions for digit systems closed under replacement by zeros | [Masks and carries](checks/masks.py) |
| §4 | Bases with common prime factors and recovery from the sum | [Block decoding](checks/shared_primes.py) |
| §§5–7 | Information, alternating walks and the stationary limit | [Finite walks](checks/walk.py) |

The constructions do not prescribe the orbit of powers of two. No conclusion on Erdős Problem 406 is claimed.

## Reproduce the checks

Use Python 3.10 or later with its standard library. The four programs check finite instances. The mathematical arguments are in the paper.

~~~sh
python3 -B run_checks.py
~~~

To typeset the source, use a current TeX Live installation with Latin Modern, microtype and the standard AMS packages.

~~~sh
pdflatex -jobname=digit-deletion-transversality digit_deletion.tex
pdflatex -jobname=digit-deletion-transversality digit_deletion.tex
pdflatex -jobname=digit-deletion-transversality digit_deletion.tex
~~~

[Version 1.0.0](https://github.com/ppadfoot/digit-deletion-transversality/releases/tag/v1.0.0) includes the approved PDF, TeX, source ZIP, verification log and SHA256SUMS. Check the original downloads with **sha256sum -c SHA256SUMS** before rebuilding. A local PDF may differ at the byte level with the TeX distribution and build date. The source archive has a separate manifest for its contents.

## Lean formalization (partial)

The [`lean/`](lean/) directory contains a Lean 4 / Mathlib formalization of the setting and the arithmetic core of the proofs. The setting covers the ring $\mathbb Z_R$, the maps $D_c$ and existence of the entropies $h_c$. The arithmetic core covers the marked-word arithmetic of Lemma 2.1 and the carry and counting lemmas of Sections 3–4. It also covers the dimension algebra behind Theorem 1.1 and (1.3), inequality (5.2), the alternating-walk identities and the small-atom and Bayes steps. The dimension theorems themselves are **not** formalized. They depend on Hausdorff dimension constructions in $\mathbb Z_R$ and on ergodic-theoretic results absent from Mathlib, among them Theorem 1.8 of Lindenstrauss, Meiri and Peres. [`lean/README.md`](lean/README.md) lists exactly what is and is not covered.

## Citation

~~~bibtex
@unpublished{iuzhakov2026digitdeletion,
  author  = {Iuzhakov, Timofei},
  title   = {Transversality for digit deletion on the {pq}-adic integers: counterexamples and a positive entropy theorem},
  year    = {2026},
  month   = dec,
  note    = {Preprint, version 1.0.0, 19 December 2026},
  doi     = {10.5281/zenodo.25409979},
  url     = {https://ppadfoot.github.io/digit-deletion-transversality/},
  keywords = {digit deletion, transversality, Hausdorff dimension, sumsets, positive entropy}
}
~~~

[Author website](https://ppadfoot.github.io/) · [Contact](mailto:yuzhakovtimofei@gmail.com) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

OpenAI ChatGPT and Codex assisted with proof development, writing, programming and internal review. This is a preprint.
