# Reflective Proof Compression and Self-Verification: Exact $n 2^{n-1}$ Analytic Tableau Separation, Divide-and-Conquer Subformula Cuts, and Stratified Checkers in Lean 4

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25213793.svg)](https://doi.org/10.5281/zenodo.25213793)

## Abstract

Computational reflection replaces object-level proof trees by executing a verified normalizer inside a type-theoretic kernel. We establish an exact three-tier proof-complexity separation on biconditional reassociation refutations $\Phi_n = \{T(R_n), F(L_n)\}$, where $R_n = p_0 \leftrightarrow (p_1 \leftrightarrow \dots \leftrightarrow p_{n-1})$ and $L_n = ((\dots(p_0 \leftrightarrow p_1) \leftrightarrow \dots) \leftrightarrow p_{n-1})$, together with a metamathematical stratification dichotomy for reflective checkers. First, the minimum leaf count of a closed cut-free Smullyan analytic tableau for $\Phi_n$—allowing unrestricted contraction, weakening, and rule interleaving—is $1$ for $n \in \{1,2\}$ and exactly $n 2^{n-1}$ for all $n \ge 3$, proved via compound-subformula disjointness and an untagged leaf decoder onto $2^{n-1} \times n$ twisted truth assignments. Second, in D'Agostino–Mondadori Analytic $\mathrm{KE}$ tableaux (with bivalence cuts restricted strictly to subformulas of $\{R_n, L_n\}$), prefix–suffix midpoint splitting compresses refutations to a divide-and-conquer bound $U_{\mathrm{KE}}(n)$ satisfying $U_{\mathrm{KE}}(3 \cdot 2^r) = 4^{r+1} = \frac{4}{9}n^2$ ($4$ vs. $12$ leaves at $n = 3$). Third, a verified sorted symmetric-difference normalizer discharges $\Phi_n$ in one kernel conversion step ($1$ step vs. $10{,}485{,}760$ minimum Smullyan leaves at $n = 20$) and equates normal forms symbolically for all $n$. Fourth, no consistent unstratified total checker satisfying Hilbert–Bernays–Lob derivability and diagonalization can certify its own consistency or reflection schema $\Box\varphi \to \varphi$, whereas an explicit universe-stratified checker tower is globally sound and certifies lower-level reflection and consistency at every level $u + 1$. All 25 theorems and two open conjectures are formalized in Lean 4.35.0.

## What was done

- Exact n 2^(n-1) Cut-Free Smullyan Analytic Tableau Theorem (Lemma 2 & Theorem 3): proves that on biconditional reassociation refutations Phi_n = {T(R_n), F(L_n)} (allowing unrestricted contraction, weakening, and rule interleaving), the minimum closed leaf count is 1 for n in {1, 2} and jumps to exactly n 2^(n-1) for all n >= 3, via compound-subformula disjointness and a left-invertible decoder from untagged closed leaf contexts onto {0, 1}^(n-1) x {0, ..., n-1}.
- Analytic KE Subformula-Cut Compression and (4/9) n^2 Scaling (Theorem 4 & Proposition 5): proves soundness of D'Agostino-Mondadori Analytic KE tableaux with bivalence cuts restricted strictly to Sub(R_n) U Sub(L_n), exhibits a 4-leaf n = 3 refutation beating the 12-leaf Smullyan minimum, and establishes a prefix-suffix divide-and-conquer bound U_KE(n) satisfying U_KE(3 * 2^r) = 4^(r+1) = (4/9) n^2.
- Certified O(1)-Step Reflection Kernel and Self-Reflection Stratification Dichotomy (Theorems 6 & 8): verifies a structurally recursive sorted XOR normalizer normIff discharging n = 20 (10,485,760 minimum Smullyan leaves) by a single kernel rfl and equating R_n and L_n symbolically for all n; proves constructively (zero axioms) that no consistent unstratified total checker under HBL D1-D3 and diagonalization can certify its own consistency or reflection schema, whereas an executable universe-stratified tower towerCheck u is globally sound and certifies lower-level reflection and consistency at every level u + 1.
- Zero-dependency Lean 4.35.0 formalization (`anc/lean/`, package `ReflectiveCompression`, 25 audited theorems, core `Init` only, zero custom axioms) with `#print axioms` audit (`AxiomAudit-output.txt`) and standalone stdlib Python 3 verifier (`anc/verify.py`).

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (12 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`anc/lean/`](anc/lean/) | Zero-dependency Lean 4.35.0 formalization (`ReflectiveCompression`, 25 audited theorems) and `#print axioms` audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`). |
| [`anc/verify.py`](anc/verify.py) | Standalone Python 3 verification suite (standard library only; RuntimeError guards; ~1 second) checking exact Smullyan leaf minima for n = 1..8, exhaustive Analytic KE dynamic programming for n = 1..6, normalizer symbolic equivalence for n = 1..50, and stratified tower consistency certificates. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | What the scripts printed when this version was built |

## Checking the computations

```bash
python3 anc/verify.py
```

## Citing this paper

```bibtex
@misc{maciejewski2026reflective,
  author = {Maciejewski, Tom},
  title  = {Reflective {Proof} {Compression} and {Self-Verification}: {Exact} $n 2^{n-1}$ {Analytic} {Tableau} {Separation}, {Divide-and-Conquer} {Subformula} {Cuts}, and {Stratified} {Checkers} in {Lean} 4},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.25213793},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` is under the [MIT License](LICENSE-CODE).
