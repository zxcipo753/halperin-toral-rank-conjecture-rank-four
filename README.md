# Halperin's Toral Rank Conjecture in Rank Four

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**

Preprint · December 13, 2026 · Version 1.0.0 · [Repository](https://github.com/zxcipo753/halperin-toral-rank-conjecture-rank-four) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Main result

Let $A$ be a nonnegatively graded unital commutative differential graded algebra over a field $k$ of characteristic zero with $0 < \dim_k H(A) < \infty$. For any four closed elements $a_i \in A^2$, Theorem 1.1 proves

$$
\dim_k H\bigl(A\otimes_k\Lambda(e_1,e_2,e_3,e_4),d\bigr)\ge 16,
\qquad |e_i|=1,\quad de_i=a_i.
$$

The elements may be dependent or zero. Equality holds for $A=k$. Applied to the rational Borel model of an almost free four-torus action, this gives the rank-four case of Halperin's toral rank conjecture under the hypotheses of Corollary 1.2.

Sections 2–7 of [the manuscript](main.tex) give the proof. A fiber of dimension below 16 would force a rank-two summand in a kernel bundle on punctured affine four-space. Its determinant and the trace identity yield duality for the cohomology product. Fiber duality then forces the odd kernel to be a symplectic plane. Self-adjoint multiplication acts there by scalars, leading to a complete intersection whose fiber has dimension 32. Example 1.3 exhibits a nonzero higher differential, with total dimensions 384, 244 and 220 on the first page, second page and abutment.

## Nilpotent Lie algebras

Write $r=\dim\mathfrak z(\mathfrak g)$ and $a=\dim(\mathfrak h/[\mathfrak h,\mathfrak h])$ for $\mathfrak h=\mathfrak g/\mathfrak z(\mathfrak g)$. Section 8 proves $\dim H^*(\mathfrak g)\ge 2^r$ in characteristic zero for class at most three if $a\le16$ or $r\le120$, without requiring a grading.

The section also gives a primitive-root proof of the Deninger–Singhof top-layer bound and a sufficient condition in class four. The example with $(a,b,r)=(17,14,121)$ shows that the coefficient test can fall short. The actual cohomology of that example and the unrestricted class-three and class-four bounds remain unresolved here.

## Reproducing the finite calculations

[The companion script](verify_toral_rank_four.py) uses Python 3.8 or later and the standard library. Run it from the repository root.

```sh
python3 -I -B -W error verify_toral_rank_four.py
```

A successful run ends with `PASS`. The script uses integers, rational numbers and prime fields, with no data files or floating-point arithmetic.

- The proof of the two class-three ranges uses 680 and 6,700 parameter tuples. The script checks the three remaining coefficient norms by integer recurrence and the strict shortfall at center dimension 121.
- The exterior-algebra computations include the nonformal example, mixed perturbations and cohomology benchmarks in classes two through four. The modular results concern their indicated fields.
- The finite algebra checks include Čech supports, shifts, rank possibilities, trace and symplectic identities, and monomial complete intersections. Each of 53 named negative controls requires a specific exception and message.

The rank-four theorem is proved in the manuscript. The script checks selected identities and examples. The proof has not been formalized in a proof assistant.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
