# Universal Nested Elevator Lift & Origin-Spike Fewnomial Records

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France) · [ORCID: 0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

Pure **Lean 4.36.0** formalization and independent 500-digit verification refuting the conjectured optimality of the lower bound $B(n, k) \ge \binom{n+k}{n}$ (F. Bihan, *"Polynomial systems with $\binom{n+k}{n}$ positive solutions"*, [arXiv:2612.02674](https://arxiv.org/abs/2612.02674), Dec. 2026) across **infinite families of dimensions $n$ and codimensions $k$**.

---

## Headline Machine-Checked Theorems (`FewnomialElevator.MainRecords`)

Let $B(n, k)$ denote the maximum number of nondegenerate positive solutions in $\mathbb{R}_{>0}^n$ of a system of $n$ real polynomial (or equivalently Laurent) equations supported on $n + k + 1$ monomials (codimension $k$).

| Theorem (`FewnomialElevator.MainRecords`) | Statement | Bihan (`2612.02674`) | Our Proven Bound | Excess |
| :--- | :--- | :---: | :---: | :---: |
| `beats_bihan_k2` | $\forall n \ge 2,\; B(n, 2) \ge \binom{n+2}{2} + 1$ | $\binom{n+2}{2}$ | $\binom{n+2}{2} + 1$ | $+1$ (all $n \ge 2$) |
| `beats_bihan_k3` | $\forall n \ge 2,\; B(n, 3) \ge \binom{n+3}{3} + (n - 1)$ | $\binom{n+3}{3}$ | $\binom{n+3}{3} + (n - 1)$ | $+(n-1)$ (all $n \ge 2$) |
| `record_B23_13` | $B(2, 3) \ge 13$ | $10$ | **$13$** | $+3$ |
| `record_B24_16` | $B(2, 4) \ge 16$ *(Origin-Spike)* | $15$ | **$16$** | $+1$ |
| `record_B34_36` | $B(3, 4) \ge 36$ *(Elevator Lift of Origin-Spike)* | $35$ | **$36$** | $+1$ |
| `beats_bihan_k4_all_n` | $\forall n \ge 2,\; B(n, 4) > \binom{n+4}{4}$ | $\binom{n+4}{4}$ | $16, 36, 73, 133, 222, \dots$ | strictly $> 0$ (all $n \ge 2$) |
| `record_diag_2` | $B(2, 2) \ge 7$ | $6$ | **$7$** | $+1$ |
| `record_diag_3` | $B(3, 3) \ge 22$ | $20$ | **$22$** | $+2$ |
| `record_diag_4` | $B(4, 4) \ge 73$ | $70$ | **$73$** | $+3$ |
| `record_diag_5` | $B(5, 5) \ge 257$ | $252$ | **$257$** | $+5$ |
| `record_diag_6` | $B(6, 6) \ge 930$ | $924$ | **$930$** | $+6$ |
| `beats_bihan_all_k_eventually` | $\forall k \ge 2,\; \exists N_0,\; \forall n \ge N_0,\; B(n, k) > \binom{n+k}{n}$ | $\binom{n+k}{n}$ | $\binom{n+k}{n} + \Omega(n^{k-2})$ | $\Omega(n^{k-2})$ (every $k \ge 2$) |

---

## Architecture & Core Mechanisms

1. **Universal Nested Elevator Lift (`NestedTower.lean`):**
   Given a $(k+1)$-floor nested fewnomial tower in dimension $n$ whose $l$-th prefix system ($n + 1 + l$ monomials) has $R_l$ nondegenerate positive roots, `NestedTower.elevatorLift` introduces one new variable $z$ and one switching equation whose exponentially separated weights turn monomials **ON** one floor at a time ($z_0 \ll z_1 \ll \dots \ll z_k < 1$). Every prefix of the lifted $(n+1)$-dimensional system preserves the cumulative root count:
   $$R'_l = \sum_{j=0}^{l} R_j \qquad (0 \le l \le k).$$
   Iterating $m$ times (`NestedTower.iteratedLift`) lifts any 2D tower with $R_2 = 7 > 6$ to arbitrary dimension $n = 2 + m$, yielding a strict $\Omega(n^{k-2})$ excess over $\binom{n+k}{n}$ for **every** codimension $k \ge 2$ (`eventually_beats_bihan_of_tower22`).

2. **Small-Exponent Infinite 2D Tower $T_{11}$ (`Tower11.lean`):**
   An explicit rational symmetric 2D system with prefix root counts
   $$1 \to 3 \to 7 \to 11 \to 13 \to 16 \to 19 \to \cdots$$
   extended to arbitrarily high codimension (`tower11_inf`) via alternating-sign diagonal monomials $(2m+6, 2m+6)$ and asymptotic intermediate-value + monotonicity proofs.

3. **Origin-Spike $+3$-Root Theorem (`WitnessB23Tower.lean`):**
   Starting from the 6-monomial 2D record $B(2, 3) \ge 13$ (`WitnessB23.lean`), adding a single steep diagonal spike monomial $p_3 (xy)^{-2K}$ creates **3 new nondegenerate positive roots simultaneously** near $xy = r_{13}(1)^{1/2}$ (one new off-diagonal symmetric pair near $u = 1$ plus one new diagonal root), while preserving all 13 existing roots via quantitative $C^1$ persistence:
   $$1 \to 3 \to 3 \to 13 \to 16 \quad \Longrightarrow \quad B(2, 4) \ge 16 > 15 \quad\text{and}\quad B(3, 4) \ge 36 > 35.$$

---

## Repository Structure

```text
lean/
  lean-toolchain                         # leanprover/lean4:v4.36.0
  lakefile.toml                          # Mathlib dependency
  FewnomialElevator.lean                 # Root library import
  FewnomialElevator/
    PrimalSystem.lean                    # Primal polynomial & Laurent systems, nondegenerate positive roots
    RootPersistence.lean                 # Quantitative Banach / Newton C^1 persistence of simple roots
    SymmetricReduction.lean              # Symmetric 2D curve reduction & Jacobian nondegeneracy bridges
    WitnessB23.lean                      # Explicit 2D 6-monomial system with 13 positive roots
    NestedTower.lean                     # Universal Nested Elevator Lift & iterated binomial excess theorem
    Tower11.lean                         # Explicit 2D nested tower (1 -> 3 -> 7 -> 11 -> 13 -> 16 -> 19 -> ...)
    WitnessB23Tower.lean                 # 5-floor tower & Origin-Spike proof for B(2,4) >= 16, B(3,4) >= 36
    MainRecords.lean                     # All 11 headline theorems beating Bihan (arXiv:2612.02674)
    Audit.lean                           # `#print axioms` verification of all 19 core & headline theorems
scripts/
  verify_260digits.py                    # Standalone 500-digit mpmath independent primal root verifier
```

---

## Reproducing the Verification

### 1. Lean 4 Build & Axiom Audit (Pure Kernel, Zero `sorry`, Zero `native_decide`)

```bash
cd lean
lake build
lake env lean FewnomialElevator/Audit.lean
```

Every theorem in `Audit.lean` prints exclusively the three standard Lean 4 axioms:
```text
[propext, Classical.choice, Quot.sound]
```
with **zero** `sorryAx`, **zero** `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), and **zero** custom axioms.

### 2. Independent 500-Digit Primal Multivariate Verification (`mpmath`)

```bash
python3 scripts/verify_260digits.py
```

Independently certifies all 15 explicit multivariate systems directly on the primal Laurent equations $F(x) = 0$ (positivity $x_i > 0$, residual $< 10^{-259}$, nonvanishing log-Jacobian determinant, and strict root separation):

- **Part 1 (`T_11` Floors 0–6):** $1, 3, 7, 11, 13, 16, 19$ roots (max residual $\le 1.1 \times 10^{-411}$).
- **Part 2 (`T_16` Floors 0–4):** $1, 3, 3, 13, 16$ roots (max residual $\le 2.4 \times 10^{-489}$).
- **Part 3 (Explicit 3D Elevator Lifts):**
  - `B(3, 2) >= 11 > 10` ($n=3, m=6$, 11 roots, max residual $8.2 \times 10^{-272}$),
  - `B(3, 3) >= 22 > 20` ($n=3, m=7$, 22 roots, max residual $1.5 \times 10^{-259}$),
  - `B(3, 4) >= 36 > 35` ($n=3, m=8$, 36 roots, max relative residual $1.1 \times 10^{-268}$).

---

## License

MIT License.
