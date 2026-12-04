# Universal Nested Elevator Lift & Origin-Spike Fewnomial Records

[![CI](https://github.com/ivan-fr/fewnomial-elevator-lift/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/fewnomial-elevator-lift/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24826802.svg)](https://doi.org/10.5281/zenodo.24826802)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France) · [ORCID: 0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

Pure **Lean 4.36.0** formalization, self-contained **LaTeX preprint** ([`paper/fewnomial_elevator_lift.pdf`](paper/fewnomial_elevator_lift.pdf)), and independent **500-digit verification** strictly improving upon the general binomial lower bound $B(n, k) \ge \binom{n+k}{n}$ of F. Bihan (*"Polynomial systems with $\binom{n+k}{n}$ positive solutions"*, [arXiv:2612.02674](https://arxiv.org/abs/2612.02674), Dec. 2026) across **infinite families of dimensions $n$ and codimensions $k$**.

In `arXiv:2612.02674`, Bihan constructed systems with $\binom{n+k}{n}$ positive solutions and noted that this was the best known general lower bound for all $(n, k)$ except $(n, k) = (2, 2)$, where $B(2, 2) \ge 7 > 6$ was first established by **Boulos El Hilany** (*"Constructing polynomial systems with many positive solutions using tropical geometry"*, *Rev. Mat. Complut.* **31** (2018), 525–544, [arXiv:1703.02272](https://arxiv.org/abs/1703.02272)). Here we show that $\binom{n+k}{n}$ is strictly exceeded for **every** $n \ge 2$ when $k \in \{2, 3, 4\}$ (with $B(2, 2) \ge 7$ attributed to El Hilany and the lifted family $B(n, 2) \ge \binom{n+2}{2} + 1$ new for $n \ge 3$), along five consecutive diagonals $n = k = 2, \dots, 6$, and for **every** fixed codimension $k \ge 2$ for all sufficiently large $n \ge N_0(k)$.

---

## Relation to Prior Work (`fewnomial-switching-and-growth`)

This work builds directly on our earlier 2-state monomial switching framework ([`fewnomial-switching-and-growth`](https://github.com/ivan-fr/fewnomial-switching-and-growth), [DOI: 10.5281/zenodo.24672997](https://doi.org/10.5281/zenodo.24672997)), which introduced the 2-state ON/OFF switch and the elementary 6-monomial witness `WitnessB23` for $B(2, 3) \ge 13$. While 2-state switching gave $B(3, 2) \ge 10$, $B(3, 3) \ge 17$, $B(4, 4) \ge 44$, $B(5, 5) \ge 130$, and $B(6, 6) \ge 351$ — later surpassed by Bihan's $\binom{n+k}{n} = 10, 20, 70, 252, 924$ — generalizing ON/OFF switching to a **$(k+1)$-floor cascaded nested tower** (**Universal Nested Elevator Lift**) together with the **Origin-Spike** mechanism raises these bounds to $11, 22, 73, 257, 930$ and exceeds $\binom{n+k}{n}$ across all codimensions $k \ge 2$.

---

## Headline Machine-Checked Theorems (`FewnomialElevator.MainRecords`)

Let $B(n, k)$ denote the maximum number of nondegenerate positive solutions in $\mathbb{R}_{>0}^n$ of a system of $n$ real polynomial (equivalently Laurent) equations supported on $m = n + k + 1$ common monomials (codimension $k = m - n - 1$). Note in particular that in dimension $n = 2$, codimension $k = 4$ corresponds to $m = 7$ monomials (Bihan bound $15$), while $m = 8$ monomials corresponds to $k = 5$ (Bihan bound $21$).

| Theorem (`FewnomialElevator.MainRecords`) | Statement | Bihan (`2612.02674`) | Our Proven Bound | Status / Attribution |
| :--- | :--- | :---: | :---: | :--- |
| `beats_bihan_k2` | $\forall n \ge 2,\; B(n, 2) \ge \binom{n+2}{2} + 1$ | $\binom{n+2}{2}$ | $\binom{n+2}{2} + 1$ | $n=2$: El Hilany (2018); **$n \ge 3$: new** |
| `beats_bihan_k3` | $\forall n \ge 2,\; B(n, 3) \ge \binom{n+3}{3} + (n - 1)$ | $\binom{n+3}{3}$ | $\binom{n+3}{3} + (n - 1)$ | **$+(n-1)$ for all $n \ge 2$** |
| `record_B23_13` | $B(2, 3) \ge 13$ ($m = 6$ monomials) | $10$ | **$13$** | $+3$ (reused from [Zenodo 24672997](https://doi.org/10.5281/zenodo.24672997)) |
| `record_B24_16` | $B(2, 4) \ge 16$ ($m = 7$ monomials, Origin-Spike) | $15$ | **$16$** | **$+1$ (new)** |
| `record_B34_36` | $B(3, 4) \ge 36$ ($m = 8$ monomials, 3D Elevator Lift) | $35$ | **$36$** | **$+1$ (new)** |
| `beats_bihan_k4_all_n` | $\forall n \ge 2,\; B(n, 4) > \binom{n+4}{4}$ | $\binom{n+4}{4}$ | $16, 36, 73, 133, 222, \dots$ | **strictly $> 0$ for all $n \ge 2$** |
| `record_diag_2` | $B(2, 2) \ge 7$ ($m = 5$ monomials) | $6$ | $7$ | El Hilany (2018); elementary nested witness |
| `record_diag_3` | $B(3, 3) \ge 22$ ($m = 7$ monomials) | $20$ | **$22$** | **$+2$ (new)** |
| `record_diag_4` | $B(4, 4) \ge 73$ ($m = 9$ monomials) | $70$ | **$73$** | **$+3$ (new)** |
| `record_diag_5` | $B(5, 5) \ge 257$ ($m = 11$ monomials) | $252$ | **$257$** | **$+5$ (new)** |
| `record_diag_6` | $B(6, 6) \ge 930$ ($m = 13$ monomials) | $924$ | **$930$** | **$+6$ (new)** |
| `beats_bihan_all_k_eventually` | $\forall k \ge 2,\; \exists N_0,\; \forall n \ge N_0,\; B(n, k) > \binom{n+k}{n}$ | $\binom{n+k}{n}$ | $\binom{n+k}{n} + \Omega(n^{k-2})$ | **$\Omega(n^{k-2})$ for every $k \ge 2$** |

---

## Architecture & Core Mechanisms

1. **Universal Nested Elevator Lift (`NestedTower.lean`):**
   Given a $(k+1)$-floor nested fewnomial tower in dimension $n$ whose $l$-th prefix system ($n + 1 + l$ monomials) has $R_l$ nondegenerate positive roots, `NestedTower.elevatorLift` introduces one new variable $z$ and one alternating-sign switching equation whose super-increasing exponents $0 = d_0 = \dots = d_n < d_{n+1} \ll \dots \ll d_{n+k+1}$ turn monomials **ON** one floor at a time ($z_0 \ll z_1 \ll \dots \ll z_k < 1$). Every prefix of the lifted $(n+1)$-dimensional system preserves the exact Pascal partial-sum count:
   $$R'_L = \sum_{l=0}^{L} R_l \qquad (0 \le L \le k).$$
   Iterating $m$ times (`NestedTower.iteratedLift`) lifts any 2D tower with $R_2 = 7 > 6$ to arbitrary dimension $n = 2 + m$, yielding a strict $\Omega(n^{k-2})$ excess over $\binom{n+k}{n}$ for **every** codimension $k \ge 2$ (`eventually_beats_bihan_of_tower22`). A full, self-contained human-readable proof is given in Section 2 of [`paper/fewnomial_elevator_lift.pdf`](paper/fewnomial_elevator_lift.pdf).

2. **Small-Exponent Infinite 2D Tower $T_{11}$ (`Tower11.lean`):**
   An explicit rational symmetric 2D system (exponents $\le 37$) with prefix root counts
   $$1 \to 3 \to 7 \to 11 \to 13 \to 16 \to 19 \to \cdots$$
   for $m = 3, 4, 5, 6, 7, 8, 9, \dots$ monomials (`tower11_inf`). Note that Floor 4 ($m = 7$, $k = 4$) has $13 < 15$ roots, while Floor 5 ($m = 8$, $k = 5$) has $16 < 21$ roots; lifting Floor 4 yields $B(n, 4) > \binom{n+4}{4}$ for all $n \ge 4$ (`73 > 70`, `133 > 126`, `222 > 210`, ...).

3. **Origin-Spike $+3$-Root Theorem (`WitnessB23Tower.lean`):**
   Starting from the $6$-monomial 2D witness for $B(2, 3) \ge 13$ (`WitnessB23.lean`), adding a single steep negative diagonal monomial $p_3 (xy)^{-2K}$ ($m = 7$, codimension $k = 4$) creates **3 new nondegenerate positive roots simultaneously** near $xy = r_{13}(1)^{1/2}$ (one new off-diagonal symmetric pair near $u = 1$ plus one new diagonal root), while preserving all 13 existing roots via quantitative $C^1$ persistence:
   $$1 \to 3 \to 3 \to 13 \to 16 \quad \Longrightarrow \quad B(2, 4) \ge 16 > 15 \quad\text{and}\quad B(3, 4) \ge 36 > 35.$$

---

## Repository Structure

```text
.github/workflows/ci.yml                 # Automated CI: Lean 4 build + axiom audit + 500-digit verifier + PDF build
paper/
  fewnomial_elevator_lift.tex            # Pure 7-bit ASCII LaTeX preprint with complete proof of Elevator Lift
  fewnomial_elevator_lift.pdf            # Compiled preprint PDF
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
    MainRecords.lean                     # All 11 headline theorems exceeding Bihan's binomial bound
    Audit.lean                           # `#print axioms` verification of all 19 core & headline theorems
scripts/
  verify_260digits.py                    # Standalone 500-digit mpmath independent primal root verifier
```

---

## Reproducing the Verification

### 1. Lean 4 Build & Axiom Audit (Pure Kernel, Zero `sorry`, Zero `native_decide`)

```bash
cd lean
lake exe cache get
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

- **Part 1 (`T_11` Floors 0–6, $m = 3 \dots 9$):** $1, 3, 7, 11, 13, 16, 19$ roots (max residual $\le 1.1 \times 10^{-411}$).
- **Part 2 (`T_16` Floors 0–4, $m = 3 \dots 7$):** $1, 3, 3, 13, 16$ roots (max residual $\le 2.4 \times 10^{-489}$), including $B(2, 4) \ge 16 > 15$ at $m = 7$.
- **Part 3 (Explicit 3D Elevator Lifts):**
  - `B(3, 2) >= 11 > 10` ($n=3, m=6$, 11 roots, max residual $8.2 \times 10^{-272}$),
  - `B(3, 3) >= 22 > 20` ($n=3, m=7$, 22 roots, max residual $1.5 \times 10^{-259}$),
  - `B(3, 4) >= 36 > 35` ($n=3, m=8$, 36 roots, max relative residual $1.1 \times 10^{-268}$).

---

## License

MIT License.
