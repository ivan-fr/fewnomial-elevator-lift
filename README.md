# Universal Nested Elevator Lift & Exponential-Step Slice Fewnomial Records

[![CI](https://github.com/ivan-fr/fewnomial-elevator-lift/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/fewnomial-elevator-lift/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24826802.svg)](https://doi.org/10.5281/zenodo.24826802)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France) · [ORCID: 0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

Pure **Lean 4.36.0** formalization (`18,596` lines across `12` modules), self-contained **LaTeX preprint** ([`paper/fewnomial_elevator_lift.pdf`](paper/fewnomial_elevator_lift.pdf)), and independent **500-digit primal verification** strictly improving upon the general binomial lower bound $B(n, k) \ge \binom{n+k}{n}$ of F. Bihan (*"Polynomial systems with $\binom{n+k}{n}$ positive solutions"*, [arXiv:2612.02674](https://arxiv.org/abs/2612.02674), Dec. 2026) across **two complementary infinite linear cones ($n > k \ge 2$ and $k \ge 3n$), all of $n \in \{2, 3\}$, all of $k \in \{2, 3, 4\}$, and five consecutive diagonals $n = k \in \{2, 3, 4, 5, 6\}$**.

In `arXiv:2612.02674`, Bihan constructed systems with $\binom{n+k}{n}$ positive solutions and noted that this was the best known general lower bound for all $(n, k)$ except $(n, k) = (2, 2)$, where $B(2, 2) \ge 7 > 6$ was first established by **Boulos El Hilany** (*"Constructing polynomial systems with many positive solutions using tropical geometry"*, *Rev. Mat. Complut.* **31** (2018), 525–544, [arXiv:1703.02272](https://arxiv.org/abs/1703.02272)). Combining the **Universal Nested Elevator Lift**, **2D Exponential-Step Slice Induction**, a new $6$-monomial bivariate witness attaining **$B(2, 3) \ge 14 > 10$**, and the **Origin-Spike** mechanism leaves only the narrow wedge $n \le k < 3n$ for $n \ge 4$ (with $n = k \in \{4, 5, 6\}$ already settled) open across the entire quadrant $n \ge 2, k \ge 2$.

---

## Relation to Prior Work (`fewnomial-switching-and-growth`)

This work builds directly on our earlier 2-state monomial switching framework ([`fewnomial-switching-and-growth`](https://github.com/ivan-fr/fewnomial-switching-and-growth), [DOI: 10.5281/zenodo.24672997](https://doi.org/10.5281/zenodo.24672997)), which introduced the 2-state ON/OFF switch and the elementary 6-monomial witness `WitnessB23` for $B(2, 3) \ge 13$. Generalizing ON/OFF switching to a **$(k+1)$-floor cascaded nested tower** (**Universal Nested Elevator Lift**), introducing **2D Exponential-Step Slice Induction** with Rolle–Descartes simplicity, and discovering the new $6$-monomial bivariate witness `WitnessB23_14` ($14$ nondegenerate positive roots) raises the small-dimension records to $B(2, 3) \ge 14$, $B(2, 4) \ge 17$, $B(2, 5) \ge 23$ (resolving Open Problem 1), $B(2, 6) \ge 30$, $B(3, 5) \ge 57$, $B(3, 6) \ge 87$, sharpens the asymptotic threshold from $N_0(k) = O(k^2)$ to the exact linear bound $N_0(k) = k + 1$ ($n > k \ge 2$), and settles the entire upper cone $k \ge 3n$.

---

## Headline Machine-Checked Theorems (`FewnomialElevator.MainRecords`)

Let $B(n, k)$ denote the maximum number of nondegenerate positive solutions in $\mathbb{R}_{>0}^n$ of a system of $n$ real polynomial (equivalently Laurent) equations supported on $m = n + k + 1$ common monomials (codimension $k = m - n - 1$).

| Theorem (`FewnomialElevator.MainRecords`) | Statement | Bihan (`2612.02674`) | Our Proven Bound | Status / Attribution |
| :--- | :--- | :---: | :---: | :--- |
| `record_B23_14` | $B(2, 3) \ge 14$ ($m = 6$ monomials) | $10$ | **$14$** | **$+4$ (new world record; beats $13$)** |
| `record_B24_17` | $B(2, 4) \ge 17$ ($m = 7$ monomials, Slice Induction) | $15$ | **$17$** | **$+2$ (new world record; beats $16$)** |
| `record_B25_23` | $B(2, 5) \ge 23$ ($m = 8$ monomials, Slice Induction) | $21$ | **$23$** | **$+2$ (Open Problem 1 resolved)** |
| `record_B26_30` | $B(2, 6) \ge 30$ ($m = 9$ monomials, Slice Induction) | $28$ | **$30$** | **$+2$ (new)** |
| `record_B34_36` | $B(3, 4) \ge 36$ ($m = 8$ monomials, Origin-Spike + Lift) | $35$ | **$36$** | **$+1$ (new)** |
| `record_B35_57` | $B(3, 5) \ge 57$ ($m = 9$ monomials, Slice Tower + Lift) | $56$ | **$57$** | **$+1$ (new)** |
| `record_B36_87` | $B(3, 6) \ge 87$ ($m = 10$ monomials, Slice Tower + Lift) | $84$ | **$87$** | **$+3$ (new)** |
| `beats_bihan_n2_ge4` | $\forall k \ge 4,\; B(2, k) \ge \binom{k+2}{2} + 2$ | $\binom{k+2}{2}$ | $\binom{k+2}{2} + 2$ | **$+2$ for all $k \ge 4$** |
| `beats_bihan_n2_all_k` | $\forall k \ge 2,\; B(2, k) > \binom{2+k}{2}$ | $\binom{2+k}{2}$ | $> \binom{2+k}{2}$ | **complete 2D coverage** |
| `beats_bihan_n3_ge5` | $\forall k \ge 5,\; B(3, k) \ge \binom{k+3}{3} + (2k - 9)$ | $\binom{k+3}{3}$ | $\binom{k+3}{3} + (2k - 9)$ | **$+(2k-9)$ for all $k \ge 5$** |
| `beats_bihan_n3_all_k` | $\forall k \ge 2,\; B(3, k) > \binom{3+k}{3}$ | $\binom{3+k}{3}$ | $> \binom{3+k}{3}$ | **complete 3D coverage** |
| `beats_bihan_k2` | $\forall n \ge 2,\; B(n, 2) \ge \binom{n+2}{2} + 1$ | $\binom{n+2}{2}$ | $\binom{n+2}{2} + 1$ | $n=2$: El Hilany (2018); **$n \ge 3$: new** |
| `beats_bihan_k3` | $\forall n \ge 2,\; B(n, 3) \ge \binom{n+3}{3} + (n - 1)$ | $\binom{n+3}{3}$ | $\binom{n+3}{3} + (n - 1)$ | **$+(n-1)$ for all $n \ge 2$** |
| `beats_bihan_k4_all_n` | $\forall n \ge 2,\; B(n, 4) > \binom{n+4}{4}$ | $\binom{n+4}{4}$ | $17, 36, 73, 133, 222, \dots$ | **strictly $> 0$ for all $n \ge 2$** |
| `record_diag_2`–`6` | $B(n, n) \ge 7, 22, 73, 257, 930$ ($n = 2..6$) | $6, 20, 70, 252, 924$ | **$7, 22, 73, 257, 930$** | **$+1, +2, +3, +5, +6$** |
| `beats_bihan_n_gt_k` | $\forall k \ge 2,\; \forall n > k,\; B(n, k) > \binom{n+k}{n}$ | $\binom{n+k}{n}$ | $> \binom{n+k}{n}$ | **entire half-plane ($N_0(k) = k + 1$)** |
| `beats_bihan_k_ge_3n` | $\forall n \ge 2,\; \forall k \ge 3n,\; B(n, k) > \binom{n+k}{n}$ | $\binom{n+k}{n}$ | $> \binom{n+k}{n}$ | **entire upper cone $k \ge 3n$** |

*(Legacy v1 records `record_B23_13`, `record_B24_16`, and `beats_bihan_all_k_eventually` remain exported for backward compatibility.)*

---

## Architecture & Core Mechanisms

1. **Universal Nested Elevator Lift (`NestedTower.lean`):**
   Given a $(k+1)$-floor nested fewnomial tower in dimension $n$ with prefix root counts $(R_0, \dots, R_k)$, `NestedTower.elevatorLift` introduces one new variable $z$ and one alternating-sign switching equation whose super-increasing exponents $0 = d_0 = \dots = d_n < d_{n+1} \ll \dots \ll d_{n+k+1}$ turn monomials **ON** one floor at a time ($z_0 \ll z_1 \ll \dots \ll z_k < 1$), yielding exact Pascal partial-sum prefix counts:
   $$R'_L = \sum_{l=0}^{L} R_l \qquad (0 \le L \le k).$$

2. **2D Exponential-Step Slice Induction (`ExponentialSlice.lean`):**
   Given a 2D `SliceTower` whose top floor has a unique maximal $x$-exponent $A_{\max}$ ($c_{0, j_{\mathrm{lead}}} \neq 0$) and a horizontal log-slice $v_*$ strictly above all $R_k$ base roots with $S$ simple zeros of $F_1 = 0$ (certified via Rolle–Descartes simplicity `expSum_simple_of_strictMono_roots`) and $a_0$ active zeros sharing a strict sign of $F_2$, `SliceTower.step` appends a single monomial $(A_{\max} + 1, D)$ (Stage A: $D \to \infty$; Stage B: tiny opposite-sign $c_{\mathrm{new}}$) to obtain $R_k + a_0$ roots and $S + 1$ **all-active** slice roots on $v_{**} > v_*$. Iterating $t$ times adds $+a_0, +(S+1), +(S+2), \dots, +(S+t-1)$ roots!

3. **Half-Plane Dominance $n > k \ge 2$ (`Tower22Slice.lean`):**
   Applying $\mathrm{GL}_2(\Z)$ $\bigl(\begin{smallmatrix}-1 & 1 \\ -8 & 7\end{smallmatrix}\bigr)$ and row combination $F_1 + \frac{101}{100} F_2$ to the $(1, 3, 7)$ base of $T_{11}$ produces a horizontal slice at $Y = 1400$ with $S = 4$ simple roots and $a_0 = 2$ active roots, yielding 2D floor counts $(1, 3, 7, 9, 14, 20, \dots)$ ($R_j = \binom{j+2}{2} - 1$ for $j \ge 3$). Lifting $n - 2$ times gives exact excess $\binom{m+k-3}{k-2} - \binom{m+k-3}{k-3} > 0 \iff n > k$, sharpening $N_0(k)$ from $O(k^2)$ to $N_0(k) = k + 1$.

4. **New World-Record Witness $B(2, 3) \ge 14$ & Upper Cone $k \ge 3n$ (`WitnessB23_14.lean`):**
   An explicit $6$-monomial symmetric-antisymmetric 2D Laurent system with exponents $(0,0), (116,0), (0,116), (108,108), (-653,159), (159,-653)$ attains $14$ nondegenerate positive roots (6 off-diagonal pairs + 2 diagonal roots, the second just $9.63 \times 10^{-12}$ above the pitchfork $s^{305} = 7$). Under $\mathrm{GL}_2(\Z)$ $\bigl(\begin{smallmatrix}0 & 1 \\ -1 & 16\end{smallmatrix}\bigr)$ and $F_1 + (-p_1 + \varepsilon) F_2$, the horizontal slice $Y = 27/20$ has $S = 5$ simple roots with $a_0 = 3$ active roots, generating the infinite tower $(1, 2, 0, 14, 17, 23, 30, \dots)$ ($R_j = \binom{j+2}{2} + 2$ for $j \ge 4$), which settles all of $n = 2$, all of $n = 3$, and the entire upper cone $k \ge 3n$!

5. **Small-Exponent Infinite Tower $T_{11}$ & Origin-Spike (`Tower11.lean`, `WitnessB23Tower.lean`):**
   Retained for sharp closed-form bounds across all $n \ge 2$ at $k \in \{2, 3, 4\}$, diagonals $n = k \in \{2..6\}$, and $B(3, 4) \ge 36 > 35$.

---

## Repository Structure

```text
.github/workflows/ci.yml                 # Automated CI: Lean 4 build + 37-theorem axiom audit + 500-digit verifier + PDF build
paper/
  fewnomial_elevator_lift.tex            # Pure 7-bit ASCII LaTeX preprint with complete proofs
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
    ExponentialSlice.lean                # 2D Exponential-Step Slice Induction & Rolle-Descartes simplicity
    Tower22Slice.lean                    # Slice tower on B(2,2)>=7 & Half-Plane Dominance theorem (n > k >= 2)
    WitnessB23_14.lean                   # World record B(2,3)>=14, B(2,k)>=C(k+2,2)+2, n=3 coverage, cone k>=3n
    MainRecords.lean                     # All headline theorems exceeding Bihan's binomial bound
    Audit.lean                           # `#print axioms` verification of all 37 core & headline theorems
scripts/
  verify_260digits.py                    # Standalone 500-digit mpmath independent primal root verifier (22 systems)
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

All 37 core and headline theorems in `Audit.lean` print exclusively the three standard Lean 4 axioms:
```text
[propext, Classical.choice, Quot.sound]
```
with **zero** `sorryAx`, **zero** `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), and **zero** custom axioms.

### 2. Independent 500-Digit Primal Multivariate Verification (`mpmath`)

```bash
python3 scripts/verify_260digits.py
```

Independently certifies all **22 explicit multivariate systems** directly on the primal Laurent equations $F(x) = 0$ (positivity $x_i > 0$, residual $< 10^{-259}$, nonvanishing log-Jacobian determinant, and strict root separation):

- **Part 1 (`T_11` Floors 0–6, $m = 3 \dots 9$):** $1, 3, 7, 11, 13, 16, 19$ roots (max residual $\le 1.1 \times 10^{-411}$).
- **Part 2 (`T_16` Floors 0–4, $m = 3 \dots 7$):** $1, 3, 3, 13, 16$ roots (max residual $\le 2.4 \times 10^{-489}$).
- **Part 3 (Explicit 3D Elevator Lifts):** `B(3,2) >= 11`, `B(3,3) >= 22`, `B(3,4) >= 36` (max residual $\le 1.5 \times 10^{-259}$).
- **Part 4 (`WitnessB23_14` & Exponential-Step Slice Induction + 3D Lift):**
  - `W14` Floors 0, 1, 3: $1, 2, \mathbf{14}$ roots (`B(2,3) >= 14 > 10`, max residual $3.7 \times 10^{-498}$),
  - Slice Step 1 ($m = 7$): $\mathbf{17}$ roots (`B(2,4) >= 17 > 15`, max relative residual $1.1 \times 10^{-317}$),
  - Slice Step 2 ($m = 8$): $\mathbf{23}$ roots (`B(2,5) >= 23 > 21`, max relative residual $1.1 \times 10^{-317}$),
  - 3D Lift ($n = 3, m = 9$): $\mathbf{57}$ roots (`B(3,5) >= 57 > 56`, max relative residual $4.9 \times 10^{-269}$).
- **Part 5 (`Tower22Slice` Horizontal Slice Witness):** $Y = 1400$ slice ($4$ simple roots, $2$ active) and explicit 1-step extension ($9$ roots, max relative residual $2.9 \times 10^{-345}$).

---

## License

MIT License.
