import FewnomialElevator.ExponentialSlice
import FewnomialElevator.Tower11
import FewnomialElevator.WitnessB23Tower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped BigOperators

namespace FewnomialElevator

/-! # World Record `B(2, 3) ≥ 14`, Exponential-Slice Tower, and Cones Beating Bihan

We construct an explicit 2-variable, 6-monomial (`k = 3`) symmetric-antisymmetric Laurent system
with exact integer exponents and rational coefficients:
```
  e₀ = (0, 0),    e₁ = (116, 0),    e₂ = (0, 116),
  e₃ = (108, 108), e₄ = (-653, 159), e₅ = (159, -653),

  F₁(x, y) = w₀ + x¹¹⁶ + y¹¹⁶ + w₁ x¹⁰⁸ y¹⁰⁸ + p₁ (x⁻⁶⁵³ y¹⁵⁹ + x¹⁵⁹ y⁻⁶⁵³),
  F₂(x, y) = (x¹¹⁶ - y¹¹⁶) + (x⁻⁶⁵³ y¹⁵⁹ - x¹⁵⁹ y⁻⁶⁵³),
```
with exact rational coefficients
`p₁ = -10964711 / 500000000`, `w₀ = -1097628801 / 1250000000`, `w₁ = -5041687523 / 5000000000`.

### Main Results Formalized in Pure Lean 4
1. **`bound_B23_ge_14`**: `AttainsFewnomialBound 2 3 14` (6 off-diagonal symmetric root pairs +
   2 nondegenerate diagonal roots, strictly beating the previous record `B(2, 3) ≥ 13`).
2. **`towerB23_14_base`**: `NestedTower 2 3 ![1, 2, 0, 14]`.
3. **`exists_sliceTower_B23_14`**: Unimodular `GL₂(ℤ)` transform `[[0, 1], [-1, 16]]` + row
   combination `F₁ ↦ F₁ + (-p₁ + ε) F₂` at `v_* = log(27/20)` yields a 5-root `SliceTower` with
   `active.card = 3` (all 5 slice roots automatically simple by `expSum_simple_of_strictMono_roots`),
   generating 2D nested towers at EVERY codimension `k ≥ 3` with floor counts:
   ```
     [1, 2, 0, 14, 17, 23, 30, 38, 47, ...],   R_j = C(j + 2, 2) + 2  for all j ≥ 4.
   ```
4. **New Concrete Records & Complete Small-Dimension Coverage**:
   - `B(2, 4) ≥ 17 > 15` (beats previous record `16`),
   - `B(2, 5) ≥ 23 > 21` (**resolves Open Problem 1**),
   - `B(2, 6) ≥ 30 > 28`, `B(3, 5) ≥ 57 > 56`, `B(3, 6) ≥ 87 > 84`,
   - **`beats_bihan_n2_all_k`**: `B(2, k) > C(k + 2, 2)` for ALL `k ≥ 2`
     (and `B(2, k) ≥ C(k + 2, 2) + 2` for ALL `k ≥ 3`),
   - **`beats_bihan_n3_all_k`**: `B(3, k) > C(k + 3, 3)` for ALL `k ≥ 2`,
   - **`beats_bihan_large_k`**: `B(n, k) > C(n + k, n)` for ALL `n ≥ 2` and ALL `k ≥ 3 * n`!
-/

namespace WitnessB23_14

open ExponentialSlice

set_option maxRecDepth 4000

/-! ## Section 1: Squaring-Chain Power Certification Helpers -/

/-- An 8-step rounded-down squaring chain certifying `c_k ≤ x^(2^(k+1))` for `k = 0..7`. -/
structure SqChainLo (x : ℝ) where
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ
  q4 : ℝ
  q5 : ℝ
  q6 : ℝ
  q7 : ℝ
  q8 : ℝ
  hx : 0 ≤ x
  h1_pos : 0 ≤ q1
  h2_pos : 0 ≤ q2
  h3_pos : 0 ≤ q3
  h4_pos : 0 ≤ q4
  h5_pos : 0 ≤ q5
  h6_pos : 0 ≤ q6
  h7_pos : 0 ≤ q7
  h8_pos : 0 ≤ q8
  h1 : q1 ≤ x * x
  h2 : q2 ≤ q1 * q1
  h3 : q3 ≤ q2 * q2
  h4 : q4 ≤ q3 * q3
  h5 : q5 ≤ q4 * q4
  h6 : q6 ≤ q5 * q5
  h7 : q7 ≤ q6 * q6
  h8 : q8 ≤ q7 * q7

/-- An 8-step rounded-up squaring chain certifying `x^(2^(k+1)) ≤ c_k` for `k = 0..7`. -/
structure SqChainHi (x : ℝ) where
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ
  q4 : ℝ
  q5 : ℝ
  q6 : ℝ
  q7 : ℝ
  q8 : ℝ
  hx : 0 ≤ x
  h1 : x * x ≤ q1
  h2 : q1 * q1 ≤ q2
  h3 : q2 * q2 ≤ q3
  h4 : q3 * q3 ≤ q4
  h5 : q4 * q4 ≤ q5
  h6 : q5 * q5 ≤ q6
  h7 : q6 * q6 ≤ q7
  h8 : q7 * q7 ≤ q8

private lemma mul_le_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul hab hab ha (le_trans ha hab)

lemma SqChainLo.le_pow2 {x : ℝ} (c : SqChainLo x) : c.q1 ≤ x ^ (2 : ℕ) := by
  simpa [sq] using c.h1
lemma SqChainLo.le_pow4 {x : ℝ} (c : SqChainLo x) : c.q2 ≤ x ^ (4 : ℕ) := by
  have h : x ^ (4 : ℕ) = x ^ (2 : ℕ) * x ^ (2 : ℕ) := by ring
  rw [h]; exact le_trans c.h2 (mul_le_mul_sq c.h1_pos c.le_pow2)
lemma SqChainLo.le_pow8 {x : ℝ} (c : SqChainLo x) : c.q3 ≤ x ^ (8 : ℕ) := by
  have h : x ^ (8 : ℕ) = x ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
  rw [h]; exact le_trans c.h3 (mul_le_mul_sq c.h2_pos c.le_pow4)
lemma SqChainLo.le_pow16 {x : ℝ} (c : SqChainLo x) : c.q4 ≤ x ^ (16 : ℕ) := by
  have h : x ^ (16 : ℕ) = x ^ (8 : ℕ) * x ^ (8 : ℕ) := by ring
  rw [h]; exact le_trans c.h4 (mul_le_mul_sq c.h3_pos c.le_pow8)
lemma SqChainLo.le_pow32 {x : ℝ} (c : SqChainLo x) : c.q5 ≤ x ^ (32 : ℕ) := by
  have h : x ^ (32 : ℕ) = x ^ (16 : ℕ) * x ^ (16 : ℕ) := by ring
  rw [h]; exact le_trans c.h5 (mul_le_mul_sq c.h4_pos c.le_pow16)
lemma SqChainLo.le_pow64 {x : ℝ} (c : SqChainLo x) : c.q6 ≤ x ^ (64 : ℕ) := by
  have h : x ^ (64 : ℕ) = x ^ (32 : ℕ) * x ^ (32 : ℕ) := by ring
  rw [h]; exact le_trans c.h6 (mul_le_mul_sq c.h5_pos c.le_pow32)
lemma SqChainLo.le_pow128 {x : ℝ} (c : SqChainLo x) : c.q7 ≤ x ^ (128 : ℕ) := by
  have h : x ^ (128 : ℕ) = x ^ (64 : ℕ) * x ^ (64 : ℕ) := by ring
  rw [h]; exact le_trans c.h7 (mul_le_mul_sq c.h6_pos c.le_pow64)
lemma SqChainLo.le_pow256 {x : ℝ} (c : SqChainLo x) : c.q8 ≤ x ^ (256 : ℕ) := by
  have h : x ^ (256 : ℕ) = x ^ (128 : ℕ) * x ^ (128 : ℕ) := by ring
  rw [h]; exact le_trans c.h8 (mul_le_mul_sq c.h7_pos c.le_pow128)

lemma SqChainHi.pow2_le {x : ℝ} (c : SqChainHi x) : x ^ (2 : ℕ) ≤ c.q1 := by
  simpa [sq] using c.h1
lemma SqChainHi.pow4_le {x : ℝ} (c : SqChainHi x) : x ^ (4 : ℕ) ≤ c.q2 := by
  have h : x ^ (4 : ℕ) = x ^ (2 : ℕ) * x ^ (2 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 2) c.pow2_le) c.h2
lemma SqChainHi.pow8_le {x : ℝ} (c : SqChainHi x) : x ^ (8 : ℕ) ≤ c.q3 := by
  have h : x ^ (8 : ℕ) = x ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 4) c.pow4_le) c.h3
lemma SqChainHi.pow16_le {x : ℝ} (c : SqChainHi x) : x ^ (16 : ℕ) ≤ c.q4 := by
  have h : x ^ (16 : ℕ) = x ^ (8 : ℕ) * x ^ (8 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 8) c.pow8_le) c.h4
lemma SqChainHi.pow32_le {x : ℝ} (c : SqChainHi x) : x ^ (32 : ℕ) ≤ c.q5 := by
  have h : x ^ (32 : ℕ) = x ^ (16 : ℕ) * x ^ (16 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 16) c.pow16_le) c.h5
lemma SqChainHi.pow64_le {x : ℝ} (c : SqChainHi x) : x ^ (64 : ℕ) ≤ c.q6 := by
  have h : x ^ (64 : ℕ) = x ^ (32 : ℕ) * x ^ (32 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 32) c.pow32_le) c.h6
lemma SqChainHi.pow128_le {x : ℝ} (c : SqChainHi x) : x ^ (128 : ℕ) ≤ c.q7 := by
  have h : x ^ (128 : ℕ) = x ^ (64 : ℕ) * x ^ (64 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 64) c.pow64_le) c.h7
lemma SqChainHi.pow256_le {x : ℝ} (c : SqChainHi x) : x ^ (256 : ℕ) ≤ c.q8 := by
  have h : x ^ (256 : ℕ) = x ^ (128 : ℕ) * x ^ (128 : ℕ) := by ring
  rw [h]; exact le_trans (mul_le_mul_sq (pow_nonneg c.hx 128) c.pow128_le) c.h8

-- Binary decompositions of all exponents used in WitnessB23_14:
-- 305 = 256 + 32 + 16 + 1
-- 247 = 128 + 64 + 32 + 16 + 4 + 2 + 1
-- 355 = 256 + 64 + 32 + 2 + 1
--  58 = 32 + 16 + 8 + 2
-- 108 = 64 + 32 + 8 + 4
--  57 = 32 + 16 + 8 + 1
-- 248 = 128 + 64 + 32 + 16 + 8
-- 107 = 64 + 32 + 8 + 2 + 1

private lemma pow_add_mul {x : ℝ} (a b : ℕ) : x ^ (a + b) = x ^ a * x ^ b := pow_add x a b

lemma SqChainLo.le_pow305 {x : ℝ} (c : SqChainLo x) :
    x * c.q4 * c.q5 * c.q8 ≤ x ^ (305 : ℕ) := by
  have h : x ^ (305 : ℕ) = x * x ^ (16 : ℕ) * x ^ (32 : ℕ) * x ^ (256 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add]
  rw [h]
  have h1 : x * c.q4 ≤ x * x ^ (16 : ℕ) := mul_le_mul_of_nonneg_left c.le_pow16 c.hx
  have h2 : x * c.q4 * c.q5 ≤ x * x ^ (16 : ℕ) * x ^ (32 : ℕ) :=
    mul_le_mul h1 c.le_pow32 c.h5_pos (mul_nonneg c.hx (pow_nonneg c.hx 16))
  exact mul_le_mul h2 c.le_pow256 c.h8_pos
    (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 16)) (pow_nonneg c.hx 32))

lemma SqChainHi.pow305_le {x : ℝ} (c : SqChainHi x) :
    x ^ (305 : ℕ) ≤ x * c.q4 * c.q5 * c.q8 := by
  have h : x ^ (305 : ℕ) = x * x ^ (16 : ℕ) * x ^ (32 : ℕ) * x ^ (256 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add]
  rw [h]
  have h1 : x * x ^ (16 : ℕ) ≤ x * c.q4 := mul_le_mul_of_nonneg_left c.pow16_le c.hx
  have hq4 : 0 ≤ c.q4 := le_trans (pow_nonneg c.hx 16) c.pow16_le
  have h2 : x * x ^ (16 : ℕ) * x ^ (32 : ℕ) ≤ x * c.q4 * c.q5 :=
    mul_le_mul h1 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg c.hx hq4)
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  exact mul_le_mul h2 c.pow256_le (pow_nonneg c.hx 256) (mul_nonneg (mul_nonneg c.hx hq4) hq5)

lemma SqChainLo.le_pow247 {x : ℝ} (c : SqChainLo x) :
    x * c.q1 * c.q2 * c.q4 * c.q5 * c.q6 * c.q7 ≤ x ^ (247 : ℕ) := by
  have h : x ^ (247 : ℕ) = x * x ^ (2 : ℕ) * x ^ (4 : ℕ) * x ^ (16 : ℕ) *
      x ^ (32 : ℕ) * x ^ (64 : ℕ) * x ^ (128 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul_of_nonneg_left c.le_pow2 c.hx
  have h2 := mul_le_mul h1 c.le_pow4 c.h2_pos (mul_nonneg c.hx (pow_nonneg c.hx 2))
  have h3 := mul_le_mul h2 c.le_pow16 c.h4_pos
    (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 4))
  have h4 := mul_le_mul h3 c.le_pow32 c.h5_pos
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 4)) (pow_nonneg c.hx 16))
  have h5 := mul_le_mul h4 c.le_pow64 c.h6_pos
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 4)) (pow_nonneg c.hx 16)) (pow_nonneg c.hx 32))
  exact mul_le_mul h5 c.le_pow128 c.h7_pos
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 4)) (pow_nonneg c.hx 16)) (pow_nonneg c.hx 32)) (pow_nonneg c.hx 64))

lemma SqChainHi.pow247_le {x : ℝ} (c : SqChainHi x) :
    x ^ (247 : ℕ) ≤ x * c.q1 * c.q2 * c.q4 * c.q5 * c.q6 * c.q7 := by
  have h : x ^ (247 : ℕ) = x * x ^ (2 : ℕ) * x ^ (4 : ℕ) * x ^ (16 : ℕ) *
      x ^ (32 : ℕ) * x ^ (64 : ℕ) * x ^ (128 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq1 : 0 ≤ c.q1 := le_trans (pow_nonneg c.hx 2) c.pow2_le
  have hq2 : 0 ≤ c.q2 := le_trans (pow_nonneg c.hx 4) c.pow4_le
  have hq4 : 0 ≤ c.q4 := le_trans (pow_nonneg c.hx 16) c.pow16_le
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  have hq6 : 0 ≤ c.q6 := le_trans (pow_nonneg c.hx 64) c.pow64_le
  have h1 := mul_le_mul_of_nonneg_left c.pow2_le c.hx
  have h2 := mul_le_mul h1 c.pow4_le (pow_nonneg c.hx 4) (mul_nonneg c.hx hq1)
  have h3 := mul_le_mul h2 c.pow16_le (pow_nonneg c.hx 16) (mul_nonneg (mul_nonneg c.hx hq1) hq2)
  have h4 := mul_le_mul h3 c.pow32_le (pow_nonneg c.hx 32)
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx hq1) hq2) hq4)
  have h5 := mul_le_mul h4 c.pow64_le (pow_nonneg c.hx 64)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c.hx hq1) hq2) hq4) hq5)
  exact mul_le_mul h5 c.pow128_le (pow_nonneg c.hx 128)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c.hx hq1) hq2) hq4) hq5) hq6)

lemma SqChainLo.le_pow355 {x : ℝ} (c : SqChainLo x) :
    x * c.q1 * c.q5 * c.q6 * c.q8 ≤ x ^ (355 : ℕ) := by
  have h : x ^ (355 : ℕ) = x * x ^ (2 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) * x ^ (256 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul_of_nonneg_left c.le_pow2 c.hx
  have h2 := mul_le_mul h1 c.le_pow32 c.h5_pos (mul_nonneg c.hx (pow_nonneg c.hx 2))
  have h3 := mul_le_mul h2 c.le_pow64 c.h6_pos
    (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 32))
  exact mul_le_mul h3 c.le_pow256 c.h8_pos
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 32)) (pow_nonneg c.hx 64))

lemma SqChainHi.pow355_le {x : ℝ} (c : SqChainHi x) :
    x ^ (355 : ℕ) ≤ x * c.q1 * c.q5 * c.q6 * c.q8 := by
  have h : x ^ (355 : ℕ) = x * x ^ (2 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) * x ^ (256 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq1 : 0 ≤ c.q1 := le_trans (pow_nonneg c.hx 2) c.pow2_le
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  have hq6 : 0 ≤ c.q6 := le_trans (pow_nonneg c.hx 64) c.pow64_le
  have h1 := mul_le_mul_of_nonneg_left c.pow2_le c.hx
  have h2 := mul_le_mul h1 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg c.hx hq1)
  have h3 := mul_le_mul h2 c.pow64_le (pow_nonneg c.hx 64) (mul_nonneg (mul_nonneg c.hx hq1) hq5)
  exact mul_le_mul h3 c.pow256_le (pow_nonneg c.hx 256)
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx hq1) hq5) hq6)

lemma SqChainLo.le_pow58 {x : ℝ} (c : SqChainLo x) :
    c.q1 * c.q3 * c.q4 * c.q5 ≤ x ^ (58 : ℕ) := by
  have h : x ^ (58 : ℕ) = x ^ (2 : ℕ) * x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul c.le_pow2 c.le_pow8 c.h3_pos (pow_nonneg c.hx 2)
  have h2 := mul_le_mul h1 c.le_pow16 c.h4_pos (mul_nonneg (pow_nonneg c.hx 2) (pow_nonneg c.hx 8))
  exact mul_le_mul h2 c.le_pow32 c.h5_pos
    (mul_nonneg (mul_nonneg (pow_nonneg c.hx 2) (pow_nonneg c.hx 8)) (pow_nonneg c.hx 16))

lemma SqChainHi.pow58_le {x : ℝ} (c : SqChainHi x) :
    x ^ (58 : ℕ) ≤ c.q1 * c.q3 * c.q4 * c.q5 := by
  have h : x ^ (58 : ℕ) = x ^ (2 : ℕ) * x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq1 : 0 ≤ c.q1 := le_trans (pow_nonneg c.hx 2) c.pow2_le
  have hq3 : 0 ≤ c.q3 := le_trans (pow_nonneg c.hx 8) c.pow8_le
  have hq4 : 0 ≤ c.q4 := le_trans (pow_nonneg c.hx 16) c.pow16_le
  have h1 := mul_le_mul c.pow2_le c.pow8_le (pow_nonneg c.hx 8) hq1
  have h2 := mul_le_mul h1 c.pow16_le (pow_nonneg c.hx 16) (mul_nonneg hq1 hq3)
  exact mul_le_mul h2 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg (mul_nonneg hq1 hq3) hq4)

lemma SqChainLo.le_pow108 {x : ℝ} (c : SqChainLo x) :
    c.q2 * c.q3 * c.q5 * c.q6 ≤ x ^ (108 : ℕ) := by
  have h : x ^ (108 : ℕ) = x ^ (4 : ℕ) * x ^ (8 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul c.le_pow4 c.le_pow8 c.h3_pos (pow_nonneg c.hx 4)
  have h2 := mul_le_mul h1 c.le_pow32 c.h5_pos (mul_nonneg (pow_nonneg c.hx 4) (pow_nonneg c.hx 8))
  exact mul_le_mul h2 c.le_pow64 c.h6_pos
    (mul_nonneg (mul_nonneg (pow_nonneg c.hx 4) (pow_nonneg c.hx 8)) (pow_nonneg c.hx 32))

lemma SqChainHi.pow108_le {x : ℝ} (c : SqChainHi x) :
    x ^ (108 : ℕ) ≤ c.q2 * c.q3 * c.q5 * c.q6 := by
  have h : x ^ (108 : ℕ) = x ^ (4 : ℕ) * x ^ (8 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq2 : 0 ≤ c.q2 := le_trans (pow_nonneg c.hx 4) c.pow4_le
  have hq3 : 0 ≤ c.q3 := le_trans (pow_nonneg c.hx 8) c.pow8_le
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  have h1 := mul_le_mul c.pow4_le c.pow8_le (pow_nonneg c.hx 8) hq2
  have h2 := mul_le_mul h1 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg hq2 hq3)
  exact mul_le_mul h2 c.pow64_le (pow_nonneg c.hx 64) (mul_nonneg (mul_nonneg hq2 hq3) hq5)

lemma SqChainLo.le_pow57 {x : ℝ} (c : SqChainLo x) :
    x * c.q3 * c.q4 * c.q5 ≤ x ^ (57 : ℕ) := by
  have h : x ^ (57 : ℕ) = x * x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul_of_nonneg_left c.le_pow8 c.hx
  have h2 := mul_le_mul h1 c.le_pow16 c.h4_pos (mul_nonneg c.hx (pow_nonneg c.hx 8))
  exact mul_le_mul h2 c.le_pow32 c.h5_pos
    (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 8)) (pow_nonneg c.hx 16))

lemma SqChainHi.pow57_le {x : ℝ} (c : SqChainHi x) :
    x ^ (57 : ℕ) ≤ x * c.q3 * c.q4 * c.q5 := by
  have h : x ^ (57 : ℕ) = x * x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add]
  rw [h]
  have hq3 : 0 ≤ c.q3 := le_trans (pow_nonneg c.hx 8) c.pow8_le
  have hq4 : 0 ≤ c.q4 := le_trans (pow_nonneg c.hx 16) c.pow16_le
  have h1 := mul_le_mul_of_nonneg_left c.pow8_le c.hx
  have h2 := mul_le_mul h1 c.pow16_le (pow_nonneg c.hx 16) (mul_nonneg c.hx hq3)
  exact mul_le_mul h2 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg (mul_nonneg c.hx hq3) hq4)

lemma SqChainLo.le_pow248 {x : ℝ} (c : SqChainLo x) :
    c.q3 * c.q4 * c.q5 * c.q6 * c.q7 ≤ x ^ (248 : ℕ) := by
  have h : x ^ (248 : ℕ) = x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) *
      x ^ (64 : ℕ) * x ^ (128 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul c.le_pow8 c.le_pow16 c.h4_pos (pow_nonneg c.hx 8)
  have h2 := mul_le_mul h1 c.le_pow32 c.h5_pos (mul_nonneg (pow_nonneg c.hx 8) (pow_nonneg c.hx 16))
  have h3 := mul_le_mul h2 c.le_pow64 c.h6_pos
    (mul_nonneg (mul_nonneg (pow_nonneg c.hx 8) (pow_nonneg c.hx 16)) (pow_nonneg c.hx 32))
  exact mul_le_mul h3 c.le_pow128 c.h7_pos
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg c.hx 8) (pow_nonneg c.hx 16)) (pow_nonneg c.hx 32)) (pow_nonneg c.hx 64))

lemma SqChainHi.pow248_le {x : ℝ} (c : SqChainHi x) :
    x ^ (248 : ℕ) ≤ c.q3 * c.q4 * c.q5 * c.q6 * c.q7 := by
  have h : x ^ (248 : ℕ) = x ^ (8 : ℕ) * x ^ (16 : ℕ) * x ^ (32 : ℕ) *
      x ^ (64 : ℕ) * x ^ (128 : ℕ) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq3 : 0 ≤ c.q3 := le_trans (pow_nonneg c.hx 8) c.pow8_le
  have hq4 : 0 ≤ c.q4 := le_trans (pow_nonneg c.hx 16) c.pow16_le
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  have hq6 : 0 ≤ c.q6 := le_trans (pow_nonneg c.hx 64) c.pow64_le
  have h1 := mul_le_mul c.pow8_le c.pow16_le (pow_nonneg c.hx 16) hq3
  have h2 := mul_le_mul h1 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg hq3 hq4)
  have h3 := mul_le_mul h2 c.pow64_le (pow_nonneg c.hx 64) (mul_nonneg (mul_nonneg hq3 hq4) hq5)
  exact mul_le_mul h3 c.pow128_le (pow_nonneg c.hx 128)
    (mul_nonneg (mul_nonneg (mul_nonneg hq3 hq4) hq5) hq6)

lemma SqChainLo.le_pow107 {x : ℝ} (c : SqChainLo x) :
    x * c.q1 * c.q3 * c.q5 * c.q6 ≤ x ^ (107 : ℕ) := by
  have h : x ^ (107 : ℕ) = x * x ^ (2 : ℕ) * x ^ (8 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have h1 := mul_le_mul_of_nonneg_left c.le_pow2 c.hx
  have h2 := mul_le_mul h1 c.le_pow8 c.h3_pos (mul_nonneg c.hx (pow_nonneg c.hx 2))
  have h3 := mul_le_mul h2 c.le_pow32 c.h5_pos
    (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 8))
  exact mul_le_mul h3 c.le_pow64 c.h6_pos
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx (pow_nonneg c.hx 2)) (pow_nonneg c.hx 8)) (pow_nonneg c.hx 32))

lemma SqChainHi.pow107_le {x : ℝ} (c : SqChainHi x) :
    x ^ (107 : ℕ) ≤ x * c.q1 * c.q3 * c.q5 * c.q6 := by
  have h : x ^ (107 : ℕ) = x * x ^ (2 : ℕ) * x ^ (8 : ℕ) * x ^ (32 : ℕ) * x ^ (64 : ℕ) := by
    rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  rw [h]
  have hq1 : 0 ≤ c.q1 := le_trans (pow_nonneg c.hx 2) c.pow2_le
  have hq3 : 0 ≤ c.q3 := le_trans (pow_nonneg c.hx 8) c.pow8_le
  have hq5 : 0 ≤ c.q5 := le_trans (pow_nonneg c.hx 32) c.pow32_le
  have h1 := mul_le_mul_of_nonneg_left c.pow2_le c.hx
  have h2 := mul_le_mul h1 c.pow8_le (pow_nonneg c.hx 8) (mul_nonneg c.hx hq1)
  have h3 := mul_le_mul h2 c.pow32_le (pow_nonneg c.hx 32) (mul_nonneg (mul_nonneg c.hx hq1) hq3)
  exact mul_le_mul h3 c.pow64_le (pow_nonneg c.hx 64)
    (mul_nonneg (mul_nonneg (mul_nonneg c.hx hq1) hq3) hq5)

private lemma pow_le_pow_real {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ ha hab n

private lemma pow_pos_real {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n :=
  pow_pos ha n

private lemma continuous_pow_real (n : ℕ) : Continuous (fun x : ℝ => x ^ n) :=
  continuous_pow n

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma nondegen_of_det_ne_zero {S : LaurentSystem 2} {x : Fin 2 → ℝ}
    (hdet : logDerivLaurent (S 0) 0 x * logDerivLaurent (S 1) 1 x -
            logDerivLaurent (S 0) 1 x * logDerivLaurent (S 1) 0 x ≠ 0) :
    ∀ v : Fin 2 → ℝ, (∀ i : Fin 2, ∑ r : Fin 2, logDerivLaurent (S i) r x * v r = 0) → v = 0 := by
  intro v hv
  have h0 := hv 0
  have h1 := hv 1
  rw [Fin.sum_univ_two] at h0 h1
  have hv0 : (logDerivLaurent (S 0) 0 x * logDerivLaurent (S 1) 1 x -
      logDerivLaurent (S 0) 1 x * logDerivLaurent (S 1) 0 x) * v 0 = 0 := by
    linear_combination logDerivLaurent (S 1) 1 x * h0 - logDerivLaurent (S 0) 1 x * h1
  have hv1 : (logDerivLaurent (S 0) 0 x * logDerivLaurent (S 1) 1 x -
      logDerivLaurent (S 0) 1 x * logDerivLaurent (S 1) 0 x) * v 1 = 0 := by
    linear_combination -logDerivLaurent (S 1) 0 x * h0 + logDerivLaurent (S 0) 0 x * h1
  funext r
  rcases fin2_eq r with rfl | rfl
  · exact (mul_eq_zero.mp hv0).resolve_left hdet
  · exact (mul_eq_zero.mp hv1).resolve_left hdet

private lemma zpow_neg_nat (x : ℝ) (n : ℕ) : x ^ (-(n : ℤ)) = (x ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma zpow_neg_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    b ^ (-(n : ℤ)) ≤ a ^ (-(n : ℤ)) := by
  rw [zpow_neg_nat, zpow_neg_nat]
  exact inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ (le_of_lt ha) hab n)

private lemma zpow_neg_lt_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) (hn : n ≠ 0) :
    b ^ (-(n : ℤ)) < a ^ (-(n : ℤ)) := by
  rw [zpow_neg_nat, zpow_neg_nat]
  exact inv_strictAnti₀ (pow_pos ha n) (pow_lt_pow_left₀ hab (le_of_lt ha) hn)

private lemma exp_zpow_log {X : ℝ} (hX : 0 < X) (n : ℤ) :
    Real.exp ((n : ℝ) * Real.log X) = X ^ n := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hX, Real.rpow_intCast]

private lemma exp_nat_log {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log X) = X ^ n := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hX, Real.rpow_natCast]

private lemma rpow_inv_305_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b ^ (305 : ℕ)) :
    a ^ ((1 : ℝ) / 305) ≤ b := by
  have h1 : a ^ ((1 : ℝ) / 305) ≤ (b ^ (305 : ℕ)) ^ ((1 : ℝ) / 305) :=
    Real.rpow_le_rpow (le_of_lt ha) h (by norm_num)
  have h2 : (b ^ (305 : ℕ)) ^ ((1 : ℝ) / 305) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]; norm_num
  linarith

private lemma le_rpow_inv_305 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ (305 : ℕ) ≤ b) :
    a ≤ b ^ ((1 : ℝ) / 305) := by
  have h1 : (a ^ (305 : ℕ)) ^ ((1 : ℝ) / 305) ≤ b ^ ((1 : ℝ) / 305) :=
    Real.rpow_le_rpow (pow_nonneg (le_of_lt ha) 305) h (by norm_num)
  have h2 : (a ^ (305 : ℕ)) ^ ((1 : ℝ) / 305) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]; norm_num
  linarith

/-! ## Section 2: Explicit 6-Monomial System & 1D Curve / Diagonal Reductions -/

noncomputable def p1 : ℝ := -(10964711 : ℝ) / 500000000
noncomputable def w0 : ℝ := -(1097628801 : ℝ) / 1250000000
noncomputable def w1 : ℝ := -(5041687523 : ℝ) / 5000000000

def exps14 : Fin 6 → (Fin 2 → ℤ) :=
  ![![0, 0], ![116, 0], ![0, 116], ![108, 108], ![-653, 159], ![159, -653]]

noncomputable def coeffs14 : Fin 2 → Fin 6 → ℝ :=
  ![![w0, 1, 1, w1, p1, p1], ![0, 1, -1, 0, 1, -1]]

lemma exps14_inj : Function.Injective exps14 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [exps14] at h0 h1

lemma exps14_zero : exps14 ⟨0, by omega⟩ = 0 := by
  funext r; fin_cases r <;> rfl

/-- Explicit top-floor evaluation formulas for `F₁` and `F₂`. -/
noncomputable def F1_14 (x y : ℝ) : ℝ :=
  w0 + x ^ (116 : ℤ) + y ^ (116 : ℤ) + w1 * (x ^ (108 : ℤ) * y ^ (108 : ℤ)) +
    p1 * (x ^ (-653 : ℤ) * y ^ (159 : ℤ)) + p1 * (x ^ (159 : ℤ) * y ^ (-653 : ℤ))

noncomputable def F2_14 (x y : ℝ) : ℝ :=
  x ^ (116 : ℤ) - y ^ (116 : ℤ) + x ^ (-653 : ℤ) * y ^ (159 : ℤ) - x ^ (159 : ℤ) * y ^ (-653 : ℤ)

private lemma eval_top14_eq (x y : ℝ) :
    evalLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 0) ![x, y] = F1_14 x y ∧
    evalLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 1) ![x, y] = F2_14 x y := by
  have hfilt : prefixIdx 2 3 ((3 : Fin 4).val) = Finset.univ := by
    ext j; simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    change j.val ≤ 2 + 3; omega
  constructor
  · unfold towerPrefixSys
    rw [evalLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt, Fin.sum_univ_six]
    simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, F1_14, zpow_zero, mul_one, one_mul]
  · unfold towerPrefixSys
    rw [evalLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt, Fin.sum_univ_six]
    simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, F2_14, zpow_zero, mul_one, one_mul,
      zero_mul, neg_one_mul]
    ring

private lemma logDeriv_top14_eq (x y : ℝ) :
    logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 0) 0 ![x, y] =
      116 * x ^ (116 : ℤ) + 108 * w1 * (x ^ (108 : ℤ) * y ^ (108 : ℤ)) -
        653 * p1 * (x ^ (-653 : ℤ) * y ^ (159 : ℤ)) + 159 * p1 * (x ^ (159 : ℤ) * y ^ (-653 : ℤ)) ∧
    logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 0) 1 ![x, y] =
      116 * y ^ (116 : ℤ) + 108 * w1 * (x ^ (108 : ℤ) * y ^ (108 : ℤ)) +
        159 * p1 * (x ^ (-653 : ℤ) * y ^ (159 : ℤ)) - 653 * p1 * (x ^ (159 : ℤ) * y ^ (-653 : ℤ)) ∧
    logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 1) 0 ![x, y] =
      116 * x ^ (116 : ℤ) - 653 * (x ^ (-653 : ℤ) * y ^ (159 : ℤ)) -
        159 * (x ^ (159 : ℤ) * y ^ (-653 : ℤ)) ∧
    logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 1) 1 ![x, y] =
      -116 * y ^ (116 : ℤ) + 159 * (x ^ (-653 : ℤ) * y ^ (159 : ℤ)) +
        653 * (x ^ (159 : ℤ) * y ^ (-653 : ℤ)) := by
  have hfilt : prefixIdx 2 3 ((3 : Fin 4).val) = Finset.univ := by
    ext j; simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    change j.val ≤ 2 + 3; omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold towerPrefixSys
    rw [logDerivLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt, Fin.sum_univ_six]
    simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul]
    norm_num; try ring

/-- Off-diagonal curve polynomial `R₁₄(u) = 1 + (u² + u⁻²) + (u⁴ + u⁻⁴) + (u⁶ + u⁻⁶)`. -/
noncomputable def R14 (u : ℝ) : ℝ :=
  1 + (u ^ (2 : ℕ) + u⁻¹ ^ (2 : ℕ)) + (u ^ (4 : ℕ) + u⁻¹ ^ (4 : ℕ)) +
    (u ^ (6 : ℕ) + u⁻¹ ^ (6 : ℕ))

/-- `r₁₄(u) = R₁₄(u)^(1/305)`. -/
noncomputable def r14 (u : ℝ) : ℝ := (R14 u) ^ ((1 : ℝ) / 305)

/-- `H₁₄(u) = 2(u + u⁻¹) + 2(u³ + u⁻³) + 2(u⁵ + u⁻⁵) + (1 + p₁)(u⁷ + u⁻⁷)`. -/
noncomputable def H14 (u : ℝ) : ℝ :=
  2 * (u + u⁻¹) + 2 * (u ^ (3 : ℕ) + u⁻¹ ^ (3 : ℕ)) +
    2 * (u ^ (5 : ℕ) + u⁻¹ ^ (5 : ℕ)) + (1 + p1) * (u ^ (7 : ℕ) + u⁻¹ ^ (7 : ℕ))

/-- `G₁₄(u) = H₁₄(u) + w₀ r₁₄(u)²⁴⁷ + w₁ r₁₄(u)³⁵⁵`. -/
noncomputable def G14 (u : ℝ) : ℝ :=
  H14 u + w0 * (r14 u) ^ (247 : ℕ) + w1 * (r14 u) ^ (355 : ℕ)

/-- Explicit `u * R₁₄'(u)`. -/
noncomputable def uR14p (u : ℝ) : ℝ :=
  2 * (u ^ (2 : ℕ) - u⁻¹ ^ (2 : ℕ)) + 4 * (u ^ (4 : ℕ) - u⁻¹ ^ (4 : ℕ)) +
    6 * (u ^ (6 : ℕ) - u⁻¹ ^ (6 : ℕ))

/-- Explicit `u * H₁₄'(u)`. -/
noncomputable def uH14p (u : ℝ) : ℝ :=
  2 * (u - u⁻¹) + 6 * (u ^ (3 : ℕ) - u⁻¹ ^ (3 : ℕ)) +
    10 * (u ^ (5 : ℕ) - u⁻¹ ^ (5 : ℕ)) + 7 * (1 + p1) * (u ^ (7 : ℕ) - u⁻¹ ^ (7 : ℕ))

/-- `u * R₁₄(u) * G₁₄'(u) = P₁₄(u) - Q₁₄(u)` where both `P₁₄` and `Q₁₄` are strictly increasing on `u > 1`. -/
noncomputable def P14 (u : ℝ) : ℝ := R14 u * uH14p u

noncomputable def Q14 (u : ℝ) : ℝ :=
  uR14p u * (-(247 : ℝ) / 305 * w0 * (r14 u) ^ (247 : ℕ) - (355 : ℝ) / 305 * w1 * (r14 u) ^ (355 : ℕ))

lemma R14_pos {u : ℝ} (hu : 0 < u) : 0 < R14 u := by
  unfold R14; positivity

lemma r14_pos {u : ℝ} (hu : 0 < u) : 0 < r14 u :=
  Real.rpow_pos_of_pos (R14_pos hu) _

lemma r14_pow_305 {u : ℝ} (hu : 0 < u) : (r14 u) ^ (305 : ℕ) = R14 u := by
  unfold r14
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (R14_pos hu))]
  norm_num

private lemma hasDerivAt_inv_pow {u : ℝ} (hu : u ≠ 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ => t⁻¹ ^ n) (-(n : ℝ) * u⁻¹ ^ (n + 1)) u := by
  cases n with
  | zero =>
    simpa using (hasDerivAt_const u (1 : ℝ))
  | succ m =>
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ (2 : ℕ))⁻¹) u := hasDerivAt_inv hu
    have h2 : HasDerivAt (fun t : ℝ => t⁻¹ ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * u⁻¹ ^ m * -(u ^ (2 : ℕ))⁻¹) u := h1.pow (m + 1)
    refine h2.congr_deriv ?_
    rw [pow_succ, pow_succ, inv_pow, inv_pow]
    field_simp [hu]; ring

lemma hasDerivAt_R14 {u : ℝ} (hu : 0 < u) :
    HasDerivAt R14 (uR14p u / u) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hd2 := (hasDerivAt_pow 2 u).add (hasDerivAt_inv_pow hu0 2)
  have hd4 := (hasDerivAt_pow 4 u).add (hasDerivAt_inv_pow hu0 4)
  have hd6 := (hasDerivAt_pow 6 u).add (hasDerivAt_inv_pow hu0 6)
  have htot := (((hasDerivAt_const u (1 : ℝ)).add hd2).add hd4).add hd6
  have hfn : (fun t => (1 : ℝ) + (t ^ (2 : ℕ) + t⁻¹ ^ (2 : ℕ)) +
      (t ^ (4 : ℕ) + t⁻¹ ^ (4 : ℕ)) + (t ^ (6 : ℕ) + t⁻¹ ^ (6 : ℕ))) = R14 := rfl
  rw [← hfn]
  refine htot.congr_deriv ?_
  unfold uR14p
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one, inv_pow]
  field_simp [hu0]; ring

lemma hasDerivAt_H14 {u : ℝ} (hu : 0 < u) :
    HasDerivAt H14 (uH14p u / u) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hd1 := ((hasDerivAt_id u).add (hasDerivAt_inv hu0)).const_mul 2
  have hd3 := ((hasDerivAt_pow 3 u).add (hasDerivAt_inv_pow hu0 3)).const_mul 2
  have hd5 := ((hasDerivAt_pow 5 u).add (hasDerivAt_inv_pow hu0 5)).const_mul 2
  have hd7 := ((hasDerivAt_pow 7 u).add (hasDerivAt_inv_pow hu0 7)).const_mul (1 + p1)
  have htot := ((hd1.add hd3).add hd5).add hd7
  have hfn : (fun t => 2 * (t + t⁻¹) + 2 * (t ^ (3 : ℕ) + t⁻¹ ^ (3 : ℕ)) +
      2 * (t ^ (5 : ℕ) + t⁻¹ ^ (5 : ℕ)) + (1 + p1) * (t ^ (7 : ℕ) + t⁻¹ ^ (7 : ℕ))) = H14 := rfl
  rw [← hfn]
  refine htot.congr_deriv ?_
  unfold uH14p
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one, inv_pow]
  field_simp [hu0]; ring

lemma hasDerivAt_r14 {u : ℝ} (hu : 0 < u) :
    HasDerivAt r14 (r14 u * (uR14p u / (305 * u * R14 u))) u := by
  have hR := R14_pos hu
  have hR0 : R14 u ≠ 0 := ne_of_gt hR
  have hu0 : u ≠ 0 := ne_of_gt hu
  have h1 := (hasDerivAt_R14 hu).rpow_const (p := (1 : ℝ) / 305) (Or.inl hR0)
  have hfn : (fun t => (R14 t) ^ ((1 : ℝ) / 305)) = r14 := rfl
  rw [← hfn]
  refine h1.congr_deriv ?_
  have hsub : (R14 u) ^ ((1 : ℝ) / 305 - 1) = (R14 u) ^ ((1 : ℝ) / 305) / R14 u := by
    rw [Real.rpow_sub hR, Real.rpow_one]
  rw [hsub]
  field_simp [hu0, hR0]

lemma hasDerivAt_G14 {u : ℝ} (hu : 0 < u) :
    HasDerivAt G14 ((P14 u - Q14 u) / (u * R14 u)) u := by
  have hR := R14_pos hu
  have hR0 : R14 u ≠ 0 := ne_of_gt hR
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hr := hasDerivAt_r14 hu
  have hd1 := (hr.pow 247).const_mul w0
  have hd2 := (hr.pow 355).const_mul w1
  have htot := ((hasDerivAt_H14 hu).add hd1).add hd2
  have hfn : (fun t => H14 t + w0 * (r14 t) ^ (247 : ℕ) + w1 * (r14 t) ^ (355 : ℕ)) = G14 := rfl
  rw [← hfn]
  refine htot.congr_deriv ?_
  unfold P14 Q14
  have h247 : (r14 u) ^ (246 : ℕ) * r14 u = (r14 u) ^ (247 : ℕ) := by
    rw [← pow_succ]
  have h355 : (r14 u) ^ (354 : ℕ) * r14 u = (r14 u) ^ (355 : ℕ) := by
    rw [← pow_succ]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  generalize (r14 u) ^ (246 : ℕ) = a246 at h247 ⊢
  generalize (r14 u) ^ (354 : ℕ) = a354 at h355 ⊢
  generalize (r14 u) ^ (247 : ℕ) = a247 at h247 ⊢
  generalize (r14 u) ^ (355 : ℕ) = a355 at h355 ⊢
  rw [← h247, ← h355]
  field_simp [hu0, hR0]
  ring

lemma continuousOn_G14 {a b : ℝ} (ha : 0 < a) : ContinuousOn G14 (Set.Icc a b) :=
  fun _u hu => (hasDerivAt_G14 (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt

/-- Monotonicity of `u^n + u^(-n)` on `1 ≤ u`. -/
private lemma pow_add_inv_pow_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n + a⁻¹ ^ n ≤ b ^ n + b⁻¹ ^ n := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1 : 0 ≤ b ^ n - a ^ n := sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt ha0) hab n)
  have h2 : 1 ≤ a ^ n * b ^ n := by
    have : 1 ≤ a * b := by nlinarith
    simpa [mul_pow] using one_le_pow₀ this (n := n)
  have h3 : (b ^ n + b⁻¹ ^ n) - (a ^ n + a⁻¹ ^ n) =
      (b ^ n - a ^ n) * (1 - (a ^ n * b ^ n)⁻¹) := by
    rw [inv_pow, inv_pow]
    field_simp [ne_of_gt (pow_pos ha0 n), ne_of_gt (pow_pos hb0 n)]; ring
  have h4 : (a ^ n * b ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  nlinarith

/-- Monotonicity of `u^n - u^(-n)` on `0 < u`. -/
private lemma pow_sub_inv_pow_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    a ^ n - a⁻¹ ^ n ≤ b ^ n - b⁻¹ ^ n := by
  have h1 : a ^ n ≤ b ^ n := pow_le_pow_left₀ (le_of_lt ha) hab n
  have h2 : b⁻¹ ^ n ≤ a⁻¹ ^ n := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le ha hab)))
    (inv_anti₀ ha hab) n
  linarith

lemma R14_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : R14 a ≤ R14 b := by
  unfold R14
  have h2 := pow_add_inv_pow_mono ha hab 2
  have h4 := pow_add_inv_pow_mono ha hab 4
  have h6 := pow_add_inv_pow_mono ha hab 6
  linarith

lemma r14_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : r14 a ≤ r14 b :=
  Real.rpow_le_rpow (le_of_lt (R14_pos (lt_of_lt_of_le zero_lt_one ha))) (R14_mono ha hab) (by norm_num)

lemma uR14p_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : uR14p a ≤ uR14p b := by
  unfold uR14p
  have h2 := pow_sub_inv_pow_mono ha hab 2
  have h4 := pow_sub_inv_pow_mono ha hab 4
  have h6 := pow_sub_inv_pow_mono ha hab 6
  linarith

lemma uR14p_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ uR14p u := by
  have h0 : uR14p 1 = 0 := by unfold uR14p; norm_num
  rw [← h0]; exact uR14p_mono zero_lt_one hu

lemma uH14p_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : uH14p a ≤ uH14p b := by
  unfold uH14p
  have h1 : a - a⁻¹ ≤ b - b⁻¹ := by
    have := inv_anti₀ ha hab; linarith
  have h3 := pow_sub_inv_pow_mono ha hab 3
  have h5 := pow_sub_inv_pow_mono ha hab 5
  have h7 := pow_sub_inv_pow_mono ha hab 7
  have hp : (0 : ℝ) < 1 + p1 := by unfold p1; norm_num
  nlinarith

lemma uH14p_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ uH14p u := by
  have h0 : uH14p 1 = 0 := by unfold uH14p; norm_num
  rw [← h0]; exact uH14p_mono zero_lt_one hu

lemma P14_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : P14 a ≤ P14 b := by
  unfold P14
  exact mul_le_mul (R14_mono ha hab) (uH14p_mono (lt_of_lt_of_le zero_lt_one ha) hab)
    (uH14p_nonneg ha) (le_of_lt (R14_pos (lt_of_lt_of_le zero_lt_one (le_trans ha hab))))

lemma Q14_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Q14 a ≤ Q14 b := by
  unfold Q14
  have hr_pos : 0 ≤ r14 a := le_of_lt (r14_pos (lt_of_lt_of_le zero_lt_one ha))
  have hr_le : r14 a ≤ r14 b := r14_mono ha hab
  have h247 : (r14 a) ^ (247 : ℕ) ≤ (r14 b) ^ (247 : ℕ) := pow_le_pow_left₀ hr_pos hr_le 247
  have h355 : (r14 a) ^ (355 : ℕ) ≤ (r14 b) ^ (355 : ℕ) := pow_le_pow_left₀ hr_pos hr_le 355
  have hc1 : (0 : ℝ) < -(247 : ℝ) / 305 * w0 := by unfold w0; norm_num
  have hc2 : (0 : ℝ) < -(355 : ℝ) / 305 * w1 := by unfold w1; norm_num
  have hfac_nn : 0 ≤ -(247 : ℝ) / 305 * w0 * (r14 a) ^ (247 : ℕ) -
      (355 : ℝ) / 305 * w1 * (r14 a) ^ (355 : ℕ) := by
    have hp1 : 0 ≤ (r14 a) ^ (247 : ℕ) := pow_nonneg hr_pos 247
    have hp2 : 0 ≤ (r14 a) ^ (355 : ℕ) := pow_nonneg hr_pos 355
    generalize (r14 a) ^ (247 : ℕ) = A at hp1 ⊢
    generalize (r14 a) ^ (355 : ℕ) = B at hp2 ⊢
    nlinarith
  have hfac_le :
      -(247 : ℝ) / 305 * w0 * (r14 a) ^ (247 : ℕ) - (355 : ℝ) / 305 * w1 * (r14 a) ^ (355 : ℕ) ≤
      -(247 : ℝ) / 305 * w0 * (r14 b) ^ (247 : ℕ) - (355 : ℝ) / 305 * w1 * (r14 b) ^ (355 : ℕ) := by
    generalize (r14 a) ^ (247 : ℕ) = A1 at h247 ⊢
    generalize (r14 b) ^ (247 : ℕ) = A2 at h247 ⊢
    generalize (r14 a) ^ (355 : ℕ) = B1 at h355 ⊢
    generalize (r14 b) ^ (355 : ℕ) = B2 at h355 ⊢
    nlinarith
  exact mul_le_mul (uR14p_mono (lt_of_lt_of_le zero_lt_one ha) hab) hfac_le hfac_nn
    (uR14p_nonneg (le_trans ha hab))

/-- Curve parametrization `(x(u), y(u))` for off-diagonal roots (`u > 1`). -/
noncomputable def w14 (u : ℝ) : ℝ := (R14 u) ^ ((1 : ℝ) / 610)
noncomputable def x14 (u : ℝ) : ℝ := w14 u * u ^ ((1 : ℝ) / 116)
noncomputable def y14 (u : ℝ) : ℝ := w14 u * u ^ (-(1 : ℝ) / 116)

lemma w14_pos {u : ℝ} (hu : 0 < u) : 0 < w14 u := Real.rpow_pos_of_pos (R14_pos hu) _
lemma x14_pos {u : ℝ} (hu : 0 < u) : 0 < x14 u := mul_pos (w14_pos hu) (Real.rpow_pos_of_pos hu _)
lemma y14_pos {u : ℝ} (hu : 0 < u) : 0 < y14 u := mul_pos (w14_pos hu) (Real.rpow_pos_of_pos hu _)

private lemma rpow_zpow_mul {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℤ) :
    (a ^ p) ^ n = a ^ (p * (n : ℝ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (le_of_lt ha)]

private lemma w14_sq {u : ℝ} (hu : 0 < u) : w14 u * w14 u = r14 u := by
  unfold w14 r14
  rw [← Real.rpow_add (R14_pos hu)]; norm_num

private lemma w14_zpow_even {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (w14 u) ^ ((2 * m : ℕ) : ℤ) = (r14 u) ^ m := by
  rw [zpow_natCast, pow_mul, sq, w14_sq hu]

private lemma w14_zpow_610 {u : ℝ} (hu : 0 < u) : (w14 u) ^ (610 : ℤ) = R14 u := by
  unfold w14
  rw [rpow_zpow_mul (R14_pos hu)]; norm_num

private lemma w14_zpow_494 {u : ℝ} (hu : 0 < u) : (w14 u) ^ (494 : ℤ) = (r14 u) ^ (247 : ℕ) := by
  have h := w14_zpow_even hu 247
  exact h

private lemma curve_monomials {u : ℝ} (hu : 0 < u) :
    (x14 u) ^ (116 : ℤ) = (w14 u) ^ (116 : ℤ) * u ∧
    (y14 u) ^ (116 : ℤ) = (w14 u) ^ (116 : ℤ) * u⁻¹ ∧
    (x14 u) ^ (108 : ℤ) * (y14 u) ^ (108 : ℤ) = (w14 u) ^ (216 : ℤ) ∧
    (x14 u) ^ (-653 : ℤ) * (y14 u) ^ (159 : ℤ) = (w14 u) ^ (-494 : ℤ) * u⁻¹ ^ (7 : ℕ) ∧
    (x14 u) ^ (159 : ℤ) * (y14 u) ^ (-653 : ℤ) = (w14 u) ^ (-494 : ℤ) * u ^ (7 : ℕ) := by
  have hw := w14_pos hu
  have hw0 := ne_of_gt hw
  have hu0 := ne_of_gt hu
  unfold x14 y14
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_zpow, rpow_zpow_mul hu]; norm_num
  · rw [mul_zpow, rpow_zpow_mul hu]; norm_num [Real.rpow_neg_one]
  · rw [mul_zpow, mul_zpow, rpow_zpow_mul hu, rpow_zpow_mul hu]
    have h1 : (w14 u) ^ (108 : ℤ) * u ^ ((1 : ℝ) / 116 * (108 : ℤ)) *
        ((w14 u) ^ (108 : ℤ) * u ^ (-(1 : ℝ) / 116 * (108 : ℤ))) =
        ((w14 u) ^ (108 : ℤ) * (w14 u) ^ (108 : ℤ)) *
        (u ^ ((1 : ℝ) / 116 * (108 : ℤ)) * u ^ (-(1 : ℝ) / 116 * (108 : ℤ))) := by ring
    rw [h1, ← zpow_add₀ hw0, ← Real.rpow_add hu]; norm_num
  · rw [mul_zpow, mul_zpow, rpow_zpow_mul hu, rpow_zpow_mul hu]
    have h1 : (w14 u) ^ (-653 : ℤ) * u ^ ((1 : ℝ) / 116 * (-653 : ℤ)) *
        ((w14 u) ^ (159 : ℤ) * u ^ (-(1 : ℝ) / 116 * (159 : ℤ))) =
        ((w14 u) ^ (-653 : ℤ) * (w14 u) ^ (159 : ℤ)) *
        (u ^ ((1 : ℝ) / 116 * (-653 : ℤ)) * u ^ (-(1 : ℝ) / 116 * (159 : ℤ))) := by ring
    rw [h1, ← zpow_add₀ hw0, ← Real.rpow_add hu]
    have hexp : (1 : ℝ) / 116 * (-653 : ℤ) + -(1 : ℝ) / 116 * (159 : ℤ) = (-7 : ℝ) := by norm_num
    rw [hexp, show (-7 : ℝ) = -(7 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hu),
      Real.rpow_natCast, inv_pow]
    norm_num
  · rw [mul_zpow, mul_zpow, rpow_zpow_mul hu, rpow_zpow_mul hu]
    have h1 : (w14 u) ^ (159 : ℤ) * u ^ ((1 : ℝ) / 116 * (159 : ℤ)) *
        ((w14 u) ^ (-653 : ℤ) * u ^ (-(1 : ℝ) / 116 * (-653 : ℤ))) =
        ((w14 u) ^ (159 : ℤ) * (w14 u) ^ (-653 : ℤ)) *
        (u ^ ((1 : ℝ) / 116 * (159 : ℤ)) * u ^ (-(1 : ℝ) / 116 * (-653 : ℤ))) := by ring
    rw [h1, ← zpow_add₀ hw0, ← Real.rpow_add hu]
    have hexp : (1 : ℝ) / 116 * (159 : ℤ) + -(1 : ℝ) / 116 * (-653 : ℤ) = (7 : ℝ) := by norm_num
    rw [hexp, show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num

lemma F2_14_curve {u : ℝ} (hu : 0 < u) : F2_14 (x14 u) (y14 u) = 0 := by
  obtain ⟨h1, h2, _, h4, h5⟩ := curve_monomials hu
  unfold F2_14
  rw [h1, h2, h4, h5]
  have hw0 : w14 u ≠ 0 := ne_of_gt (w14_pos hu)
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hrel : (w14 u) ^ (116 : ℤ) = (w14 u) ^ (-494 : ℤ) * R14 u := by
    rw [← w14_zpow_610 hu, ← zpow_add₀ hw0]; norm_num
  rw [hrel]
  have htel : R14 u * (u - u⁻¹) = u ^ (7 : ℕ) - u⁻¹ ^ (7 : ℕ) := by
    unfold R14; field_simp [hu0]; ring
  calc (w14 u) ^ (-494 : ℤ) * R14 u * u - (w14 u) ^ (-494 : ℤ) * R14 u * u⁻¹ +
        (w14 u) ^ (-494 : ℤ) * u⁻¹ ^ (7 : ℕ) - (w14 u) ^ (-494 : ℤ) * u ^ (7 : ℕ)
      = (w14 u) ^ (-494 : ℤ) * (R14 u * (u - u⁻¹) - (u ^ (7 : ℕ) - u⁻¹ ^ (7 : ℕ))) := by ring
    _ = 0 := by rw [htel, sub_self, mul_zero]

lemma F1_14_curve {u : ℝ} (hu : 0 < u) :
    F1_14 (x14 u) (y14 u) = (w14 u) ^ (-494 : ℤ) * G14 u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curve_monomials hu
  unfold F1_14 G14
  rw [h1, h2, h3, h4, h5]
  have hw0 : w14 u ≠ 0 := ne_of_gt (w14_pos hu)
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hrel1 : (w14 u) ^ (116 : ℤ) = (w14 u) ^ (-494 : ℤ) * R14 u := by
    rw [← w14_zpow_610 hu, ← zpow_add₀ hw0]; norm_num
  have hrel0 : (1 : ℝ) = (w14 u) ^ (-494 : ℤ) * (r14 u) ^ (247 : ℕ) := by
    rw [← w14_zpow_494 hu, ← zpow_add₀ hw0]; norm_num
  have hrelw1 : (w14 u) ^ (216 : ℤ) = (w14 u) ^ (-494 : ℤ) * (r14 u) ^ (355 : ℕ) := by
    rw [← w14_zpow_even hu 355, ← zpow_add₀ hw0]; norm_num
  have hH : R14 u * (u + u⁻¹) + p1 * (u⁻¹ ^ (7 : ℕ) + u ^ (7 : ℕ)) = H14 u := by
    unfold R14 H14; field_simp [hu0]; ring
  rw [hrel1, hrelw1]
  have h0' : w0 = (w14 u) ^ (-494 : ℤ) * (w0 * (r14 u) ^ (247 : ℕ)) := by
    calc w0 = w0 * 1 := (mul_one w0).symm
      _ = w0 * ((w14 u) ^ (-494 : ℤ) * (r14 u) ^ (247 : ℕ)) := by rw [← hrel0]
      _ = _ := by ring
  conv_lhs => rw [h0']
  generalize (r14 u) ^ (247 : ℕ) = A247
  generalize (r14 u) ^ (355 : ℕ) = A355
  generalize (w14 u) ^ (-494 : ℤ) = W
  calc W * (w0 * A247) + W * R14 u * u + W * R14 u * u⁻¹ + w1 * (W * A355) +
        p1 * (W * u⁻¹ ^ (7 : ℕ)) + p1 * (W * u ^ (7 : ℕ))
      = W * (R14 u * (u + u⁻¹) + p1 * (u⁻¹ ^ (7 : ℕ) + u ^ (7 : ℕ)) +
          w0 * A247 + w1 * A355) := by ring
    _ = W * (H14 u + w0 * A247 + w1 * A355) := by rw [hH]

/-- Off-diagonal nondegeneracy: if `u > 1`, `G₁₄(u) = 0`, and `P₁₄(u) ≠ Q₁₄(u)`, then BOTH
    `(x₁₄(u), y₁₄(u))` and `(y₁₄(u), x₁₄(u))` are nondegenerate positive roots of floor 3! -/
lemma offdiag_root_pair_nondegen {u : ℝ} (hu1 : 1 < u) (hG : G14 u = 0) (hPQ : P14 u ≠ Q14 u) :
    IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4)) ![x14 u, y14 u] ∧
    IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4)) ![y14 u, x14 u] := by
  have hu : 0 < u := lt_trans zero_lt_one hu1
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hR0 : R14 u ≠ 0 := ne_of_gt (R14_pos hu)
  have hw := w14_pos hu
  have hw0 := ne_of_gt hw
  have hx := x14_pos hu
  have hy := y14_pos hu
  -- First compute `det J_log(x14 u, y14 u) ≠ 0` by chain rule along `(log x14, log y14)`!
  have hF1_zero : F1_14 (x14 u) (y14 u) = 0 := by rw [F1_14_curve hu, hG, mul_zero]
  have hF2_zero : F2_14 (x14 u) (y14 u) = 0 := F2_14_curve hu
  -- Derivatives of `X(t) = log (x14 t)` and `Y(t) = log (y14 t)` at `t = u`:
  have hd_logw : HasDerivAt (fun t => Real.log (w14 t)) (uR14p u / (610 * u * R14 u)) u := by
    have hR := R14_pos hu
    have hfn : (fun t => Real.log (w14 t)) =ᶠ[nhds u] (fun t => ((1 : ℝ) / 610) * Real.log (R14 t)) := by
      filter_upwards [(hasDerivAt_R14 hu).continuousAt.eventually (Ioi_mem_nhds hR)] with t ht
      unfold w14; rw [Real.log_rpow ht]
    have hd := ((hasDerivAt_R14 hu).log hR0).const_mul ((1 : ℝ) / 610)
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by field_simp [hu0, hR0])
  have hd_logx : HasDerivAt (fun t => Real.log (x14 t))
      (uR14p u / (610 * u * R14 u) + 1 / (116 * u)) u := by
    have hfn : (fun t => Real.log (x14 t)) =ᶠ[nhds u]
        (fun t => Real.log (w14 t) + ((1 : ℝ) / 116) * Real.log t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      unfold x14
      rw [Real.log_mul (ne_of_gt (w14_pos ht)) (ne_of_gt (Real.rpow_pos_of_pos ht _)),
        Real.log_rpow ht]
    have hd := hd_logw.add ((Real.hasDerivAt_log hu0).const_mul ((1 : ℝ) / 116))
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by field_simp [hu0, hR0])
  have hd_logy : HasDerivAt (fun t => Real.log (y14 t))
      (uR14p u / (610 * u * R14 u) - 1 / (116 * u)) u := by
    have hfn : (fun t => Real.log (y14 t)) =ᶠ[nhds u]
        (fun t => Real.log (w14 t) + (-(1 : ℝ) / 116) * Real.log t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      unfold y14
      rw [Real.log_mul (ne_of_gt (w14_pos ht)) (ne_of_gt (Real.rpow_pos_of_pos ht _)),
        Real.log_rpow ht]
    have hd := hd_logw.add ((Real.hasDerivAt_log hu0).const_mul (-(1 : ℝ) / 116))
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by field_simp [hu0, hR0]; ring)
  set dx := uR14p u / (610 * u * R14 u) + 1 / (116 * u)
  set dy := uR14p u / (610 * u * R14 u) - 1 / (116 * u)
  -- Helper: derivative of `t ↦ (x14 t)^a * (y14 t)^b` is `(a * dx + b * dy) * (x14 u)^a * (y14 u)^b`
  have hd_mono : ∀ (a b : ℤ),
      HasDerivAt (fun t => (x14 t) ^ a * (y14 t) ^ b)
        (((a : ℝ) * dx + (b : ℝ) * dy) * ((x14 u) ^ a * (y14 u) ^ b)) u := by
    intro a b
    have hfn : (fun t => (x14 t) ^ a * (y14 t) ^ b) =ᶠ[nhds u]
        (fun t => Real.exp ((a : ℝ) * Real.log (x14 t) + (b : ℝ) * Real.log (y14 t))) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      rw [Real.exp_add, exp_zpow_log (x14_pos ht) a, exp_zpow_log (y14_pos ht) b]
    have hd := ((hd_logx.const_mul (a : ℝ)).add (hd_logy.const_mul (b : ℝ))).exp
    refine (hd.congr_of_eventuallyEq hfn).congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [Real.exp_add, exp_zpow_log hx a, exp_zpow_log hy b]; ring
  have hd_x116 : HasDerivAt (fun t => (x14 t) ^ (116 : ℤ))
      ((116 : ℝ) * dx * (x14 u) ^ (116 : ℤ)) u := by
    have h := hd_mono 116 0
    simpa [zpow_zero] using h
  have hd_y116 : HasDerivAt (fun t => (y14 t) ^ (116 : ℤ))
      ((116 : ℝ) * dy * (y14 u) ^ (116 : ℤ)) u := by
    have h := hd_mono 0 116
    simpa [zpow_zero] using h
  set L11 := logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 0) 0 ![x14 u, y14 u]
  set L12 := logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 0) 1 ![x14 u, y14 u]
  set L21 := logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 1) 0 ![x14 u, y14 u]
  set L22 := logDerivLaurent (towerPrefixSys exps14 coeffs14 (3 : Fin 4) 1) 1 ![x14 u, y14 u]
  obtain ⟨hL11, hL12, hL21, hL22⟩ := logDeriv_top14_eq (x14 u) (y14 u)
  -- Derivative of `t ↦ F1_14 (x14 t) (y14 t)` at `u` equals BOTH `L11 * dx + L12 * dy` AND `(w14 u)^(-494) * ((P14 u - Q14 u)/(u * R14 u))`
  have hdF1_chain : HasDerivAt (fun t => F1_14 (x14 t) (y14 t)) (L11 * dx + L12 * dy) u := by
    unfold F1_14
    have h := (((((hasDerivAt_const u w0).add hd_x116).add hd_y116).add
      ((hd_mono 108 108).const_mul w1)).add
      ((hd_mono (-653) 159).const_mul p1)).add
      ((hd_mono 159 (-653)).const_mul p1)
    convert h using 1
    rw [show L11 = _ from hL11, show L12 = _ from hL12]; norm_num; ring
  have hdF1_G : HasDerivAt (fun t => F1_14 (x14 t) (y14 t))
      ((w14 u) ^ (-494 : ℤ) * ((P14 u - Q14 u) / (u * R14 u))) u := by
    have hfn : (fun t => F1_14 (x14 t) (y14 t)) =ᶠ[nhds u]
        (fun t => (w14 t) ^ (-494 : ℤ) * G14 t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht; exact F1_14_curve ht
    have hdw : HasDerivAt (fun t => (w14 t) ^ (-494 : ℤ))
        ((-494 : ℝ) * (uR14p u / (610 * u * R14 u)) * (w14 u) ^ (-494 : ℤ)) u := by
      have hfnw : (fun t => (w14 t) ^ (-494 : ℤ)) =ᶠ[nhds u]
          (fun t => Real.exp ((-494 : ℝ) * Real.log (w14 t))) := by
        filter_upwards [Ioi_mem_nhds hu] with t ht
        exact (exp_zpow_log (w14_pos ht) (-494)).symm
      have hd := (hd_logw.const_mul (-494 : ℝ)).exp
      refine (hd.congr_of_eventuallyEq hfnw).congr_deriv ?_
      rw [show (-494 : ℝ) = ((-494 : ℤ) : ℝ) by norm_num, exp_zpow_log hw (-494)]; ring
    have hprod := hdw.mul (hasDerivAt_G14 hu)
    refine (hprod.congr_of_eventuallyEq hfn).congr_deriv ?_
    rw [hG, mul_zero, zero_add]
  have hEq1 : L11 * dx + L12 * dy = (w14 u) ^ (-494 : ℤ) * ((P14 u - Q14 u) / (u * R14 u)) :=
    hdF1_chain.unique hdF1_G
  -- Derivative of `t ↦ F2_14 (x14 t) (y14 t)` at `u` equals BOTH `L21 * dx + L22 * dy` AND `0`
  have hdF2_chain : HasDerivAt (fun t => F2_14 (x14 t) (y14 t)) (L21 * dx + L22 * dy) u := by
    unfold F2_14
    have h := ((hd_x116.sub hd_y116).add (hd_mono (-653) 159)).sub (hd_mono 159 (-653))
    convert h using 1
    rw [show L21 = _ from hL21, show L22 = _ from hL22]; norm_num; ring
  have hdF2_zero : HasDerivAt (fun t => F2_14 (x14 t) (y14 t)) 0 u := by
    have hfn : (fun t => F2_14 (x14 t) (y14 t)) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht; exact F2_14_curve ht
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hfn
  have hEq2 : L21 * dx + L22 * dy = 0 := hdF2_chain.unique hdF2_zero
  -- Adjugate elimination: `(L11*L22 - L12*L21) * (dx - dy) = (L22 + L21) * (L11*dx + L12*dy)`!
  have hadj : (L11 * L22 - L12 * L21) * (dx - dy) = (L22 + L21) * (L11 * dx + L12 * dy) := by
    linear_combination (L22 + L21) * 0 - (L12 + L11) * hEq2
  have hdx_sub : dx - dy = 1 / (58 * u) := by
    simp only [dx, dy]; field_simp [hu0]; ring
  have hL2_sum : L22 + L21 = 610 * ((w14 u) ^ (116 : ℤ) * (u - u⁻¹)) := by
    rw [show L21 = _ from hL21, show L22 = _ from hL22]
    obtain ⟨hm1, hm2, _, hm4, hm5⟩ := curve_monomials hu
    have hF2' : (x14 u) ^ (-653 : ℤ) * (y14 u) ^ (159 : ℤ) -
        (x14 u) ^ (159 : ℤ) * (y14 u) ^ (-653 : ℤ) =
        -((x14 u) ^ (116 : ℤ) - (y14 u) ^ (116 : ℤ)) := by
      unfold F2_14 at hF2_zero; linarith
    have hcomb : -116 * (y14 u) ^ (116 : ℤ) + 159 * ((x14 u) ^ (-653 : ℤ) * (y14 u) ^ (159 : ℤ)) +
        653 * ((x14 u) ^ (159 : ℤ) * (y14 u) ^ (-653 : ℤ)) +
        (116 * (x14 u) ^ (116 : ℤ) - 653 * ((x14 u) ^ (-653 : ℤ) * (y14 u) ^ (159 : ℤ)) -
        159 * ((x14 u) ^ (159 : ℤ) * (y14 u) ^ (-653 : ℤ))) =
        116 * ((x14 u) ^ (116 : ℤ) - (y14 u) ^ (116 : ℤ)) -
        494 * ((x14 u) ^ (-653 : ℤ) * (y14 u) ^ (159 : ℤ) -
          (x14 u) ^ (159 : ℤ) * (y14 u) ^ (-653 : ℤ)) := by ring
    rw [hcomb, hF2', hm1, hm2]; ring
  have hdet_ne : L11 * L22 - L12 * L21 ≠ 0 := by
    intro hdet0
    rw [hdet0, zero_mul, hL2_sum, hEq1] at hadj
    have hu_sub : u - u⁻¹ ≠ 0 := by
      have : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1; linarith
    have hPQ_sub : P14 u - Q14 u ≠ 0 := sub_ne_zero.mpr hPQ
    have hne : 610 * ((w14 u) ^ (116 : ℤ) * (u - u⁻¹)) *
        ((w14 u) ^ (-494 : ℤ) * ((P14 u - Q14 u) / (u * R14 u))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (zpow_ne_zero 116 hw0) hu_sub))
        (mul_ne_zero (zpow_ne_zero (-494) hw0) (div_ne_zero hPQ_sub (mul_ne_zero hu0 hR0)))
    exact hne hadj.symm
  -- Assemble both `(x14 u, y14 u)` and `(y14 u, x14 u)`!
  constructor
  · refine ⟨?_, ?_, nondegen_of_det_ne_zero hdet_ne⟩
    · intro r; rcases fin2_eq r with rfl | rfl; exact hx; exact hy
    · intro i
      obtain ⟨he0, he1⟩ := eval_top14_eq (x14 u) (y14 u)
      rcases fin2_eq i with rfl | rfl
      · exact he0.trans hF1_zero
      · exact he1.trans hF2_zero
  · -- Swapped point `(y14 u, x14 u)`: `F1` is symmetric, `F2` is antisymmetric, `det` preserves `L11*L22 - L12*L21`!
    refine ⟨?_, ?_, nondegen_of_det_ne_zero ?_⟩
    · intro r; rcases fin2_eq r with rfl | rfl; exact hy; exact hx
    · intro i
      obtain ⟨he0, he1⟩ := eval_top14_eq (y14 u) (x14 u)
      rcases fin2_eq i with rfl | rfl
      · rw [he0]; unfold F1_14 at hF1_zero ⊢; linarith
      · rw [he1]; unfold F2_14 at hF2_zero ⊢; linarith
    · obtain ⟨hs11, hs12, hs21, hs22⟩ := logDeriv_top14_eq (y14 u) (x14 u)
      rw [hs11, hs12, hs21, hs22]
      have hswap :
          (116 * (y14 u) ^ (116 : ℤ) + 108 * w1 * ((y14 u) ^ (108 : ℤ) * (x14 u) ^ (108 : ℤ)) -
            653 * p1 * ((y14 u) ^ (-653 : ℤ) * (x14 u) ^ (159 : ℤ)) +
            159 * p1 * ((y14 u) ^ (159 : ℤ) * (x14 u) ^ (-653 : ℤ))) *
          (-116 * (x14 u) ^ (116 : ℤ) + 159 * ((y14 u) ^ (-653 : ℤ) * (x14 u) ^ (159 : ℤ)) +
            653 * ((y14 u) ^ (159 : ℤ) * (x14 u) ^ (-653 : ℤ))) -
          (116 * (x14 u) ^ (116 : ℤ) + 108 * w1 * ((y14 u) ^ (108 : ℤ) * (x14 u) ^ (108 : ℤ)) +
            159 * p1 * ((y14 u) ^ (-653 : ℤ) * (x14 u) ^ (159 : ℤ)) -
            653 * p1 * ((y14 u) ^ (159 : ℤ) * (x14 u) ^ (-653 : ℤ))) *
          (116 * (y14 u) ^ (116 : ℤ) - 653 * ((y14 u) ^ (-653 : ℤ) * (x14 u) ^ (159 : ℤ)) -
            159 * ((y14 u) ^ (159 : ℤ) * (x14 u) ^ (-653 : ℤ))) =
          (L11 * L22 - L12 * L21) := by
        rw [show L11 = _ from hL11, show L12 = _ from hL12,
            show L21 = _ from hL21, show L22 = _ from hL22]
        ring
      rw [hswap]; exact hdet_ne

/-- Diagonal function `D₁₄(s) = w₀ + 2 s⁵⁸ + 2 p₁ s⁻²⁴⁷ + w₁ s¹⁰⁸` (`x = y = s^(1/2)`). -/
noncomputable def D14 (s : ℝ) : ℝ :=
  w0 + 2 * s ^ (58 : ℕ) + 2 * p1 * (s ^ (247 : ℕ))⁻¹ + w1 * s ^ (108 : ℕ)

noncomputable def D14p (s : ℝ) : ℝ :=
  116 * s ^ (57 : ℕ) - 494 * p1 * (s ^ (248 : ℕ))⁻¹ + 108 * w1 * s ^ (107 : ℕ)

lemma continuousOn_D14 {a b : ℝ} (ha : 0 < a) : ContinuousOn D14 (Set.Icc a b) := by
  intro s hs
  have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hs.1)
  unfold D14
  have h1 : ContinuousAt (fun t : ℝ => (t ^ (247 : ℕ))⁻¹) s :=
    ((continuous_pow_real 247).continuousAt).inv₀ (pow_ne_zero 247 hs0)
  exact ((((continuousAt_const).add (((continuous_pow_real 58).continuousAt).const_mul 2)).add
    (h1.const_mul (2 * p1))).add (((continuous_pow_real 108).continuousAt).const_mul w1)).continuousWithinAt

/-- Diagonal nondegeneracy: at `x = y = s^(1/2)` (`s > 0`), if `D₁₄(s) = 0`, `D₁₄'(s) ≠ 0`,
    and `s³⁰⁵ ≠ 7`, then `(s^(1/2), s^(1/2))` is a nondegenerate positive root of floor 3! -/
lemma diag_root_nondegen {s : ℝ} (hs : 0 < s) (hD : D14 s = 0)
    (hDp : D14p s ≠ 0) (hs305 : s ^ (305 : ℕ) ≠ 7) :
    IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4))
      ![Real.sqrt s, Real.sqrt s] := by
  set x := Real.sqrt s
  have hx : 0 < x := Real.sqrt_pos.mpr hs
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hsq : x * x = s := Real.mul_self_sqrt (le_of_lt hs)
  have hx_even : ∀ m : ℕ, x ^ ((2 * m : ℕ) : ℤ) = s ^ m := by
    intro m; rw [zpow_natCast, pow_mul, sq, hsq]
  have h116 : x ^ (116 : ℤ) = s ^ (58 : ℕ) := hx_even 58
  have h216 : x ^ (108 : ℤ) * x ^ (108 : ℤ) = s ^ (108 : ℕ) := by
    rw [← zpow_add₀ hx0]; exact hx_even 108
  have hneg494 : x ^ (-653 : ℤ) * x ^ (159 : ℤ) = (s ^ (247 : ℕ))⁻¹ := by
    rw [← zpow_add₀ hx0, show (-653 : ℤ) + 159 = -(494 : ℕ) by norm_num,
      zpow_neg_nat, show (494 : ℕ) = 2 * 247 by norm_num, pow_mul, sq, hsq]
  have hneg494' : x ^ (159 : ℤ) * x ^ (-653 : ℤ) = (s ^ (247 : ℕ))⁻¹ := by
    rw [mul_comm]; exact hneg494
  refine ⟨?_, ?_, nondegen_of_det_ne_zero ?_⟩
  · intro r; rcases fin2_eq r with rfl | rfl <;> simpa using hx
  · intro i
    obtain ⟨he0, he1⟩ := eval_top14_eq x x
    rcases fin2_eq i with rfl | rfl
    · rw [he0]; unfold F1_14; rw [h116, h216, hneg494, hneg494']
      unfold D14 at hD; linarith
    · rw [he1]; unfold F2_14; rw [h116, hneg494, hneg494']; ring
  · obtain ⟨h11, h12, h21, h22⟩ := logDeriv_top14_eq x x
    rw [h11, h12, h21, h22, h116, h216, hneg494, hneg494']
    have hL1 : 116 * s ^ (58 : ℕ) + 108 * w1 * s ^ (108 : ℕ) - 653 * p1 * (s ^ (247 : ℕ))⁻¹ +
        159 * p1 * (s ^ (247 : ℕ))⁻¹ = s * D14p s := by
      unfold D14p
      have h58 : s * s ^ (57 : ℕ) = s ^ (58 : ℕ) := by rw [← pow_succ']
      have h108 : s * s ^ (107 : ℕ) = s ^ (108 : ℕ) := by rw [← pow_succ']
      have h248 : s * (s ^ (248 : ℕ))⁻¹ = (s ^ (247 : ℕ))⁻¹ := by
        have hsp : s ^ (248 : ℕ) = s * s ^ (247 : ℕ) := by rw [pow_succ']
        rw [hsp, mul_inv]; field_simp [hs0]
      generalize s ^ (57 : ℕ) = A57 at h58 ⊢
      generalize s ^ (58 : ℕ) = A58 at h58 ⊢
      generalize s ^ (107 : ℕ) = A107 at h108 ⊢
      generalize s ^ (108 : ℕ) = A108 at h108 ⊢
      generalize (s ^ (248 : ℕ))⁻¹ = B248 at h248 ⊢
      generalize (s ^ (247 : ℕ))⁻¹ = B247 at h248 ⊢
      rw [← h58, ← h108, ← h248]; ring
    have hL1' : 116 * s ^ (58 : ℕ) + 108 * w1 * s ^ (108 : ℕ) + 159 * p1 * (s ^ (247 : ℕ))⁻¹ -
        653 * p1 * (s ^ (247 : ℕ))⁻¹ = s * D14p s := by linarith
    have hL2 : 116 * s ^ (58 : ℕ) - 653 * (s ^ (247 : ℕ))⁻¹ - 159 * (s ^ (247 : ℕ))⁻¹ =
        116 * (s ^ (247 : ℕ))⁻¹ * (s ^ (305 : ℕ) - 7) := by
      have h305 : s ^ (58 : ℕ) = (s ^ (247 : ℕ))⁻¹ * s ^ (305 : ℕ) := by
        have hadd : s ^ (305 : ℕ) = s ^ (247 : ℕ) * s ^ (58 : ℕ) := by rw [← pow_add]
        rw [hadd]; field_simp [pow_ne_zero 247 hs0]
      rw [h305]; ring
    have hL2' : -116 * s ^ (58 : ℕ) + 159 * (s ^ (247 : ℕ))⁻¹ + 653 * (s ^ (247 : ℕ))⁻¹ =
        -(116 * (s ^ (247 : ℕ))⁻¹ * (s ^ (305 : ℕ) - 7)) := by linarith
    rw [hL1, hL1', hL2, hL2']
    have hdet_eq :
        s * D14p s * -(116 * (s ^ (247 : ℕ))⁻¹ * (s ^ (305 : ℕ) - 7)) -
          s * D14p s * (116 * (s ^ (247 : ℕ))⁻¹ * (s ^ (305 : ℕ) - 7)) =
        -232 * s * D14p s * (s ^ (247 : ℕ))⁻¹ * (s ^ (305 : ℕ) - 7) := by ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) hDp)
      (inv_ne_zero (pow_ne_zero 247 hs0))) (sub_ne_zero.mpr hs305)

/-! ## Section 3: Exact Rational Certification of the 6 Off-Diagonal + 2 Diagonal Roots -/

/-- General off-diagonal root certification for a decreasing crossing `G₁₄(a) > 0 > G₁₄(b)`
    with `P₁₄(b) < Q₁₄(a)` (forcing `G₁₄' < 0` on `[a, b]`). -/
private lemma certify_offdiag_dec {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (rhi_a rlo_a rlo_b : ℝ)
    (hrhia : 0 < rhi_a) (hrloa : 0 < rlo_a) (hrlob : 0 < rlo_b)
    (cl_rhia : SqChainLo rhi_a) (ch_rhia : SqChainHi rhi_a)
    (ch_rloa : SqChainHi rlo_a) (cl_rloa : SqChainLo rlo_a)
    (ch_rlob : SqChainHi rlo_b) (cl_rlob : SqChainLo rlo_b)
    -- `R14 a ≤ rhi_a^305` (via `cl_rhia`), so `r14 a ≤ rhi_a`
    (hRa_hi : R14 a ≤ rhi_a * cl_rhia.q4 * cl_rhia.q5 * cl_rhia.q8)
    -- `rlo_a^305 ≤ R14 a` (via `ch_rloa`), so `rlo_a ≤ r14 a`
    (hRa_lo : rlo_a * ch_rloa.q4 * ch_rloa.q5 * ch_rloa.q8 ≤ R14 a)
    -- `rlo_b^305 ≤ R14 b` (via `ch_rlob`), so `rlo_b ≤ r14 b`
    (hRb_lo : rlo_b * ch_rlob.q4 * ch_rlob.q5 * ch_rlob.q8 ≤ R14 b)
    -- `G14 a > 0`: since `w0 < 0, w1 < 0`, upper-bounding `r14 a ≤ rhi_a` gives a lower bound on `G14 a`!
    (hGa_pos : 0 < H14 a + w0 * (rhi_a * ch_rhia.q1 * ch_rhia.q2 * ch_rhia.q4 * ch_rhia.q5 * ch_rhia.q6 * ch_rhia.q7) +
      w1 * (rhi_a * ch_rhia.q1 * ch_rhia.q5 * ch_rhia.q6 * ch_rhia.q8))
    -- `G14 b < 0`: lower-bounding `r14 b ≥ rlo_b` gives an upper bound on `G14 b`!
    (hGb_neg : H14 b + w0 * (rlo_b * cl_rlob.q1 * cl_rlob.q2 * cl_rlob.q4 * cl_rlob.q5 * cl_rlob.q6 * cl_rlob.q7) +
      w1 * (rlo_b * cl_rlob.q1 * cl_rlob.q5 * cl_rlob.q6 * cl_rlob.q8) < 0)
    -- `P14 b < Q14 a` (using `rlo_a ≤ r14 a` via `cl_rloa`)
    (hPQ : P14 b < uR14p a * (-(247 : ℝ) / 305 * w0 *
        (rlo_a * cl_rloa.q1 * cl_rloa.q2 * cl_rloa.q4 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q7) -
      (355 : ℝ) / 305 * w1 * (rlo_a * cl_rloa.q1 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q8))) :
    ∃ u ∈ Set.Ioo a b, G14 u = 0 ∧ P14 u ≠ Q14 u := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have hr_a_le : r14 a ≤ rhi_a :=
    rpow_inv_305_le (R14_pos ha0) hrhia (le_trans hRa_hi cl_rhia.le_pow305)
  have hr_a_ge : rlo_a ≤ r14 a :=
    le_rpow_inv_305 hrloa (R14_pos ha0) (le_trans ch_rloa.pow305_le hRa_lo)
  have hr_b_ge : rlo_b ≤ r14 b :=
    le_rpow_inv_305 hrlob (R14_pos hb0) (le_trans ch_rlob.pow305_le hRb_lo)
  have hGa : 0 < G14 a := by
    unfold G14
    have h247 : (r14 a) ^ (247 : ℕ) ≤ rhi_a * ch_rhia.q1 * ch_rhia.q2 * ch_rhia.q4 * ch_rhia.q5 * ch_rhia.q6 * ch_rhia.q7 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos ha0)) hr_a_le 247) ch_rhia.pow247_le
    have h355 : (r14 a) ^ (355 : ℕ) ≤ rhi_a * ch_rhia.q1 * ch_rhia.q5 * ch_rhia.q6 * ch_rhia.q8 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos ha0)) hr_a_le 355) ch_rhia.pow355_le
    have hw0 : w0 < 0 := by unfold w0; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    generalize (r14 a) ^ (247 : ℕ) = X1 at h247 ⊢
    generalize (r14 a) ^ (355 : ℕ) = X2 at h355 ⊢
    nlinarith only [hGa_pos, h247, h355, hw0, hw1]
  have hGb : G14 b < 0 := by
    unfold G14
    have h247 : rlo_b * cl_rlob.q1 * cl_rlob.q2 * cl_rlob.q4 * cl_rlob.q5 * cl_rlob.q6 * cl_rlob.q7 ≤ (r14 b) ^ (247 : ℕ) :=
      le_trans cl_rlob.le_pow247 (pow_le_pow_real (le_of_lt hrlob) hr_b_ge 247)
    have h355 : rlo_b * cl_rlob.q1 * cl_rlob.q5 * cl_rlob.q6 * cl_rlob.q8 ≤ (r14 b) ^ (355 : ℕ) :=
      le_trans cl_rlob.le_pow355 (pow_le_pow_real (le_of_lt hrlob) hr_b_ge 355)
    have hw0 : w0 < 0 := by unfold w0; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    generalize (r14 b) ^ (247 : ℕ) = X1 at h247 ⊢
    generalize (r14 b) ^ (355 : ℕ) = X2 at h355 ⊢
    nlinarith only [hGb_neg, h247, h355, hw0, hw1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (G14 b) (G14 a) := ⟨le_of_lt hGb, le_of_lt hGa⟩
  obtain ⟨u, hu_mem, hGu⟩ := intermediate_value_Icc' (le_of_lt hab) (continuousOn_G14 ha0) h0_mem
  have hua : a < u := lt_of_le_of_ne hu_mem.1 (by rintro rfl; linarith only [hGa, hGu])
  have hub : u < b := lt_of_le_of_ne hu_mem.2 (by rintro rfl; linarith only [hGb, hGu])
  refine ⟨u, ⟨hua, hub⟩, hGu, ?_⟩
  have hPu : P14 u ≤ P14 b := P14_mono (le_of_lt (lt_trans ha hua)) (le_of_lt hub)
  have hQa : Q14 a ≤ Q14 u := Q14_mono (le_of_lt ha) (le_of_lt hua)
  have hQa_ge : uR14p a * (-(247 : ℝ) / 305 * w0 *
        (rlo_a * cl_rloa.q1 * cl_rloa.q2 * cl_rloa.q4 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q7) -
      (355 : ℝ) / 305 * w1 * (rlo_a * cl_rloa.q1 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q8)) ≤ Q14 a := by
    unfold Q14
    have h247 : rlo_a * cl_rloa.q1 * cl_rloa.q2 * cl_rloa.q4 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q7 ≤ (r14 a) ^ (247 : ℕ) :=
      le_trans cl_rloa.le_pow247 (pow_le_pow_real (le_of_lt hrloa) hr_a_ge 247)
    have h355 : rlo_a * cl_rloa.q1 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q8 ≤ (r14 a) ^ (355 : ℕ) :=
      le_trans cl_rloa.le_pow355 (pow_le_pow_real (le_of_lt hrloa) hr_a_ge 355)
    have huR : 0 ≤ uR14p a := uR14p_nonneg (le_of_lt ha)
    have hc1 : (0 : ℝ) ≤ -(247 : ℝ) / 305 * w0 := by unfold w0; norm_num
    have hc2 : (0 : ℝ) ≤ -(355 : ℝ) / 305 * w1 := by unfold w1; norm_num
    apply mul_le_mul_of_nonneg_left _ huR
    have h1 := mul_le_mul_of_nonneg_left h247 hc1
    have h2 := mul_le_mul_of_nonneg_left h355 hc2
    linarith only [h1, h2]
  linarith only [hPu, hQa, hQa_ge, hPQ]

/-- General off-diagonal root certification for an increasing crossing `G₁₄(a) < 0 < G₁₄(b)`
    with `Q₁₄(b) < P₁₄(a)` (forcing `G₁₄' > 0` on `[a, b]`). -/
private lemma certify_offdiag_inc {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (rlo_a rhi_b : ℝ)
    (hrloa : 0 < rlo_a) (hrhib : 0 < rhi_b)
    (ch_rloa : SqChainHi rlo_a) (cl_rloa : SqChainLo rlo_a)
    (cl_rhib : SqChainLo rhi_b) (ch_rhib : SqChainHi rhi_b)
    (hRa_lo : rlo_a * ch_rloa.q4 * ch_rloa.q5 * ch_rloa.q8 ≤ R14 a)
    (hRb_hi : R14 b ≤ rhi_b * cl_rhib.q4 * cl_rhib.q5 * cl_rhib.q8)
    (hGa_neg : H14 a + w0 * (rlo_a * cl_rloa.q1 * cl_rloa.q2 * cl_rloa.q4 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q7) +
      w1 * (rlo_a * cl_rloa.q1 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q8) < 0)
    (hGb_pos : 0 < H14 b + w0 * (rhi_b * ch_rhib.q1 * ch_rhib.q2 * ch_rhib.q4 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q7) +
      w1 * (rhi_b * ch_rhib.q1 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q8))
    (hQP : uR14p b * (-(247 : ℝ) / 305 * w0 *
        (rhi_b * ch_rhib.q1 * ch_rhib.q2 * ch_rhib.q4 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q7) -
      (355 : ℝ) / 305 * w1 * (rhi_b * ch_rhib.q1 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q8)) < P14 a) :
    ∃ u ∈ Set.Ioo a b, G14 u = 0 ∧ P14 u ≠ Q14 u := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have hr_a_ge : rlo_a ≤ r14 a :=
    le_rpow_inv_305 hrloa (R14_pos ha0) (le_trans ch_rloa.pow305_le hRa_lo)
  have hr_b_le : r14 b ≤ rhi_b :=
    rpow_inv_305_le (R14_pos hb0) hrhib (le_trans hRb_hi cl_rhib.le_pow305)
  have hGa : G14 a < 0 := by
    unfold G14
    have h247 : rlo_a * cl_rloa.q1 * cl_rloa.q2 * cl_rloa.q4 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q7 ≤ (r14 a) ^ (247 : ℕ) :=
      le_trans cl_rloa.le_pow247 (pow_le_pow_real (le_of_lt hrloa) hr_a_ge 247)
    have h355 : rlo_a * cl_rloa.q1 * cl_rloa.q5 * cl_rloa.q6 * cl_rloa.q8 ≤ (r14 a) ^ (355 : ℕ) :=
      le_trans cl_rloa.le_pow355 (pow_le_pow_real (le_of_lt hrloa) hr_a_ge 355)
    have hw0 : w0 < 0 := by unfold w0; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    generalize (r14 a) ^ (247 : ℕ) = X1 at h247 ⊢
    generalize (r14 a) ^ (355 : ℕ) = X2 at h355 ⊢
    nlinarith only [hGa_neg, h247, h355, hw0, hw1]
  have hGb : 0 < G14 b := by
    unfold G14
    have h247 : (r14 b) ^ (247 : ℕ) ≤ rhi_b * ch_rhib.q1 * ch_rhib.q2 * ch_rhib.q4 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q7 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos hb0)) hr_b_le 247) ch_rhib.pow247_le
    have h355 : (r14 b) ^ (355 : ℕ) ≤ rhi_b * ch_rhib.q1 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q8 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos hb0)) hr_b_le 355) ch_rhib.pow355_le
    have hw0 : w0 < 0 := by unfold w0; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    generalize (r14 b) ^ (247 : ℕ) = X1 at h247 ⊢
    generalize (r14 b) ^ (355 : ℕ) = X2 at h355 ⊢
    nlinarith only [hGb_pos, h247, h355, hw0, hw1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (G14 a) (G14 b) := ⟨le_of_lt hGa, le_of_lt hGb⟩
  obtain ⟨u, hu_mem, hGu⟩ := intermediate_value_Icc (le_of_lt hab) (continuousOn_G14 ha0) h0_mem
  have hua : a < u := lt_of_le_of_ne hu_mem.1 (by rintro rfl; linarith only [hGa, hGu])
  have hub : u < b := lt_of_le_of_ne hu_mem.2 (by rintro rfl; linarith only [hGb, hGu])
  refine ⟨u, ⟨hua, hub⟩, hGu, ?_⟩
  have hPa : P14 a ≤ P14 u := P14_mono (le_of_lt ha) (le_of_lt hua)
  have hQu : Q14 u ≤ Q14 b := Q14_mono (le_of_lt (lt_trans ha hua)) (le_of_lt hub)
  have hQb_le : Q14 b ≤ uR14p b * (-(247 : ℝ) / 305 * w0 *
        (rhi_b * ch_rhib.q1 * ch_rhib.q2 * ch_rhib.q4 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q7) -
      (355 : ℝ) / 305 * w1 * (rhi_b * ch_rhib.q1 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q8)) := by
    unfold Q14
    have h247 : (r14 b) ^ (247 : ℕ) ≤ rhi_b * ch_rhib.q1 * ch_rhib.q2 * ch_rhib.q4 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q7 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos hb0)) hr_b_le 247) ch_rhib.pow247_le
    have h355 : (r14 b) ^ (355 : ℕ) ≤ rhi_b * ch_rhib.q1 * ch_rhib.q5 * ch_rhib.q6 * ch_rhib.q8 :=
      le_trans (pow_le_pow_real (le_of_lt (r14_pos hb0)) hr_b_le 355) ch_rhib.pow355_le
    have huR : 0 ≤ uR14p b := uR14p_nonneg (le_of_lt (lt_trans ha hab))
    have hc1 : (0 : ℝ) ≤ -(247 : ℝ) / 305 * w0 := by unfold w0; norm_num
    have hc2 : (0 : ℝ) ≤ -(355 : ℝ) / 305 * w1 := by unfold w1; norm_num
    apply mul_le_mul_of_nonneg_left _ huR
    have h1 := mul_le_mul_of_nonneg_left h247 hc1
    have h2 := mul_le_mul_of_nonneg_left h355 hc2
    linarith only [h1, h2]
  linarith only [hPa, hQu, hQb_le, hQP]

private lemma offdiag_root1 :
    ∃ u ∈ Set.Ioo ((1293439443 : ℝ) / 1250000000) ((2069503109 : ℝ) / 2000000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let cl_rhia : SqChainLo ((503215587755650572256151 : ℝ) / 500000000000000000000000) :=
    { q1 := (20258074220821188971243 : ℝ) / 20000000000000000000000
      q2 := (256493481960187514160529 : ℝ) / 250000000000000000000000
      q3 := (1052622500608976604184029 : ℝ) / 1000000000000000000000000
      q4 := (554007064394147475723129 : ℝ) / 500000000000000000000000
      q5 := (76730956849655266943029 : ℝ) / 62500000000000000000000
      q6 := (753617886600148291566297 : ℝ) / 500000000000000000000000
      q7 := (1135879838007347939827173 : ℝ) / 500000000000000000000000
      q8 := (12902230063915989974011 : ℝ) / 2500000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhia : SqChainHi ((503215587755650572256151 : ℝ) / 500000000000000000000000) :=
    { q1 := (1012903711041059448562151 : ℝ) / 1000000000000000000000000
      q2 := (1025973927840750056642119 : ℝ) / 1000000000000000000000000
      q3 := (263155625152244151046009 : ℝ) / 250000000000000000000000
      q4 := (554007064394147475723137 : ℝ) / 500000000000000000000000
      q5 := (1227695309594484271088501 : ℝ) / 1000000000000000000000000
      q6 := (753617886600148291566343 : ℝ) / 500000000000000000000000
      q7 := (18174077408117567037237 : ℝ) / 8000000000000000000000
      q8 := (1290223006391598997401417 : ℝ) / 250000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rloa : SqChainHi ((1006431175511301144512299 : ℝ) / 1000000000000000000000000) :=
    { q1 := (202580742208211889712429 : ℝ) / 200000000000000000000000
      q2 := (1025973927840750056642107 : ℝ) / 1000000000000000000000000
      q3 := (1052622500608976604184011 : ℝ) / 1000000000000000000000000
      q4 := (1108014128788294951446221 : ℝ) / 1000000000000000000000000
      q5 := (1227695309594484271088383 : ℝ) / 1000000000000000000000000
      q6 := (376808943300074145783099 : ℝ) / 250000000000000000000000
      q7 := (2271759676014695879653751 : ℝ) / 1000000000000000000000000
      q8 := (5160892025566395989601697 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((1006431175511301144512299 : ℝ) / 1000000000000000000000000) :=
    { q1 := (31653240970033107767567 : ℝ) / 31250000000000000000000
      q2 := (128246740980093757080263 : ℝ) / 125000000000000000000000
      q3 := (263155625152244151046001 : ℝ) / 250000000000000000000000
      q4 := (554007064394147475723103 : ℝ) / 500000000000000000000000
      q5 := (1227695309594484271088349 : ℝ) / 1000000000000000000000000
      q6 := (188404471650037072891539 : ℝ) / 125000000000000000000000
      q7 := (283969959501836984956687 : ℝ) / 125000000000000000000000
      q8 := (2580446012783197994800269 : ℝ) / 500000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rlob : SqChainHi ((1006431175511474772487929 : ℝ) / 1000000000000000000000000) :=
    { q1 := (8103229688331271502219 : ℝ) / 8000000000000000000000
      q2 := (512986963920729027244129 : ℝ) / 500000000000000000000000
      q3 := (131577812576303672355781 : ℝ) / 125000000000000000000000
      q4 := (554007064395676699020897 : ℝ) / 500000000000000000000000
      q5 := (1227695309601261875168471 : ℝ) / 1000000000000000000000000
      q6 := (1507235773216938248611267 : ℝ) / 1000000000000000000000000
      q7 := (2271759676064861706724801 : ℝ) / 1000000000000000000000000
      q8 := (5160892025794325395712089 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rlob : SqChainLo ((1006431175511474772487929 : ℝ) / 1000000000000000000000000) :=
    { q1 := (506451855520704468888687 : ℝ) / 500000000000000000000000
      q2 := (205194785568291610897651 : ℝ) / 200000000000000000000000
      q3 := (1052622500610429378846241 : ℝ) / 1000000000000000000000000
      q4 := (554007064395676699020889 : ℝ) / 500000000000000000000000
      q5 := (245539061920252375033687 : ℝ) / 200000000000000000000000
      q6 := (753617886608469124305589 : ℝ) / 500000000000000000000000
      q7 := (567939919016215426681133 : ℝ) / 250000000000000000000000
      q8 := (2580446012897162697855433 : ℝ) / 500000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_dec (by norm_num) (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num)
    cl_rhia ch_rhia ch_rloa cl_rloa ch_rlob cl_rlob
    (by unfold R14; norm_num [cl_rhia])
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [ch_rlob])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhia])
    (by unfold H14 w0 w1 p1; norm_num [cl_rlob])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [cl_rloa])

private lemma offdiag_root2 :
    ∃ u ∈ Set.Ioo ((1110796851 : ℝ) / 1000000000) ((11107968511 : ℝ) / 10000000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let ch_rloa : SqChainHi ((1006686745144442962268579 : ℝ) / 1000000000000000000000000) :=
    { q1 := (1013418202849512656069491 : ℝ) / 1000000000000000000000000
      q2 := (32094264183335499428189 : ℝ) / 31250000000000000000000
      q3 := (263690699128251359245363 : ℝ) / 250000000000000000000000
      q4 := (1112524556907935714410691 : ℝ) / 1000000000000000000000000
      q5 := (1237710889723198691926941 : ℝ) / 1000000000000000000000000
      q6 := (1531928246539392113340079 : ℝ) / 1000000000000000000000000
      q7 := (469360830509051308896309 : ℝ) / 200000000000000000000000
      q8 := (550748973040365974928623 : ℝ) / 100000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((1006686745144442962268579 : ℝ) / 1000000000000000000000000) :=
    { q1 := (101341820284951265606949 : ℝ) / 100000000000000000000000
      q2 := (205403290773347196340409 : ℝ) / 200000000000000000000000
      q3 := (210952559302601087396289 : ℝ) / 200000000000000000000000
      q4 := (278131139226983928602669 : ℝ) / 250000000000000000000000
      q5 := (1237710889723198691926907 : ℝ) / 1000000000000000000000000
      q6 := (765964123269696056669997 : ℝ) / 500000000000000000000000
      q7 := (586701038136314136120321 : ℝ) / 250000000000000000000000
      q8 := (1376872432600914937321251 : ℝ) / 250000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rhib : SqChainLo ((503343372572462519097153 : ℝ) / 500000000000000000000000) :=
    { q1 := (15834659419538800858729 : ℝ) / 15625000000000000000000
      q2 := (1027016453868703226865939 : ℝ) / 1000000000000000000000000
      q3 := (1054762796517046223285667 : ℝ) / 1000000000000000000000000
      q4 := (1112524556916459856535397 : ℝ) / 1000000000000000000000000
      q5 := (1237710889742165326807631 : ℝ) / 1000000000000000000000000
      q6 := (765964123293171267203453 : ℝ) / 500000000000000000000000
      q7 := (2346804152689105896922129 : ℝ) / 1000000000000000000000000
      q8 := (5507489731078832264603939 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhib : SqChainHi ((503343372572462519097153 : ℝ) / 500000000000000000000000) :=
    { q1 := (1013418202850483254958657 : ℝ) / 1000000000000000000000000
      q2 := (513508226934351613432971 : ℝ) / 500000000000000000000000
      q3 := (527381398258523111642837 : ℝ) / 500000000000000000000000
      q4 := (1112524556916459856535413 : ℝ) / 1000000000000000000000000
      q5 := (1237710889742165326807667 : ℝ) / 1000000000000000000000000
      q6 := (382982061646585633601749 : ℝ) / 250000000000000000000000
      q7 := (1173402076344552948461203 : ℝ) / 500000000000000000000000
      q8 := (137687243276970806615131 : ℝ) / 25000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_inc (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    ch_rloa cl_rloa cl_rhib ch_rhib
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [cl_rhib])
    (by unfold H14 w0 w1 p1; norm_num [cl_rloa])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhib])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [ch_rhib])

private lemma offdiag_root3 :
    ∃ u ∈ Set.Ioo ((36705553 : ℝ) / 31250000) ((11745776961 : ℝ) / 10000000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let cl_rhia : SqChainLo ((503528395794961501466769 : ℝ) / 500000000000000000000000) :=
    { q1 := (1014163381487389613890673 : ℝ) / 1000000000000000000000000
      q2 := (1028527364349936558612847 : ℝ) / 1000000000000000000000000
      q3 := (1057868539216627148517061 : ℝ) / 1000000000000000000000000
      q4 := (223817169252864122253177 : ℝ) / 200000000000000000000000
      q5 := (250470626261826125163461 : ℝ) / 200000000000000000000000
      q6 := (98024272843736535959759 : ℝ) / 62500000000000000000000
      q7 := (614960516258771462809967 : ℝ) / 250000000000000000000000
      q8 := (121016459698321510610671 : ℝ) / 20000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhia : SqChainHi ((503528395794961501466769 : ℝ) / 500000000000000000000000) :=
    { q1 := (507081690743694806945337 : ℝ) / 500000000000000000000000
      q2 := (20570547286998731172257 : ℝ) / 20000000000000000000000
      q3 := (264467134804156787129267 : ℝ) / 250000000000000000000000
      q4 := (1119085846264320611265901 : ℝ) / 1000000000000000000000000
      q5 := (626176565654565312908671 : ℝ) / 500000000000000000000000
      q6 := (784194182749892287678119 : ℝ) / 500000000000000000000000
      q7 := (614960516258771462810041 : ℝ) / 250000000000000000000000
      q8 := (6050822984916075530535007 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rloa : SqChainHi ((201411358317984600586707 : ℝ) / 200000000000000000000000) :=
    { q1 := (253540845371847403472667 : ℝ) / 250000000000000000000000
      q2 := (514263682174968279306419 : ℝ) / 500000000000000000000000
      q3 := (264467134804156787129261 : ℝ) / 250000000000000000000000
      q4 := (1119085846264320611265851 : ℝ) / 1000000000000000000000000
      q5 := (125235313130913062581723 : ℝ) / 100000000000000000000000
      q6 := (1568388365499784575355957 : ℝ) / 1000000000000000000000000
      q7 := (2459842065035085851239283 : ℝ) / 1000000000000000000000000
      q8 := (6050822984916075530530673 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((201411358317984600586707 : ℝ) / 200000000000000000000000) :=
    { q1 := (1014163381487389613890667 : ℝ) / 1000000000000000000000000
      q2 := (205705472869987311722567 : ℝ) / 200000000000000000000000
      q3 := (264467134804156787129259 : ℝ) / 250000000000000000000000
      q4 := (1119085846264320611265833 : ℝ) / 1000000000000000000000000
      q5 := (1252353131309130625817189 : ℝ) / 1000000000000000000000000
      q6 := (1568388365499784575355853 : ℝ) / 1000000000000000000000000
      q7 := (491968413007017170247791 : ℝ) / 200000000000000000000000
      q8 := (3025411492458037765264529 : ℝ) / 500000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rlob : SqChainHi ((503528395795295482459651 : ℝ) / 500000000000000000000000) :=
    { q1 := (4056653525954939860797 : ℝ) / 4000000000000000000000
      q2 := (25713184108816634266941 : ℝ) / 25000000000000000000000
      q3 := (211573707844448092855737 : ℝ) / 200000000000000000000000
      q4 := (55954292313809845577787 : ℝ) / 50000000000000000000000
      q5 := (125235313133571182493817 : ℝ) / 100000000000000000000000
      q6 := (313677673113272534252557 : ℝ) / 200000000000000000000000
      q7 := (2459842065243926473278511 : ℝ) / 1000000000000000000000000
      q8 := (302541149297175271226733 : ℝ) / 50000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rlob : SqChainLo ((503528395795295482459651 : ℝ) / 500000000000000000000000) :=
    { q1 := (1014163381488734965199249 : ℝ) / 1000000000000000000000000
      q2 := (1028527364352665370677637 : ℝ) / 1000000000000000000000000
      q3 := (528934269611120232139339 : ℝ) / 500000000000000000000000
      q4 := (279771461569049227888931 : ℝ) / 250000000000000000000000
      q5 := (1252353131335711824938133 : ℝ) / 1000000000000000000000000
      q6 := (1568388365566362671262691 : ℝ) / 1000000000000000000000000
      q7 := (491968413048785294655643 : ℝ) / 200000000000000000000000
      q8 := (6050822985943505424533203 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_dec (by norm_num) (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num)
    cl_rhia ch_rhia ch_rloa cl_rloa ch_rlob cl_rlob
    (by unfold R14; norm_num [cl_rhia])
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [ch_rlob])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhia])
    (by unfold H14 w0 w1 p1; norm_num [cl_rlob])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [cl_rloa])

private lemma offdiag_root4 :
    ∃ u ∈ Set.Ioo ((76256597 : ℝ) / 62500000) ((1220105553 : ℝ) / 1000000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let ch_rloa : SqChainHi ((1007384125454043978397161 : ℝ) / 1000000000000000000000000) :=
    { q1 := (507411388108404508492221 : ℝ) / 500000000000000000000000
      q2 := (257466316782097908250743 : ℝ) / 250000000000000000000000
      q3 := (265155617109358363955707 : ℝ) / 250000000000000000000000
      q4 := (562460010277157263596251 : ℝ) / 500000000000000000000000
      q5 := (10123560421151355346709 : ℝ) / 8000000000000000000000
      q6 := (320270236252194397612259 : ℝ) / 200000000000000000000000
      q7 := (641081401431477590911963 : ℝ) / 250000000000000000000000
      q8 := (6575765812181557090401043 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((1007384125454043978397161 : ℝ) / 1000000000000000000000000) :=
    { q1 := (1014822776216809016984441 : ℝ) / 1000000000000000000000000
      q2 := (1029865267128391633002969 : ℝ) / 1000000000000000000000000
      q3 := (1060622468437433455822821 : ℝ) / 1000000000000000000000000
      q4 := (562460010277157263596243 : ℝ) / 500000000000000000000000
      q5 := (316361263160979854584647 : ℝ) / 250000000000000000000000
      q6 := (4003377953152429970153 : ℝ) / 2500000000000000000000
      q7 := (2564325605725910363647547 : ℝ) / 1000000000000000000000000
      q8 := (6575765812181557090399477 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rhib : SqChainLo ((503692062730849903122841 : ℝ) / 500000000000000000000000) :=
    { q1 := (507411388116116867934059 : ℝ) / 500000000000000000000000
      q2 := (1029865267159698345083001 : ℝ) / 1000000000000000000000000
      q3 := (1060622468501916846622229 : ℝ) / 1000000000000000000000000
      q4 := (281230005172774898360603 : ℝ) / 250000000000000000000000
      q5 := (632722526475831968716039 : ℝ) / 500000000000000000000000
      q6 := (320270236407967909297237 : ℝ) / 200000000000000000000000
      q7 := (2564325608220391333713579 : ℝ) / 1000000000000000000000000
      q8 := (6575765824974879945694581 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhib : SqChainHi ((503692062730849903122841 : ℝ) / 500000000000000000000000) :=
    { q1 := (1014822776232233735868119 : ℝ) / 1000000000000000000000000
      q2 := (257466316789924586270751 : ℝ) / 250000000000000000000000
      q3 := (265155617125479211655559 : ℝ) / 250000000000000000000000
      q4 := (281230005172774898360607 : ℝ) / 250000000000000000000000
      q5 := (253089010590332787486423 : ℝ) / 200000000000000000000000
      q6 := (40033779550995988662157 : ℝ) / 25000000000000000000000
      q7 := (512865121644078266742777 : ℝ) / 200000000000000000000000
      q8 := (6575765824974879945696151 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_inc (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    ch_rloa cl_rloa cl_rhib ch_rhib
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [cl_rhib])
    (by unfold H14 w0 w1 p1; norm_num [cl_rloa])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhib])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [ch_rhib])

private lemma offdiag_root5 :
    ∃ u ∈ Set.Ioo ((17242893 : ℝ) / 12500000) ((27588629 : ℝ) / 20000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let cl_rhia : SqChainLo ((1008774197669981928758277 : ℝ) / 1000000000000000000000000) :=
    { q1 := (1017625381884715773824159 : ℝ) / 1000000000000000000000000
      q2 := (1035561417856013614611761 : ℝ) / 1000000000000000000000000
      q3 := (1072387450151957233170053 : ℝ) / 1000000000000000000000000
      q4 := (287503710810854139899917 : ℝ) / 250000000000000000000000
      q5 := (330633534920044990550619 : ℝ) / 250000000000000000000000
      q6 := (1749096550619593762815653 : ℝ) / 1000000000000000000000000
      q7 := (61186774867787222525373 : ℝ) / 20000000000000000000000
      q8 := (4679776773401597603187597 : ℝ) / 500000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhia : SqChainHi ((1008774197669981928758277 : ℝ) / 1000000000000000000000000) :=
    { q1 := (6360158636779473586401 : ℝ) / 6250000000000000000000
      q2 := (258890354464003403652941 : ℝ) / 250000000000000000000000
      q3 := (53619372507597861658503 : ℝ) / 50000000000000000000000
      q4 := (287503710810854139899921 : ℝ) / 250000000000000000000000
      q5 := (661267069840089981101257 : ℝ) / 500000000000000000000000
      q6 := (874548275309796881407877 : ℝ) / 500000000000000000000000
      q7 := (764834685847340281567251 : ℝ) / 250000000000000000000000
      q8 := (9359553546803195206377361 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rloa : SqChainHi ((504387098834990964379137 : ℝ) / 500000000000000000000000) :=
    { q1 := (508812690942357886912077 : ℝ) / 500000000000000000000000
      q2 := (129445177232001701826469 : ℝ) / 125000000000000000000000
      q3 := (214477490030391446634007 : ℝ) / 200000000000000000000000
      q4 := (115001484324341655959963 : ℝ) / 100000000000000000000000
      q5 := (1322534139680179962202389 : ℝ) / 1000000000000000000000000
      q6 := (1749096550619593762815423 : ℝ) / 1000000000000000000000000
      q7 := (1529669371694680563133923 : ℝ) / 500000000000000000000000
      q8 := (374382141872127808254811 : ℝ) / 40000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((504387098834990964379137 : ℝ) / 500000000000000000000000) :=
    { q1 := (1017625381884715773824153 : ℝ) / 1000000000000000000000000
      q2 := (1035561417856013614611749 : ℝ) / 1000000000000000000000000
      q3 := (268096862537989308292507 : ℝ) / 250000000000000000000000
      q4 := (575007421621708279799807 : ℝ) / 500000000000000000000000
      q5 := (82658383730011247637647 : ℝ) / 62500000000000000000000
      q6 := (69963862024783750512613 : ℝ) / 40000000000000000000000
      q7 := (1529669371694680563133751 : ℝ) / 500000000000000000000000
      q8 := (9359553546803195206368169 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rlob : SqChainHi ((1008774197764486602087021 : ℝ) / 1000000000000000000000000) :=
    { q1 := (1017625382075383525859627 : ℝ) / 1000000000000000000000000
      q2 := (1035561418244070302604503 : ℝ) / 1000000000000000000000000
      q3 := (1072387450955670301373187 : ℝ) / 1000000000000000000000000
      q4 := (1150014844967200175973953 : ℝ) / 1000000000000000000000000
      q5 := (1322534143644933455914393 : ℝ) / 1000000000000000000000000
      q6 := (43727414027665937005887 : ℝ) / 25000000000000000000000
      q7 := (3059338780075065220918539 : ℝ) / 1000000000000000000000000
      q8 := (4679776885635594141388171 : ℝ) / 500000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rlob : SqChainLo ((1008774197764486602087021 : ℝ) / 1000000000000000000000000) :=
    { q1 := (508812691037691762929813 : ℝ) / 500000000000000000000000
      q2 := (2071122836488140605209 : ℝ) / 2000000000000000000000
      q3 := (53619372547783515068659 : ℝ) / 50000000000000000000000
      q4 := (1150014844967200175973937 : ℝ) / 1000000000000000000000000
      q5 := (264506828728986691182871 : ℝ) / 200000000000000000000000
      q6 := (874548280553318740117689 : ℝ) / 500000000000000000000000
      q7 := (3059338780075065220918181 : ℝ) / 1000000000000000000000000
      q8 := (9359553771271188282774151 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_dec (by norm_num) (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num)
    cl_rhia ch_rhia ch_rloa cl_rloa ch_rlob cl_rlob
    (by unfold R14; norm_num [cl_rhia])
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [ch_rlob])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhia])
    (by unfold H14 w0 w1 p1; norm_num [cl_rlob])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [cl_rloa])

private lemma offdiag_root6 :
    ∃ u ∈ Set.Ioo ((36662 : ℝ) / 15625) ((2346369 : ℝ) / 1000000),
      G14 u = 0 ∧ P14 u ≠ Q14 u := by
  let ch_rloa : SqChainHi ((508793906877935824391111 : ℝ) / 500000000000000000000000) :=
    { q1 := (1035484958704454525557353 : ℝ) / 1000000000000000000000000
      q2 := (268057274925791473528897 : ℝ) / 250000000000000000000000
      q3 := (229935048450052333536923 : ℝ) / 200000000000000000000000
      q4 := (660876581321598925389949 : ℝ) / 500000000000000000000000
      q5 := (1747031422957295830533573 : ℝ) / 1000000000000000000000000
      q6 := (1526059396400096938549947 : ℝ) / 500000000000000000000000
      q7 := (9315429125364112803720161 : ℝ) / 1000000000000000000000000
      q8 := (86777219789681999658252971 : ℝ) / 1000000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rloa : SqChainLo ((508793906877935824391111 : ℝ) / 500000000000000000000000) :=
    { q1 := (129435619838056815694669 : ℝ) / 125000000000000000000000
      q2 := (214445819940633178823117 : ℝ) / 200000000000000000000000
      q3 := (4490918915040084639393 : ℝ) / 3906250000000000000000
      q4 := (1321753162643197850779881 : ℝ) / 1000000000000000000000000
      q5 := (1747031422957295830533527 : ℝ) / 1000000000000000000000000
      q6 := (763029698200048469274933 : ℝ) / 250000000000000000000000
      q7 := (9315429125364112803719171 : ℝ) / 1000000000000000000000000
      q8 := (3471088791587279986329381 : ℝ) / 40000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cl_rhib : SqChainLo ((254396955414083288149713 : ℝ) / 250000000000000000000000) :=
    { q1 := (41419398991331251465481 : ℝ) / 40000000000000000000000
      q2 := (536114566500966341034791 : ℝ) / 500000000000000000000000
      q3 := (287418828414519061259917 : ℝ) / 250000000000000000000000
      q4 := (660876663417397997710377 : ℝ) / 500000000000000000000000
      q5 := (1747031856998851043654609 : ℝ) / 1000000000000000000000000
      q6 := (15260601546844269611623 : ℝ) / 5000000000000000000000
      q7 := (9315438382861828575898493 : ℝ) / 1000000000000000000000000
      q8 := (10847174033111924989250149 : ℝ) / 125000000000000000000000
      hx := by norm_num
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let ch_rhib : SqChainHi ((254396955414083288149713 : ℝ) / 250000000000000000000000) :=
    { q1 := (517742487391640643318513 : ℝ) / 500000000000000000000000
      q2 := (214445826600386536413917 : ℝ) / 200000000000000000000000
      q3 := (287418828414519061259919 : ℝ) / 250000000000000000000000
      q4 := (1321753326834795995420773 : ℝ) / 1000000000000000000000000
      q5 := (87351592849942552182733 : ℝ) / 50000000000000000000000
      q6 := (3052120309368853922324779 : ℝ) / 1000000000000000000000000
      q7 := (9315438382861828575899587 : ℝ) / 1000000000000000000000000
      q8 := (3471095690595815996560863 : ℝ) / 40000000000000000000000
      hx := by norm_num
      h1 := by norm_num, h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  exact certify_offdiag_inc (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    ch_rloa cl_rloa cl_rhib ch_rhib
    (by unfold R14; norm_num [ch_rloa])
    (by unfold R14; norm_num [cl_rhib])
    (by unfold H14 w0 w1 p1; norm_num [cl_rloa])
    (by unfold H14 w0 w1 p1; norm_num [ch_rhib])
    (by unfold P14 R14 uH14p uR14p w0 w1 p1; norm_num [ch_rhib])

/-- Diagonal root 1 (`D₁₄' > 0`, `s³⁰⁵ < 7`): `s ∈ (997/1000, 499/500)`. -/
private lemma diag_root1 :
    ∃ s ∈ Set.Ioo ((997 : ℝ) / 1000) ((499 : ℝ) / 500),
      D14 s = 0 ∧ D14p s ≠ 0 ∧ s ^ (305 : ℕ) ≠ 7 := by
  let a : ℝ := (997 : ℝ) / 1000
  let b : ℝ := (499 : ℝ) / 500
  let cla : SqChainLo a :=
    { q1 := (994009 : ℝ) / 1000000
      q2 := (988053892081 : ℝ) / 1000000000000
      q3 := (122031311707 : ℝ) / 125000000000
      q4 := (953065026363 : ℝ) / 1000000000000
      q5 := (227083236119 : ℝ) / 250000000000
      q6 := (41253436901 : ℝ) / 50000000000
      q7 := (680738422457 : ℝ) / 1000000000000
      q8 := (463404799809 : ℝ) / 1000000000000
      hx := by norm_num [a]
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num [a], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cha : SqChainHi a :=
    { q1 := (994009 : ℝ) / 1000000
      q2 := (988053892081 : ℝ) / 1000000000000
      q3 := (976250493657 : ℝ) / 1000000000000
      q4 := (476532513183 : ℝ) / 500000000000
      q5 := (908332944483 : ℝ) / 1000000000000
      q6 := (412534369017 : ℝ) / 500000000000
      q7 := (340369211241 : ℝ) / 500000000000
      q8 := (115851199961 : ℝ) / 250000000000
      hx := by norm_num [a]
      h1 := by norm_num [a], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let clb : SqChainLo b :=
    { q1 := (249001 : ℝ) / 250000
      q2 := (62001498001 : ℝ) / 62500000000
      q3 := (492055776559 : ℝ) / 500000000000
      q4 := (48423777449 : ℝ) / 50000000000
      q5 := (234486222243 : ℝ) / 250000000000
      q6 := (219935153687 : ℝ) / 250000000000
      q7 := (773943549237 : ℝ) / 1000000000000
      q8 := (119797723481 : ℝ) / 200000000000
      hx := by norm_num [b]
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num [b], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let chb : SqChainHi b :=
    { q1 := (249001 : ℝ) / 250000
      q2 := (62001498001 : ℝ) / 62500000000
      q3 := (984111553119 : ℝ) / 1000000000000
      q4 := (968475548983 : ℝ) / 1000000000000
      q5 := (468972444489 : ℝ) / 500000000000
      q6 := (21993515369 : ℝ) / 25000000000
      q7 := (773943549259 : ℝ) / 1000000000000
      q8 := (3743678859 : ℝ) / 6250000000
      hx := by norm_num [b]
      h1 := by norm_num [b], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  have ha0 : 0 < a := by norm_num [a]
  have hb0 : 0 < b := by norm_num [b]
  have hab : a < b := by norm_num [a, b]
  have hDa : D14 a < 0 := by
    unfold D14
    have h58 := cha.pow58_le
    have h247 := inv_anti₀ (pow_pos_real ha0 247) cha.pow247_le
    have h108 := cla.le_pow108
    have hnum : w0 + 2 * (cha.q1 * cha.q3 * cha.q4 * cha.q5) +
        2 * p1 * (a * cha.q1 * cha.q2 * cha.q4 * cha.q5 * cha.q6 * cha.q7)⁻¹ +
        w1 * (cla.q2 * cla.q3 * cla.q5 * cla.q6) < 0 := by
      unfold w0 w1 p1; norm_num [a, cha, cla]
    have h2p1 : 2 * p1 < 0 := by unfold p1; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    have hp_le := mul_le_mul_of_nonpos_left h247 (le_of_lt h2p1)
    have hw_le := mul_le_mul_of_nonpos_left h108 (le_of_lt hw1)
    have h58_le := mul_le_mul_of_nonneg_left h58 (by norm_num : (0 : ℝ) ≤ 2)
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl h58_le) hp_le) hw_le) hnum
  have hDb : 0 < D14 b := by
    unfold D14
    have h58 := clb.le_pow58
    have h247 := inv_anti₀ (by norm_num [b, clb] : (0 : ℝ) < b * clb.q1 * clb.q2 * clb.q4 * clb.q5 * clb.q6 * clb.q7) clb.le_pow247
    have h108 := chb.pow108_le
    have hnum : 0 < w0 + 2 * (clb.q1 * clb.q3 * clb.q4 * clb.q5) +
        2 * p1 * (b * clb.q1 * clb.q2 * clb.q4 * clb.q5 * clb.q6 * clb.q7)⁻¹ +
        w1 * (chb.q2 * chb.q3 * chb.q5 * chb.q6) := by
      unfold w0 w1 p1; norm_num [b, clb, chb]
    have h2p1 : 2 * p1 < 0 := by unfold p1; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    have hp_le := mul_le_mul_of_nonpos_left h247 (le_of_lt h2p1)
    have hw_le := mul_le_mul_of_nonpos_left h108 (le_of_lt hw1)
    have h58_le := mul_le_mul_of_nonneg_left h58 (by norm_num : (0 : ℝ) ≤ 2)
    exact lt_of_lt_of_le hnum (add_le_add (add_le_add (add_le_add le_rfl h58_le) hp_le) hw_le)
  obtain ⟨s, hs_mem, hDs⟩ := intermediate_value_Icc (le_of_lt hab) (continuousOn_D14 ha0) ⟨le_of_lt hDa, le_of_lt hDb⟩
  have hsa : a < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; linarith only [hDa, hDs])
  have hsb : s < b := lt_of_le_of_ne hs_mem.2 (by rintro rfl; linarith only [hDb, hDs])
  refine ⟨s, ⟨hsa, hsb⟩, hDs, ?_, ?_⟩
  · -- `D14p s > 0`
    have hDp : 0 < D14p s := by
      unfold D14p
      have h57 : a * cla.q3 * cla.q4 * cla.q5 ≤ s ^ (57 : ℕ) :=
        le_trans cla.le_pow57 (pow_le_pow_real (le_of_lt ha0) (le_of_lt hsa) 57)
      have h248 : (chb.q3 * chb.q4 * chb.q5 * chb.q6 * chb.q7)⁻¹ ≤ (s ^ (248 : ℕ))⁻¹ :=
        inv_anti₀ (pow_pos_real (lt_trans ha0 hsa) 248)
          (le_trans (pow_le_pow_real (le_of_lt (lt_trans ha0 hsa)) (le_of_lt hsb) 248) chb.pow248_le)
      have h107 : s ^ (107 : ℕ) ≤ b * chb.q1 * chb.q3 * chb.q5 * chb.q6 :=
        le_trans (pow_le_pow_real (le_of_lt (lt_trans ha0 hsa)) (le_of_lt hsb) 107) chb.pow107_le
      have hnum : 0 < 116 * (a * cla.q3 * cla.q4 * cla.q5) -
          494 * p1 * (chb.q3 * chb.q4 * chb.q5 * chb.q6 * chb.q7)⁻¹ +
          108 * w1 * (b * chb.q1 * chb.q3 * chb.q5 * chb.q6) := by
        unfold w1 p1; norm_num [a, b, cla, chb]
      have hp1 : 494 * p1 < 0 := by unfold p1; norm_num
      have hw1 : 108 * w1 < 0 := by unfold w1; norm_num
      have hp_le := mul_le_mul_of_nonpos_left h248 (le_of_lt hp1)
      have hw_le := mul_le_mul_of_nonpos_left h107 (le_of_lt hw1)
      have h57_le := mul_le_mul_of_nonneg_left h57 (by norm_num : (0 : ℝ) ≤ 116)
      exact lt_of_lt_of_le hnum (add_le_add (sub_le_sub h57_le hp_le) hw_le)
    exact ne_of_gt hDp
  · -- `s ^ 305 < 1 < 7` since `s < b < 1`
    have hs1 : s < 1 := lt_trans hsb (by norm_num [b])
    have hlt : s ^ (305 : ℕ) < 1 := pow_lt_one₀ (le_of_lt (lt_trans ha0 hsa)) hs1 (by norm_num)
    linarith only [hlt]

/-- Diagonal root 2 (`D₁₄' < 0`, `s³⁰⁵ > 7`): `s ∈ (201280085809/200000000000, 201280085811/200000000000)`. -/
private lemma diag_root2 :
    ∃ s ∈ Set.Ioo ((201280085809 : ℝ) / 200000000000) ((201280085811 : ℝ) / 200000000000),
      D14 s = 0 ∧ D14p s ≠ 0 ∧ s ^ (305 : ℕ) ≠ 7 := by
  let a : ℝ := (201280085809 : ℝ) / 200000000000
  let b : ℝ := (201280085811 : ℝ) / 200000000000
  let cla : SqChainLo a :=
    { q1 := (40513672943278403184481 : ℝ) / 40000000000000000000000
      q2 := (512924279798415172616807 : ℝ) / 500000000000000000000000
      q3 := (1052365267226891580606957 : ℝ) / 1000000000000000000000000
      q4 := (17304260244773858229101 : ℝ) / 15625000000000000000000
      q5 := (153311960380856846291583 : ℝ) / 125000000000000000000000
      q6 := (1504291660532570836084133 : ℝ) / 1000000000000000000000000
      q7 := (282861674993479916805601 : ℝ) / 125000000000000000000000
      q8 := (2560343269763745974176909 : ℝ) / 500000000000000000000000
      hx := by norm_num [a]
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num [a], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let cha : SqChainHi a :=
    { q1 := (40513672943278403184481 : ℝ) / 40000000000000000000000
      q2 := (205169711919366069046723 : ℝ) / 200000000000000000000000
      q3 := (13154565840336144757587 : ℝ) / 12500000000000000000000
      q4 := (1107472655665526926662471 : ℝ) / 1000000000000000000000000
      q5 := (1226495683046854770332681 : ℝ) / 1000000000000000000000000
      q6 := (60171666421302833443367 : ℝ) / 40000000000000000000000
      q7 := (452578679989567866888987 : ℝ) / 200000000000000000000000
      q8 := (5120686539527491948354393 : ℝ) / 1000000000000000000000000
      hx := by norm_num [a]
      h1 := by norm_num [a], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let clb : SqChainLo b :=
    { q1 := (40513672944083523527721 : ℝ) / 40000000000000000000000
      q2 := (512924279818801661533263 : ℝ) / 500000000000000000000000
      q3 := (131545658413818172721169 : ℝ) / 125000000000000000000000
      q4 := (27686816396039890907477 : ℝ) / 25000000000000000000000
      q5 := (306623920859209333311349 : ℝ) / 250000000000000000000000
      q6 := (188036457686149336998531 : ℝ) / 125000000000000000000000
      q7 := (1131446701412960962400207 : ℝ) / 500000000000000000000000
      q8 := (5120686552553080153078141 : ℝ) / 1000000000000000000000000
      hx := by norm_num [b]
      h1_pos := by norm_num, h2_pos := by norm_num, h3_pos := by norm_num, h4_pos := by norm_num
      h5_pos := by norm_num, h6_pos := by norm_num, h7_pos := by norm_num, h8_pos := by norm_num
      h1 := by norm_num [b], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  let chb : SqChainHi b :=
    { q1 := (40513672944083523527721 : ℝ) / 40000000000000000000000
      q2 := (1025848559637603323066527 : ℝ) / 1000000000000000000000000
      q3 := (210473053462109076353871 : ℝ) / 200000000000000000000000
      q4 := (1107472655841595636299087 : ℝ) / 1000000000000000000000000
      q5 := (306623920859209333311353 : ℝ) / 250000000000000000000000
      q6 := (23504557210768667124817 : ℝ) / 15625000000000000000000
      q7 := (282861675353240240600067 : ℝ) / 125000000000000000000000
      q8 := (2560343276276540076539347 : ℝ) / 500000000000000000000000
      hx := by norm_num [b]
      h1 := by norm_num [b], h2 := by norm_num, h3 := by norm_num, h4 := by norm_num
      h5 := by norm_num, h6 := by norm_num, h7 := by norm_num, h8 := by norm_num }
  have ha0 : 0 < a := by norm_num [a]
  have hb0 : 0 < b := by norm_num [b]
  have hab : a < b := by norm_num [a, b]
  have hDa : 0 < D14 a := by
    unfold D14
    have h58 := cla.le_pow58
    have h247 := inv_anti₀ (by norm_num [a, cla] : (0 : ℝ) < a * cla.q1 * cla.q2 * cla.q4 * cla.q5 * cla.q6 * cla.q7) cla.le_pow247
    have h108 := cha.pow108_le
    have hnum : 0 < w0 + 2 * (cla.q1 * cla.q3 * cla.q4 * cla.q5) +
        2 * p1 * (a * cla.q1 * cla.q2 * cla.q4 * cla.q5 * cla.q6 * cla.q7)⁻¹ +
        w1 * (cha.q2 * cha.q3 * cha.q5 * cha.q6) := by
      unfold w0 w1 p1; norm_num [a, cla, cha]
    have h2p1 : 2 * p1 < 0 := by unfold p1; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    have hp_le := mul_le_mul_of_nonpos_left h247 (le_of_lt h2p1)
    have hw_le := mul_le_mul_of_nonpos_left h108 (le_of_lt hw1)
    have h58_le := mul_le_mul_of_nonneg_left h58 (by norm_num : (0 : ℝ) ≤ 2)
    exact lt_of_lt_of_le hnum (add_le_add (add_le_add (add_le_add le_rfl h58_le) hp_le) hw_le)
  have hDb : D14 b < 0 := by
    unfold D14
    have h58 := chb.pow58_le
    have h247 := inv_anti₀ (pow_pos_real hb0 247) chb.pow247_le
    have h108 := clb.le_pow108
    have hnum : w0 + 2 * (chb.q1 * chb.q3 * chb.q4 * chb.q5) +
        2 * p1 * (b * chb.q1 * chb.q2 * chb.q4 * chb.q5 * chb.q6 * chb.q7)⁻¹ +
        w1 * (clb.q2 * clb.q3 * clb.q5 * clb.q6) < 0 := by
      unfold w0 w1 p1; norm_num [b, chb, clb]
    have h2p1 : 2 * p1 < 0 := by unfold p1; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    have hp_le := mul_le_mul_of_nonpos_left h247 (le_of_lt h2p1)
    have hw_le := mul_le_mul_of_nonpos_left h108 (le_of_lt hw1)
    have h58_le := mul_le_mul_of_nonneg_left h58 (by norm_num : (0 : ℝ) ≤ 2)
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl h58_le) hp_le) hw_le) hnum
  obtain ⟨s, hs_mem, hDs⟩ := intermediate_value_Icc' (le_of_lt hab) (continuousOn_D14 ha0) ⟨le_of_lt hDb, le_of_lt hDa⟩
  have hsa : a < s := lt_of_le_of_ne hs_mem.1 (by rintro rfl; linarith only [hDa, hDs])
  have hsb : s < b := lt_of_le_of_ne hs_mem.2 (by rintro rfl; linarith only [hDb, hDs])
  refine ⟨s, ⟨hsa, hsb⟩, hDs, ?_, ?_⟩
  · -- `D14p s < 0`
    have hDp : D14p s < 0 := by
      unfold D14p
      have h57 : s ^ (57 : ℕ) ≤ b * chb.q3 * chb.q4 * chb.q5 :=
        le_trans (pow_le_pow_real (le_of_lt (lt_trans ha0 hsa)) (le_of_lt hsb) 57) chb.pow57_le
      have h248 : (s ^ (248 : ℕ))⁻¹ ≤ (cla.q3 * cla.q4 * cla.q5 * cla.q6 * cla.q7)⁻¹ :=
        inv_anti₀ (by norm_num [cla] : (0 : ℝ) < cla.q3 * cla.q4 * cla.q5 * cla.q6 * cla.q7)
          (le_trans cla.le_pow248 (pow_le_pow_real (le_of_lt ha0) (le_of_lt hsa) 248))
      have h107 : a * cla.q1 * cla.q3 * cla.q5 * cla.q6 ≤ s ^ (107 : ℕ) :=
        le_trans cla.le_pow107 (pow_le_pow_real (le_of_lt ha0) (le_of_lt hsa) 107)
      have hnum : 116 * (b * chb.q3 * chb.q4 * chb.q5) -
          494 * p1 * (cla.q3 * cla.q4 * cla.q5 * cla.q6 * cla.q7)⁻¹ +
          108 * w1 * (a * cla.q1 * cla.q3 * cla.q5 * cla.q6) < 0 := by
        unfold w1 p1; norm_num [a, b, cla, chb]
      have hp1 : 494 * p1 < 0 := by unfold p1; norm_num
      have hw1 : 108 * w1 < 0 := by unfold w1; norm_num
      have hp_le := mul_le_mul_of_nonpos_left h248 (le_of_lt hp1)
      have hw_le := mul_le_mul_of_nonpos_left h107 (le_of_lt hw1)
      have h57_le := mul_le_mul_of_nonneg_left h57 (by norm_num : (0 : ℝ) ≤ 116)
      exact lt_of_le_of_lt (add_le_add (sub_le_sub h57_le hp_le) hw_le) hnum
    exact ne_of_lt hDp
  · -- `7 < a ^ 305 < s ^ 305`!
    have h7 : (7 : ℝ) < a * cla.q4 * cla.q5 * cla.q8 := by norm_num [a, cla]
    have ha305 : a * cla.q4 * cla.q5 * cla.q8 ≤ a ^ (305 : ℕ) := cla.le_pow305
    have hs305 : a ^ (305 : ℕ) ≤ s ^ (305 : ℕ) := pow_le_pow_real (le_of_lt ha0) (le_of_lt hsa) 305
    linarith only [h7, ha305, hs305]

/-! ## Section 4: Assembly of `towerB23_14_base` (`NestedTower 2 3 ![1, 2, 0, 14]`) & `B(2, 3) ≥ 14` -/

/-- Upper bound `x⁻¹ y¹⁶ < 27/20` on all 14 top-floor roots (for the horizontal slice `v_* = log(27/20)`). -/
private lemma ybound_offdiag {u : ℝ} (hu1 : 1 < u) (hu_hi : u < (235 : ℝ) / 100) :
    (x14 u) ^ (-1 : ℤ) * (y14 u) ^ (16 : ℤ) < 27 / 20 ∧
    (y14 u) ^ (-1 : ℤ) * (x14 u) ^ (16 : ℤ) < 27 / 20 := by
  have hu : 0 < u := lt_trans zero_lt_one hu1
  have hw := w14_pos hu
  have hR_le : R14 u < 209 := by
    have h1 : R14 u ≤ R14 ((235 : ℝ) / 100) := R14_mono (le_of_lt hu1) (le_of_lt hu_hi)
    have h2 : R14 ((235 : ℝ) / 100) < 209 := by unfold R14; norm_num
    linarith
  -- Show `(w14 u)^15 < 23/20`: since `R14 u < 209 < (23/20)^40`, `(R14 u)^(15/610) < (23/20)^(600/610) < 23/20`
  have hw15 : (w14 u) ^ (15 : ℤ) < 23 / 20 := by
    have h23 : (209 : ℝ) < ((23 : ℝ) / 20) ^ (40 : ℕ) := by
      have h10 : (4 : ℝ) < ((23 : ℝ) / 20) ^ (10 : ℕ) := by norm_num
      have h40 : ((23 : ℝ) / 20) ^ (40 : ℕ) = (((23 : ℝ) / 20) ^ (10 : ℕ)) ^ (4 : ℕ) := by ring
      rw [h40]; nlinarith [sq_nonneg (((23 : ℝ) / 20) ^ (10 : ℕ) - 4),
        pow_lt_pow_left₀ h10 (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : 4 ≠ 0)]
    have hR40 : R14 u < ((23 : ℝ) / 20) ^ (40 : ℕ) := lt_trans hR_le h23
    unfold w14
    rw [rpow_zpow_mul (R14_pos hu)]
    have h1 : (R14 u) ^ ((1 : ℝ) / 610 * (15 : ℤ)) < (((23 : ℝ) / 20) ^ (40 : ℕ)) ^ ((1 : ℝ) / 610 * (15 : ℤ)) :=
      Real.rpow_lt_rpow (le_of_lt (R14_pos hu)) hR40 (by norm_num)
    have h2 : (((23 : ℝ) / 20) ^ (40 : ℕ)) ^ ((1 : ℝ) / 610 * (15 : ℤ)) =
        ((23 : ℝ) / 20) ^ ((600 : ℝ) / 610) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : ((23 : ℝ) / 20) ^ ((600 : ℝ) / 610) < (23 : ℝ) / 20 := by
      conv_rhs => rw [← Real.rpow_one ((23 : ℝ) / 20)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith
  -- Show `u^(17/116) < 27/23`: since `u < 235/100 < (27/23)^6`, `u^(17/116) < (27/23)^(102/116) < 27/23`
  have hu17 : u ^ ((17 : ℝ) / 116) < 27 / 23 := by
    have h27 : (235 : ℝ) / 100 < ((27 : ℝ) / 23) ^ (6 : ℕ) := by norm_num
    have hu6 : u < ((27 : ℝ) / 23) ^ (6 : ℕ) := lt_trans hu_hi h27
    have h1 : u ^ ((17 : ℝ) / 116) < (((27 : ℝ) / 23) ^ (6 : ℕ)) ^ ((17 : ℝ) / 116) :=
      Real.rpow_lt_rpow (le_of_lt hu) hu6 (by norm_num)
    have h2 : (((27 : ℝ) / 23) ^ (6 : ℕ)) ^ ((17 : ℝ) / 116) = ((27 : ℝ) / 23) ^ ((102 : ℝ) / 116) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : ((27 : ℝ) / 23) ^ ((102 : ℝ) / 116) < (27 : ℝ) / 23 := by
      conv_rhs => rw [← Real.rpow_one ((27 : ℝ) / 23)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith
  have h1 : (x14 u) ^ (-1 : ℤ) * (y14 u) ^ (16 : ℤ) = (w14 u) ^ (15 : ℤ) * u ^ (-(17 : ℝ) / 116) := by
    unfold x14 y14
    rw [mul_zpow, mul_zpow, rpow_zpow_mul hu, rpow_zpow_mul hu]
    have hre : (w14 u) ^ (-1 : ℤ) * u ^ ((1 : ℝ) / 116 * (-1 : ℤ)) *
        ((w14 u) ^ (16 : ℤ) * u ^ (-(1 : ℝ) / 116 * (16 : ℤ))) =
        ((w14 u) ^ (-1 : ℤ) * (w14 u) ^ (16 : ℤ)) *
        (u ^ ((1 : ℝ) / 116 * (-1 : ℤ)) * u ^ (-(1 : ℝ) / 116 * (16 : ℤ))) := by ring
    rw [hre, ← zpow_add₀ (ne_of_gt hw), ← Real.rpow_add hu]; norm_num
  have h2 : (y14 u) ^ (-1 : ℤ) * (x14 u) ^ (16 : ℤ) = (w14 u) ^ (15 : ℤ) * u ^ ((17 : ℝ) / 116) := by
    unfold x14 y14
    rw [mul_zpow, mul_zpow, rpow_zpow_mul hu, rpow_zpow_mul hu]
    have hre : (w14 u) ^ (-1 : ℤ) * u ^ (-(1 : ℝ) / 116 * (-1 : ℤ)) *
        ((w14 u) ^ (16 : ℤ) * u ^ ((1 : ℝ) / 116 * (16 : ℤ))) =
        ((w14 u) ^ (-1 : ℤ) * (w14 u) ^ (16 : ℤ)) *
        (u ^ (-(1 : ℝ) / 116 * (-1 : ℤ)) * u ^ ((1 : ℝ) / 116 * (16 : ℤ))) := by ring
    rw [hre, ← zpow_add₀ (ne_of_gt hw), ← Real.rpow_add hu]; norm_num
  have hu_neg : u ^ (-(17 : ℝ) / 116) < 1 := by
    rw [← Real.rpow_zero u]; exact Real.rpow_lt_rpow_of_exponent_lt hu1 (by norm_num)
  constructor
  · rw [h1]
    have hpos : 0 < (w14 u) ^ (15 : ℤ) := zpow_pos hw 15
    have hpos2 : 0 < u ^ (-(17 : ℝ) / 116) := Real.rpow_pos_of_pos hu _
    nlinarith
  · rw [h2]
    have hpos : 0 < (w14 u) ^ (15 : ℤ) := zpow_pos hw 15
    have hpos2 : 0 < u ^ ((17 : ℝ) / 116) := Real.rpow_pos_of_pos hu _
    nlinarith

private lemma ybound_diag {s : ℝ} (hs : 0 < s) (hs_hi : s < (1007 : ℝ) / 1000) :
    (Real.sqrt s) ^ (-1 : ℤ) * (Real.sqrt s) ^ (16 : ℤ) < 27 / 20 := by
  have hx : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : (Real.sqrt s) ^ (-1 : ℤ) * (Real.sqrt s) ^ (16 : ℤ) = (Real.sqrt s) ^ (15 : ℕ) := by
    rw [← zpow_add₀ (ne_of_gt hx)]; norm_num
  rw [h1]
  have hsq : ((Real.sqrt s) ^ (15 : ℕ)) ^ (2 : ℕ) = s ^ (15 : ℕ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt hs)]
  have h15 : s ^ (15 : ℕ) < ((27 : ℝ) / 20) ^ (2 : ℕ) := by
    have ha : s ^ (15 : ℕ) < ((1007 : ℝ) / 1000) ^ (15 : ℕ) :=
      pow_lt_pow_left₀ hs_hi (le_of_lt hs) (by norm_num)
    have hb : ((1007 : ℝ) / 1000) ^ (15 : ℕ) < ((27 : ℝ) / 20) ^ (2 : ℕ) := by norm_num
    linarith
  have hpos : 0 ≤ (Real.sqrt s) ^ (15 : ℕ) := pow_nonneg (le_of_lt hx) 15
  nlinarith [sq_nonneg ((Real.sqrt s) ^ (15 : ℕ) - 27 / 20), hsq]

/-- Helper: distinctness of off-diagonal points via their ratio `x / y = u^(1/58)`. -/
private lemma x14_div_y14 {u : ℝ} (hu : 0 < u) :
    x14 u / y14 u = u ^ ((1 : ℝ) / 58) := by
  unfold x14 y14
  have hw0 : w14 u ≠ 0 := ne_of_gt (w14_pos hu)
  rw [mul_div_mul_left _ _ hw0, ← Real.rpow_sub hu]; norm_num

private lemma ratio_strictMono {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    x14 u / y14 u < x14 v / y14 v := by
  rw [x14_div_y14 hu, x14_div_y14 (lt_trans hu huv)]
  exact Real.rpow_lt_rpow (le_of_lt hu) huv (by norm_num)

private lemma x14_gt_y14 {u : ℝ} (hu : 1 < u) : y14 u < x14 u := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have h1 : 1 < x14 u / y14 u := by
    rw [x14_div_y14 hu0]
    exact Real.one_lt_rpow hu (by norm_num)
  exact (one_lt_div (y14_pos hu0)).mp h1

/-- All 14 nondegenerate positive top-floor roots of `exps14, coeffs14`, together with
    the uniform bound `x⁻¹ y¹⁶ < 27/20` on every root. -/
theorem top14_roots_with_ybound :
    ∃ roots : Fin 14 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      (∀ q : Fin 14, IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4)) (roots q)) ∧
      (∀ q : Fin 14, (roots q 0) ^ (-1 : ℤ) * (roots q 1) ^ (16 : ℤ) < 27 / 20) := by
  obtain ⟨u1, hu1_I, hG1, hPQ1⟩ := offdiag_root1
  obtain ⟨u2, hu2_I, hG2, hPQ2⟩ := offdiag_root2
  obtain ⟨u3, hu3_I, hG3, hPQ3⟩ := offdiag_root3
  obtain ⟨u4, hu4_I, hG4, hPQ4⟩ := offdiag_root4
  obtain ⟨u5, hu5_I, hG5, hPQ5⟩ := offdiag_root5
  obtain ⟨u6, hu6_I, hG6, hPQ6⟩ := offdiag_root6
  obtain ⟨s1, hs1_I, hD1, hDp1, h305_1⟩ := diag_root1
  obtain ⟨s2, hs2_I, hD2, hDp2, h305_2⟩ := diag_root2
  have hu1_gt1 : 1 < u1 := lt_trans (by norm_num) hu1_I.1
  have hu2_gt1 : 1 < u2 := lt_trans (by norm_num) hu2_I.1
  have hu3_gt1 : 1 < u3 := lt_trans (by norm_num) hu3_I.1
  have hu4_gt1 : 1 < u4 := lt_trans (by norm_num) hu4_I.1
  have hu5_gt1 : 1 < u5 := lt_trans (by norm_num) hu5_I.1
  have hu6_gt1 : 1 < u6 := lt_trans (by norm_num) hu6_I.1
  have hs1_pos : 0 < s1 := lt_trans (by norm_num) hs1_I.1
  have hs2_pos : 0 < s2 := lt_trans (by norm_num) hs2_I.1
  have hu_ord12 : u1 < u2 := lt_trans hu1_I.2 (lt_trans (by norm_num) hu2_I.1)
  have hu_ord23 : u2 < u3 := lt_trans hu2_I.2 (lt_trans (by norm_num) hu3_I.1)
  have hu_ord34 : u3 < u4 := lt_trans hu3_I.2 (lt_trans (by norm_num) hu4_I.1)
  have hu_ord45 : u4 < u5 := lt_trans hu4_I.2 (lt_trans (by norm_num) hu5_I.1)
  have hu_ord56 : u5 < u6 := lt_trans hu5_I.2 (lt_trans (by norm_num) hu6_I.1)
  have hs_ord : s1 < s2 := lt_trans hs1_I.2 (lt_trans (by norm_num) hs2_I.1)
  let us : Fin 6 → ℝ := ![u1, u2, u3, u4, u5, u6]
  let roots : Fin 14 → (Fin 2 → ℝ) := fun q =>
    if h6 : q.val < 6 then ![x14 (us ⟨q.val, h6⟩), y14 (us ⟨q.val, h6⟩)]
    else if h12 : q.val < 12 then ![y14 (us ⟨q.val - 6, by omega⟩), x14 (us ⟨q.val - 6, by omega⟩)]
    else if q.val = 12 then ![Real.sqrt s1, Real.sqrt s1]
    else ![Real.sqrt s2, Real.sqrt s2]
  have hus_gt1 : ∀ i : Fin 6, 1 < us i := by
    intro i; fin_cases i <;> assumption
  have hus_lt : ∀ i j : Fin 6, i < j → us i < us j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [us] <;> linarith
  have hus_hi : ∀ i : Fin 6, us i < (235 : ℝ) / 100 := by
    intro i; fin_cases i <;> simp only [us, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact lt_trans hu1_I.2 (by norm_num)
    · exact lt_trans hu2_I.2 (by norm_num)
    · exact lt_trans hu3_I.2 (by norm_num)
    · exact lt_trans hu4_I.2 (by norm_num)
    · exact lt_trans hu5_I.2 (by norm_num)
    · exact lt_trans hu6_I.2 (by norm_num)
  refine ⟨roots, ?_, ?_, ?_⟩
  · -- Injectivity: separate branches by `x > y` (`q < 6`), `x < y` (`6 ≤ q < 12`), `x = y` (`q ∈ {12, 13}`)
    intro a b hab
    have h0 : roots a 0 = roots b 0 := congrFun hab 0
    have h1 : roots a 1 = roots b 1 := congrFun hab 1
    by_cases ha6 : a.val < 6 <;> by_cases hb6 : b.val < 6
    · -- Both in `0..5`: ratio `x / y` strictly increasing in `u`!
      simp only [roots, ha6, hb6, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hrat : x14 (us ⟨a.val, ha6⟩) / y14 (us ⟨a.val, ha6⟩) =
          x14 (us ⟨b.val, hb6⟩) / y14 (us ⟨b.val, hb6⟩) := by rw [h0, h1]
      rcases lt_trichotomy (⟨a.val, ha6⟩ : Fin 6) ⟨b.val, hb6⟩ with hlt | heq | hgt
      · exfalso
        have := ratio_strictMono (lt_trans zero_lt_one (hus_gt1 _)) (hus_lt _ _ hlt)
        linarith
      · exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      · exfalso
        have := ratio_strictMono (lt_trans zero_lt_one (hus_gt1 _)) (hus_lt _ _ hgt)
        linarith
    · -- `a < 6` (`x > y`), `b ≥ 6` (`x ≤ y`): contradiction!
      exfalso
      have hgt : roots a 1 < roots a 0 := by
        simp only [roots, ha6, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact x14_gt_y14 (hus_gt1 _)
      have hle : roots b 0 ≤ roots b 1 := by
        simp only [roots, hb6, ↓reduceDIte]
        by_cases hb12 : b.val < 12
        · simp only [hb12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact le_of_lt (x14_gt_y14 (hus_gt1 _))
        · simp only [hb12, ↓reduceDIte]
          split_ifs <;> simp
      linarith
    · -- `a ≥ 6` (`x ≤ y`), `b < 6` (`x > y`): contradiction!
      exfalso
      have hgt : roots b 1 < roots b 0 := by
        simp only [roots, hb6, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact x14_gt_y14 (hus_gt1 _)
      have hle : roots a 0 ≤ roots a 1 := by
        simp only [roots, ha6, ↓reduceDIte]
        by_cases ha12 : a.val < 12
        · simp only [ha12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact le_of_lt (x14_gt_y14 (hus_gt1 _))
        · simp only [ha12, ↓reduceDIte]
          split_ifs <;> simp
      linarith
    · -- Both `≥ 6`
      by_cases ha12 : a.val < 12 <;> by_cases hb12 : b.val < 12
      · -- Both in `6..11`: ratio `y / x` is inverse of `x14 / y14`!
        simp only [roots, ha6, hb6, ha12, hb12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hrat : x14 (us ⟨a.val - 6, by omega⟩) / y14 (us ⟨a.val - 6, by omega⟩) =
            x14 (us ⟨b.val - 6, by omega⟩) / y14 (us ⟨b.val - 6, by omega⟩) := by rw [h0, h1]
        rcases lt_trichotomy (⟨a.val - 6, by omega⟩ : Fin 6) ⟨b.val - 6, by omega⟩ with hlt | heq | hgt
        · exfalso
          have := ratio_strictMono (lt_trans zero_lt_one (hus_gt1 _)) (hus_lt _ _ hlt)
          linarith
        · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · exfalso
          have := ratio_strictMono (lt_trans zero_lt_one (hus_gt1 _)) (hus_lt _ _ hgt)
          linarith
      · -- `a < 12` (`x < y`), `b ≥ 12` (`x = y`)
        exfalso
        have hlt : roots a 0 < roots a 1 := by
          simp only [roots, ha6, ha12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact x14_gt_y14 (hus_gt1 _)
        have heq : roots b 0 = roots b 1 := by
          simp only [roots, hb6, hb12, ↓reduceDIte]; split_ifs <;> simp
        linarith
      · -- `a ≥ 12` (`x = y`), `b < 12` (`x < y`)
        exfalso
        have hlt : roots b 0 < roots b 1 := by
          simp only [roots, hb6, hb12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact x14_gt_y14 (hus_gt1 _)
        have heq : roots a 0 = roots a 1 := by
          simp only [roots, ha6, ha12, ↓reduceDIte]; split_ifs <;> simp
        linarith
      · -- Both in `{12, 13}`
        by_cases ha12' : a.val = 12 <;> by_cases hb12' : b.val = 12
        · exact Fin.ext (by omega)
        · exfalso
          have h0' : Real.sqrt s1 = Real.sqrt s2 := by
            simpa only [roots, dif_neg ha6, dif_neg hb6, dif_neg ha12, dif_neg hb12,
              if_pos ha12', if_neg hb12', Matrix.cons_val_zero] using h0
          have hsq := Real.sqrt_lt_sqrt (le_of_lt hs1_pos) hs_ord
          linarith only [h0', hsq]
        · exfalso
          have h0' : Real.sqrt s2 = Real.sqrt s1 := by
            simpa only [roots, dif_neg ha6, dif_neg hb6, dif_neg ha12, dif_neg hb12,
              if_neg ha12', if_pos hb12', Matrix.cons_val_zero] using h0
          have hsq := Real.sqrt_lt_sqrt (le_of_lt hs1_pos) hs_ord
          linarith only [h0', hsq]
        · exact Fin.ext (by omega)
  · -- Nondegenerate positive roots
    intro q
    have hpair : ∀ i : Fin 6,
        IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4)) ![x14 (us i), y14 (us i)] ∧
        IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (3 : Fin 4)) ![y14 (us i), x14 (us i)] := by
      intro i
      match i with
      | ⟨0, _⟩ => exact offdiag_root_pair_nondegen hu1_gt1 hG1 hPQ1
      | ⟨1, _⟩ => exact offdiag_root_pair_nondegen hu2_gt1 hG2 hPQ2
      | ⟨2, _⟩ => exact offdiag_root_pair_nondegen hu3_gt1 hG3 hPQ3
      | ⟨3, _⟩ => exact offdiag_root_pair_nondegen hu4_gt1 hG4 hPQ4
      | ⟨4, _⟩ => exact offdiag_root_pair_nondegen hu5_gt1 hG5 hPQ5
      | ⟨5, _⟩ => exact offdiag_root_pair_nondegen hu6_gt1 hG6 hPQ6
    by_cases hq6 : q.val < 6
    · simp only [roots, hq6, ↓reduceDIte]
      exact (hpair ⟨q.val, hq6⟩).1
    · by_cases hq12 : q.val < 12
      · simp only [roots, hq6, hq12, ↓reduceDIte]
        exact (hpair ⟨q.val - 6, by omega⟩).2
      · simp only [roots, hq6, hq12, ↓reduceDIte]
        by_cases hq12' : q.val = 12
        · simp only [hq12', ↓reduceIte]
          exact diag_root_nondegen hs1_pos hD1 hDp1 h305_1
        · simp only [hq12', ↓reduceIte]
          exact diag_root_nondegen hs2_pos hD2 hDp2 h305_2
  · -- Uniform `y`-bound: `(roots q 0)^(-1) * (roots q 1)^16 < 27/20`
    intro q
    by_cases hq6 : q.val < 6
    · simp only [roots, hq6, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (ybound_offdiag (hus_gt1 ⟨q.val, hq6⟩) (hus_hi ⟨q.val, hq6⟩)).1
    · by_cases hq12 : q.val < 12
      · simp only [roots, hq6, hq12, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (ybound_offdiag (hus_gt1 ⟨q.val - 6, by omega⟩) (hus_hi ⟨q.val - 6, by omega⟩)).2
      · simp only [roots, hq6, hq12, ↓reduceDIte]
        by_cases hq12' : q.val = 12
        · simp only [hq12', ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ybound_diag hs1_pos (lt_trans hs1_I.2 (by norm_num))
        · simp only [hq12', ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ybound_diag hs2_pos (lt_trans hs2_I.2 (by norm_num))

/-- Floor 0 (`m = 3`: `e₀, e₁, e₂`): 1 nondegenerate positive root `x = y = (-w₀/2)^(1/116)`. -/
private lemma floor0_roots :
    ∃ roots : Fin 1 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q : Fin 1, IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (0 : Fin 4)) (roots q) := by
  let a : ℝ := (-w0 / 2) ^ ((1 : ℝ) / 116)
  have hw0_neg : 0 < -w0 / 2 := by unfold w0; norm_num
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hw0_neg _
  have ha116 : a ^ (116 : ℤ) = -w0 / 2 := by
    simp only [a]; rw [rpow_zpow_mul hw0_neg]; norm_num
  have hfilt : prefixIdx 2 3 ((0 : Fin 4).val) = {(0 : Fin 6), 1, 2} := by
    ext j; fin_cases j <;> decide
  refine ⟨fun _ => ![a, a], fun i j _ => Subsingleton.elim i j, fun _ => ?_⟩
  refine ⟨?_, ?_, nondegen_of_det_ne_zero ?_⟩
  · intro r; rcases fin2_eq r with rfl | rfl <;> simpa using ha_pos
  · intro i
    unfold towerPrefixSys
    rw [evalLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rcases fin2_eq i with rfl | rfl
    · simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul, ha116]
      ring
    · simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul,
        zero_mul, neg_one_mul, ha116]
      ring
  · unfold towerPrefixSys
    rw [logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
        logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
        logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
        logDerivLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt]
    simp only [
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({(1 : Fin 6), 2} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({(2 : Fin 6)} : Finset (Fin 6))),
      Finset.sum_singleton, evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul, ha116]
    unfold w0; norm_num

/-- Floor 1 (`m = 4`: `e₀, e₁, e₂, e₃`): 2 nondegenerate positive roots on the diagonal
    via Rolle–Descartes simplicity (`expSum_simple_of_strictMono_roots`)! -/
private lemma floor1_roots :
    ∃ roots : Fin 2 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q : Fin 2, IsNondegenPosLaurentRoot (towerPrefixSys exps14 coeffs14 (1 : Fin 4)) (roots q) := by
  let A : Fin 3 → ℝ := ![0, 116, 216]
  let C : Fin 3 → ℝ := ![w0, 2, w1]
  have hA_inj : Function.Injective A := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [A] at h ⊢ <;> norm_num at h
  have hC_ne : ∀ j : Fin 3, C j ≠ 0 := by
    intro j; fin_cases j <;> simp [C, w0, w1] <;> norm_num
  have hexp_eq : ∀ t : ℝ, expSum A C t = w0 + 2 * Real.exp (116 * t) + w1 * Real.exp (216 * t) := by
    intro t
    simp only [expSum, Fin.sum_univ_three, A, C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, Real.exp_zero, mul_one]
  have hcont : Continuous (expSum A C) := by
    unfold expSum
    exact continuous_finset_sum _ (fun j _ => continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  -- Evaluate at `t0 = log(9/10)/4`, `t1 = 0`, `t2 = log(11/10)/4`
  let t0 : ℝ := Real.log ((9 : ℝ) / 10) / 4
  let t1 : ℝ := 0
  let t2 : ℝ := Real.log ((11 : ℝ) / 10) / 4
  have ht01 : t0 < t1 := by
    simp only [t0, t1]; exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) (by norm_num)
  have ht12 : t1 < t2 := by
    simp only [t1, t2]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hf_t0 : expSum A C t0 < 0 := by
    rw [hexp_eq]
    have h116 : Real.exp (116 * t0) = ((9 : ℝ) / 10) ^ (29 : ℕ) := by
      have : 116 * t0 = (29 : ℕ) * Real.log ((9 : ℝ) / 10) := by simp [t0]; ring
      rw [this, exp_nat_log (by norm_num)]
    have h216 : Real.exp (216 * t0) = ((9 : ℝ) / 10) ^ (54 : ℕ) := by
      have : 216 * t0 = (54 : ℕ) * Real.log ((9 : ℝ) / 10) := by simp [t0]; ring
      rw [this, exp_nat_log (by norm_num)]
    rw [h116, h216]
    have hp5 : ((9 : ℝ) / 10) ^ (5 : ℕ) < 3 / 5 := by norm_num
    have hp25 : ((9 : ℝ) / 10) ^ (25 : ℕ) < (3 / 5 : ℝ) ^ (5 : ℕ) := by
      rw [show (25 : ℕ) = 5 * 5 by norm_num, pow_mul]
      exact pow_lt_pow_left₀ hp5 (by positivity) (by norm_num)
    have hp29 : ((9 : ℝ) / 10) ^ (29 : ℕ) < 1 / 10 := by
      have h4 : ((9 : ℝ) / 10) ^ (4 : ℕ) ≤ 1 := by norm_num
      have hsp : ((9 : ℝ) / 10) ^ (29 : ℕ) = ((9 : ℝ) / 10) ^ (25 : ℕ) * ((9 : ℝ) / 10) ^ (4 : ℕ) := by
        rw [← pow_add]
      rw [hsp]
      have hp5' : (3 / 5 : ℝ) ^ (5 : ℕ) < 1 / 10 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 25]
    have hp54 : 0 ≤ ((9 : ℝ) / 10) ^ (54 : ℕ) := pow_nonneg (by norm_num) 54
    have hw0 : w0 < -4 / 5 := by unfold w0; norm_num
    have hw1 : w1 < 0 := by unfold w1; norm_num
    have hmul : w1 * ((9 : ℝ) / 10) ^ (54 : ℕ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hw1) hp54
    generalize ((9 : ℝ) / 10) ^ (29 : ℕ) = A29 at hp29 ⊢
    generalize ((9 : ℝ) / 10) ^ (54 : ℕ) = A54 at hmul ⊢
    linarith only [hp29, hw0, hmul]
  have hf_t1 : 0 < expSum A C t1 := by
    rw [hexp_eq]; simp only [t1, mul_zero, Real.exp_zero]; unfold w0 w1; norm_num
  have hf_t2 : expSum A C t2 < 0 := by
    rw [hexp_eq]
    have h116 : Real.exp (116 * t2) = ((11 : ℝ) / 10) ^ (29 : ℕ) := by
      have : 116 * t2 = (29 : ℕ) * Real.log ((11 : ℝ) / 10) := by simp [t2]; ring
      rw [this, exp_nat_log (by norm_num)]
    have h216 : Real.exp (216 * t2) = ((11 : ℝ) / 10) ^ (54 : ℕ) := by
      have : 216 * t2 = (54 : ℕ) * Real.log ((11 : ℝ) / 10) := by simp [t2]; ring
      rw [this, exp_nat_log (by norm_num)]
    rw [h116, h216]
    have hp5 : (8 : ℝ) / 5 < ((11 : ℝ) / 10) ^ (5 : ℕ) := by norm_num
    have hp25 : (10 : ℝ) < ((11 : ℝ) / 10) ^ (25 : ℕ) := by
      have h1 : ((8 : ℝ) / 5) ^ (5 : ℕ) < ((11 : ℝ) / 10) ^ (25 : ℕ) := by
        rw [show (25 : ℕ) = 5 * 5 by norm_num, pow_mul]
        exact pow_lt_pow_left₀ hp5 (by norm_num) (by norm_num)
      have h2 : (10 : ℝ) < ((8 : ℝ) / 5) ^ (5 : ℕ) := by norm_num
      linarith
    have hsp : ((11 : ℝ) / 10) ^ (54 : ℕ) = ((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ) := by
      rw [← pow_add]
    rw [hsp]
    have hp29 : 0 < ((11 : ℝ) / 10) ^ (29 : ℕ) := pow_pos (by norm_num) 29
    have hw0 : w0 < 0 := by unfold w0; norm_num
    have hw1 : w1 < -1 := by unfold w1; norm_num
    have hprod : 10 * ((11 : ℝ) / 10) ^ (29 : ℕ) < ((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ) := by
      have := mul_lt_mul_of_pos_left hp25 hp29; linarith
    have hw1_prod : w1 * (((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ)) < -10 * ((11 : ℝ) / 10) ^ (29 : ℕ) := by
      have hpos_prod : 0 < ((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ) := by positivity
      have h1 : w1 * (((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ)) <
          (-1) * (((11 : ℝ) / 10) ^ (29 : ℕ) * ((11 : ℝ) / 10) ^ (25 : ℕ)) :=
        mul_lt_mul_of_pos_right hw1 hpos_prod
      linarith only [h1, hprod]
    linarith only [hw0, hp29, hw1_prod]
  obtain ⟨r1, hr1_I, hr1_z⟩ := intermediate_value_Icc (le_of_lt ht01) hcont.continuousOn ⟨le_of_lt hf_t0, le_of_lt hf_t1⟩
  obtain ⟨r2, hr2_I, hr2_z⟩ := intermediate_value_Icc' (le_of_lt ht12) hcont.continuousOn ⟨le_of_lt hf_t2, le_of_lt hf_t1⟩
  have hr1_lt : r1 < t1 := lt_of_le_of_ne hr1_I.2 (by rintro rfl; linarith)
  have hr2_gt : t1 < r2 := lt_of_le_of_ne hr2_I.1 (by rintro rfl; linarith)
  have hr12 : r1 < r2 := lt_trans hr1_lt hr2_gt
  let rs : Fin 2 → ℝ := ![r1, r2]
  have hrs_mono : StrictMono rs := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [rs]
  have hrs_zero : ∀ k : Fin 2, expSum A C (rs k) = 0 := by
    intro k; fin_cases k <;> simp [rs, hr1_z, hr2_z]
  have hrs_simple : ∀ k : Fin 2, (∑ j : Fin 3, C j * A j * Real.exp (A j * rs k)) ≠ 0 :=
    expSum_simple_of_strictMono_roots A C hA_inj hC_ne rs hrs_mono hrs_zero
  have hderiv_eq : ∀ t : ℝ, (∑ j : Fin 3, C j * A j * Real.exp (A j * t)) =
      232 * Real.exp (116 * t) + 216 * w1 * Real.exp (216 * t) := by
    intro t
    simp only [Fin.sum_univ_three, A, C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, zero_add]; ring
  have hfilt : prefixIdx 2 3 ((1 : Fin 4).val) = {(0 : Fin 6), 1, 2, 3} := by
    ext j; fin_cases j <;> decide
  refine ⟨fun q => ![Real.exp (rs q), Real.exp (rs q)], ?_, ?_⟩
  · intro i j hij
    have h0 := congrFun hij 0
    simp only [Matrix.cons_val_zero] at h0
    exact hrs_mono.injective (Real.exp_injective h0)
  · intro q
    set t := rs q
    set x := Real.exp t
    have hx : 0 < x := Real.exp_pos t
    have hx116 : x ^ (116 : ℤ) = Real.exp (116 * t) := by
      simp only [x]; rw [← Real.rpow_intCast, ← Real.exp_mul]; ring_nf
    have hx216 : x ^ (108 : ℤ) * x ^ (108 : ℤ) = Real.exp (216 * t) := by
      rw [← zpow_add₀ (ne_of_gt hx)]
      simp only [x]; rw [← Real.rpow_intCast, ← Real.exp_mul]; norm_num; ring_nf
    refine ⟨?_, ?_, nondegen_of_det_ne_zero ?_⟩
    · intro r; rcases fin2_eq r with rfl | rfl <;> simpa using hx
    · intro i
      unfold towerPrefixSys
      rw [evalLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      rcases fin2_eq i with rfl | rfl
      · simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul]
        have h0 := hrs_zero q; rw [hexp_eq] at h0
        rw [hx116, hx216]; linarith
      · simp only [evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul,
          zero_mul, neg_one_mul]; ring
    · unfold towerPrefixSys
      rw [logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
          logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
          logDerivLaurent_indexedLaurentPoly exps14 exps14_inj,
          logDerivLaurent_indexedLaurentPoly exps14 exps14_inj, hfilt]
      simp only [
        Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({(1 : Fin 6), 2, 3} : Finset (Fin 6))),
        Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({(2 : Fin 6), 3} : Finset (Fin 6))),
        Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({(3 : Fin 6)} : Finset (Fin 6))),
        Finset.sum_singleton, evalLaurentMono, Fin.prod_univ_two, exps14, coeffs14,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, mul_one, one_mul]
      rw [hx116, hx216]
      have hdet :
          (w0 * (0 : ℤ) + ((116 : ℤ) * Real.exp (116 * t) + ((0 : ℤ) * Real.exp (116 * t) + w1 * (108 : ℤ) * Real.exp (216 * t)))) *
          ((0 : ℝ) * (0 : ℤ) + ((0 : ℤ) * Real.exp (116 * t) + (-1 * (116 : ℤ) * Real.exp (116 * t) + 0 * (108 : ℤ) * Real.exp (216 * t)))) -
          (w0 * (0 : ℤ) + ((0 : ℤ) * Real.exp (116 * t) + ((116 : ℤ) * Real.exp (116 * t) + w1 * (108 : ℤ) * Real.exp (216 * t)))) *
          ((0 : ℝ) * (0 : ℤ) + ((116 : ℤ) * Real.exp (116 * t) + (-1 * (0 : ℤ) * Real.exp (116 * t) + 0 * (108 : ℤ) * Real.exp (216 * t)))) =
          -116 * Real.exp (116 * t) * (232 * Real.exp (116 * t) + 216 * w1 * Real.exp (216 * t)) := by
        norm_num; ring
      rw [hdet, ← hderiv_eq t]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (Real.exp_pos _))) (hrs_simple q)

/-- Base 4-floor 2D nested tower `NestedTower 2 3 ![1, 2, 0, 14]`! -/
noncomputable def towerB23_14_base : NestedTower 2 3 ![1, 2, 0, 14] where
  exps := exps14
  exps_inj := exps14_inj
  exps_zero := exps14_zero
  coeffs := coeffs14
  prefix_roots := fun l => by
    fin_cases l
    · exact floor0_roots
    · exact floor1_roots
    · exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
    · obtain ⟨roots, hinj, hnd, _⟩ := top14_roots_with_ybound
      exact ⟨roots, hinj, hnd⟩

/-- **NEW WORLD RECORD:** `B(2, 3) ≥ 14 > 10 = C(5, 3)` (strictly beating the previous `13`)! -/
theorem bound_B23_ge_14 : AttainsFewnomialBound 2 3 14 :=
  towerB23_14_base.toAttainsFewnomialBound

/-! ## Section 5: 5-Root `SliceTower 3 ![1, 2, 0, 14] 5` (`active.card = 3`) -/

/-- Unimodular `GL₂(ℤ)` coordinate change `[[0, 1], [-1, 16]]` (`det = +1`) applied to `towerB23_14_base`. -/
noncomputable def glTower : NestedTower 2 3 ![1, 2, 0, 14] :=
  mapGL2Z towerB23_14_base 0 1 (-1) 16 (by norm_num)

/-- Parametric row combination `F₁ ↦ F₁ + (-p₁ + ε) * F₂` on `glTower`. -/
noncomputable def sliceBase (ε : ℝ) : NestedTower 2 3 ![1, 2, 0, 14] :=
  rowComb glTower (-p1 + ε)

private lemma sliceBase_exps_vals (ε : ℝ) :
    (sliceBase ε).exps 0 = ![0, 0] ∧
    (sliceBase ε).exps 1 = ![1856, -116] ∧
    (sliceBase ε).exps 2 = ![116, 0] ∧
    (sliceBase ε).exps 3 = ![1836, -108] ∧
    (sliceBase ε).exps 4 = ![-10289, 653] ∧
    (sliceBase ε).exps 5 = ![1891, -159] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext r; fin_cases r <;> rfl)

private lemma sliceBase_coeffs0_vals (ε : ℝ) :
    (sliceBase ε).coeffs 0 0 = w0 ∧
    (sliceBase ε).coeffs 0 1 = 1 - p1 + ε ∧
    (sliceBase ε).coeffs 0 2 = 1 + p1 - ε ∧
    (sliceBase ε).coeffs 0 3 = w1 ∧
    (sliceBase ε).coeffs 0 4 = ε ∧
    (sliceBase ε).coeffs 0 5 = 2 * p1 - ε := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [sliceBase, rowComb, glTower, mapGL2Z, ↓reduceIte, towerB23_14_base, coeffs14,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma sliceBase_coeffs1_vals (ε : ℝ) :
    (sliceBase ε).coeffs 1 0 = 0 ∧
    (sliceBase ε).coeffs 1 1 = 1 ∧
    (sliceBase ε).coeffs 1 2 = -1 ∧
    (sliceBase ε).coeffs 1 3 = 0 ∧
    (sliceBase ε).coeffs 1 4 = 1 ∧
    (sliceBase ε).coeffs 1 5 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [sliceBase, rowComb, glTower, mapGL2Z, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      towerB23_14_base, coeffs14, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- Slice exponents `a : Fin 6 → ℝ` for `F₁(exp u, 27/20)`. -/
def sliceA14 : Fin 6 → ℝ := ![0, 1856, 116, 1836, -10289, 1891]

/-- Slice coefficients `c(ε) : Fin 6 → ℝ` for `F₁(exp u, 27/20)`. -/
noncomputable def sliceC14 (ε : ℝ) : Fin 6 → ℝ :=
  ![w0,
    (1 - p1 + ε) * ((20 : ℝ) / 27) ^ (116 : ℝ),
    1 + p1 - ε,
    w1 * ((20 : ℝ) / 27) ^ (108 : ℝ),
    ε * ((27 : ℝ) / 20) ^ (653 : ℝ),
    (2 * p1 - ε) * ((20 : ℝ) / 27) ^ (159 : ℝ)]

private lemma sliceA14_inj : Function.Injective sliceA14 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sliceA14] at h ⊢ <;> norm_num at h

private lemma sliceC14_ne {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    ∀ j : Fin 6, sliceC14 ε j ≠ 0 := by
  intro j
  have hY1 : (0 : ℝ) < (20 : ℝ) / 27 := by norm_num
  have hY2 : (0 : ℝ) < (27 : ℝ) / 20 := by norm_num
  fin_cases j
  · change w0 ≠ 0; unfold w0; norm_num
  · change (1 - p1 + ε) * ((20 : ℝ) / 27) ^ (116 : ℝ) ≠ 0
    exact mul_ne_zero (by unfold p1; linarith) (ne_of_gt (Real.rpow_pos_of_pos hY1 _))
  · change 1 + p1 - ε ≠ 0; unfold p1; linarith
  · change w1 * ((20 : ℝ) / 27) ^ (108 : ℝ) ≠ 0
    exact mul_ne_zero (by unfold w1; norm_num) (ne_of_gt (Real.rpow_pos_of_pos hY1 _))
  · change ε * ((27 : ℝ) / 20) ^ (653 : ℝ) ≠ 0
    exact mul_ne_zero (ne_of_gt hε0) (ne_of_gt (Real.rpow_pos_of_pos hY2 _))
  · change (2 * p1 - ε) * ((20 : ℝ) / 27) ^ (159 : ℝ) ≠ 0
    exact mul_ne_zero (by unfold p1; linarith) (ne_of_gt (Real.rpow_pos_of_pos hY1 _))

private lemma exp_rpow_log {X : ℝ} (hX : 0 < X) (r : ℝ) :
    Real.exp (r * Real.log X) = X ^ r := by
  rw [mul_comm, Real.rpow_def_of_pos hX]

private lemma Y_exp_neg (r : ℝ) :
    Real.exp (-r * Real.log ((27 : ℝ) / 20)) = ((20 : ℝ) / 27) ^ r := by
  rw [exp_rpow_log (by norm_num : (0 : ℝ) < 27 / 20), Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num)]
  norm_num

private lemma evalTop_slice14_eq_expSum (ε u : ℝ) :
    evalTop (sliceBase ε).exps (sliceBase ε).coeffs 0 ![u, Real.log ((27 : ℝ) / 20)] =
      expSum sliceA14 (sliceC14 ε) u := by
  have hY : (0 : ℝ) < (27 : ℝ) / 20 := by norm_num
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := sliceBase_exps_vals ε
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := sliceBase_coeffs0_vals ε
  unfold evalTop expSum
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [expDot, Fin.sum_univ_two, he0, he1, he2, he3, he4, he5, hc0, hc1, hc2, hc3, hc4, hc5,
    sliceA14, sliceC14, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, Real.exp_add,
    Y_exp_neg 116, Y_exp_neg 108, Y_exp_neg 159, exp_rpow_log hY 653]
  ring

private lemma jacTop_slice14_eq_expSum_deriv (ε u : ℝ) :
    jacTop (sliceBase ε).exps (sliceBase ε).coeffs ![u, Real.log ((27 : ℝ) / 20)] 0 0 =
      ∑ j : Fin 6, sliceC14 ε j * sliceA14 j * Real.exp (sliceA14 j * u) := by
  have hY : (0 : ℝ) < (27 : ℝ) / 20 := by norm_num
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := sliceBase_exps_vals ε
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := sliceBase_coeffs0_vals ε
  unfold jacTop
  rw [Matrix.of_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [expDot, Fin.sum_univ_two, he0, he1, he2, he3, he4, he5, hc0, hc1, hc2, hc3, hc4, hc5,
    sliceA14, sliceC14, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, Real.exp_add,
    Y_exp_neg 116, Y_exp_neg 108, Y_exp_neg 159, exp_rpow_log hY 653]
  ring

/-- `S5_fn X` and `F2_fn X` defined via `Real.rpow` (zero `Nat.pow` kernel reduction!). -/
noncomputable def S5_fn (X : ℝ) : ℝ :=
  w0 + (1 - p1) * (X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ)) +
    (1 + p1) * X ^ (116 : ℝ) +
    w1 * (X ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) +
    2 * p1 * (X ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ))

noncomputable def F2_fn (X : ℝ) : ℝ :=
  X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) - X ^ (116 : ℝ) +
    X ^ (-10289 : ℝ) * ((27 : ℝ) / 20) ^ (653 : ℝ) -
    X ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)

private lemma expSum14_at_log (ε X : ℝ) (hX : 0 < X) :
    expSum sliceA14 (sliceC14 ε) (Real.log X) = S5_fn X + ε * F2_fn X := by
  unfold expSum
  rw [Fin.sum_univ_six]
  simp only [sliceA14, sliceC14, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, Real.exp_zero, mul_one,
    exp_rpow_log hX 1856, exp_rpow_log hX 116, exp_rpow_log hX 1836,
    exp_rpow_log hX (-10289), exp_rpow_log hX 1891]
  unfold S5_fn F2_fn; ring

private lemma F2_slice_eq_F2_fn (ε X : ℝ) (hX : 0 < X) :
    evalTop (sliceBase ε).exps (sliceBase ε).coeffs 1 ![Real.log X, Real.log ((27 : ℝ) / 20)] =
      F2_fn X := by
  have hY : (0 : ℝ) < (27 : ℝ) / 20 := by norm_num
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := sliceBase_exps_vals ε
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := sliceBase_coeffs1_vals ε
  unfold evalTop
  rw [Fin.sum_univ_six]
  simp only [expDot, Fin.sum_univ_two, he0, he1, he2, he3, he4, he5, hc0, hc1, hc2, hc3, hc4, hc5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, Real.exp_add,
    Y_exp_neg 116, Y_exp_neg 159, exp_rpow_log hY 653,
    exp_rpow_log hX 1856, exp_rpow_log hX 116, exp_rpow_log hX (-10289), exp_rpow_log hX 1891]
  unfold F2_fn; ring

-- Elementary low-power sign bounds for `S5_fn` at `X = 99/100, 1, 11/10, 6/5, 2` (pure `Real.rpow`!):

private lemma rpow_le_rpow_of_le_one {x a b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
  have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma rpow_le_rpow_of_one_le {x a b : ℝ} (hx1 : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma bound_20_27_rpow108 : ((20 : ℝ) / 27) ^ (108 : ℝ) < 1 / 100 := by
  have h4 : ((20 : ℝ) / 27) ^ (4 : ℝ) < 1 / 3 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h20 : ((20 : ℝ) / 27) ^ (20 : ℝ) < (1 / 3 : ℝ) ^ (5 : ℝ) := by
    have hsp : ((20 : ℝ) / 27) ^ (20 : ℝ) = (((20 : ℝ) / 27) ^ (4 : ℝ)) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [hsp]
    exact Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20 / 27) 4)) h4 (by norm_num)
  have hle : ((20 : ℝ) / 27) ^ (108 : ℝ) ≤ ((20 : ℝ) / 27) ^ (20 : ℝ) :=
    rpow_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1 / 3 : ℝ) ^ (5 : ℝ) < 1 / 100 := by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  linarith

private lemma S5_at_99_100 : S5_fn ((99 : ℝ) / 100) < 0 := by
  unfold S5_fn
  have h116 : ((99 : ℝ) / 100) ^ (116 : ℝ) < 81 / 256 := by
    have h29 : ((99 : ℝ) / 100) ^ (29 : ℝ) < 3 / 4 := by
      have h10 : ((99 : ℝ) / 100) ^ (10 : ℝ) < 905 / 1000 := by
        rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      have h9 : ((99 : ℝ) / 100) ^ (9 : ℝ) < 914 / 1000 := by
        rw [show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      have h20 : ((99 : ℝ) / 100) ^ (20 : ℝ) < ((905 : ℝ) / 1000) ^ (2 : ℕ) := by
        rw [show (20 : ℝ) = 10 + 10 by norm_num, Real.rpow_add (by norm_num), sq]
        exact mul_lt_mul'' h10 h10 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have hsp : ((99 : ℝ) / 100) ^ (29 : ℝ) = ((99 : ℝ) / 100) ^ (20 : ℝ) * ((99 : ℝ) / 100) ^ (9 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      rw [hsp]
      have hmul := mul_lt_mul'' h20 h9 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have hnum : ((905 : ℝ) / 1000) ^ (2 : ℕ) * ((914 : ℝ) / 1000) < 3 / 4 := by norm_num
      linarith
    rw [show (116 : ℝ) = 29 * 4 by norm_num, Real.rpow_mul (by norm_num),
        show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hlt := pow_lt_pow_left₀ h29 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num : 4 ≠ 0)
    have h4 : ((3 : ℝ) / 4) ^ (4 : ℕ) = 81 / 256 := by norm_num
    linarith
  have h1856 : ((99 : ℝ) / 100) ^ (1856 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hY116 : ((20 : ℝ) / 27) ^ (116 : ℝ) < 1 / 100 :=
    lt_of_le_of_lt (rpow_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num : (108 : ℝ) ≤ 116))
      bound_20_27_rpow108
  have hY116_nn : 0 ≤ ((20 : ℝ) / 27) ^ (116 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have ht1 : ((99 : ℝ) / 100) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) < 1 / 100 := by
    have := mul_le_mul_of_nonneg_right h1856 hY116_nn
    linarith
  have ht1_nn : 0 ≤ ((99 : ℝ) / 100) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hY116_nn
  have ht2_nn : 0 ≤ ((99 : ℝ) / 100) ^ (116 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have ht3_nn : 0 ≤ ((99 : ℝ) / 100) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have ht5_nn : 0 ≤ ((99 : ℝ) / 100) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hw0 : w0 < -8 / 10 := by unfold w0; norm_num
  have hp1_neg : 2 * p1 < 0 := by unfold p1; norm_num
  have hp1_le : 1 - p1 < 2 := by unfold p1; norm_num
  have hp1_pos : 0 < 1 - p1 := by unfold p1; norm_num
  have hp1_le2 : 1 + p1 < 1 := by unfold p1; norm_num
  have hp1_pos2 : 0 < 1 + p1 := by unfold p1; norm_num
  have hw1_neg : w1 < 0 := by unfold w1; norm_num
  nlinarith only [h116, ht1, ht1_nn, ht2_nn, ht3_nn, ht5_nn, hw0, hp1_neg, hp1_le, hp1_pos, hp1_le2, hp1_pos2, hw1_neg]

private lemma S5_at_1 : 0 < S5_fn 1 := by
  unfold S5_fn
  simp only [Real.one_rpow, one_mul, mul_one]
  have hY116_nn : 0 ≤ ((20 : ℝ) / 27) ^ (116 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hY108 : ((20 : ℝ) / 27) ^ (108 : ℝ) < 1 / 100 := bound_20_27_rpow108
  have hY108_nn : 0 ≤ ((20 : ℝ) / 27) ^ (108 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hY159 : ((20 : ℝ) / 27) ^ (159 : ℝ) < 1 / 100 :=
    lt_of_le_of_lt (rpow_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num : (108 : ℝ) ≤ 159))
      bound_20_27_rpow108
  have hY159_nn : 0 ≤ ((20 : ℝ) / 27) ^ (159 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hw01 : (9 : ℝ) / 100 < w0 + (1 + p1) := by unfold w0 p1; norm_num
  have h1p1 : 0 < 1 - p1 := by unfold p1; norm_num
  have hw1 : -2 < w1 := by unfold w1; norm_num
  have hp1 : -1 < 2 * p1 := by unfold p1; norm_num
  have hw1_neg : w1 < 0 := by unfold w1; norm_num
  have hp1_neg : 2 * p1 < 0 := by unfold p1; norm_num
  nlinarith only [hY116_nn, hY108, hY108_nn, hY159, hY159_nn, hw01, h1p1, hw1, hp1, hw1_neg, hp1_neg]

private lemma S5_at_11_10 : S5_fn ((11 : ℝ) / 10) < 0 := by
  unfold S5_fn
  have hX : (0 : ℝ) < 11 / 10 := by norm_num
  have hY : (0 : ℝ) < 20 / 27 := by norm_num
  have hT1 : ((11 : ℝ) / 10) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) =
      (((11 : ℝ) / 10) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) *
      (((11 : ℝ) / 10) ^ (20 : ℝ) * ((20 : ℝ) / 27) ^ (8 : ℝ)) := by
    have h1 : ((11 : ℝ) / 10) ^ (1856 : ℝ) = ((11 : ℝ) / 10) ^ (1836 : ℝ) * ((11 : ℝ) / 10) ^ (20 : ℝ) := by
      rw [← Real.rpow_add hX]; norm_num
    have h2 : ((20 : ℝ) / 27) ^ (116 : ℝ) = ((20 : ℝ) / 27) ^ (108 : ℝ) * ((20 : ℝ) / 27) ^ (8 : ℝ) := by
      rw [← Real.rpow_add hY]; norm_num
    rw [h1, h2]; ring
  have hT3_gt : 4 * ((11 : ℝ) / 10) ^ (116 : ℝ) < ((11 : ℝ) / 10) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) := by
    have hsp : ((11 : ℝ) / 10) ^ (1836 : ℝ) = ((11 : ℝ) / 10) ^ (116 : ℝ) * ((11 : ℝ) / 10) ^ (1720 : ℝ) := by
      rw [← Real.rpow_add hX]; norm_num
    have h1720 : ((11 : ℝ) / 10) ^ (1620 : ℝ) ≤ ((11 : ℝ) / 10) ^ (1720 : ℝ) :=
      rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
    have h1620 : ((11 : ℝ) / 10) ^ (1620 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) =
        (((11 : ℝ) / 10) ^ (15 : ℝ) * ((20 : ℝ) / 27)) ^ (108 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hX _)) (le_of_lt hY),
          ← Real.rpow_mul (le_of_lt hX)]; norm_num
    have hbase : (2 : ℝ) < ((11 : ℝ) / 10) ^ (15 : ℝ) * ((20 : ℝ) / 27) := by
      rw [show (15 : ℝ) = (15 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hpow : (4 : ℝ) < (((11 : ℝ) / 10) ^ (15 : ℝ) * ((20 : ℝ) / 27)) ^ (108 : ℝ) := by
      have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      have hge : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (108 : ℝ) := rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
      have hlt := Real.rpow_lt_rpow (by norm_num) hbase (by norm_num : (0 : ℝ) < 108)
      linarith
    have hmul : 4 < ((11 : ℝ) / 10) ^ (1720 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1720 (le_of_lt (Real.rpow_pos_of_pos hY (108 : ℝ)))
      linarith
    rw [hsp, mul_assoc]
    exact mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hX 116) |> fun h => by linarith [mul_comm (((11 : ℝ) / 10) ^ (116 : ℝ)) 4, mul_comm (((11 : ℝ) / 10) ^ (116 : ℝ)) (((11 : ℝ) / 10) ^ (1720 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ))]
  have hfac : (1 - p1) * (((11 : ℝ) / 10) ^ (20 : ℝ) * ((20 : ℝ) / 27) ^ (8 : ℝ)) + w1 < -1 / 3 := by
    rw [show (20 : ℝ) = (20 : ℕ) by norm_num, Real.rpow_natCast,
        show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    unfold p1 w1; norm_num
  have hT5_nn : 0 ≤ ((11 : ℝ) / 10) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hX _)) (le_of_lt (Real.rpow_pos_of_pos hY _))
  have hT3_pos : 0 < ((11 : ℝ) / 10) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  have hX116_pos : 0 < ((11 : ℝ) / 10) ^ (116 : ℝ) := Real.rpow_pos_of_pos hX _
  have hw0 : w0 < 0 := by unfold w0; norm_num
  have hp1_neg : 2 * p1 < 0 := by unfold p1; norm_num
  have hp1_le : 1 + p1 < 1 := by unfold p1; norm_num
  rw [hT1]
  nlinarith only [hT3_gt, hfac, hT5_nn, hT3_pos, hX116_pos, hw0, hp1_neg, hp1_le]

private lemma bound_6_5_rpow_ratio : ((6 : ℝ) / 5) ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) < 1 / 128 := by
  have h56 : ((6 : ℝ) / 5) ^ (5 : ℝ) * ((20 : ℝ) / 27) ^ (6 : ℝ) < 1 / 2 := by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast,
        show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h35_42 : ((6 : ℝ) / 5) ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (42 : ℝ) < (1 / 2 : ℝ) ^ (7 : ℝ) := by
    have hsp : ((6 : ℝ) / 5) ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (42 : ℝ) =
        (((6 : ℝ) / 5) ^ (5 : ℝ) * ((20 : ℝ) / 27) ^ (6 : ℝ)) ^ (7 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hsp]
    exact Real.rpow_lt_rpow (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))) h56 (by norm_num)
  have h43 : ((20 : ℝ) / 27) ^ (43 : ℝ) ≤ ((20 : ℝ) / 27) ^ (42 : ℝ) :=
    rpow_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h43 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6 / 5) 35))
  have h7 : (1 / 2 : ℝ) ^ (7 : ℝ) = 1 / 128 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  linarith

private lemma S5_at_6_5 : 0 < S5_fn ((6 : ℝ) / 5) := by
  unfold S5_fn
  have hX : (0 : ℝ) < 6 / 5 := by norm_num
  have hY : (0 : ℝ) < 20 / 27 := by norm_num
  have hT3 : ((6 : ℝ) / 5) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) =
      (((6 : ℝ) / 5) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ)) *
      (((5 : ℝ) / 6) ^ (20 : ℝ) * ((27 : ℝ) / 20) ^ (8 : ℝ)) := by
    have h1 : ((6 : ℝ) / 5) ^ (1856 : ℝ) = ((6 : ℝ) / 5) ^ (1836 : ℝ) * ((6 : ℝ) / 5) ^ (20 : ℝ) := by
      rw [← Real.rpow_add hX]; norm_num
    have h2 : ((20 : ℝ) / 27) ^ (116 : ℝ) = ((20 : ℝ) / 27) ^ (108 : ℝ) * ((20 : ℝ) / 27) ^ (8 : ℝ) := by
      rw [← Real.rpow_add hY]; norm_num
    have hXinv : ((6 : ℝ) / 5) ^ (20 : ℝ) * ((5 : ℝ) / 6) ^ (20 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hYinv : ((20 : ℝ) / 27) ^ (8 : ℝ) * ((27 : ℝ) / 20) ^ (8 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2]
    linear_combination (((6 : ℝ) / 5) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) *
      (((20 : ℝ) / 27) ^ (8 : ℝ) * ((27 : ℝ) / 20) ^ (8 : ℝ) * hXinv.symm + hYinv.symm)
  have hT5 : ((6 : ℝ) / 5) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) =
      (((6 : ℝ) / 5) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ)) *
      (((6 : ℝ) / 5) ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ)) := by
    have h1 : ((6 : ℝ) / 5) ^ (1891 : ℝ) = ((6 : ℝ) / 5) ^ (1856 : ℝ) * ((6 : ℝ) / 5) ^ (35 : ℝ) := by
      rw [← Real.rpow_add hX]; norm_num
    have h2 : ((20 : ℝ) / 27) ^ (159 : ℝ) = ((20 : ℝ) / 27) ^ (116 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) := by
      rw [← Real.rpow_add hY]; norm_num
    rw [h1, h2]; ring
  have hratio : ((6 : ℝ) / 5) ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) < 1 / 128 := bound_6_5_rpow_ratio
  have hfac : (1 : ℝ) / 2 < (1 - p1) + w1 * (((5 : ℝ) / 6) ^ (20 : ℝ) * ((27 : ℝ) / 20) ^ (8 : ℝ)) +
      2 * p1 * (1 / 128) := by
    rw [show (20 : ℝ) = (20 : ℕ) by norm_num, Real.rpow_natCast,
        show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    unfold p1 w1; norm_num
  have hT1_gt : 4 < ((6 : ℝ) / 5) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) := by
    have hsp : ((6 : ℝ) / 5) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) =
        (((6 : ℝ) / 5) ^ (16 : ℝ) * ((20 : ℝ) / 27)) ^ (116 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hX _)) (le_of_lt hY),
          ← Real.rpow_mul (le_of_lt hX)]; norm_num
    rw [hsp]
    have hb : (2 : ℝ) < ((6 : ℝ) / 5) ^ (16 : ℝ) * ((20 : ℝ) / 27) := by
      rw [show (16 : ℝ) = (16 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (116 : ℝ) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      rw [this]; exact rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
    have hlt := Real.rpow_lt_rpow (by norm_num) hb (by norm_num : (0 : ℝ) < 116)
    linarith
  have hT2_nn : 0 ≤ (1 + p1) * ((6 : ℝ) / 5) ^ (116 : ℝ) :=
    mul_nonneg (by unfold p1; norm_num) (le_of_lt (Real.rpow_pos_of_pos hX _))
  have hw0 : -1 < w0 := by unfold w0; norm_num
  have hp1_neg : 2 * p1 < 0 := by unfold p1; norm_num
  rw [hT3, hT5]
  nlinarith only [hT1_gt, hfac, hratio, hT2_nn, hw0, hp1_neg]

private lemma S5_at_2 : S5_fn 2 < 0 := by
  unfold S5_fn
  have hY : (0 : ℝ) < 20 / 27 := by norm_num
  have hT1 : (2 : ℝ) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) =
      ((2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)) *
      ((1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ)) := by
    have h1 : (2 : ℝ) ^ (1891 : ℝ) = (2 : ℝ) ^ (1856 : ℝ) * (2 : ℝ) ^ (35 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have h2 : ((20 : ℝ) / 27) ^ (159 : ℝ) = ((20 : ℝ) / 27) ^ (116 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) := by
      rw [← Real.rpow_add hY]; norm_num
    have h2inv : (2 : ℝ) ^ (35 : ℝ) * (1 / 2 : ℝ) ^ (35 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hYinv : ((20 : ℝ) / 27) ^ (43 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2]
    linear_combination ((2 : ℝ) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ)) *
      (((20 : ℝ) / 27) ^ (43 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ) * h2inv.symm + hYinv.symm)
  have hratio : (1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ) < (1 / 5 : ℝ) ^ (7 : ℝ) * ((27 : ℝ) / 20) := by
    have h56 : (1 / 2 : ℝ) ^ (5 : ℝ) * ((27 : ℝ) / 20) ^ (6 : ℝ) < 1 / 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast,
          show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h35_42 : (1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (42 : ℝ) < (1 / 5 : ℝ) ^ (7 : ℝ) := by
      have hsp : (1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (42 : ℝ) =
          ((1 / 2 : ℝ) ^ (5 : ℝ) * ((27 : ℝ) / 20) ^ (6 : ℝ)) ^ (7 : ℝ) := by
        rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
            (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hsp]
      exact Real.rpow_lt_rpow (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))) h56 (by norm_num)
    have h43 : ((27 : ℝ) / 20) ^ (43 : ℝ) = ((27 : ℝ) / 20) ^ (42 : ℝ) * ((27 : ℝ) / 20) := by
      conv_rhs => rhs; rw [← Real.rpow_one ((27 : ℝ) / 20)]
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [h43, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h35_42 (by norm_num)
  have hfac : (1 - p1) * ((1 / 5 : ℝ) ^ (7 : ℝ) * ((27 : ℝ) / 20)) + 2 * p1 < -1 / 50 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    unfold p1; norm_num
  have hT5_gt : 100 * (2 : ℝ) ^ (116 : ℝ) < (2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) := by
    have hsp : (2 : ℝ) ^ (1891 : ℝ) = (2 : ℝ) ^ (116 : ℝ) * (2 : ℝ) ^ (1775 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hle : (2 : ℝ) ^ (1749 : ℝ) ≤ (2 : ℝ) ^ (1775 : ℝ) :=
      rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
    have h1749 : (2 : ℝ) ^ (1749 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) =
        ((2 : ℝ) ^ (11 : ℝ) * ((20 : ℝ) / 27)) ^ (159 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt hY),
          ← Real.rpow_mul (by norm_num)]; norm_num
    have hb : (2 : ℝ) < (2 : ℝ) ^ (11 : ℝ) * ((20 : ℝ) / 27) := by
      rw [show (11 : ℝ) = (11 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h100 : (100 : ℝ) < ((2 : ℝ) ^ (11 : ℝ) * ((20 : ℝ) / 27)) ^ (159 : ℝ) := by
      have h7 : (100 : ℝ) < (2 : ℝ) ^ (7 : ℝ) := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      have hge : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (159 : ℝ) := rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
      have hlt := Real.rpow_lt_rpow (by norm_num) hb (by norm_num : (0 : ℝ) < 159)
      linarith
    have hmul : 100 < (2 : ℝ) ^ (1775 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) := by
      rw [← h1749] at h100
      exact lt_of_lt_of_le h100 (mul_le_mul_of_nonneg_right hle (le_of_lt (Real.rpow_pos_of_pos hY (159 : ℝ))))
    rw [hsp, mul_assoc]
    have hmul2 := mul_lt_mul_of_pos_left hmul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) 116)
    rw [mul_comm ((2 : ℝ) ^ (116 : ℝ)) 100] at hmul2
    exact hmul2
  have hT3_nn : 0 ≤ (2 : ℝ) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt (Real.rpow_pos_of_pos hY _))
  have hT5_pos : 0 < (2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hY _)
  have h2_116_pos : 0 < (2 : ℝ) ^ (116 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hw0 : w0 < 0 := by unfold w0; norm_num
  have hw1 : w1 < 0 := by unfold w1; norm_num
  have h1p1_pos : 0 < 1 - p1 := by unfold p1; norm_num
  have hp1_le : 1 + p1 < 1 := by unfold p1; norm_num
  have hcomb : (1 - p1) * ((1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ)) + 2 * p1 < -1 / 50 := by
    have h1 := mul_lt_mul_of_pos_left hratio h1p1_pos
    linarith only [h1, hfac]
  rw [hT1]
  have hgroup :
      w0 + (1 - p1) * (((2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)) *
          ((1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ))) +
        (1 + p1) * (2 : ℝ) ^ (116 : ℝ) +
        w1 * ((2 : ℝ) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) +
        2 * p1 * ((2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)) =
      w0 + ((2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)) *
          ((1 - p1) * ((1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ)) + 2 * p1) +
        (1 + p1) * (2 : ℝ) ^ (116 : ℝ) +
        w1 * ((2 : ℝ) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) := by ring
  rw [hgroup]
  have hterm_comb : ((2 : ℝ) ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ)) *
      ((1 - p1) * ((1 / 2 : ℝ) ^ (35 : ℝ) * ((27 : ℝ) / 20) ^ (43 : ℝ)) + 2 * p1) <
      -2 * (2 : ℝ) ^ (116 : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hcomb hT5_pos
    have h2 := mul_lt_mul_of_neg_right hT5_gt (by norm_num : (-1 : ℝ) / 50 < 0)
    have h3 : 100 * (2 : ℝ) ^ (116 : ℝ) * (-1 / 50) = -2 * (2 : ℝ) ^ (116 : ℝ) := by ring
    exact lt_trans h1 (h3 ▸ h2)
  have hterm2 : (1 + p1) * (2 : ℝ) ^ (116 : ℝ) < (2 : ℝ) ^ (116 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hp1_le h2_116_pos
    rwa [one_mul] at h
  have hterm3 : w1 * ((2 : ℝ) ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hw1) hT3_nn
  have hsum_neg : (0 : ℝ) + (-2 * (2 : ℝ) ^ (116 : ℝ)) + (2 : ℝ) ^ (116 : ℝ) + 0 < 0 := by
    have heq : (0 : ℝ) + (-2 * (2 : ℝ) ^ (116 : ℝ)) + (2 : ℝ) ^ (116 : ℝ) + 0 = -((2 : ℝ) ^ (116 : ℝ)) := by ring
    rw [heq]; exact neg_lt_zero.mpr h2_116_pos
  exact lt_trans (add_lt_add_of_lt_of_le (add_lt_add (add_lt_add hw0 hterm_comb) hterm2) hterm3) hsum_neg

/-- Positivity of `F₂(X, 27/20)` on `(0, 1]` (covers active roots `u₀` and `u₁`!). -/
private lemma F2_pos_on_Ioc_0_1 {X : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) : 0 < F2_fn X := by
  unfold F2_fn
  have h116 : X ^ (116 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hX0) hX1 (by norm_num)
  have h1891 : X ^ (1891 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hX0) hX1 (by norm_num)
  have hY159 : ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hterm5 : X ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := by
    have := mul_le_mul h1891 hY159 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) zero_le_one
    linarith
  have hinv : (1 : ℝ) ≤ X ^ (-10289 : ℝ) := by
    rw [← Real.rpow_zero X]
    exact rpow_le_rpow_of_le_one hX0 hX1 (by norm_num)
  have hY653 : (2 : ℝ) < ((27 : ℝ) / 20) ^ (653 : ℝ) := by
    have h3 : (2 : ℝ) < ((27 : ℝ) / 20) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hle : ((27 : ℝ) / 20) ^ (3 : ℝ) ≤ ((27 : ℝ) / 20) ^ (653 : ℝ) :=
      rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
    linarith
  have hterm4 : 2 < X ^ (-10289 : ℝ) * ((27 : ℝ) / 20) ^ (653 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 27 / 20) 653))
    linarith
  have hterm1 : 0 ≤ X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hX0 _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  linarith

/-- Positivity of `F₂(X, 27/20)` on `[11/10, 6/5]` (covers active root `u₃`!). -/
private lemma F2_pos_on_Icc_11_12 {X : ℝ} (hlo : (11 : ℝ) / 10 ≤ X) (hhi : X ≤ (6 : ℝ) / 5) :
    0 < F2_fn X := by
  unfold F2_fn
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hlo
  have hY : (0 : ℝ) < 20 / 27 := by norm_num
  have hT5 : X ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) =
      (X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ)) * (X ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ)) := by
    have h1 : X ^ (1891 : ℝ) = X ^ (1856 : ℝ) * X ^ (35 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
    have h2 : ((20 : ℝ) / 27) ^ (159 : ℝ) = ((20 : ℝ) / 27) ^ (116 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) := by
      rw [← Real.rpow_add hY]; norm_num
    rw [h1, h2]; ring
  have hrat : X ^ (35 : ℝ) * ((20 : ℝ) / 27) ^ (43 : ℝ) < 1 / 2 := by
    have h1 : X ^ (35 : ℝ) ≤ ((6 : ℝ) / 5) ^ (35 : ℝ) := Real.rpow_le_rpow (le_of_lt hX0) hhi (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hY (43 : ℝ)))
    have h3 := bound_6_5_rpow_ratio
    linarith
  have hT1_gt : 2 * X ^ (116 : ℝ) < X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) := by
    have hlow : ((11 : ℝ) / 10) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) ≤
        X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
        (le_of_lt (Real.rpow_pos_of_pos hY _))
    have hhigh : X ^ (116 : ℝ) ≤ ((6 : ℝ) / 5) ^ (116 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hX0) hhi (by norm_num)
    have hsp : ((11 : ℝ) / 10) ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) =
        (((11 : ℝ) / 10) ^ (16 : ℝ) * ((20 : ℝ) / 27)) ^ (116 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt hY),
          ← Real.rpow_mul (by norm_num)]; norm_num
    have hb : (3 : ℝ) < ((11 : ℝ) / 10) ^ (16 : ℝ) * ((20 : ℝ) / 27) := by
      rw [show (16 : ℝ) = (16 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hcmp : 2 * ((6 : ℝ) / 5) ^ (116 : ℝ) < (3 : ℝ) ^ (116 : ℝ) := by
      have h52 : (2 : ℝ) < ((5 : ℝ) / 2) ^ (116 : ℝ) := by
        have h1 : (2 : ℝ) < (5 : ℝ) / 2 := by norm_num
        have h2 : (5 : ℝ) / 2 ≤ ((5 : ℝ) / 2) ^ (116 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one ((5 : ℝ) / 2)]
          exact rpow_le_rpow_of_one_le (by norm_num) (by norm_num)
        linarith
      have hmul := mul_lt_mul_of_pos_right h52 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6 / 5) 116)
      rw [← Real.mul_rpow (by norm_num) (by norm_num)] at hmul
      have h3 : (5 : ℝ) / 2 * (6 / 5) = 3 := by norm_num
      rwa [h3] at hmul
    have h3lt := Real.rpow_lt_rpow (by norm_num) hb (by norm_num : (0 : ℝ) < 116)
    linarith
  have hT4_nn : 0 ≤ X ^ (-10289 : ℝ) * ((27 : ℝ) / 20) ^ (653 : ℝ) :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hX0 _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hT1_pos : 0 < X ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hX0 _) (Real.rpow_pos_of_pos hY _)
  rw [hT5]
  nlinarith only [hT1_gt, hrat, hT4_nn, hT1_pos]

/-- **5-Root Exponential Slice Theorem for `towerB23_14_base`:**
    There exists `ε > 0` such that `sliceBase ε` carries a `SliceTower 3 ![1, 2, 0, 14] 5`
    with `active.card = 3` (`σ₂ = +1`), yielding iterated 2D floor counts
    `[1, 2, 0, 14, 17, 23, 30, 38, 47, ...]` (`R_j = C(j + 2, 2) + 2` for all `j ≥ 4`)! -/
theorem exists_sliceTower_B23_14 :
    ∃ ST : SliceTower 3 ![1, 2, 0, 14] 5, ST.active.card = 3 := by
  -- Pick `ε > 0` small enough to preserve all 5 signs of `S5_fn` at `{99/100, 1, 11/10, 6/5, 2}`!
  have hS0 : S5_fn ((99 : ℝ) / 100) < 0 := S5_at_99_100
  have hS1 : 0 < S5_fn 1 := S5_at_1
  have hS2 : S5_fn ((11 : ℝ) / 10) < 0 := S5_at_11_10
  have hS3 : 0 < S5_fn ((6 : ℝ) / 5) := S5_at_6_5
  have hS4 : S5_fn 2 < 0 := S5_at_2
  let M : ℝ := max 1 (max |F2_fn ((99 : ℝ) / 100)|
    (max |F2_fn 1| (max |F2_fn ((11 : ℝ) / 10)| (max |F2_fn ((6 : ℝ) / 5)| |F2_fn 2|))))
  let m : ℝ := min (-S5_fn ((99 : ℝ) / 100))
    (min (S5_fn 1) (min (-S5_fn ((11 : ℝ) / 10)) (min (S5_fn ((6 : ℝ) / 5)) (-S5_fn 2))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_pos : 0 < m := by
    simp only [m, lt_min_iff]; exact ⟨by linarith, hS1, by linarith, hS3, by linarith⟩
  let ε : ℝ := min (1 / 200) (m / (2 * M))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hm_pos (by linarith))
  have hε1 : ε < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεM : ∀ (X : ℝ), |F2_fn X| ≤ M → |ε * F2_fn X| ≤ m / 2 := by
    intro X hFX
    rw [abs_mul, abs_of_pos hε0]
    have h1 : ε ≤ m / (2 * M) := min_le_right _ _
    have h2 : ε * |F2_fn X| ≤ (m / (2 * M)) * M :=
      mul_le_mul h1 hFX (abs_nonneg _) (le_of_lt (div_pos hm_pos (by linarith)))
    have h3 : (m / (2 * M)) * M = m / 2 := by field_simp [ne_of_gt hM_pos]
    linarith
  have hf_X0 : expSum sliceA14 (sliceC14 ε) (Real.log ((99 : ℝ) / 100)) < 0 := by
    rw [expSum14_at_log ε _ (by norm_num)]
    have hb := hεM ((99 : ℝ) / 100) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hm0 : m ≤ -S5_fn ((99 : ℝ) / 100) := min_le_left _ _
    linarith [(abs_le.mp hb).2]
  have hf_X1 : 0 < expSum sliceA14 (sliceC14 ε) (Real.log 1) := by
    rw [expSum14_at_log ε _ (by norm_num)]
    have hb := hεM 1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hm1 : m ≤ S5_fn 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [(abs_le.mp hb).1]
  have hf_X2 : expSum sliceA14 (sliceC14 ε) (Real.log ((11 : ℝ) / 10)) < 0 := by
    rw [expSum14_at_log ε _ (by norm_num)]
    have hb := hεM ((11 : ℝ) / 10)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hm2 : m ≤ -S5_fn ((11 : ℝ) / 10) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [(abs_le.mp hb).2]
  have hf_X3 : 0 < expSum sliceA14 (sliceC14 ε) (Real.log ((6 : ℝ) / 5)) := by
    rw [expSum14_at_log ε _ (by norm_num)]
    have hb := hεM ((6 : ℝ) / 5)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hm3 : m ≤ S5_fn ((6 : ℝ) / 5) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [(abs_le.mp hb).1]
  have hf_X4 : expSum sliceA14 (sliceC14 ε) (Real.log 2) < 0 := by
    rw [expSum14_at_log ε _ (by norm_num)]
    have hb := hεM 2
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hm4 : m ≤ -S5_fn 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith [(abs_le.mp hb).2]
  -- Find `t_neg < log(99/100)` where `expSum sliceA14 (sliceC14 ε) t_neg > 0`!
  -- Because for `X ∈ (0, 1)`, all non-negative-exponent terms are bounded, while `ε * X^(-10289) * Y^653 → +∞` as `X → 0+`!
  have hex_neg : ∃ t_neg : ℝ, t_neg < Real.log ((99 : ℝ) / 100) ∧ 0 < expSum sliceA14 (sliceC14 ε) t_neg := by
    -- Pick `X_neg = min (1/2) (ε / 10)` so `0 < X_neg < 99/100` and `X_neg^(-10289) ≥ X_neg^(-1) = 1/X_neg ≥ 10/ε`!
    let Xn : ℝ := min (1 / 2) (ε / 10)
    have hXn_pos : 0 < Xn := lt_min (by norm_num) (by linarith)
    have hXn_le_half : Xn ≤ 1 / 2 := min_le_left _ _
    have hXn_le1 : Xn ≤ 1 := le_trans hXn_le_half (by norm_num)
    have hXn_lt99 : Xn < (99 : ℝ) / 100 := lt_of_le_of_lt hXn_le_half (by norm_num)
    refine ⟨Real.log Xn, Real.log_lt_log hXn_pos hXn_lt99, ?_⟩
    rw [expSum14_at_log ε Xn hXn_pos]
    -- On `Xn ∈ (0, 1)`: `S5_fn Xn ≥ -5` and `F2_fn Xn ≥ Xn^(-1) * 2 - 2 ≥ 20/ε - 2`!
    have hS5_ge : -5 ≤ S5_fn Xn := by
      unfold S5_fn
      have h1856_nn : 0 ≤ Xn ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hXn_pos _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have h116_nn : 0 ≤ Xn ^ (116 : ℝ) := le_of_lt (Real.rpow_pos_of_pos hXn_pos _)
      have h1836_le : Xn ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) ≤ 1 := by
        have h1 : Xn ^ (1836 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hXn_pos) hXn_le1 (by norm_num)
        have h2 : ((20 : ℝ) / 27) ^ (108 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul h1 h2 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20 / 27) 108)) zero_le_one
        linarith
      have h1836_nn : 0 ≤ Xn ^ (1836 : ℝ) * ((20 : ℝ) / 27) ^ (108 : ℝ) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hXn_pos _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have h1891_le : Xn ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := by
        have h1 : Xn ^ (1891 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hXn_pos) hXn_le1 (by norm_num)
        have h2 : ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul h1 h2 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20 / 27) 159)) zero_le_one
        linarith
      have h1891_nn : 0 ≤ Xn ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hXn_pos _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have hw0 : -1 ≤ w0 := by unfold w0; norm_num
      have h1p1 : 0 ≤ 1 - p1 := by unfold p1; norm_num
      have h1p1' : 0 ≤ 1 + p1 := by unfold p1; norm_num
      have hw1 : -2 ≤ w1 := by unfold w1; norm_num
      have hp1 : -1 ≤ 2 * p1 := by unfold p1; norm_num
      have hw1_neg : w1 ≤ 0 := by unfold w1; norm_num
      have hp1_neg : 2 * p1 ≤ 0 := by unfold p1; norm_num
      nlinarith only [h1856_nn, h116_nn, h1836_le, h1836_nn, h1891_le, h1891_nn, hw0, h1p1, h1p1', hw1, hp1, hw1_neg, hp1_neg]
    have hF2_ge : 20 / ε - 2 ≤ F2_fn Xn := by
      unfold F2_fn
      have h1856_nn : 0 ≤ Xn ^ (1856 : ℝ) * ((20 : ℝ) / 27) ^ (116 : ℝ) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hXn_pos _)) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have h116_le : Xn ^ (116 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hXn_pos) hXn_le1 (by norm_num)
      have h1891_le : Xn ^ (1891 : ℝ) * ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := by
        have h1 : Xn ^ (1891 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt hXn_pos) hXn_le1 (by norm_num)
        have h2 : ((20 : ℝ) / 27) ^ (159 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul h1 h2 (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20 / 27) 159)) zero_le_one
        linarith
      have hinv : Xn⁻¹ ≤ Xn ^ (-10289 : ℝ) := by
        rw [← Real.rpow_neg_one Xn]
        exact rpow_le_rpow_of_le_one hXn_pos hXn_le1 (by norm_num)
      have hXn_inv : 10 / ε ≤ Xn⁻¹ := by
        have hle : Xn ≤ ε / 10 := min_le_right _ _
        have := inv_anti₀ hXn_pos hle
        rw [inv_div] at this; exact this
      have hY653 : (2 : ℝ) ≤ ((27 : ℝ) / 20) ^ (653 : ℝ) := by
        have h3 : (2 : ℝ) ≤ ((27 : ℝ) / 20) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        exact le_trans h3 (rpow_le_rpow_of_one_le (by norm_num) (by norm_num))
      have hterm4 : 20 / ε ≤ Xn ^ (-10289 : ℝ) * ((27 : ℝ) / 20) ^ (653 : ℝ) := by
        have h1 : 10 / ε ≤ Xn ^ (-10289 : ℝ) := le_trans hXn_inv hinv
        have h2 := mul_le_mul h1 hY653 (by norm_num) (le_trans (by positivity) h1)
        have h3 : 10 / ε * 2 = 20 / ε := by ring
        linarith
      linarith
    have hmul : 20 - 2 * ε ≤ ε * F2_fn Xn := by
      have := mul_le_mul_of_nonneg_left hF2_ge (le_of_lt hε0)
      have heq : ε * (20 / ε - 2) = 20 - 2 * ε := by field_simp [ne_of_gt hε0]
      linarith
    linarith
  obtain ⟨t_neg, ht_neg_lt, hf_neg⟩ := hex_neg
  have hcont : Continuous (expSum sliceA14 (sliceC14 ε)) := by
    unfold expSum
    exact continuous_finset_sum _ (fun j _ => continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  -- 5 IVT crossings across `t_neg (+) < log(99/100) (-) < log 1 (+) < log(11/10) (-) < log(6/5) (+) < log 2 (-)`!
  have h01 : Real.log ((99 : ℝ) / 100) < Real.log 1 := Real.log_lt_log (by norm_num) (by norm_num)
  have h12 : Real.log 1 < Real.log ((11 : ℝ) / 10) := Real.log_lt_log (by norm_num) (by norm_num)
  have h23 : Real.log ((11 : ℝ) / 10) < Real.log ((6 : ℝ) / 5) := Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log ((6 : ℝ) / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨u0, hu0_I, hu0_z⟩ := intermediate_value_Icc' (le_of_lt ht_neg_lt) hcont.continuousOn ⟨le_of_lt hf_X0, le_of_lt hf_neg⟩
  obtain ⟨u1, hu1_I, hu1_z⟩ := intermediate_value_Icc (le_of_lt h01) hcont.continuousOn ⟨le_of_lt hf_X0, le_of_lt hf_X1⟩
  obtain ⟨u2, hu2_I, hu2_z⟩ := intermediate_value_Icc' (le_of_lt h12) hcont.continuousOn ⟨le_of_lt hf_X2, le_of_lt hf_X1⟩
  obtain ⟨u3, hu3_I, hu3_z⟩ := intermediate_value_Icc (le_of_lt h23) hcont.continuousOn ⟨le_of_lt hf_X2, le_of_lt hf_X3⟩
  obtain ⟨u4, hu4_I, hu4_z⟩ := intermediate_value_Icc' (le_of_lt h34) hcont.continuousOn ⟨le_of_lt hf_X4, le_of_lt hf_X3⟩
  have hu0_hi : u0 < Real.log ((99 : ℝ) / 100) := lt_of_le_of_ne hu0_I.2 (by rintro rfl; linarith)
  have hu1_lo : Real.log ((99 : ℝ) / 100) < u1 := lt_of_le_of_ne hu1_I.1 (by rintro rfl; linarith)
  have hu1_hi : u1 < Real.log 1 := lt_of_le_of_ne hu1_I.2 (by rintro rfl; linarith)
  have hu2_lo : Real.log 1 < u2 := lt_of_le_of_ne hu2_I.1 (by rintro rfl; linarith)
  have hu2_hi : u2 < Real.log ((11 : ℝ) / 10) := lt_of_le_of_ne hu2_I.2 (by rintro rfl; linarith)
  have hu3_lo : Real.log ((11 : ℝ) / 10) < u3 := lt_of_le_of_ne hu3_I.1 (by rintro rfl; linarith)
  have hu3_hi : u3 < Real.log ((6 : ℝ) / 5) := lt_of_le_of_ne hu3_I.2 (by rintro rfl; linarith)
  have hu4_lo : Real.log ((6 : ℝ) / 5) < u4 := lt_of_le_of_ne hu4_I.1 (by rintro rfl; linarith)
  let us : Fin 5 → ℝ := ![u0, u1, u2, u3, u4]
  have hus_mono : StrictMono us := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [us] <;> linarith
  have hus_zero : ∀ s : Fin 5, expSum sliceA14 (sliceC14 ε) (us s) = 0 := by
    intro s; fin_cases s <;> simp [us, hu0_z, hu1_z, hu2_z, hu3_z, hu4_z]
  -- ALL FIVE ROOTS ARE AUTOMATICALLY SIMPLE BY ROLLE–DESCARTES (`expSum_simple_of_strictMono_roots`)!
  have hus_simple := expSum_simple_of_strictMono_roots sliceA14 (sliceC14 ε) sliceA14_inj (sliceC14_ne hε0 hε1) us hus_mono hus_zero
  -- Pull the 14 top-floor roots of `towerB23_14_base` through `mapGL2Z 0 1 (-1) 16` + `rowComb (-p1 + ε)`!
  obtain ⟨roots0, hroots0_inj, hroots0_valid, hroots0_yb⟩ := top14_roots_with_ybound
  let top_r : Fin 14 → (Fin 2 → ℝ) := fun q =>
    gl2zLog 0 1 (-1) 16 (fun i => Real.log (roots0 q i))
  have hdet : (0 : ℤ) * 16 - 1 * (-1) = 1 := by norm_num
  have htop_inj : Function.Injective top_r := by
    intro a b h
    have hlog := gl2zLog_inj hdet h
    apply hroots0_inj
    funext i
    exact Real.log_injOn_pos ((hroots0_valid a).1 i) ((hroots0_valid b).1 i) (congrFun hlog i)
  have htop_valid : ∀ q : Fin 14,
      IsNondegenPosLaurentRoot (towerPrefixSys (sliceBase ε).exps (sliceBase ε).coeffs ⟨3, Nat.lt_succ_self 3⟩)
        (expVec (top_r q)) := by
    intro q
    set lw : Fin 2 → ℝ := fun i => Real.log (roots0 q i)
    have hroot_eq : expVec lw = roots0 q := by
      funext i; exact Real.exp_log ((hroots0_valid q).1 i)
    have hmono_eq : ∀ j : Fin 6,
        evalLaurentMono ((sliceBase ε).exps j) (expVec (top_r q)) =
          evalLaurentMono (towerB23_14_base.exps j) (roots0 q) := by
      intro j
      change evalLaurentMono (gl2zExp 0 1 (-1) 16 (towerB23_14_base.exps j))
        (expVec (gl2zLog 0 1 (-1) 16 lw)) = _
      rw [evalLaurentMono_expVec_eq, expDot_gl2z hdet, ← evalLaurentMono_expVec_eq, hroot_eq]
    refine ⟨fun _ => Real.exp_pos _, ?_, ?_⟩
    · intro i
      unfold towerPrefixSys
      rw [evalLaurent_indexedLaurentPoly _ (sliceBase ε).exps_inj]
      have h0 := (hroots0_valid q).2.1 0
      have h1 := (hroots0_valid q).2.1 1
      unfold towerPrefixSys at h0 h1
      rw [evalLaurent_indexedLaurentPoly exps14 exps14_inj] at h0 h1
      change ∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 0 j * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) = 0 at h0
      change ∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 1 j * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) = 0 at h1
      rcases fin2_eq i with rfl | rfl
      · simp only [sliceBase, rowComb, glTower, mapGL2Z, ↓reduceIte]
        have hsum : ∑ j ∈ prefixIdx 2 3 3,
            (towerB23_14_base.coeffs 0 j + (-p1 + ε) * towerB23_14_base.coeffs 1 j) *
              evalLaurentMono ((sliceBase ε).exps j) (expVec (top_r q)) =
            (∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 0 j * evalLaurentMono (towerB23_14_base.exps j) (roots0 q)) +
            (-p1 + ε) * (∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 1 j * evalLaurentMono (towerB23_14_base.exps j) (roots0 q)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by rw [hmono_eq j]; ring)
        change ∑ j ∈ prefixIdx 2 3 3,
            (towerB23_14_base.coeffs 0 j + (-p1 + ε) * towerB23_14_base.coeffs 1 j) *
              evalLaurentMono ((sliceBase ε).exps j) (expVec (top_r q)) = 0
        rw [hsum, h0, h1]; ring
      · change ∑ j ∈ prefixIdx 2 3 3,
            towerB23_14_base.coeffs 1 j * evalLaurentMono ((sliceBase ε).exps j) (expVec (top_r q)) = 0
        rw [← h1]
        exact Finset.sum_congr rfl (fun j _ => by rw [hmono_eq j])
    · intro v hv
      let v' : Fin 2 → ℝ := ![(16 : ℝ) * v 0 - (1 : ℝ) * v 1, -(-1 : ℝ) * v 0 + (0 : ℝ) * v 1]
      have hv1 : ∑ r : Fin 2, logDerivLaurent (towerPrefixSys towerB23_14_base.exps towerB23_14_base.coeffs (3 : Fin 4) 1) r (roots0 q) * v' r = 0 := by
        have hvi := hv 1
        unfold towerPrefixSys at hvi ⊢
        simp_rw [logDerivLaurent_indexedLaurentPoly _ (sliceBase ε).exps_inj] at hvi
        simp_rw [logDerivLaurent_indexedLaurentPoly _ towerB23_14_base.exps_inj]
        rw [← hvi, Fin.sum_univ_two, Fin.sum_univ_two]
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hmono_eq j]
        change towerB23_14_base.coeffs 1 j * (towerB23_14_base.exps j 0 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v' 0 +
            towerB23_14_base.coeffs 1 j * (towerB23_14_base.exps j 1 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v' 1 =
          towerB23_14_base.coeffs 1 j * (gl2zExp 0 1 (-1) 16 (towerB23_14_base.exps j) 0 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v 0 +
            towerB23_14_base.coeffs 1 j * (gl2zExp 0 1 (-1) 16 (towerB23_14_base.exps j) 1 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v 1
        simp only [gl2zExp, v', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
        ring
      have hv0 : ∑ r : Fin 2, logDerivLaurent (towerPrefixSys towerB23_14_base.exps towerB23_14_base.coeffs (3 : Fin 4) 0) r (roots0 q) * v' r = 0 := by
        have hvi := hv 0
        have hv1' : ∑ r : Fin 2, logDerivLaurent (towerPrefixSys towerB23_14_base.exps towerB23_14_base.coeffs ⟨3, Nat.lt_succ_self 3⟩ 1) r (roots0 q) * v' r = 0 := hv1
        unfold towerPrefixSys at hvi hv1' ⊢
        simp_rw [logDerivLaurent_indexedLaurentPoly _ (sliceBase ε).exps_inj] at hvi
        simp_rw [logDerivLaurent_indexedLaurentPoly _ towerB23_14_base.exps_inj] at hv1' ⊢
        have hcomb :
            ∑ r : Fin 2, (∑ j ∈ prefixIdx 2 3 3, (sliceBase ε).coeffs 0 j * ((sliceBase ε).exps j r : ℝ) * evalLaurentMono ((sliceBase ε).exps j) (expVec (top_r q))) * v r =
            (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 0 j * (towerB23_14_base.exps j r : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q)) * v' r) +
            (-p1 + ε) * (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 1 j * (towerB23_14_base.exps j r : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q)) * v' r) := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, mul_add]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hmono_eq j]
          change (towerB23_14_base.coeffs 0 j + (-p1 + ε) * towerB23_14_base.coeffs 1 j) *
              (gl2zExp 0 1 (-1) 16 (towerB23_14_base.exps j) 0 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v 0 +
            (towerB23_14_base.coeffs 0 j + (-p1 + ε) * towerB23_14_base.coeffs 1 j) *
              (gl2zExp 0 1 (-1) 16 (towerB23_14_base.exps j) 1 : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q) * v 1 = _
          simp only [gl2zExp, v', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
          ring
        rw [hcomb, hv1'] at hvi
        change ∑ r : Fin 2, (∑ j ∈ prefixIdx 2 3 3, towerB23_14_base.coeffs 0 j * (towerB23_14_base.exps j r : ℝ) * evalLaurentMono (towerB23_14_base.exps j) (roots0 q)) * v' r = 0
        linarith
      have hv'_zero : v' = 0 := (hroots0_valid q).2.2 v' (fun i => by rcases fin2_eq i with rfl | rfl; exact hv0; exact hv1)
      have h0 : (16 : ℝ) * v 0 - (1 : ℝ) * v 1 = 0 := by have := congrFun hv'_zero 0; simpa [v'] using this
      have h1 : -(-1 : ℝ) * v 0 + (0 : ℝ) * v 1 = 0 := by have := congrFun hv'_zero 1; simpa [v'] using this
      funext i; rcases fin2_eq i with rfl | rfl
      · change v 0 = 0; linarith
      · change v 1 = 0; linarith
  have htop_above : ∀ q : Fin 14, top_r q 1 < Real.log ((27 : ℝ) / 20) := by
    intro q
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 27 / 20)]
    have hx0 := (hroots0_valid q).1 0
    have hy0 := (hroots0_valid q).1 1
    have hexp : Real.exp (top_r q 1) = (roots0 q 0) ^ (-1 : ℤ) * (roots0 q 1) ^ (16 : ℤ) := by
      simp only [top_r, gl2zLog, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
      rw [Real.exp_add]
      have h1 := exp_zpow_log hx0 (-1)
      have h2 := exp_zpow_log hy0 16
      simpa using congrArg₂ (· * ·) h1 h2
    rw [hexp]
    exact hroots0_yb q
  have hcard3 : ({(0 : Fin 5), 1, 3} : Finset (Fin 5)).card = 3 := by decide
  refine ⟨{
    tower := sliceBase ε
    A_max := 1891
    j_lead := 5
    hA_lead := by rw [(sliceBase_exps_vals ε).2.2.2.2.2]; rfl
    hA_strict := fun j hj => by
      have ⟨he0, he1, he2, he3, he4, _⟩ := sliceBase_exps_vals ε
      match j with
      | ⟨0, _⟩ => change (sliceBase ε).exps 0 0 < 1891; rw [he0]; decide
      | ⟨1, _⟩ => change (sliceBase ε).exps 1 0 < 1891; rw [he1]; decide
      | ⟨2, _⟩ => change (sliceBase ε).exps 2 0 < 1891; rw [he2]; decide
      | ⟨3, _⟩ => change (sliceBase ε).exps 3 0 < 1891; rw [he3]; decide
      | ⟨4, _⟩ => change (sliceBase ε).exps 4 0 < 1891; rw [he4]; decide
      | ⟨5, _⟩ => exact False.elim (hj rfl)
    hlead_ne := by
      rw [(sliceBase_coeffs0_vals ε).2.2.2.2.2]
      have hp1 : p1 < 0 := by unfold p1; norm_num
      linarith
    top_roots := top_r
    top_roots_inj := htop_inj
    top_roots_valid := htop_valid
    v_star := Real.log ((27 : ℝ) / 20)
    hv_above := htop_above
    u_slice := us
    hu_inj := hus_mono.injective
    hu_root := fun s => by
      rw [evalLaurent_top_eq _ (sliceBase ε).exps_inj, evalTop_slice14_eq_expSum]
      exact hus_zero s
    hu_deriv := fun s => by
      rw [logDerivLaurent_top_eq _ (sliceBase ε).exps_inj, jacTop_slice14_eq_expSum_deriv]
      exact hus_simple s
    σ₂ := 1
    hσ₂ := Or.inl rfl
    active := {0, 1, 3}
    hu_f2_sgn := fun s hs => by
      rw [evalLaurent_top_eq _ (sliceBase ε).exps_inj]
      simp only [one_mul, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      have hX_pos : 0 < Real.exp (us s) := Real.exp_pos _
      have heq : evalTop (sliceBase ε).exps (sliceBase ε).coeffs 1 ![us s, Real.log ((27 : ℝ) / 20)] =
          F2_fn (Real.exp (us s)) := by
        have hlog : Real.log (Real.exp (us s)) = us s := Real.log_exp _
        simpa [hlog] using F2_slice_eq_F2_fn ε (Real.exp (us s)) hX_pos
      rw [heq]
      rcases hs with rfl | rfl | rfl
      · have hle : Real.exp (us 0) ≤ 1 := by
          simp only [us, Matrix.cons_val_zero]
          exact le_of_lt (lt_trans (Real.exp_lt_exp.mpr hu0_hi) (by rw [Real.exp_log (by norm_num)]; norm_num))
        exact F2_pos_on_Ioc_0_1 hX_pos hle
      · have hle : Real.exp (us 1) ≤ 1 := by
          simp only [us, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact le_of_lt (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 1)] using Real.exp_lt_exp.mpr hu1_hi)
        exact F2_pos_on_Ioc_0_1 hX_pos hle
      · have hlo : (11 : ℝ) / 10 ≤ Real.exp (us 3) := by
          simp only [us, Matrix.cons_val]
          exact le_of_lt (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 11 / 10)] using Real.exp_lt_exp.mpr hu3_lo)
        have hhi : Real.exp (us 3) ≤ (6 : ℝ) / 5 := by
          simp only [us, Matrix.cons_val]
          exact le_of_lt (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 6 / 5)] using Real.exp_lt_exp.mpr hu3_hi)
        exact F2_pos_on_Icc_11_12 hlo hhi
  }, hcard3⟩

/-! ## Section 6: Exact Floor Counts, New World Records, `n = 2, 3` Complete Coverage, and Cone `k ≥ 3n` -/

/-- Exact closed-form 2D floor counts of the iterated `SliceTower` from `towerB23_14_base`:
    `[1, 2, 0, 14, 17, 23, 30, 38, 47, ...]`, i.e., `R_j = C(j + 2, 2) + 2` for EVERY `j ≥ 4`! -/
theorem iterSliceCounts14_apply :
    ∀ (t : ℕ) (j : Fin (3 + t + 1)),
      iterSliceCounts ![1, 2, 0, 14] 5 3 t j =
        if j.val = 0 then 1
        else if j.val = 1 then 2
        else if j.val = 2 then 0
        else if j.val = 3 then 14
        else Nat.choose (2 + j.val) 2 + 2
  | 0, j => by fin_cases j <;> decide
  | 1, j => by fin_cases j <;> decide
  | t + 2, j => by
      rw [iterSliceCounts_succ_succ]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, cast_eq]
        have hih := iterSliceCounts14_apply (t + 1) ⟨3 + t + 1, by omega⟩
        have hval : (⟨3 + t + 1, by omega⟩ : Fin (3 + (t + 1) + 1)).val = 3 + t + 1 := rfl
        rw [hval] at hih
        rw [hih]
        have hch : Nat.choose (2 + (3 + (t + 2))) 2 =
            Nat.choose (2 + (3 + t + 1)) 2 + (5 + t + 1) := by
          have h1 : 2 + (3 + (t + 2)) = (2 + (3 + t + 1)) + 1 := by omega
          rw [h1]
          have h2 := Nat.choose_succ_succ (2 + (3 + t + 1)) 1
          change Nat.choose (2 + (3 + t + 1) + 1) 2 = Nat.choose (2 + (3 + t + 1)) 1 + Nat.choose (2 + (3 + t + 1)) 2 at h2
          rw [Nat.choose_one_right] at h2
          omega
        simp only [show 3 + t + 1 ≠ 0 by omega, show 3 + t + 1 ≠ 1 by omega,
          show 3 + t + 1 ≠ 2 by omega, show 3 + t + 1 ≠ 3 by omega,
          show 3 + (t + 2) ≠ 0 by omega, show 3 + (t + 2) ≠ 1 by omega,
          show 3 + (t + 2) ≠ 2 by omega, show 3 + (t + 2) ≠ 3 by omega, ↓reduceIte]
        omega
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact iterSliceCounts14_apply (t + 1) j'

/-- For EVERY codimension `k ≥ 4`: `B(2, k) ≥ C(k + 2, 2) + 2`! -/
theorem bound_B2k_ge_choose_plus_2 (k : ℕ) (hk : 4 ≤ k) :
    AttainsFewnomialBound 2 k (Nat.choose (k + 2) 2 + 2) := by
  set t : ℕ := k - 3
  have hkt : 3 + t = k := by omega
  obtain ⟨ST0, hact⟩ := exists_sliceTower_B23_14
  obtain ⟨STk, _⟩ := ST0.iterStep t
  have hb := STk.tower.toAttainsFewnomialBound
  rw [hact] at hb
  have hval := iterSliceCounts14_apply t ⟨3 + t, Nat.lt_succ_self _⟩
  simp only [show 3 + t ≠ 0 by omega, show 3 + t ≠ 1 by omega,
    show 3 + t ≠ 2 by omega, show 3 + t ≠ 3 by omega, ↓reduceIte] at hval
  rw [hval, hkt, show 2 + k = k + 2 by omega] at hb
  exact hb

/-- **NEW WORLD RECORD:** `B(2, 4) ≥ 17 > 15 = C(6, 4)` (beats previous record `16`)! -/
theorem bound_B24_ge_17 : AttainsFewnomialBound 2 4 17 :=
  (show Nat.choose (4 + 2) 2 + 2 = 17 by decide) ▸ bound_B2k_ge_choose_plus_2 4 (by omega)

/-- **OPEN PROBLEM 1 RESOLVED:** `B(2, 5) ≥ 23 > 21 = C(7, 5)`! -/
theorem bound_B25_ge_23 : AttainsFewnomialBound 2 5 23 :=
  (show Nat.choose (5 + 2) 2 + 2 = 23 by decide) ▸ bound_B2k_ge_choose_plus_2 5 (by omega)

/-- **NEW RECORD:** `B(2, 6) ≥ 30 > 28 = C(8, 6)`! -/
theorem bound_B26_ge_30 : AttainsFewnomialBound 2 6 30 :=
  (show Nat.choose (6 + 2) 2 + 2 = 30 by decide) ▸ bound_B2k_ge_choose_plus_2 6 (by omega)

/-- **Complete 2D Coverage (`n = 2`, ALL `k ≥ 2`):**
    `B(2, k) > C(k + 2, 2)` for EVERY codimension `k ≥ 2`! -/
theorem beats_bihan_n2_all_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ R : ℕ, Nat.choose (2 + k) 2 < R ∧ AttainsFewnomialBound 2 k R := by
  by_cases hk2 : k = 2
  · subst hk2; exact ⟨7, by decide, Tower11.tower22_base.toAttainsFewnomialBound⟩
  · by_cases hk3 : k = 3
    · subst hk3; exact ⟨14, by decide, bound_B23_ge_14⟩
    · have hk4 : 4 ≤ k := by omega
      refine ⟨Nat.choose (k + 2) 2 + 2, ?_, bound_B2k_ge_choose_plus_2 k hk4⟩
      rw [show 2 + k = k + 2 by omega]; omega

/-- Hockey-stick identity: `∑_{r = 0}^{d} C(a + r, r) = C(a + d + 1, d)`. -/
private lemma hockey_stick (a : ℕ) :
    ∀ d : ℕ, ∑ r ∈ Finset.range (d + 1), Nat.choose (a + r) r = Nat.choose (a + d + 1) d
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, hockey_stick a d]
      have h1 : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
      change Nat.choose (a + d + 1) d + Nat.choose (a + (d + 1)) (d + 1) =
        Nat.choose (a + d + 1) d + Nat.choose (a + d + 1) (d + 1)
      have h2 : a + (d + 1) = a + d + 1 := by omega
      rw [h2]

/-- Exact 3D lifted formula for `k ≥ 5` from the iterated `SliceTower` of `towerB23_14_base`:
    `B(3, k) ≥ C(k + 3, 3) + (2 * k - 9)`!
    In particular: `B(3, 5) ≥ 57 > 56`, `B(3, 6) ≥ 87 > 84`, `B(3, 7) ≥ 125 > 120`, ... -/
theorem bound_B3k_ge_choose_plus (k : ℕ) (hk : 5 ≤ k) :
    AttainsFewnomialBound 3 k (Nat.choose (k + 3) 3 + (2 * k - 9)) := by
  set t : ℕ := k - 3
  have hkt : 3 + t = k := by omega
  obtain ⟨ST0, hact⟩ := exists_sliceTower_B23_14
  obtain ⟨STk, _⟩ := ST0.iterStep t
  obtain ⟨T3k⟩ := STk.tower.iteratedLift 1
  let R_sl : Fin (3 + t + 1) → ℕ := iterSliceCounts ![1, 2, 0, 14] 5 3 t
  have hR_eq : iterSliceCounts ![1, 2, 0, 14] 5 ST0.active.card t = R_sl := by rw [hact]
  have hb := T3k.toAttainsFewnomialBound
  rw [hR_eq] at hb
  -- Show `iterLiftCounts 1 R_sl ⟨3 + t, _⟩ = C(k + 3, 3) + (2 * k - 9)`
  let R_k : Fin (k + 1) → ℕ := fun l => R_sl ⟨l.val, by omega⟩
  have hval_eq : iterLiftCounts 1 R_sl ⟨3 + t, Nat.lt_succ_self _⟩ =
      iterLiftCounts 1 R_k ⟨k, Nat.lt_succ_self k⟩ := by
    rw [iterLiftCounts_eq_sum 1 (by omega), iterLiftCounts_eq_sum 1 (by omega)]
    refine Finset.sum_nbij (fun j : Fin (3 + t + 1) => (⟨j.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro j _; simp; omega
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, by simp; omega, Fin.ext rfl⟩
    · intro j _; simp [R_k, hkt]
  have hRk_val : ∀ j : Fin (k + 1),
      R_k j = if j.val = 0 then 1
              else if j.val = 1 then 2
              else if j.val = 2 then 0
              else if j.val = 3 then 14
              else Nat.choose (2 + j.val) 2 + 2 := fun j =>
    iterSliceCounts14_apply t ⟨j.val, by omega⟩
  have hbihan : Nat.choose (k + 3) 3 =
      iterLiftCounts 1 (fun l : Fin (k + 1) => Nat.choose (2 + l.val) 2) ⟨k, Nat.lt_succ_self k⟩ := by
    have h := iterLiftCounts_choose 2 k 1 ⟨k, Nat.lt_succ_self k⟩
    rw [show 2 + 1 + k = k + 3 by omega, show 2 + 1 = 3 by omega] at h
    exact h.symm
  have hsum_eq : iterLiftCounts 1 R_k ⟨k, Nat.lt_succ_self k⟩ = Nat.choose (k + 3) 3 + (2 * k - 9) := by
    rw [hbihan, iterLiftCounts_eq_sum 1 (by omega), iterLiftCounts_eq_sum 1 (by omega)]
    have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ k) = Finset.univ := by
      ext j; simp; omega
    rw [hfilt]
    simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one]
    have hsplit : ∀ f : Fin (k + 1) → ℕ,
        ∑ j : Fin (k + 1), f j =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), f j := by
      intro f
      have hpart : (Finset.univ : Finset (Fin (k + 1))) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩ (insert ⟨3, by omega⟩
            (Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val))))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    rw [hsplit, hsplit]
    have hR0 : R_k ⟨0, by omega⟩ = 1 := hRk_val ⟨0, by omega⟩
    have hR1 : R_k ⟨1, by omega⟩ = 2 := hRk_val ⟨1, by omega⟩
    have hR2 : R_k ⟨2, by omega⟩ = 0 := hRk_val ⟨2, by omega⟩
    have hR3 : R_k ⟨3, by omega⟩ = 14 := hRk_val ⟨3, by omega⟩
    have hB0 : Nat.choose (2 + 0) 2 = 1 := by decide
    have hB1 : Nat.choose (2 + 1) 2 = 3 := by decide
    have hB2 : Nat.choose (2 + 2) 2 = 6 := by decide
    have hB3 : Nat.choose (2 + 3) 2 = 10 := by decide
    simp only [hR0, hR1, hR2, hR3, hB0, hB1, hB2, hB3]
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), R_k j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), Nat.choose (2 + j.val) 2) +
        2 * (k - 3) := by
      have hcongr :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), R_k j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), (Nat.choose (2 + j.val) 2 + 2) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj4 : 4 ≤ j.val := (Finset.mem_filter.mp hj).2
        rw [hRk_val j]
        simp only [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
          show j.val ≠ 2 by omega, show j.val ≠ 3 by omega, ↓reduceIte]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val)).card = k - 3 := by
        have hbij : (Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val)).card =
            (Finset.range (k - 3)).card := by
          refine Finset.card_bij (fun j _ => j.val - 4) ?_ ?_ ?_
          · intro j hj; have := (Finset.mem_filter.mp hj).2; simp; omega
          · intro a ha b hb hab
            have ha4 := (Finset.mem_filter.mp ha).2
            have hb4 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro r hr; have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r + 4, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      rw [hcard]; ring
    rw [htail]; omega
  rw [hval_eq, hsum_eq, hkt] at hb
  exact hb

/-- **NEW 3D RECORD:** `B(3, 5) ≥ 57 > 56 = C(8, 3)`! -/
theorem bound_B35_ge_57 : AttainsFewnomialBound 3 5 57 :=
  (show Nat.choose (5 + 3) 3 + (2 * 5 - 9) = 57 by decide) ▸ bound_B3k_ge_choose_plus 5 (by omega)

/-- **NEW 3D RECORD:** `B(3, 6) ≥ 87 > 84 = C(9, 3)`! -/
theorem bound_B36_ge_87 : AttainsFewnomialBound 3 6 87 :=
  (show Nat.choose (6 + 3) 3 + (2 * 6 - 9) = 87 by decide) ▸ bound_B3k_ge_choose_plus 6 (by omega)

/-- **Complete 3D Coverage (`n = 3`, ALL `k ≥ 2`):**
    `B(3, k) > C(k + 3, 3)` for EVERY codimension `k ≥ 2`! -/
theorem beats_bihan_n3_all_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ R : ℕ, Nat.choose (3 + k) 3 < R ∧ AttainsFewnomialBound 3 k R := by
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨T⟩ := Tower11.tower22_base.iteratedLift 1
    exact ⟨11, by decide, (show iterLiftCounts 1 ![1, 3, 7] ⟨2, by omega⟩ = 11 by decide) ▸ T.toAttainsFewnomialBound⟩
  · by_cases hk3 : k = 3
    · subst hk3
      obtain ⟨T⟩ := Tower11.tower11_base.iteratedLift 1
      exact ⟨22, by decide, (show iterLiftCounts 1 ![1, 3, 7, 11] ⟨3, by omega⟩ = 22 by decide) ▸ T.toAttainsFewnomialBound⟩
    · by_cases hk4 : k = 4
      · subst hk4; exact ⟨36, by decide, WitnessB23Tower.bound_B34_ge_36⟩
      · have hk5 : 5 ≤ k := by omega
        refine ⟨Nat.choose (k + 3) 3 + (2 * k - 9), ?_, bound_B3k_ge_choose_plus k hk5⟩
        rw [show 3 + k = k + 3 by omega]; omega

/-- **Upper Linear Cone Dominance Theorem (`k ≥ 3n`, ALL `n ≥ 2`):**
    For EVERY `n ≥ 2` and EVERY `k ≥ 3 * n`, the fewnomial system bound `B(n, k)` strictly
    exceeds Bihan's lower bound `C(n + k, n)`! -/
theorem beats_bihan_large_k (n k : ℕ) (hn : 2 ≤ n) (hk : 3 * n ≤ k) :
    ∃ R : ℕ, Nat.choose (n + k) n < R ∧ AttainsFewnomialBound n k R := by
  by_cases hn2 : n = 2
  · subst hn2; exact beats_bihan_n2_all_k k (by omega)
  · set m : ℕ := n - 2
    set t : ℕ := k - 3
    have hm1 : 1 ≤ m := by omega
    have hnm : 2 + m = n := by omega
    have hkt : 3 + t = k := by omega
    have hk9 : 9 ≤ k := by omega
    obtain ⟨ST0, hact⟩ := exists_sliceTower_B23_14
    obtain ⟨STk, _⟩ := ST0.iterStep t
    obtain ⟨Tnm⟩ := STk.tower.iteratedLift m
    let R_sl : Fin (3 + t + 1) → ℕ := iterSliceCounts ![1, 2, 0, 14] 5 3 t
    have hR_eq : iterSliceCounts ![1, 2, 0, 14] 5 ST0.active.card t = R_sl := by rw [hact]
    have hbound : AttainsFewnomialBound n k (iterLiftCounts m R_sl ⟨3 + t, Nat.lt_succ_self _⟩) := by
      generalize hR_def : iterLiftCounts m R_sl ⟨3 + t, Nat.lt_succ_self _⟩ = R_val
      have hb := Tnm.toAttainsFewnomialBound
      rw [hR_eq, hR_def, hnm, hkt] at hb
      exact hb
    refine ⟨iterLiftCounts m R_sl ⟨3 + t, Nat.lt_succ_self _⟩, ?_, hbound⟩
    let R_k : Fin (k + 1) → ℕ := fun l => R_sl ⟨l.val, by omega⟩
    have hval_eq : iterLiftCounts m R_sl ⟨3 + t, Nat.lt_succ_self _⟩ =
        iterLiftCounts m R_k ⟨k, Nat.lt_succ_self k⟩ := by
      rw [iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
      refine Finset.sum_nbij (fun j : Fin (3 + t + 1) => (⟨j.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro j _; simp; omega
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _; exact ⟨⟨b.val, by omega⟩, by simp; omega, Fin.ext rfl⟩
      · intro j _; simp [R_k, hkt]
    rw [hval_eq]
    have hbihan : Nat.choose (n + k) n =
        iterLiftCounts m (fun l : Fin (k + 1) => Nat.choose (2 + l.val) 2) ⟨k, Nat.lt_succ_self k⟩ := by
      rw [iterLiftCounts_choose 2 k m ⟨k, Nat.lt_succ_self k⟩, hnm]
    rw [hbihan, iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
    have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ k) = Finset.univ := by
      ext j; simp; omega
    rw [hfilt]
    have hRk_val : ∀ j : Fin (k + 1),
        R_k j = if j.val = 0 then 1
                else if j.val = 1 then 2
                else if j.val = 2 then 0
                else if j.val = 3 then 14
                else Nat.choose (2 + j.val) 2 + 2 := fun j =>
      iterSliceCounts14_apply t ⟨j.val, by omega⟩
    have hsplit : ∀ f : Fin (k + 1) → ℕ,
        ∑ j : Fin (k + 1), f j =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val), f j := by
      intro f
      have hpart : (Finset.univ : Finset (Fin (k + 1))) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩ (insert ⟨3, by omega⟩
            (Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val))))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    rw [hsplit, hsplit]
    have hR0 : R_k ⟨0, by omega⟩ = 1 := hRk_val ⟨0, by omega⟩
    have hR1 : R_k ⟨1, by omega⟩ = 2 := hRk_val ⟨1, by omega⟩
    have hR2 : R_k ⟨2, by omega⟩ = 0 := hRk_val ⟨2, by omega⟩
    have hR3 : R_k ⟨3, by omega⟩ = 14 := hRk_val ⟨3, by omega⟩
    have hB0 : Nat.choose (2 + 0) 2 = 1 := by decide
    have hB1 : Nat.choose (2 + 1) 2 = 3 := by decide
    have hB2 : Nat.choose (2 + 2) 2 = 6 := by decide
    have hB3 : Nat.choose (2 + 3) 2 = 10 := by decide
    simp only [hR0, hR1, hR2, hR3, hB0, hB1, hB2, hB3]
    -- On `j ≥ 4`: `R_k j * w_j = C(2 + j, 2) * w_j + 2 * w_j`, and `j = 3` adds `+4 * w_3 = 2 * w_3 + 2 * w_3`!
    -- So total surplus = `2 * (∑_{j=3}^k w_j) + 2 * w_3 = 2 * C(m + k - 3, k - 3) + 2 * C(m + k - 4, k - 3)`,
    -- while total deficit = `1 * w_1 + 6 * w_2 = C(m + k - 2, k - 1) + 6 * C(m + k - 3, k - 2)`!
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val),
          R_k j * Nat.choose (m - 1 + (k - j.val)) (k - j.val) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val),
          Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - j.val)) (k - j.val)) +
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val),
          Nat.choose (m - 1 + (k - j.val)) (k - j.val)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj4 : 4 ≤ j.val := (Finset.mem_filter.mp hj).2
      rw [hRk_val j]
      simp only [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
        show j.val ≠ 2 by omega, show j.val ≠ 3 by omega, ↓reduceIte]
      ring
    -- Hockey-stick: `w_3 + ∑_{j=4}^k w_j = ∑_{j=3}^k w_j = C(m + k - 3, k - 3)`!
    have hhs :
        Nat.choose (m - 1 + (k - 3)) (k - 3) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val),
          Nat.choose (m - 1 + (k - j.val)) (k - j.val)) =
        Nat.choose (m - 1 + (k - 3) + 1) (k - 3) := by
      have hpart3 :
          Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val) =
          insert ⟨3, by omega⟩ (Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hsum_ins := Finset.sum_insert
        (f := fun j : Fin (k + 1) => Nat.choose (m - 1 + (k - j.val)) (k - j.val))
        (by simp : (⟨3, by omega⟩ : Fin (k + 1)) ∉ Finset.univ.filter (fun j : Fin (k + 1) => 4 ≤ j.val))
      rw [← hpart3] at hsum_ins
      rw [← hsum_ins]
      rw [← hockey_stick (m - 1) (k - 3)]
      refine Finset.sum_nbij (fun j : Fin (k + 1) => k - j.val) ?_ ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        have ha3 := (Finset.mem_filter.mp ha).2
        have hb3 := (Finset.mem_filter.mp hb).2
        have ha_le : a.val ≤ k := Nat.le_of_lt_succ a.isLt
        have hb_le : b.val ≤ k := Nat.le_of_lt_succ b.isLt
        dsimp only at hab; exact Fin.ext (by omega)
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨⟨k - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      · intro j _; rfl
    -- Exact binomial dominance:
    -- `C(m+k-2, k-1) + 6 * C(m+k-3, k-2) < 2 * C(m+k-3, k-3) + 2 * C(m+k-4, k-3)` for all `m ≥ 1, k ≥ 3m + 6`!
    have hbinom_ineq :
        Nat.choose (m - 1 + (k - 1)) (k - 1) + 6 * Nat.choose (m - 1 + (k - 2)) (k - 2) <
        2 * Nat.choose (m - 1 + (k - 3) + 1) (k - 3) + 2 * Nat.choose (m - 1 + (k - 3)) (k - 3) := by
      set C0 := Nat.choose (m + k - 3) (k - 3)
      set C_w3 := Nat.choose (m + k - 4) (k - 3)
      set C_w2 := Nat.choose (m + k - 3) (k - 2)
      set C_w1 := Nat.choose (m + k - 2) (k - 1)
      have heq0 : Nat.choose (m - 1 + (k - 3) + 1) (k - 3) = C0 := by
        simp only [C0, show m - 1 + (k - 3) + 1 = m + k - 3 by omega]
      have heq3 : Nat.choose (m - 1 + (k - 3)) (k - 3) = C_w3 := by
        simp only [C_w3, show m - 1 + (k - 3) = m + k - 4 by omega]
      have heq2 : Nat.choose (m - 1 + (k - 2)) (k - 2) = C_w2 := by
        simp only [C_w2, show m - 1 + (k - 2) = m + k - 3 by omega]
      have heq1 : Nat.choose (m - 1 + (k - 1)) (k - 1) = C_w1 := by
        simp only [C_w1, show m - 1 + (k - 1) = m + k - 2 by omega]
      rw [heq0, heq3, heq2, heq1]
      -- Three exact ratio identities linking `C_w2, C_w1, C_w3` to `C0`:
      -- (1) `(k - 2) * C_w2 = m * C0`
      have hrel2 : C_w2 * (k - 2) = C0 * m := by
        have h := Nat.choose_succ_right_eq (m + k - 3) (k - 3)
        rw [show (k - 3) + 1 = k - 2 by omega, show m + k - 3 - (k - 3) = m by omega] at h
        exact h
      -- (2) `(k - 1) * C_w1 = (m + k - 2) * C_w2`
      have hrel1 : C_w1 * (k - 1) = (m + k - 2) * C_w2 := by
        have h := Nat.add_one_mul_choose_eq (m + k - 3) (k - 2)
        rw [show m + k - 3 + 1 = m + k - 2 by omega, show k - 2 + 1 = k - 1 by omega] at h
        linarith
      -- (3) `(m + k - 3) * C_w3 = m * C0` (via `C(N, r) = C(N, N - r)`)
      have hrel3 : (m + k - 3) * C_w3 = m * C0 := by
        have h1 : C0 = Nat.choose (m + k - 3) m := by
          simp only [C0]; rw [← Nat.choose_symm (by omega : k - 3 ≤ m + k - 3)]
          congr 1; omega
        have h2 : C_w3 = Nat.choose (m + k - 4) (m - 1) := by
          simp only [C_w3]; rw [← Nat.choose_symm (by omega : k - 3 ≤ m + k - 4)]
          congr 1; omega
        rw [h1, h2]
        have h := Nat.add_one_mul_choose_eq (m + k - 4) (m - 1)
        rw [show m + k - 4 + 1 = m + k - 3 by omega, show m - 1 + 1 = m by omega] at h
        linarith
      have hC0_pos : 0 < C0 := Nat.choose_pos (by omega)
      -- Multiply desired inequality by `D = (m + k - 3) * (k - 1) * (k - 2) > 0`!
      have hD_pos : 0 < (m + k - 3) * (k - 1) * (k - 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hLHS_mul :
          (C_w1 + 6 * C_w2) * ((m + k - 3) * (k - 1) * (k - 2)) =
          ((m + k - 2) + 6 * (k - 1)) * m * (m + k - 3) * C0 := by
        have step1 : C_w1 * (k - 1) * (k - 2) = (m + k - 2) * (C0 * m) := by
          rw [hrel1, mul_assoc, hrel2]
        have step2 : C_w2 * (k - 2) = C0 * m := hrel2
        calc (C_w1 + 6 * C_w2) * ((m + k - 3) * (k - 1) * (k - 2))
            = (m + k - 3) * (C_w1 * (k - 1) * (k - 2)) +
              6 * (m + k - 3) * (k - 1) * (C_w2 * (k - 2)) := by ring
          _ = (m + k - 3) * ((m + k - 2) * (C0 * m)) +
              6 * (m + k - 3) * (k - 1) * (C0 * m) := by rw [step1, step2]
          _ = ((m + k - 2) + 6 * (k - 1)) * m * (m + k - 3) * C0 := by ring
      have hRHS_mul :
          (2 * C0 + 2 * C_w3) * ((m + k - 3) * (k - 1) * (k - 2)) =
          2 * ((m + k - 3) + m) * (k - 1) * (k - 2) * C0 := by
        calc (2 * C0 + 2 * C_w3) * ((m + k - 3) * (k - 1) * (k - 2))
            = 2 * (m + k - 3) * (k - 1) * (k - 2) * C0 +
              2 * ((m + k - 3) * C_w3) * (k - 1) * (k - 2) := by ring
          _ = 2 * (m + k - 3) * (k - 1) * (k - 2) * C0 +
              2 * (m * C0) * (k - 1) * (k - 2) := by rw [hrel3]
          _ = 2 * ((m + k - 3) + m) * (k - 1) * (k - 2) * C0 := by ring
      -- Now prove the pure polynomial inequality for `k = 3 * m + 6 + r` (`r = k - 3 * n`):
      have hpoly :
          ((m + k - 2) + 6 * (k - 1)) * m * (m + k - 3) <
          2 * ((m + k - 3) + m) * (k - 1) * (k - 2) := by
        set r : ℕ := k - 3 * n
        have hk_eq : k = 3 * m + 6 + r := by omega
        have h1 : m + k - 2 = 4 * m + 4 + r := by omega
        have h2 : k - 1 = 3 * m + 5 + r := by omega
        have h3 : m + k - 3 = 4 * m + 3 + r := by omega
        have h4 : k - 2 = 3 * m + 4 + r := by omega
        rw [h1, h2, h3, h4]
        -- Difference is `2m³ + 28m²r + 122m² + 15mr² + 125mr + 260m + 2r³ + 24r² + 94r + 120 > 0`!
        have hdiff :
            ((4 * m + 4 + r) + 6 * (3 * m + 5 + r)) * m * (4 * m + 3 + r) +
              (2 * m ^ 3 + 28 * m ^ 2 * r + 122 * m ^ 2 + 15 * m * r ^ 2 +
                125 * m * r + 260 * m + 2 * r ^ 3 + 24 * r ^ 2 + 94 * r + 120) =
            2 * ((4 * m + 3 + r) + m) * (3 * m + 5 + r) * (3 * m + 4 + r) := by ring
        omega
      have hmul_lt :
          (C_w1 + 6 * C_w2) * ((m + k - 3) * (k - 1) * (k - 2)) <
          (2 * C0 + 2 * C_w3) * ((m + k - 3) * (k - 1) * (k - 2)) := by
        rw [hLHS_mul, hRHS_mul]
        exact Nat.mul_lt_mul_of_pos_right hpoly hC0_pos
      exact lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    rw [htail]
    omega

end WitnessB23_14
end FewnomialElevator
