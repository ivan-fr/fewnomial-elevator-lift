import FewnomialElevator.ExponentialSlice
import FewnomialElevator.Tower11

open scoped BigOperators

namespace FewnomialElevator

/-! # Exponential-Slice Extension of `Tower11.tower22_base` & The Half-Plane `n > k ≥ 2`

Starting from the 5-monomial 2D nested tower `Tower11.tower22_base` with floor counts `[1, 3, 7]`,
we apply:
1. Unimodular `GL₂(ℤ)` coordinate change `(a, b, c, d) = (-1, 1, -8, 7)` (`a*d - b*c = 1`),
2. Invertible row combination `F₁ ↦ F₁ + (101/100) * F₂`,
3. Horizontal log-slice at `v_* = log 1400`, strictly above all 7 roots of floor 2 (`x⁻⁸ y⁷ < 1400`),
   where `F₁_new(exp u, 1400)` is a 5-term exponential sum with 4 strict sign changes across
   `X ∈ {1, 2, 71/25, 3, 4}`. By Rolle–Descartes simplicity (`expSum_simple_of_strictMono_roots`),
   all 4 slice roots are automatically simple, and the upper two (`X > 71/25`) satisfy `F₂ < 0`.

Iterating `ExponentialSlice.SliceTower.step` yields a 2D nested tower at EVERY codimension `k ≥ 2`
with floor counts:
```
  R₀ = 1,  R₁ = 3,  R₂ = 7,  R_j = C(j + 2, 2) - 1  (for all j ≥ 3).
```
Lifting this tower `m = n - 2` times via `NestedTower.iteratedLift` yields exact surplus over
the binomial bound `C(n + k, n)` of Bihan equal to:
```
  C(n + k - 5, k - 2) - C(n + k - 5, k - 3) > 0   ⟺   n > k  (for every k ≥ 2).
```
This sharpens the asymptotic threshold `N₀(k)` from `O(k²)` down to the linear
threshold `N₀(k) = k + 1`, strictly exceeding `C(n + k, n)` on the entire half-plane `n > k ≥ 2`.
-/

namespace Tower22Slice

open ExponentialSlice

/-! ## Section 1: Transformed Tower & Explicit `SliceTower 2 ![1, 3, 7] 4` -/

/-- Transformed 2D nested tower: `GL₂(ℤ)` matrix `[[-1, 1], [-8, 7]]` + row comb `λ = 101/100`. -/
noncomputable def baseTower : NestedTower 2 2 ![1, 3, 7] :=
  rowComb (mapGL2Z Tower11.tower22_base (-1) 1 (-8) 7 (by norm_num)) (101 / 100)

private lemma baseTower_exps_vals :
    baseTower.exps 0 = ![0, 0] ∧
    baseTower.exps 1 = ![4, 0] ∧
    baseTower.exps 2 = ![-247, 36] ∧
    baseTower.exps 3 = ![-289, 36] ∧
    baseTower.exps 4 = ![-28, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext r; fin_cases r <;> rfl)

private lemma baseTower_coeffs0_vals :
    baseTower.coeffs 0 0 = 201 / 100 ∧
    baseTower.coeffs 0 1 = -1 / 100 ∧
    baseTower.coeffs 0 2 = 79 / 10000 ∧
    baseTower.coeffs 0 3 = -20121 / 10000 ∧
    baseTower.coeffs 0 4 = -21389 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [baseTower, rowComb, mapGL2Z, ↓reduceIte, Tower11.tower22_base,
      NestedTower.ofUnshifted, Tower11.towerCoeffs, Tower11.p1, Tower11.c0]; norm_num)

private lemma baseTower_coeffs1_vals :
    baseTower.coeffs 1 0 = 1 ∧
    baseTower.coeffs 1 1 = -1 ∧
    baseTower.coeffs 1 2 = 1 ∧
    baseTower.coeffs 1 3 = -1 ∧
    baseTower.coeffs 1 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [baseTower, rowComb, mapGL2Z, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Tower11.tower22_base, NestedTower.ofUnshifted, Tower11.towerCoeffs]; try norm_num)

/-- Slice exponents `a : Fin 5 → ℝ` for `F₁(exp u, 1400)`. -/
def sliceA : Fin 5 → ℝ := ![0, 4, -247, -289, -28]

/-- Slice coefficients `c : Fin 5 → ℝ` for `F₁(exp u, 1400)`. -/
noncomputable def sliceC : Fin 5 → ℝ :=
  ![201 / 100, -1 / 100, (79 / 10000) * (1400 : ℝ) ^ (36 : ℕ),
    (-20121 / 10000) * (1400 : ℝ) ^ (36 : ℕ), (-21389 / 10000) * (1400 : ℝ) ^ (4 : ℕ)]

private lemma sliceA_inj : Function.Injective sliceA := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sliceA] at h ⊢ <;> norm_num at h

private lemma sliceC_ne : ∀ j : Fin 5, sliceC j ≠ 0 := by
  intro j; fin_cases j <;> simp [sliceC] <;> norm_num

private lemma exp_zpow_log {X : ℝ} (hX : 0 < X) (n : ℤ) :
    Real.exp ((n : ℝ) * Real.log X) = X ^ n := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hX, Real.rpow_intCast]

private lemma exp_nat_log {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log X) = X ^ n := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hX, Real.rpow_natCast]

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

private lemma sliceA_vals :
    sliceA 0 = 0 ∧ sliceA 1 = 4 ∧ sliceA 2 = -247 ∧ sliceA 3 = -289 ∧ sliceA 4 = -28 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma sliceC_vals :
    sliceC 0 = 201 / 100 ∧
    sliceC 1 = -1 / 100 ∧
    sliceC 2 = (79 / 10000) * (1400 : ℝ) ^ (36 : ℕ) ∧
    sliceC 3 = (-20121 / 10000) * (1400 : ℝ) ^ (36 : ℕ) ∧
    sliceC 4 = (-21389 / 10000) * (1400 : ℝ) ^ (4 : ℕ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma evalTop_slice_eq_expSum (u : ℝ) :
    evalTop baseTower.exps baseTower.coeffs 0 ![u, Real.log 1400] = expSum sliceA sliceC u := by
  have ⟨he0, he1, he2, he3, he4⟩ := baseTower_exps_vals
  have ⟨hc0, hc1, hc2, hc3, hc4⟩ := baseTower_coeffs0_vals
  have ⟨ha0, ha1, ha2, ha3, ha4⟩ := sliceA_vals
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := sliceC_vals
  unfold evalTop expSum
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  rw [he0, he1, he2, he3, he4, hc0, hc1, hc2, hc3, hc4, ha0, ha1, ha2, ha3, ha4, hs0, hs1, hs2, hs3, hs4]
  simp only [expDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, zero_add]
  have h1400 : (0 : ℝ) < 1400 := by norm_num
  have h36 : Real.exp (36 * Real.log 1400) = (1400 : ℝ) ^ (36 : ℕ) := exp_nat_log h1400 36
  have h4 : Real.exp (4 * Real.log 1400) = (1400 : ℝ) ^ (4 : ℕ) := exp_nat_log h1400 4
  rw [Real.exp_add, Real.exp_add, Real.exp_add, h36, h4]
  ring

private lemma jacTop_slice_eq_expSum_deriv (u : ℝ) :
    jacTop baseTower.exps baseTower.coeffs ![u, Real.log 1400] 0 0 =
      ∑ j : Fin 5, sliceC j * sliceA j * Real.exp (sliceA j * u) := by
  have ⟨he0, he1, he2, he3, he4⟩ := baseTower_exps_vals
  have ⟨hc0, hc1, hc2, hc3, hc4⟩ := baseTower_coeffs0_vals
  have ⟨ha0, ha1, ha2, ha3, ha4⟩ := sliceA_vals
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := sliceC_vals
  unfold jacTop
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  rw [he0, he1, he2, he3, he4, hc0, hc1, hc2, hc3, hc4, ha0, ha1, ha2, ha3, ha4, hs0, hs1, hs2, hs3, hs4]
  simp only [expDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, zero_add]
  have h1400 : (0 : ℝ) < 1400 := by norm_num
  have h36 : Real.exp (36 * Real.log 1400) = (1400 : ℝ) ^ (36 : ℕ) := exp_nat_log h1400 36
  have h4 : Real.exp (4 * Real.log 1400) = (1400 : ℝ) ^ (4 : ℕ) := exp_nat_log h1400 4
  rw [Real.exp_add, Real.exp_add, Real.exp_add, h36, h4]
  ring

private lemma evalTop_f2_slice_eq (u : ℝ) :
    evalTop baseTower.exps baseTower.coeffs 1 ![u, Real.log 1400] =
      1 - (Real.exp u) ^ (4 : ℕ) +
      (1400 : ℝ) ^ (36 : ℕ) * (Real.exp u) ^ (-247 : ℤ) -
      (1400 : ℝ) ^ (36 : ℕ) * (Real.exp u) ^ (-289 : ℤ) := by
  have ⟨he0, he1, he2, he3, he4⟩ := baseTower_exps_vals
  have ⟨hd0, hd1, hd2, hd3, hd4⟩ := baseTower_coeffs1_vals
  unfold evalTop
  rw [Fin.sum_univ_five]
  rw [he0, he1, he2, he3, he4, hd0, hd1, hd2, hd3, hd4]
  simp only [expDot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, zero_add, one_mul, neg_one_mul]
  have h1400 : (0 : ℝ) < 1400 := by norm_num
  have h36 : Real.exp (36 * Real.log 1400) = (1400 : ℝ) ^ (36 : ℕ) := exp_nat_log h1400 36
  have hXpos : 0 < Real.exp u := Real.exp_pos u
  have hx4 : Real.exp (4 * u) = (Real.exp u) ^ (4 : ℕ) := by
    simpa using (Real.exp_nat_mul u 4)
  have hx247 : Real.exp (-247 * u) = (Real.exp u) ^ (-247 : ℤ) := by
    have := exp_zpow_log hXpos (-247); simpa [Real.log_exp] using this
  have hx289 : Real.exp (-289 * u) = (Real.exp u) ^ (-289 : ℤ) := by
    have := exp_zpow_log hXpos (-289); simpa [Real.log_exp] using this
  rw [Real.exp_zero, Real.exp_add, Real.exp_add, h36, hx4]
  have hx247' : Real.exp (-(247 * u)) = (Real.exp u) ^ (-247 : ℤ) := by
    simpa [neg_mul] using hx247
  have hx289' : Real.exp (-(289 * u)) = (Real.exp u) ^ (-289 : ℤ) := by
    simpa [neg_mul] using hx289
  rw [show -247 * u = -(247 * u) by ring, show -289 * u = -(289 * u) by ring, hx247', hx289']
  ring

private lemma expSum_at_log {X : ℝ} (hX : 0 < X) :
    expSum sliceA sliceC (Real.log X) =
      201 / 100 - (1 / 100) * X ^ (4 : ℕ) +
      (79 / 10000) * (1400 : ℝ) ^ (36 : ℕ) * X ^ (-247 : ℤ) -
      (20121 / 10000) * (1400 : ℝ) ^ (36 : ℕ) * X ^ (-289 : ℤ) -
      (21389 / 10000) * (1400 : ℝ) ^ (4 : ℕ) * X ^ (-28 : ℤ) := by
  have ⟨ha0, ha1, ha2, ha3, ha4⟩ := sliceA_vals
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := sliceC_vals
  unfold expSum
  rw [Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha4, hs0, hs1, hs2, hs3, hs4]
  simp only [zero_mul, Real.exp_zero]
  have h4 : Real.exp (4 * Real.log X) = X ^ (4 : ℕ) := exp_nat_log hX 4
  have h247 : Real.exp (-247 * Real.log X) = X ^ (-247 : ℤ) := by
    simpa using exp_zpow_log hX (-247)
  have h289 : Real.exp (-289 * Real.log X) = X ^ (-289 : ℤ) := by
    simpa using exp_zpow_log hX (-289)
  have h28 : Real.exp (-28 * Real.log X) = X ^ (-28 : ℤ) := by
    simpa using exp_zpow_log hX (-28)
  rw [h4, h247, h289, h28]
  ring

private lemma pow_cancel_252 {x : ℝ} (hx : x ≠ 0) :
    (x ^ (252 : ℕ))⁻¹ * x ^ (5 : ℕ) = x ^ (-247 : ℤ) := by
  rw [show (-247 : ℤ) = -((247 : ℕ) : ℤ) by rfl, zpow_neg_nat,
      show (252 : ℕ) = 247 + 5 by rfl, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 5 hx), mul_one]

/-- Fast 14th-power bound: `1400^36 * (71/25)^(-247) < 25`. -/
private lemma bound_1400_71_25 :
    (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-247 : ℤ) < 25 := by
  have hbase : (1400 : ℝ) ^ (2 : ℕ) / (71 / 25 : ℝ) ^ (14 : ℕ) ≤ 89 / 100 := by norm_num
  have hpow18 : ((1400 : ℝ) ^ (2 : ℕ) / (71 / 25 : ℝ) ^ (14 : ℕ)) ^ (18 : ℕ) ≤ (89 / 100 : ℝ) ^ (18 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hbase 18
  have hid : (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-247 : ℤ) =
      ((1400 : ℝ) ^ (2 : ℕ) / (71 / 25 : ℝ) ^ (14 : ℕ)) ^ (18 : ℕ) * (71 / 25 : ℝ) ^ (5 : ℕ) := by
    rw [div_pow, ← pow_mul, ← pow_mul, show 2 * 18 = 36 by rfl, show 14 * 18 = 252 by rfl]
    rw [div_eq_mul_inv (a := (1400 : ℝ) ^ (36 : ℕ)), mul_assoc, pow_cancel_252 (by norm_num)]
  rw [hid]
  have hnum : (89 / 100 : ℝ) ^ (18 : ℕ) * (71 / 25 : ℝ) ^ (5 : ℕ) < 25 := by norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow18 (by positivity)) hnum

set_option maxRecDepth 2000 in
/-- Sign evaluation at the 5 clean rationals `X = 1, 2, 71/25, 3, 4` (using only low powers!). -/
private lemma slice_signs :
    expSum sliceA sliceC (Real.log 1) < 0 ∧
    0 < expSum sliceA sliceC (Real.log 2) ∧
    expSum sliceA sliceC (Real.log (71 / 25)) < 0 ∧
    0 < expSum sliceA sliceC (Real.log 3) ∧
    expSum sliceA sliceC (Real.log 4) < 0 := by
  have h1400_36_pos : (0 : ℝ) < (1400 : ℝ) ^ (36 : ℕ) := pow_pos (by norm_num) 36
  have h1400_4_pos : (0 : ℝ) < (1400 : ℝ) ^ (4 : ℕ) := pow_pos (by norm_num) 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [expSum_at_log (by norm_num)]
    have h1 : (1 : ℝ) ^ (4 : ℕ) = 1 := one_pow 4
    have h2 : (1 : ℝ) ^ (-247 : ℤ) = 1 := one_zpow (-247)
    have h3 : (1 : ℝ) ^ (-289 : ℤ) = 1 := one_zpow (-289)
    have h4 : (1 : ℝ) ^ (-28 : ℤ) = 1 := one_zpow (-28)
    rw [h1, h2, h3, h4]
    have h1400_big : (10 : ℝ) < (1400 : ℝ) ^ (36 : ℕ) :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 1 ≤ 36 by omega))
    generalize (1400 : ℝ) ^ (36 : ℕ) = A at h1400_big h1400_36_pos ⊢
    generalize (1400 : ℝ) ^ (4 : ℕ) = B at h1400_4_pos ⊢
    linarith
  · rw [expSum_at_log (by norm_num)]
    have hfact : (79 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) -
        (20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-289 : ℤ) =
        ((79 / 10000 : ℝ) - (20121 / 10000 : ℝ) * (2 : ℝ) ^ (-42 : ℤ)) *
          ((1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ)) := by
      have h289 : (2 : ℝ) ^ (-289 : ℤ) = (2 : ℝ) ^ (-42 : ℤ) * (2 : ℝ) ^ (-247 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [h289]; ring
    have hcoeff : (1 / 1000 : ℝ) ≤ (79 / 10000 : ℝ) - (20121 / 10000 : ℝ) * (2 : ℝ) ^ (-42 : ℤ) := by
      norm_num
    have hbig : (10 : ℝ) ^ (18 : ℕ) ≤ (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) := by
      have hid : (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) =
          ((1400 : ℝ) / (2 : ℝ) ^ (7 : ℕ)) ^ (36 : ℕ) * (2 : ℝ) ^ (5 : ℕ) := by
        rw [div_pow, ← pow_mul, show 7 * 36 = 252 by rfl, div_eq_mul_inv, mul_assoc,
          pow_cancel_252 (by norm_num)]
      rw [hid]
      have h10 : (10 : ℝ) ≤ (1400 : ℝ) / (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have hp : (10 : ℝ) ^ (18 : ℕ) ≤ ((1400 : ℝ) / (2 : ℝ) ^ (7 : ℕ)) ^ (36 : ℕ) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (show 18 ≤ 36 by omega))
          (pow_le_pow_left₀ (by norm_num) h10 36)
      have h32 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have hpos10 : (0 : ℝ) ≤ (10 : ℝ) ^ (18 : ℕ) := by norm_num
      calc (10 : ℝ) ^ (18 : ℕ) = (10 : ℝ) ^ (18 : ℕ) * 1 := (mul_one _).symm
        _ ≤ ((1400 : ℝ) / (2 : ℝ) ^ (7 : ℕ)) ^ (36 : ℕ) * (2 : ℝ) ^ (5 : ℕ) :=
            mul_le_mul hp h32 zero_le_one (le_trans hpos10 hp)
    have hT : (1000000 : ℝ) <
        (79 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) -
        (20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-289 : ℤ) := by
      rw [hfact]
      have h1 : (1000000 : ℝ) < (1 / 1000 : ℝ) * (10 : ℝ) ^ (18 : ℕ) := by norm_num
      exact lt_of_lt_of_le h1 (mul_le_mul hcoeff hbig (by norm_num) (by norm_num))
    have hrest : (21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (-28 : ℤ) < 100000 := by
      norm_num
    have hpow24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
    rw [hpow24]
    have hsub : 201 / 100 - 1 / 100 * 16 +
        79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) -
        20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-289 : ℤ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (-28 : ℤ) =
        (201 / 100 - 1 / 100 * 16) +
        (79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) -
         20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-289 : ℤ)) -
        (21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (-28 : ℤ)) := by ring
    rw [hsub]
    generalize (79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-247 : ℤ) -
        20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (2 : ℝ) ^ (-289 : ℤ)) = T at hT ⊢
    generalize (21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (-28 : ℤ)) = R at hrest ⊢
    clear h1400_36_pos h1400_4_pos hfact hcoeff hbig hpow24 hsub
    linarith
  · rw [expSum_at_log (by norm_num)]
    have hb := bound_1400_71_25
    have h289 : (0 : ℝ) < (20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-289 : ℤ) :=
      mul_pos (mul_pos (by norm_num) h1400_36_pos) (zpow_pos (by norm_num) (-289))
    have hnum : 201 / 100 - (1 / 100 : ℝ) * (71 / 25 : ℝ) ^ (4 : ℕ) + (79 / 10000 : ℝ) * 25 -
        (21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (71 / 25 : ℝ) ^ (-28 : ℤ) < 0 := by norm_num
    have hrew : 201 / 100 - 1 / 100 * (71 / 25 : ℝ) ^ (4 : ℕ) +
        79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-247 : ℤ) -
        20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-289 : ℤ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (71 / 25 : ℝ) ^ (-28 : ℤ) =
        (201 / 100 - 1 / 100 * (71 / 25 : ℝ) ^ (4 : ℕ) -
         21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (71 / 25 : ℝ) ^ (-28 : ℤ)) +
        (79 / 10000 : ℝ) * ((1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-247 : ℤ)) -
        ((20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-289 : ℤ)) := by ring
    rw [hrew]
    have hnum' : (201 / 100 - 1 / 100 * (71 / 25 : ℝ) ^ (4 : ℕ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (71 / 25 : ℝ) ^ (-28 : ℤ)) + (79 / 10000 : ℝ) * 25 < 0 := by
      linarith
    generalize ((1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-247 : ℤ)) = A at hb ⊢
    generalize ((20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (71 / 25 : ℝ) ^ (-289 : ℤ)) = B at h289 ⊢
    generalize (201 / 100 - 1 / 100 * (71 / 25 : ℝ) ^ (4 : ℕ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (71 / 25 : ℝ) ^ (-28 : ℤ)) = C at hnum' ⊢
    clear h1400_36_pos h1400_4_pos hnum hrew
    linarith
  · rw [expSum_at_log (by norm_num)]
    have h3 : (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ) < 1 / 100 := by
      have hbase : (1400 : ℝ) ^ (2 : ℕ) / (3 : ℝ) ^ (14 : ℕ) ≤ 1 / 2 := by norm_num
      have hpow18 : ((1400 : ℝ) ^ (2 : ℕ) / (3 : ℝ) ^ (14 : ℕ)) ^ (18 : ℕ) ≤ (1 / 2 : ℝ) ^ (18 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hbase 18
      have hid : (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ) =
          ((1400 : ℝ) ^ (2 : ℕ) / (3 : ℝ) ^ (14 : ℕ)) ^ (18 : ℕ) * (3 : ℝ) ^ (5 : ℕ) := by
        rw [div_pow, ← pow_mul, ← pow_mul, show 2 * 18 = 36 by rfl, show 14 * 18 = 252 by rfl,
          div_eq_mul_inv, mul_assoc, pow_cancel_252 (by norm_num)]
      rw [hid]
      have hnum : (1 / 2 : ℝ) ^ (18 : ℕ) * (3 : ℝ) ^ (5 : ℕ) < 1 / 100 := by norm_num
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow18 (by positivity)) hnum
    have h3_289 : (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-289 : ℤ) < 1 / 100 := by
      have hle : (3 : ℝ) ^ (-289 : ℤ) ≤ (3 : ℝ) ^ (-247 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt h1400_36_pos)) h3
    have hpos : (0 : ℝ) < (79 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ) :=
      mul_pos (mul_pos (by norm_num) h1400_36_pos) (zpow_pos (by norm_num) (-247))
    have hnum : 0 < 201 / 100 - (1 / 100 : ℝ) * (3 : ℝ) ^ (4 : ℕ) - (20121 / 10000 : ℝ) * (1 / 100) -
        (21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (-28 : ℤ) := by norm_num
    have hrew : 201 / 100 - 1 / 100 * (3 : ℝ) ^ (4 : ℕ) +
        79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ) -
        20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-289 : ℤ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (-28 : ℤ) =
        (201 / 100 - 1 / 100 * (3 : ℝ) ^ (4 : ℕ) -
         21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (-28 : ℤ)) +
        ((79 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ)) -
        (20121 / 10000 : ℝ) * ((1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-289 : ℤ)) := by ring
    rw [hrew]
    have hnum' : 0 < (201 / 100 - 1 / 100 * (3 : ℝ) ^ (4 : ℕ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (-28 : ℤ)) - (20121 / 10000 : ℝ) * (1 / 100) := by
      linarith
    generalize ((79 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-247 : ℤ)) = A at hpos ⊢
    generalize ((1400 : ℝ) ^ (36 : ℕ) * (3 : ℝ) ^ (-289 : ℤ)) = B at h3_289 ⊢
    generalize (201 / 100 - 1 / 100 * (3 : ℝ) ^ (4 : ℕ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (-28 : ℤ)) = C at hnum' ⊢
    clear h1400_36_pos h1400_4_pos h3 hnum hrew
    linarith
  · rw [expSum_at_log (by norm_num)]
    have hle : (4 : ℝ) ^ (-247 : ℤ) ≤ (71 / 25 : ℝ) ^ (-247 : ℤ) :=
      zpow_neg_le_of_le (by norm_num) (by norm_num) 247
    have h4_247 : (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-247 : ℤ) < 25 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt h1400_36_pos)) bound_1400_71_25
    have h289 : (0 : ℝ) < (20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-289 : ℤ) :=
      mul_pos (mul_pos (by norm_num) h1400_36_pos) (zpow_pos (by norm_num) (-289))
    have h28 : (0 : ℝ) < (21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (4 : ℝ) ^ (-28 : ℤ) :=
      mul_pos (mul_pos (by norm_num) h1400_4_pos) (zpow_pos (by norm_num) (-28))
    have hnum : 201 / 100 - (1 / 100 : ℝ) * (4 : ℝ) ^ (4 : ℕ) + (79 / 10000 : ℝ) * 25 < 0 := by norm_num
    have hrew : 201 / 100 - 1 / 100 * (4 : ℝ) ^ (4 : ℕ) +
        79 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-247 : ℤ) -
        20121 / 10000 * (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-289 : ℤ) -
        21389 / 10000 * (1400 : ℝ) ^ (4 : ℕ) * (4 : ℝ) ^ (-28 : ℤ) =
        201 / 100 - 1 / 100 * (4 : ℝ) ^ (4 : ℕ) +
        (79 / 10000 : ℝ) * ((1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-247 : ℤ)) -
        ((20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-289 : ℤ)) -
        ((21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (4 : ℝ) ^ (-28 : ℤ)) := by ring
    rw [hrew]
    generalize ((1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-247 : ℤ)) = A at h4_247 ⊢
    generalize ((20121 / 10000 : ℝ) * (1400 : ℝ) ^ (36 : ℕ) * (4 : ℝ) ^ (-289 : ℤ)) = B at h289 ⊢
    generalize ((21389 / 10000 : ℝ) * (1400 : ℝ) ^ (4 : ℕ) * (4 : ℝ) ^ (-28 : ℤ)) = D at h28 ⊢
    clear h1400_36_pos h1400_4_pos hle hrew
    linarith

set_option maxRecDepth 2000 in
/-- On the entire half-line `X > 71/25`, `F₂(X, 1400) < 0`! -/
private lemma f2_neg_of_gt {u : ℝ} (hu : Real.log (71 / 25) < u) :
    evalTop baseTower.exps baseTower.coeffs 1 ![u, Real.log 1400] < 0 := by
  rw [evalTop_f2_slice_eq]
  set X := Real.exp u
  have hX_gt : (71 : ℝ) / 25 < X := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 71 / 25)]
    exact Real.exp_lt_exp.mpr hu
  have hX0 : 0 < X := by linarith
  have h4 : (71 / 25 : ℝ) ^ (4 : ℕ) < X ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hX_gt (by norm_num) (by norm_num)
  have h247 : X ^ (-247 : ℤ) < (71 / 25 : ℝ) ^ (-247 : ℤ) :=
    zpow_neg_lt_of_lt (by norm_num) hX_gt 247 (by decide)
  have h1400_36_pos : (0 : ℝ) < (1400 : ℝ) ^ (36 : ℕ) := pow_pos (by norm_num) 36
  have h289_pos : 0 < (1400 : ℝ) ^ (36 : ℕ) * X ^ (-289 : ℤ) :=
    mul_pos h1400_36_pos (zpow_pos hX0 (-289))
  have hbound : (1400 : ℝ) ^ (36 : ℕ) * X ^ (-247 : ℤ) < 25 :=
    lt_trans (mul_lt_mul_of_pos_left h247 h1400_36_pos) bound_1400_71_25
  have hnum : 1 - (71 / 25 : ℝ) ^ (4 : ℕ) + 25 < 0 := by norm_num
  generalize ((1400 : ℝ) ^ (36 : ℕ) * X ^ (-247 : ℤ)) = T1 at hbound ⊢
  generalize ((1400 : ℝ) ^ (36 : ℕ) * X ^ (-289 : ℤ)) = T2 at h289_pos ⊢
  clear h247 h1400_36_pos
  linarith

/-- Existence of a `SliceTower 2 ![1, 3, 7] 4` built on `baseTower` with `active.card = 2`. -/
theorem exists_sliceTower22 :
    ∃ ST : SliceTower 2 ![1, 3, 7] 4, ST.active.card = 2 := by
  -- 1) Extract the 4 strictly increasing slice roots via IVT
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := slice_signs
  have hcont : Continuous (expSum sliceA sliceC) :=
    continuous_finset_sum _ (fun j _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hl01 : Real.log 1 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl12 : Real.log 2 < Real.log (71 / 25) := Real.log_lt_log (by norm_num) (by norm_num)
  have hl23 : Real.log (71 / 25) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨u0, hu0, hz0⟩ := intermediate_value_Ioo (le_of_lt hl01) hcont.continuousOn ⟨hs0, hs1⟩
  obtain ⟨u1, hu1, hz1⟩ := intermediate_value_Ioo' (le_of_lt hl12) hcont.continuousOn ⟨hs2, hs1⟩
  obtain ⟨u2, hu2, hz2⟩ := intermediate_value_Ioo (le_of_lt hl23) hcont.continuousOn ⟨hs2, hs3⟩
  obtain ⟨u3, hu3, hz3⟩ := intermediate_value_Ioo' (le_of_lt hl34) hcont.continuousOn ⟨hs4, hs3⟩
  let u_s : Fin 4 → ℝ := ![u0, u1, u2, u3]
  have hu_mono : StrictMono u_s := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp [u_s]
    · exact lt_trans hu0.2 hu1.1
    · exact lt_trans hu1.2 hu2.1
    · exact lt_trans hu2.2 hu3.1
  have hu_zero : ∀ q : Fin 4, expSum sliceA sliceC (u_s q) = 0 := fun q => by
    match q with
    | ⟨0, _⟩ => exact hz0
    | ⟨1, _⟩ => exact hz1
    | ⟨2, _⟩ => exact hz2
    | ⟨3, _⟩ => exact hz3
  have hu_simple := expSum_simple_of_strictMono_roots sliceA sliceC sliceA_inj sliceC_ne u_s hu_mono hu_zero
  -- 2) Pull the 7 top-floor roots of `tower22_base` through `mapGL2Z` + `rowComb`!
  obtain ⟨roots0, hroots0_inj, hroots0_valid, hroots0_yb⟩ := Tower11.tower22_base_top_roots_ybound
  let top_r : Fin 7 → (Fin 2 → ℝ) := fun q =>
    gl2zLog (-1) 1 (-8) 7 (fun i => Real.log (roots0 q i))
  have hdet : (-1 : ℤ) * 7 - 1 * (-8) = 1 := by norm_num
  have htop_inj : Function.Injective top_r := by
    intro a b h
    have hlog := gl2zLog_inj hdet h
    apply hroots0_inj
    funext i
    exact Real.log_injOn_pos ((hroots0_valid a).1 i) ((hroots0_valid b).1 i) (congrFun hlog i)
  have htop_valid : ∀ q : Fin 7,
      IsNondegenPosLaurentRoot (towerPrefixSys baseTower.exps baseTower.coeffs ⟨2, Nat.lt_succ_self 2⟩)
        (expVec (top_r q)) := by
    intro q
    -- Exact same invariance as `mapGL2Z` + `rowComb`!
    set w0 : Fin 2 → ℝ := fun i => Real.log (roots0 q i)
    have hroot_eq : expVec w0 = roots0 q := by
      funext i; exact Real.exp_log ((hroots0_valid q).1 i)
    have hmono_eq : ∀ j : Fin 5,
        evalLaurentMono (baseTower.exps j) (expVec (top_r q)) =
          evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) := by
      intro j
      change evalLaurentMono (gl2zExp (-1) 1 (-8) 7 (Tower11.tower22_base.exps j))
        (expVec (gl2zLog (-1) 1 (-8) 7 w0)) = _
      rw [evalLaurentMono_expVec_eq, expDot_gl2z hdet, ← evalLaurentMono_expVec_eq, hroot_eq]
    refine ⟨fun _ => Real.exp_pos _, ?_, ?_⟩
    · intro i
      unfold towerPrefixSys
      rw [evalLaurent_indexedLaurentPoly _ baseTower.exps_inj]
      have h0 := (hroots0_valid q).2.1 0
      have h1 := (hroots0_valid q).2.1 1
      unfold towerPrefixSys at h0 h1
      rw [evalLaurent_indexedLaurentPoly _ Tower11.tower22_base.exps_inj] at h0 h1
      fin_cases i
      · simp only [baseTower, rowComb, mapGL2Z, ↓reduceIte]
        have hsum : ∑ j ∈ prefixIdx 2 2 2,
            (Tower11.tower22_base.coeffs 0 j + (101 / 100 : ℝ) * Tower11.tower22_base.coeffs 1 j) *
              evalLaurentMono (baseTower.exps j) (expVec (top_r q)) =
            (∑ j ∈ prefixIdx 2 2 2, Tower11.tower22_base.coeffs 0 j * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q)) +
            (101 / 100 : ℝ) * (∑ j ∈ prefixIdx 2 2 2, Tower11.tower22_base.coeffs 1 j * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by rw [hmono_eq j]; ring)
        change ∑ j ∈ prefixIdx 2 2 2,
            (Tower11.tower22_base.coeffs 0 j + (101 / 100 : ℝ) * Tower11.tower22_base.coeffs 1 j) *
              evalLaurentMono (baseTower.exps j) (expVec (top_r q)) = 0
        rw [hsum, h0, h1]; ring
      · change ∑ j ∈ prefixIdx 2 2 2,
            Tower11.tower22_base.coeffs 1 j * evalLaurentMono (baseTower.exps j) (expVec (top_r q)) = 0
        rw [← h1]
        exact Finset.sum_congr rfl (fun j _ => by rw [hmono_eq j])
    · intro v hv
      let v' : Fin 2 → ℝ := ![(7 : ℝ) * v 0 - (1 : ℝ) * v 1, -(-8 : ℝ) * v 0 + (-1 : ℝ) * v 1]
      have hv1 : ∑ r : Fin 2, logDerivLaurent (towerPrefixSys Tower11.tower22_base.exps Tower11.tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩ 1) r (roots0 q) * v' r = 0 := by
        have hvi := hv 1
        unfold towerPrefixSys at hvi ⊢
        simp_rw [logDerivLaurent_indexedLaurentPoly _ baseTower.exps_inj] at hvi
        simp_rw [logDerivLaurent_indexedLaurentPoly _ Tower11.tower22_base.exps_inj]
        rw [← hvi, Fin.sum_univ_two, Fin.sum_univ_two]
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hmono_eq j]
        change Tower11.tower22_base.coeffs 1 j * (Tower11.tower22_base.exps j 0 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v' 0 +
            Tower11.tower22_base.coeffs 1 j * (Tower11.tower22_base.exps j 1 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v' 1 =
          Tower11.tower22_base.coeffs 1 j * (gl2zExp (-1) 1 (-8) 7 (Tower11.tower22_base.exps j) 0 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v 0 +
            Tower11.tower22_base.coeffs 1 j * (gl2zExp (-1) 1 (-8) 7 (Tower11.tower22_base.exps j) 1 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v 1
        simp only [gl2zExp, v', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
        ring
      have hv0 : ∑ r : Fin 2, logDerivLaurent (towerPrefixSys Tower11.tower22_base.exps Tower11.tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩ 0) r (roots0 q) * v' r = 0 := by
        have hvi := hv 0
        have hv1' := hv1
        unfold towerPrefixSys at hvi hv1' ⊢
        simp_rw [logDerivLaurent_indexedLaurentPoly _ baseTower.exps_inj] at hvi
        simp_rw [logDerivLaurent_indexedLaurentPoly _ Tower11.tower22_base.exps_inj] at hv1' ⊢
        have hcomb :
            ∑ r : Fin 2, (∑ j ∈ prefixIdx 2 2 2, baseTower.coeffs 0 j * (baseTower.exps j r : ℝ) * evalLaurentMono (baseTower.exps j) (expVec (top_r q))) * v r =
            (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 2 2, Tower11.tower22_base.coeffs 0 j * (Tower11.tower22_base.exps j r : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q)) * v' r) +
            (101 / 100 : ℝ) * (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 2 2, Tower11.tower22_base.coeffs 1 j * (Tower11.tower22_base.exps j r : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q)) * v' r) := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, mul_add]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hmono_eq j]
          change (Tower11.tower22_base.coeffs 0 j + (101 / 100 : ℝ) * Tower11.tower22_base.coeffs 1 j) *
              (gl2zExp (-1) 1 (-8) 7 (Tower11.tower22_base.exps j) 0 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v 0 +
            (Tower11.tower22_base.coeffs 0 j + (101 / 100 : ℝ) * Tower11.tower22_base.coeffs 1 j) *
              (gl2zExp (-1) 1 (-8) 7 (Tower11.tower22_base.exps j) 1 : ℝ) * evalLaurentMono (Tower11.tower22_base.exps j) (roots0 q) * v 1 = _
          simp only [gl2zExp, v', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
          ring
        rw [hcomb, hv1'] at hvi
        linarith
      have hv'_zero : v' = 0 := (hroots0_valid q).2.2 v' (fun i => by fin_cases i; exact hv0; exact hv1)
      have h0 : (7 : ℝ) * v 0 - (1 : ℝ) * v 1 = 0 := by have := congrFun hv'_zero 0; simpa [v'] using this
      have h1 : -(-8 : ℝ) * v 0 + (-1 : ℝ) * v 1 = 0 := by have := congrFun hv'_zero 1; simpa [v'] using this
      funext i; fin_cases i
      · change v 0 = 0; linarith
      · change v 1 = 0; linarith
  have htop_above : ∀ q : Fin 7, top_r q 1 < Real.log 1400 := by
    intro q
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 1400)]
    have hx0 := (hroots0_valid q).1 0
    have hy0 := (hroots0_valid q).1 1
    have hexp : Real.exp (top_r q 1) = (roots0 q 0) ^ (-8 : ℤ) * (roots0 q 1) ^ (7 : ℤ) := by
      simp only [top_r, gl2zLog, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat]
      rw [Real.exp_add]
      have h1 := exp_zpow_log hx0 (-8)
      have h2 := exp_zpow_log hy0 7
      simpa using congrArg₂ (· * ·) h1 h2
    rw [hexp]
    exact hroots0_yb q
  have hcard2 : ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin 4)).card = 2 := by decide
  have hu2s : u_s ⟨2, by omega⟩ = u2 := rfl
  have hu3s : u_s ⟨3, by omega⟩ = u3 := rfl
  refine ⟨{
    tower := baseTower
    A_max := 4
    j_lead := 1
    hA_lead := by rw [baseTower_exps_vals.2.1]; rfl
    hA_strict := fun j hj => by
      have ⟨he0, _, he2, he3, he4⟩ := baseTower_exps_vals
      match j with
      | ⟨0, _⟩ => change baseTower.exps 0 0 < 4; rw [he0]; decide
      | ⟨1, _⟩ => exact False.elim (hj rfl)
      | ⟨2, _⟩ => change baseTower.exps 2 0 < 4; rw [he2]; decide
      | ⟨3, _⟩ => change baseTower.exps 3 0 < 4; rw [he3]; decide
      | ⟨4, _⟩ => change baseTower.exps 4 0 < 4; rw [he4]; decide
    hlead_ne := by rw [baseTower_coeffs0_vals.2.1]; norm_num
    top_roots := top_r
    top_roots_inj := htop_inj
    top_roots_valid := htop_valid
    v_star := Real.log 1400
    hv_above := htop_above
    u_slice := u_s
    hu_inj := hu_mono.injective
    hu_root := fun q => by
      rw [evalLaurent_top_eq _ baseTower.exps_inj, evalTop_slice_eq_expSum]
      exact hu_zero q
    hu_deriv := fun q => by
      rw [logDerivLaurent_top_eq _ baseTower.exps_inj, jacTop_slice_eq_expSum_deriv]
      exact hu_simple q
    σ₂ := -1
    hσ₂ := Or.inr rfl
    active := {⟨2, by omega⟩, ⟨3, by omega⟩}
    hu_f2_sgn := fun q hq => by
      rw [evalLaurent_top_eq _ baseTower.exps_inj]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [hu2s]; linarith [f2_neg_of_gt hu2.1]
      · rw [hu3s]; linarith [f2_neg_of_gt (lt_trans hl23 hu3.1)]
  }, hcard2⟩

/-! ## Section 2: Exact Floor Counts `[1, 3, 7, 9, 14, 20, ...]` & The Half-Plane `n > k ≥ 2` -/

/-- Entry formula for `iterSliceCounts ![1, 3, 7] 4 2 t`:
    `0 ↦ 1, 1 ↦ 3, 2 ↦ 7, j ↦ C(j + 2, 2) - 1` for all `3 ≤ j ≤ 2 + t`! -/
lemma iterSliceCounts22_apply :
    ∀ (t : ℕ) (j : Fin (2 + t + 1)),
      iterSliceCounts (![1, 3, 7] : Fin 3 → ℕ) 4 2 t j =
        if j.val = 0 then 1
        else if j.val = 1 then 3
        else if j.val = 2 then 7
        else Nat.choose (2 + j.val) 2 - 1
  | 0, j => by fin_cases j <;> decide
  | 1, j => by fin_cases j <;> decide
  | t + 2, j => by
      rw [iterSliceCounts_succ_succ]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, cast_eq]
        have hih := iterSliceCounts22_apply (t + 1) ⟨2 + t + 1, by omega⟩
        have hval : (⟨2 + t + 1, by omega⟩ : Fin (2 + (t + 1) + 1)).val = 2 + t + 1 := rfl
        rw [hval] at hih
        rw [hih]
        have hch : Nat.choose (2 + (2 + (t + 2))) 2 =
            Nat.choose (2 + (2 + t + 1)) 2 + (4 + t + 1) := by
          have h1 : 2 + (2 + (t + 2)) = (2 + (2 + t + 1)) + 1 := by omega
          rw [h1]
          have h2 := Nat.choose_succ_succ (2 + (2 + t + 1)) 1
          change Nat.choose (2 + (2 + t + 1) + 1) 2 = Nat.choose (2 + (2 + t + 1)) 1 + Nat.choose (2 + (2 + t + 1)) 2 at h2
          rw [Nat.choose_one_right] at h2
          omega
        have hge : 1 ≤ Nat.choose (2 + (2 + t + 1)) 2 := Nat.choose_pos (by omega)
        simp only [show 2 + t + 1 ≠ 0 by omega, show 2 + t + 1 ≠ 1 by omega, show 2 + t + 1 ≠ 2 by omega,
          show 2 + (t + 2) ≠ 0 by omega, show 2 + (t + 2) ≠ 1 by omega, show 2 + (t + 2) ≠ 2 by omega, ↓reduceIte]
        omega
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact iterSliceCounts22_apply (t + 1) j'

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

/-- **Half-Plane Binomial-Excess Theorem (`n > k ≥ 2`)**:
    For every `k ≥ 2` and every `n > k`, the fewnomial lower bound `B(n, k)` strictly exceeds
    the binomial lower bound `C(n + k, n)`.
    (Sharpens the asymptotic threshold from `N₀(k) = O(k²)` to the exact linear threshold `N₀(k) = k + 1`.) -/
theorem exceeds_binomial_n_gt_k (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    ∃ R : ℕ, Nat.choose (n + k) n < R ∧ AttainsFewnomialBound n k R := by
  set t : ℕ := k - 2
  set m : ℕ := n - 2
  have hkt : 2 + t = k := by omega
  have hnm : 2 + m = n := by omega
  have hm1 : 1 ≤ m := by omega
  -- Build the 2D `SliceTower` at codimension `2 + t = k`
  obtain ⟨ST0, hact⟩ := exists_sliceTower22
  obtain ⟨STk, _⟩ := ST0.iterStep t
  -- Lift `m = n - 2` times into dimension `2 + m = n`
  obtain ⟨Tnm⟩ := STk.tower.iteratedLift m
  let R_sl : Fin (2 + t + 1) → ℕ := iterSliceCounts ![1, 3, 7] 4 2 t
  have hR_eq : iterSliceCounts ![1, 3, 7] 4 ST0.active.card t = R_sl := by
    rw [hact]
  have hbound : AttainsFewnomialBound n k (iterLiftCounts m R_sl ⟨2 + t, Nat.lt_succ_self _⟩) := by
    generalize hR_def : iterLiftCounts m R_sl ⟨2 + t, Nat.lt_succ_self _⟩ = R_val
    have hb := Tnm.toAttainsFewnomialBound
    rw [hR_eq, hR_def, hnm, hkt] at hb
    exact hb
  refine ⟨iterLiftCounts m R_sl ⟨2 + t, Nat.lt_succ_self _⟩, ?_, hbound⟩
  -- Rewrite both sides as sums over `Fin (k + 1)` via `iterLiftCounts_eq_sum` and `iterLiftCounts_choose`
  let R_k : Fin (k + 1) → ℕ := fun l => R_sl ⟨l.val, by omega⟩
  have hval_eq : iterLiftCounts m R_sl ⟨2 + t, Nat.lt_succ_self _⟩ =
      iterLiftCounts m R_k ⟨k, Nat.lt_succ_self k⟩ := by
    rw [iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
    refine Finset.sum_nbij (fun j : Fin (2 + t + 1) => (⟨j.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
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
              else if j.val = 1 then 3
              else if j.val = 2 then 7
              else Nat.choose (2 + j.val) 2 - 1 := fun j =>
    iterSliceCounts22_apply t ⟨j.val, by omega⟩
  by_cases hk2 : k = 2
  · subst hk2
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : R_k 0 = 1 := hRk_val 0
    have h1 : R_k 1 = 3 := hRk_val 1
    have h2 : R_k 2 = 7 := hRk_val 2
    have hb0 : Nat.choose (2 + (0 : Fin 3).val) 2 = 1 := by decide
    have hb1 : Nat.choose (2 + (1 : Fin 3).val) 2 = 3 := by decide
    have hb2 : Nat.choose (2 + (2 : Fin 3).val) 2 = 6 := by decide
    rw [h0, h1, h2, hb0, hb1, hb2]
    have hc2 : Nat.choose (m - 1 + (2 - (2 : Fin 3).val)) (2 - (2 : Fin 3).val) = 1 := by simp
    rw [hc2]; omega
  · have hk3 : 3 ≤ k := by omega
    have hsplit_sum : ∀ f : Fin (k + 1) → ℕ,
        ∑ j : Fin (k + 1), f j =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val), f j := by
      intro f
      have hpart : (Finset.univ : Finset (Fin (k + 1))) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
            (Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val)))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    rw [hsplit_sum, hsplit_sum]
    have hR0 : R_k ⟨0, by omega⟩ = 1 := hRk_val ⟨0, by omega⟩
    have hR1 : R_k ⟨1, by omega⟩ = 3 := hRk_val ⟨1, by omega⟩
    have hR2 : R_k ⟨2, by omega⟩ = 7 := hRk_val ⟨2, by omega⟩
    have hB0 : Nat.choose (2 + 0) 2 = 1 := by decide
    have hB1 : Nat.choose (2 + 1) 2 = 3 := by decide
    have hB2 : Nat.choose (2 + 2) 2 = 6 := by decide
    simp only [hR0, hR1, hR2, hB0, hB1, hB2]
    -- On `j ≥ 3`: `R_k j * w_j + w_j = C(2 + j, 2) * w_j`, where `w_j = C(m - 1 + (k - j), k - j)`.
    have htail_rel :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          R_k j * Nat.choose (m - 1 + (k - j.val)) (k - j.val)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          Nat.choose (m - 1 + (k - j.val)) (k - j.val)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - j.val)) (k - j.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj3 : 3 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hne0 : j.val ≠ 0 := by omega
      have hne1 : j.val ≠ 1 := by omega
      have hne2 : j.val ≠ 2 := by omega
      rw [hRk_val j]
      simp only [hne0, hne1, hne2, ↓reduceIte]
      have hge1 : 1 ≤ Nat.choose (2 + j.val) 2 := Nat.choose_pos (by omega)
      have hsub : (Nat.choose (2 + j.val) 2 - 1) + 1 = Nat.choose (2 + j.val) 2 := by omega
      calc (Nat.choose (2 + j.val) 2 - 1) * Nat.choose (m - 1 + (k - j.val)) (k - j.val) +
            Nat.choose (m - 1 + (k - j.val)) (k - j.val)
          = ((Nat.choose (2 + j.val) 2 - 1) + 1) * Nat.choose (m - 1 + (k - j.val)) (k - j.val) := by ring
        _ = _ := by rw [hsub]
    -- Evaluate the deficit sum by hockey-stick: `∑_{j=3}^k C(m-1 + k-j, k-j) = C(m + k - 3, k - 3)`!
    have hdef_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          Nat.choose (m - 1 + (k - j.val)) (k - j.val) =
        Nat.choose (m - 1 + (k - 3) + 1) (k - 3) := by
      rw [← hockey_stick (m - 1) (k - 3)]
      refine Finset.sum_nbij (fun j : Fin (k + 1) => k - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hj3 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        have ha3 := (Finset.mem_filter.mp ha).2
        have hb3 := (Finset.mem_filter.mp hb).2
        have ha_le : a.val ≤ k := Nat.le_of_lt_succ a.isLt
        have hb_le : b.val ≤ k := Nat.le_of_lt_succ b.isLt
        dsimp only at hab
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < k - 3 + 1 := Finset.mem_range.mp hr
        exact ⟨⟨k - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp; omega⟩
      · intro j _; rfl
    -- Now compare `C(m - 1 + (k - 2), k - 2)` vs `C(m - 1 + (k - 3) + 1, k - 3)`!
    -- Both have the EXACT SAME upper index `N = m + k - 3`!
    -- Since `(k - 2) * C(N, k - 2) = (N - (k - 3)) * C(N, k - 3) = m * C(N, k - 3)` and `m > k - 2` (`n > k`)!
    have hstrict : Nat.choose (m - 1 + (k - 3) + 1) (k - 3) <
        Nat.choose (m - 1 + (k - 2)) (k - 2) := by
      have hN : m - 1 + (k - 3) + 1 = m - 1 + (k - 2) := by omega
      rw [hN]
      set N := m - 1 + (k - 2)
      have hmul : Nat.choose N (k - 2) * (k - 2) = Nat.choose N (k - 3) * (N - (k - 3)) := by
        have hk_eq : k - 2 = (k - 3) + 1 := by omega
        rw [hk_eq]
        exact Nat.choose_succ_right_eq N (k - 3)
      have hNm : N - (k - 3) = m := by omega
      have hpos : 0 < Nat.choose N (k - 3) := Nat.choose_pos (by omega)
      have hlt_mul : Nat.choose N (k - 3) * (k - 2) < Nat.choose N (k - 2) * (k - 2) := by
        rw [hmul, hNm]
        exact Nat.mul_lt_mul_of_pos_left (by omega : k - 2 < m) hpos
      exact lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le _)
    omega

end Tower22Slice
end FewnomialElevator
