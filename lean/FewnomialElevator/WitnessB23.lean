import FewnomialElevator.SymmetricReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped BigOperators

namespace FewnomialElevator

/-! # Elementary Symmetric Witness for `B(2, 3) ≥ 13`

We construct an explicit 2-variable, 6-monomial (codimension `k = 6 - 2 - 1 = 3`)
symmetric-antisymmetric Laurent system with exact integer exponents and 7-digit rational
coefficients:
```
  F₁(x, y) = -(872683/400000) + x²⁰ + y²⁰
             - (5016667/5000000)(x⁻⁸⁷ y²³ + x²³ y⁻⁸⁷)
             - (3449251/2500000) x⁻⁴⁰ y⁻⁴⁰ = 0,
  F₂(x, y) = (x²⁰ - y²⁰) + (x⁻⁸⁷ y²³ - x²³ y⁻⁸⁷) = 0.
```
Setting `x = w(u) u^(1/10)`, `y = w(u) u^(-1/10)` for `u > 1`, the equation `F₂ = 0` solves
in closed form to `w(u) = R₁₃(u)^(1/84)`, where
`R₁₃(u) = (u¹¹ - u⁻¹¹) / (u² - u⁻²) = S₁₀(u) / (u + u⁻¹) > 0`
is completely nonsingular at `u = 1`.
Along this 1D curve, `r(u)²⁰ F₁(x(u), y(u)) = G₁₃(u)` (with `r(u) = R₁₃(u)^(1/21)`) has
6 strictly nondegenerate zeros on `u ∈ (1, 3)` (yielding 6 symmetric off-diagonal root pairs),
plus 1 strictly nondegenerate diagonal root `(w_d, w_d)` with `w_d⁴ ∈ (203281/187431, 3/2)`.
This yields `13` distinct nondegenerate positive roots, proving `HasLaurentSystem 2 3 13`
and `AttainsFewnomialBound 2 3 13`.
-/

namespace WitnessB23

/-! ## Section 1: Explicit 6-Monomial Laurent System -/

noncomputable abbrev c0 : ℝ := -(872683 : ℝ) / 400000
noncomputable abbrev p1 : ℝ := -(5016667 : ℝ) / 5000000
noncomputable abbrev p2 : ℝ := -(3449251 : ℝ) / 2500000

def e0 : Fin 2 → ℤ := ![0, 0]
def e1 : Fin 2 → ℤ := ![20, 0]
def e2 : Fin 2 → ℤ := ![0, 20]
def e3 : Fin 2 → ℤ := ![-87, 23]
def e4 : Fin 2 → ℤ := ![23, -87]
def e5 : Fin 2 → ℤ := ![-40, -40]

private lemma e_ne_01 : e0 ≠ e1 := by decide
private lemma e_ne_02 : e0 ≠ e2 := by decide
private lemma e_ne_03 : e0 ≠ e3 := by decide
private lemma e_ne_04 : e0 ≠ e4 := by decide
private lemma e_ne_05 : e0 ≠ e5 := by decide
private lemma e_ne_12 : e1 ≠ e2 := by decide
private lemma e_ne_13 : e1 ≠ e3 := by decide
private lemma e_ne_14 : e1 ≠ e4 := by decide
private lemma e_ne_15 : e1 ≠ e5 := by decide
private lemma e_ne_23 : e2 ≠ e3 := by decide
private lemma e_ne_24 : e2 ≠ e4 := by decide
private lemma e_ne_25 : e2 ≠ e5 := by decide
private lemma e_ne_34 : e3 ≠ e4 := by decide
private lemma e_ne_35 : e3 ≠ e5 := by decide
private lemma e_ne_45 : e4 ≠ e5 := by decide

def supp1 : Finset (Fin 2 → ℤ) := {e0, e1, e2, e3, e4, e5}
def supp2 : Finset (Fin 2 → ℤ) := {e1, e2, e3, e4}

lemma supp1_card_le : supp1.card ≤ 2 + 3 + 1 := by
  unfold supp1
  rw [Finset.card_insert_of_notMem (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_04, e_ne_05]),
      Finset.card_insert_of_notMem (by simp [e_ne_12, e_ne_13, e_ne_14, e_ne_15]),
      Finset.card_insert_of_notMem (by simp [e_ne_23, e_ne_24, e_ne_25]),
      Finset.card_insert_of_notMem (by simp [e_ne_34, e_ne_35]),
      Finset.card_pair e_ne_45]

noncomputable def poly1 : LaurentPoly 2 where
  support := supp1
  coeff := fun α =>
    if α = e0 then c0
    else if α = e1 then 1
    else if α = e2 then 1
    else if α = e3 then p1
    else if α = e4 then p1
    else p2

noncomputable def poly2 : LaurentPoly 2 where
  support := supp2
  coeff := fun α =>
    if α = e1 then 1
    else if α = e2 then -1
    else if α = e3 then 1
    else -1

noncomputable def sysB23 : LaurentSystem 2 :=
  fun i => if i = 0 then poly1 else poly2

/-! ## Section 2: Explicit Evaluation & Log-Jacobian Formulas -/

noncomputable def F1 (x y : ℝ) : ℝ :=
  c0 + x ^ (20 : ℤ) + y ^ (20 : ℤ) +
    p1 * (x ^ (-87 : ℤ) * y ^ (23 : ℤ) + x ^ (23 : ℤ) * y ^ (-87 : ℤ)) +
    p2 * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ))

noncomputable def F2 (x y : ℝ) : ℝ :=
  (x ^ (20 : ℤ) - y ^ (20 : ℤ)) +
    (x ^ (-87 : ℤ) * y ^ (23 : ℤ) - x ^ (23 : ℤ) * y ^ (-87 : ℤ))

noncomputable def L11 (x y : ℝ) : ℝ :=
  20 * x ^ (20 : ℤ) +
    p1 * ((-87 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) + (23 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ))) +
    p2 * ((-40 : ℝ) * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ)))

noncomputable def L12 (x y : ℝ) : ℝ :=
  20 * y ^ (20 : ℤ) +
    p1 * ((23 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) + (-87 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ))) +
    p2 * ((-40 : ℝ) * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ)))

noncomputable def L21 (x y : ℝ) : ℝ :=
  20 * x ^ (20 : ℤ) +
    ((-87 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) - (23 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ)))

noncomputable def L22 (x y : ℝ) : ℝ :=
  -20 * y ^ (20 : ℤ) +
    ((23 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) - (-87 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ)))

private lemma eval_mono_two (a b : ℤ) (x y : ℝ) :
    evalLaurentMono (![a, b] : Fin 2 → ℤ) ![x, y] = x ^ a * y ^ b := by
  unfold evalLaurentMono
  rw [Fin.prod_univ_two]
  rfl

lemma eval_poly1 (x y : ℝ) : evalLaurent poly1 ![x, y] = F1 x y := by
  unfold evalLaurent poly1 supp1
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_04, e_ne_05]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14, e_ne_15]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24, e_ne_25]),
      Finset.sum_insert (by simp [e_ne_34, e_ne_35]),
      Finset.sum_pair e_ne_45]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_04.symm, e_ne_05.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_14.symm, e_ne_15.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_25.symm, e_ne_34.symm, e_ne_35.symm, e_ne_45.symm]
  unfold e0 e1 e2 e3 e4 e5 F1
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [zpow_zero]
  ring

lemma eval_poly2 (x y : ℝ) : evalLaurent poly2 ![x, y] = F2 x y := by
  unfold evalLaurent poly2 supp2
  rw [Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24]),
      Finset.sum_pair e_ne_34]
  simp only [↓reduceIte, e_ne_12.symm, e_ne_13.symm, e_ne_14.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_34.symm]
  unfold e1 e2 e3 e4 F2
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [zpow_zero]
  ring

lemma logDeriv_poly1_0 (x y : ℝ) : logDerivLaurent poly1 0 ![x, y] = L11 x y := by
  unfold logDerivLaurent poly1 supp1
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_04, e_ne_05]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14, e_ne_15]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24, e_ne_25]),
      Finset.sum_insert (by simp [e_ne_34, e_ne_35]),
      Finset.sum_pair e_ne_45]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_04.symm, e_ne_05.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_14.symm, e_ne_15.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_25.symm, e_ne_34.symm, e_ne_35.symm, e_ne_45.symm]
  unfold e0 e1 e2 e3 e4 e5 L11
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
  ring

lemma logDeriv_poly1_1 (x y : ℝ) : logDerivLaurent poly1 1 ![x, y] = L12 x y := by
  unfold logDerivLaurent poly1 supp1
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_04, e_ne_05]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14, e_ne_15]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24, e_ne_25]),
      Finset.sum_insert (by simp [e_ne_34, e_ne_35]),
      Finset.sum_pair e_ne_45]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_04.symm, e_ne_05.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_14.symm, e_ne_15.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_25.symm, e_ne_34.symm, e_ne_35.symm, e_ne_45.symm]
  unfold e0 e1 e2 e3 e4 e5 L12
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat,
    Int.cast_neg, zpow_zero]
  ring

lemma logDeriv_poly2_0 (x y : ℝ) : logDerivLaurent poly2 0 ![x, y] = L21 x y := by
  unfold logDerivLaurent poly2 supp2
  rw [Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24]),
      Finset.sum_pair e_ne_34]
  simp only [↓reduceIte, e_ne_12.symm, e_ne_13.symm, e_ne_14.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_34.symm]
  unfold e1 e2 e3 e4 L21
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
  ring

lemma logDeriv_poly2_1 (x y : ℝ) : logDerivLaurent poly2 1 ![x, y] = L22 x y := by
  unfold logDerivLaurent poly2 supp2
  rw [Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_14]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_24]),
      Finset.sum_pair e_ne_34]
  simp only [↓reduceIte, e_ne_12.symm, e_ne_13.symm, e_ne_14.symm,
    e_ne_23.symm, e_ne_24.symm, e_ne_34.symm]
  unfold e1 e2 e3 e4 L22
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat,
    Int.cast_neg, zpow_zero]
  ring

lemma isRoot_sysB23 {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : F1 x y = 0) (h2 : F2 x y = 0)
    (hdet : L11 x y * L22 x y - L12 x y * L21 x y ≠ 0) :
    IsNondegenPosLaurentRoot sysB23 ![x, y] := by
  refine isNondegenPosLaurentRoot_two_of_det_ne_zero sysB23 ![x, y] hx hy ?_ ?_ ?_
  · simp only [sysB23, ↓reduceIte]; rw [eval_poly1, h1]
  · simp only [sysB23, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [eval_poly2, h2]
  · simp only [sysB23, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [logDeriv_poly1_0, logDeriv_poly1_1, logDeriv_poly2_0, logDeriv_poly2_1]
    exact hdet

lemma F1_swap (x y : ℝ) : F1 y x = F1 x y := by unfold F1; ring
lemma F2_swap (x y : ℝ) : F2 y x = -F2 x y := by unfold F2; ring
lemma det_swap (x y : ℝ) :
    L11 y x * L22 y x - L12 y x * L21 y x = L11 x y * L22 x y - L12 x y * L21 x y := by
  unfold L11 L12 L21 L22; ring

/-! ## Section 3: Nonsingular 1D Curve Reduction in `u = t¹⁰ > 1` -/

noncomputable def S10 (u : ℝ) : ℝ :=
  1 + (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + (u ^ (4 : ℤ) + u ^ (-4 : ℤ)) +
      (u ^ (6 : ℤ) + u ^ (-6 : ℤ)) + (u ^ (8 : ℤ) + u ^ (-8 : ℤ)) +
      (u ^ (10 : ℤ) + u ^ (-10 : ℤ))

noncomputable def C_u (u : ℝ) : ℝ := u + u⁻¹

noncomputable def R13 (u : ℝ) : ℝ := S10 u / C_u u

noncomputable def N_H (u : ℝ) : ℝ :=
  2 + 2 * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + 2 * (u ^ (4 : ℤ) + u ^ (-4 : ℤ)) +
      2 * (u ^ (6 : ℤ) + u ^ (-6 : ℤ)) + 2 * (u ^ (8 : ℤ) + u ^ (-8 : ℤ)) -
      (16667 : ℝ) / 5000000 * (u ^ (10 : ℤ) + u ^ (-10 : ℤ)) -
      (16667 : ℝ) / 5000000 * (u ^ (12 : ℤ) + u ^ (-12 : ℤ))

noncomputable def H13 (u : ℝ) : ℝ := N_H u / C_u u

noncomputable def r13 (u : ℝ) : ℝ := (R13 u) ^ ((1 : ℝ) / 21)
noncomputable def w13 (u : ℝ) : ℝ := (R13 u) ^ ((1 : ℝ) / 84)
noncomputable def t13 (u : ℝ) : ℝ := u ^ ((1 : ℝ) / 10)

noncomputable def G13 (u : ℝ) : ℝ :=
  p2 + (r13 u) ^ (4 : ℕ) * H13 u + c0 * (r13 u) ^ (20 : ℕ)

/-- `u * C_u(u)² * R13'(u)` — all 6 terms strictly positive on `u > 1`! -/
noncomputable def uN_Rp (u : ℝ) : ℝ :=
  2 * (u ^ (1 : ℤ) - u ^ (-1 : ℤ)) + 6 * (u ^ (3 : ℤ) - u ^ (-3 : ℤ)) +
  10 * (u ^ (5 : ℤ) - u ^ (-5 : ℤ)) + 14 * (u ^ (7 : ℤ) - u ^ (-7 : ℤ)) +
  18 * (u ^ (9 : ℤ) - u ^ (-9 : ℤ)) + 9 * (u ^ (11 : ℤ) - u ^ (-11 : ℤ))

/-- `u * C_u(u)² * H13'(u)`. -/
noncomputable def uN_Hp (u : ℝ) : ℝ :=
  4 * (u ^ (1 : ℤ) - u ^ (-1 : ℤ)) + 12 * (u ^ (3 : ℤ) - u ^ (-3 : ℤ)) +
  20 * (u ^ (5 : ℤ) - u ^ (-5 : ℤ)) + 28 * (u ^ (7 : ℤ) - u ^ (-7 : ℤ)) +
  (69816663 : ℝ) / 5000000 * (u ^ (9 : ℤ) - u ^ (-9 : ℤ)) -
  (183337 : ℝ) / 2500000 * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) -
  (183337 : ℝ) / 5000000 * (u ^ (13 : ℤ) - u ^ (-13 : ℤ))

noncomputable def R13' (u : ℝ) : ℝ := uN_Rp u / (u * (C_u u) ^ (2 : ℕ))
noncomputable def H13' (u : ℝ) : ℝ := uN_Hp u / (u * (C_u u) ^ (2 : ℕ))

/-- Positive monotone part of `21 S10 uN_Hp + 4 uN_Rp N_H`. -/
noncomputable def uP_pos (u : ℝ) : ℝ :=
  (71349987 : ℝ) / 500000 * (u ^ (1 : ℤ) - u ^ (-1 : ℤ)) +
  (774183267 : ℝ) / 1250000 * (u ^ (3 : ℤ) - u ^ (-3 : ℤ)) +
  (1609049931 : ℝ) / 1250000 * (u ^ (5 : ℤ) - u ^ (-5 : ℤ)) +
  (438783319 : ℝ) / 250000 * (u ^ (7 : ℤ) - u ^ (-7 : ℤ)) +
  (2528783259 : ℝ) / 1250000 * (u ^ (9 : ℤ) - u ^ (-9 : ℤ)) +
  (2613649923 : ℝ) / 1250000 * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) +
  (2448516587 : ℝ) / 1250000 * (u ^ (13 : ℤ) - u ^ (-13 : ℤ)) +
  (2033383251 : ℝ) / 1250000 * (u ^ (15 : ℤ) - u ^ (-15 : ℤ)) +
  (273649983 : ℝ) / 250000 * (u ^ (17 : ℤ) - u ^ (-17 : ℤ)) +
  (453116579 : ℝ) / 1250000 * (u ^ (19 : ℤ) - u ^ (-19 : ℤ))

/-- Negative monotone part of `21 S10 uN_Hp + 4 uN_Rp N_H` (only 2 tiny terms!). -/
noncomputable def uP_neg (u : ℝ) : ℝ :=
  (13350267 : ℝ) / 5000000 * (u ^ (21 : ℤ) - u ^ (-21 : ℤ)) +
  (4450089 : ℝ) / 5000000 * (u ^ (23 : ℤ) - u ^ (-23 : ℤ))

/-- `(-20 c0) * C_u(u) * uN_Rp(u)` — all 6 terms strictly positive and increasing! -/
noncomputable def uQ_pos (u : ℝ) : ℝ :=
  (872683 : ℝ) / 2500 * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) +
  (872683 : ℝ) / 1250 * (u ^ (4 : ℤ) - u ^ (-4 : ℤ)) +
  (2618049 : ℝ) / 2500 * (u ^ (6 : ℤ) - u ^ (-6 : ℤ)) +
  (872683 : ℝ) / 625 * (u ^ (8 : ℤ) - u ^ (-8 : ℤ)) +
  (23562441 : ℝ) / 20000 * (u ^ (10 : ℤ) - u ^ (-10 : ℤ)) +
  (7854147 : ℝ) / 20000 * (u ^ (12 : ℤ) - u ^ (-12 : ℤ))

lemma C_u_pos {u : ℝ} (hu : 0 < u) : 0 < C_u u := by
  unfold C_u; positivity

lemma S10_pos {u : ℝ} (hu : 0 < u) : 0 < S10 u := by
  unfold S10
  have h : ∀ n : ℤ, 0 < u ^ n := fun n => zpow_pos hu n
  linarith [h 2, h (-2), h 4, h (-4), h 6, h (-6), h 8, h (-8), h 10, h (-10)]

lemma R13_pos {u : ℝ} (hu : 0 < u) : 0 < R13 u :=
  div_pos (S10_pos hu) (C_u_pos hu)

lemma r13_pos {u : ℝ} (hu : 0 < u) : 0 < r13 u :=
  Real.rpow_pos_of_pos (R13_pos hu) _

lemma w13_pos {u : ℝ} (hu : 0 < u) : 0 < w13 u :=
  Real.rpow_pos_of_pos (R13_pos hu) _

lemma t13_pos {u : ℝ} (hu : 0 < u) : 0 < t13 u :=
  Real.rpow_pos_of_pos hu _

lemma r13_pow21 {u : ℝ} (hu : 0 < u) : (r13 u) ^ (21 : ℕ) = R13 u :=
  rpow_one_div_pow_self (le_of_lt (R13_pos hu)) (by norm_num)

lemma w13_pow4 {u : ℝ} (hu : 0 < u) : (w13 u) ^ (4 : ℕ) = r13 u := by
  unfold w13 r13
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (R13_pos hu))]
  norm_num

lemma t13_pow10 {u : ℝ} (hu : 0 < u) : (t13 u) ^ (10 : ℕ) = u :=
  rpow_one_div_pow_self (le_of_lt hu) (by norm_num)

lemma R13_mul_sub {u : ℝ} (hu : 0 < u) :
    R13 u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) = u ^ (11 : ℤ) - u ^ (-11 : ℤ) := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hC : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  unfold C_u at hC
  unfold R13 S10 C_u
  field_simp [hne, hC]
  ring

lemma H13_eq_formula {u : ℝ} (hu : 0 < u) :
    H13 u = R13 u * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + p1 * (u ^ (11 : ℤ) + u ^ (-11 : ℤ)) := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hC : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  unfold C_u at hC
  unfold H13 N_H R13 S10 C_u p1
  field_simp [hne, hC]
  ring

private lemma curve_powers {u : ℝ} (hu : 0 < u) :
    (w13 u * t13 u) ^ (20 : ℤ) = (r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) ∧
    (w13 u / t13 u) ^ (20 : ℤ) = (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ) ∧
    (w13 u * t13 u) ^ (-87 : ℤ) * (w13 u / t13 u) ^ (23 : ℤ) = (r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) ∧
    (w13 u * t13 u) ^ (23 : ℤ) * (w13 u / t13 u) ^ (-87 : ℤ) = (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ) ∧
    (w13 u * t13 u) ^ (-40 : ℤ) * (w13 u / t13 u) ^ (-40 : ℤ) = (r13 u) ^ (-20 : ℤ) := by
  have hw0 : 0 < w13 u := w13_pos hu
  have ht0 : 0 < t13 u := t13_pos hu
  have hr0 : 0 < r13 u := r13_pos hu
  have hwne : w13 u ≠ 0 := ne_of_gt hw0
  have htne : t13 u ≠ 0 := ne_of_gt ht0
  have hrne : r13 u ≠ 0 := ne_of_gt hr0
  have hune : u ≠ 0 := ne_of_gt hu
  have hw4 : (w13 u) ^ (4 : ℤ) = r13 u := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]; exact w13_pow4 hu
  have ht10 : (t13 u) ^ (10 : ℤ) = u := by
    rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) by rfl, zpow_natCast]; exact t13_pow10 hu
  have hw_zpow : ∀ (k : ℤ), (w13 u) ^ (4 * k) = (r13 u) ^ k := fun k => by
    rw [zpow_mul, hw4]
  have ht_zpow : ∀ (k : ℤ), (t13 u) ^ (10 * k) = u ^ k := fun k => by
    rw [zpow_mul, ht10]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_zpow, show (20 : ℤ) = 4 * 5 by omega, hw_zpow,
        show (4 * 5 : ℤ) = 10 * 2 by omega, ht_zpow]
    norm_cast
  · rw [div_zpow, show (20 : ℤ) = 4 * 5 by omega, hw_zpow,
        show (4 * 5 : ℤ) = 10 * 2 by omega, ht_zpow, div_eq_mul_inv, ← zpow_neg]
    norm_cast
  · rw [mul_zpow, div_zpow, div_eq_mul_inv, ← zpow_neg]
    calc (w13 u) ^ (-87 : ℤ) * (t13 u) ^ (-87 : ℤ) * ((w13 u) ^ (23 : ℤ) * (t13 u) ^ (-23 : ℤ))
        = ((w13 u) ^ (-87 : ℤ) * (w13 u) ^ (23 : ℤ)) * ((t13 u) ^ (-87 : ℤ) * (t13 u) ^ (-23 : ℤ)) := by ring
      _ = (w13 u) ^ (4 * (-16) : ℤ) * (t13 u) ^ (10 * (-11) : ℤ) := by
          rw [← zpow_add₀ hwne, ← zpow_add₀ htne]; norm_num
      _ = (r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) := by rw [hw_zpow, ht_zpow]
  · rw [mul_zpow, div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg]
    calc (w13 u) ^ (23 : ℤ) * (t13 u) ^ (23 : ℤ) * ((w13 u) ^ (-87 : ℤ) * (t13 u) ^ (87 : ℤ))
        = ((w13 u) ^ (23 : ℤ) * (w13 u) ^ (-87 : ℤ)) * ((t13 u) ^ (23 : ℤ) * (t13 u) ^ (87 : ℤ)) := by ring
      _ = (w13 u) ^ (4 * (-16) : ℤ) * (t13 u) ^ (10 * 11 : ℤ) := by
          rw [← zpow_add₀ hwne, ← zpow_add₀ htne]; norm_num
      _ = (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ) := by rw [hw_zpow, ht_zpow]
  · rw [mul_zpow, div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg]
    calc (w13 u) ^ (-40 : ℤ) * (t13 u) ^ (-40 : ℤ) * ((w13 u) ^ (-40 : ℤ) * (t13 u) ^ (40 : ℤ))
        = ((w13 u) ^ (-40 : ℤ) * (w13 u) ^ (-40 : ℤ)) * ((t13 u) ^ (-40 : ℤ) * (t13 u) ^ (40 : ℤ)) := by ring
      _ = (w13 u) ^ (4 * (-20) : ℤ) * 1 := by
          rw [← zpow_add₀ hwne, ← zpow_add₀ htne]; norm_num
      _ = (r13 u) ^ (-20 : ℤ) := by rw [hw_zpow, mul_one]

lemma F2_curve_eq_zero {u : ℝ} (hu : 0 < u) :
    F2 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
  have hrne : r13 u ≠ 0 := ne_of_gt (r13_pos hu)
  obtain ⟨hp1, hp2, hp3, hp4, _⟩ := curve_powers hu
  have hmul : (r13 u) ^ (16 : ℕ) * F2 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
    unfold F2
    rw [hp1, hp2, hp3, hp4]
    have h21 : (r13 u) ^ (16 : ℕ) * (r13 u) ^ (5 : ℕ) = R13 u := by
      rw [← pow_add, r13_pow21 hu]
    have hinv : (r13 u) ^ (16 : ℕ) * (r13 u) ^ (-16 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hrne]; simp
    calc (r13 u) ^ (16 : ℕ) * ((r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) - (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ) +
          ((r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) - (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ)))
        = ((r13 u) ^ (16 : ℕ) * (r13 u) ^ (5 : ℕ)) * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) -
          ((r13 u) ^ (16 : ℕ) * (r13 u) ^ (-16 : ℤ)) * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) := by ring
      _ = R13 u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) - (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) := by
          rw [h21, hinv, one_mul]
      _ = 0 := by rw [R13_mul_sub hu, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 16 hrne)

lemma F1_curve_eq {u : ℝ} (hu : 0 < u) :
    (r13 u) ^ (20 : ℕ) * F1 (w13 u * t13 u) (w13 u / t13 u) = G13 u := by
  have hrne : r13 u ≠ 0 := ne_of_gt (r13_pos hu)
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := curve_powers hu
  unfold F1 G13
  rw [hp1, hp2, hp3, hp4, hp5, H13_eq_formula hu]
  have h25 : (r13 u) ^ (20 : ℕ) * (r13 u) ^ (5 : ℕ) = (r13 u) ^ (4 : ℕ) * R13 u := by
    rw [← pow_add, show (20 : ℕ) + 5 = 4 + 21 by rfl, pow_add, r13_pow21 hu]
  have h4 : (r13 u) ^ (20 : ℕ) * (r13 u) ^ (-16 : ℤ) = (r13 u) ^ (4 : ℕ) := by
    rw [← zpow_natCast, ← zpow_add₀ hrne, show ((20 : ℕ) : ℤ) + (-16 : ℤ) = ((4 : ℕ) : ℤ) by omega,
        zpow_natCast]
  have hinv : (r13 u) ^ (20 : ℕ) * (r13 u) ^ (-20 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hrne]; simp
  calc (r13 u) ^ (20 : ℕ) * (c0 + (r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) + (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ) +
        p1 * ((r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) + (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ)) +
        p2 * (r13 u) ^ (-20 : ℤ))
      = p2 * ((r13 u) ^ (20 : ℕ) * (r13 u) ^ (-20 : ℤ)) +
        ((r13 u) ^ (20 : ℕ) * (r13 u) ^ (5 : ℕ)) * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) +
        p1 * ((r13 u) ^ (20 : ℕ) * (r13 u) ^ (-16 : ℤ)) * (u ^ (11 : ℤ) + u ^ (-11 : ℤ)) +
        c0 * (r13 u) ^ (20 : ℕ) := by ring
    _ = p2 + (r13 u) ^ (4 : ℕ) * (R13 u * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) +
        p1 * (u ^ (11 : ℤ) + u ^ (-11 : ℤ))) + c0 * (r13 u) ^ (20 : ℕ) := by
        rw [hinv, h25, h4]; ring

/-! ## Section 4: Derivatives & Exact Odd-Symmetric Derivative Identity -/

private lemma hasDerivAt_even_sym (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => x ^ (k : ℤ) + x ^ (-(k : ℤ)))
      ((k : ℝ) * (u ^ (k : ℤ) - u ^ (-(k : ℤ))) / u) u := by
  have hne : u ≠ 0 := ne_of_gt hu
  have h1 := hasDerivAt_zpow (k : ℤ) u (Or.inl hne)
  have h2 := hasDerivAt_zpow (-(k : ℤ)) u (Or.inl hne)
  refine (h1.add h2).congr_deriv ?_
  have hs1 : u ^ ((k : ℤ) - 1) = u ^ (k : ℤ) / u := by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one, div_eq_mul_inv]
  have hs2 : u ^ (-(k : ℤ) - 1) = u ^ (-(k : ℤ)) / u := by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one, div_eq_mul_inv]
  rw [hs1, hs2]
  push_cast
  ring

lemma hasDerivAt_C_u {u : ℝ} (hu : 0 < u) :
    HasDerivAt C_u ((u ^ (1 : ℤ) - u ^ (-1 : ℤ)) / u) u := by
  have hne : u ≠ 0 := ne_of_gt hu
  have h := hasDerivAt_even_sym 1 hu
  have heq : C_u = fun x : ℝ => x ^ ((1 : ℕ) : ℤ) + x ^ (-((1 : ℕ) : ℤ)) := by
    funext x; unfold C_u; simp
  rw [heq]
  exact h.congr_deriv (by simp)

lemma hasDerivAt_S10 {u : ℝ} (hu : 0 < u) :
    HasDerivAt S10
      ((2 * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) + 4 * (u ^ (4 : ℤ) - u ^ (-4 : ℤ)) +
        6 * (u ^ (6 : ℤ) - u ^ (-6 : ℤ)) + 8 * (u ^ (8 : ℤ) - u ^ (-8 : ℤ)) +
        10 * (u ^ (10 : ℤ) - u ^ (-10 : ℤ))) / u) u := by
  unfold S10
  have htot := (((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_even_sym 2 hu)).add
    (hasDerivAt_even_sym 4 hu)).add (hasDerivAt_even_sym 6 hu)).add
    (hasDerivAt_even_sym 8 hu)).add (hasDerivAt_even_sym 10 hu)
  refine htot.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_N_H {u : ℝ} (hu : 0 < u) :
    HasDerivAt N_H
      ((4 * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) + 8 * (u ^ (4 : ℤ) - u ^ (-4 : ℤ)) +
        12 * (u ^ (6 : ℤ) - u ^ (-6 : ℤ)) + 16 * (u ^ (8 : ℤ) - u ^ (-8 : ℤ)) -
        (16667 : ℝ) / 500000 * (u ^ (10 : ℤ) - u ^ (-10 : ℤ)) -
        (16667 : ℝ) * 12 / 5000000 * (u ^ (12 : ℤ) - u ^ (-12 : ℤ))) / u) u := by
  unfold N_H
  have htot := ((((((hasDerivAt_const u (2 : ℝ)).add ((hasDerivAt_even_sym 2 hu).const_mul 2)).add
    ((hasDerivAt_even_sym 4 hu).const_mul 2)).add
    ((hasDerivAt_even_sym 6 hu).const_mul 2)).add
    ((hasDerivAt_even_sym 8 hu).const_mul 2)).sub
    ((hasDerivAt_even_sym 10 hu).const_mul ((16667 : ℝ) / 5000000))).sub
    ((hasDerivAt_even_sym 12 hu).const_mul ((16667 : ℝ) / 5000000))
  refine htot.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_R13 {u : ℝ} (hu : 0 < u) : HasDerivAt R13 (R13' u) u := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hC : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  unfold R13 R13'
  refine ((hasDerivAt_S10 hu).div (hasDerivAt_C_u hu) hC).congr_deriv ?_
  unfold C_u at hC
  unfold S10 C_u uN_Rp
  field_simp [hne, hC]
  ring

lemma hasDerivAt_H13 {u : ℝ} (hu : 0 < u) : HasDerivAt H13 (H13' u) u := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hC : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  unfold H13 H13'
  refine ((hasDerivAt_N_H hu).div (hasDerivAt_C_u hu) hC).congr_deriv ?_
  unfold C_u at hC
  unfold N_H C_u uN_Hp
  field_simp [hne, hC]
  ring

lemma hasDerivAt_r13 {u : ℝ} (hu : 0 < u) :
    HasDerivAt r13 (R13' u / (21 * R13 u) * r13 u) u := by
  have hR : 0 < R13 u := R13_pos hu
  have hRne : R13 u ≠ 0 := ne_of_gt hR
  have hrp : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 21))
      (((1 : ℝ) / 21) * (R13 u) ^ ((1 : ℝ) / 21 - 1)) (R13 u) :=
    Real.hasDerivAt_rpow_const (Or.inl hRne)
  have hcomp : HasDerivAt r13 (((1 : ℝ) / 21) * (R13 u) ^ ((1 : ℝ) / 21 - 1) * R13' u) u :=
    hrp.comp u (hasDerivAt_R13 hu)
  refine hcomp.congr_deriv ?_
  have hpow : (R13 u) ^ ((1 : ℝ) / 21 - 1) = r13 u / R13 u := by
    unfold r13; rw [Real.rpow_sub hR, Real.rpow_one]
  rw [hpow]; field_simp [hRne]

lemma hasDerivAt_w13 {u : ℝ} (hu : 0 < u) :
    HasDerivAt w13 (R13' u / (84 * R13 u) * w13 u) u := by
  have hR : 0 < R13 u := R13_pos hu
  have hRne : R13 u ≠ 0 := ne_of_gt hR
  have hrp : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 84))
      (((1 : ℝ) / 84) * (R13 u) ^ ((1 : ℝ) / 84 - 1)) (R13 u) :=
    Real.hasDerivAt_rpow_const (Or.inl hRne)
  have hcomp : HasDerivAt w13 (((1 : ℝ) / 84) * (R13 u) ^ ((1 : ℝ) / 84 - 1) * R13' u) u :=
    hrp.comp u (hasDerivAt_R13 hu)
  refine hcomp.congr_deriv ?_
  have hpow : (R13 u) ^ ((1 : ℝ) / 84 - 1) = w13 u / R13 u := by
    unfold w13; rw [Real.rpow_sub hR, Real.rpow_one]
  rw [hpow]; field_simp [hRne]

lemma hasDerivAt_t13 {u : ℝ} (hu : 0 < u) :
    HasDerivAt t13 (t13 u / (10 * u)) u := by
  have hune : u ≠ 0 := ne_of_gt hu
  have hrp : HasDerivAt t13 (((1 : ℝ) / 10) * u ^ ((1 : ℝ) / 10 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hune)
  refine hrp.congr_deriv ?_
  have hpow : u ^ ((1 : ℝ) / 10 - 1) = t13 u / u := by
    unfold t13; rw [Real.rpow_sub hu, Real.rpow_one]
  rw [hpow]; field_simp [hune]

private lemma hasDerivAt_r13_pow {u : ℝ} (hu : 0 < u) (n : ℕ) :
    HasDerivAt (fun x => (r13 x) ^ n)
      ((n : ℝ) * (R13' u / (21 * R13 u)) * (r13 u) ^ n) u := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const u (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul (hasDerivAt_r13 hu)
    have heq : (fun x => (r13 x) ^ (k + 1)) = fun x => (r13 x) ^ k * r13 x := by
      funext x; rw [pow_succ]
    rw [heq]
    refine hmul.congr_deriv ?_
    rw [pow_succ]; push_cast; ring

noncomputable def G13' (u : ℝ) : ℝ :=
  (r13 u) ^ (4 : ℕ) / (21 * u * (C_u u) ^ (3 : ℕ) * R13 u) *
    (uP_pos u - uP_neg u - uQ_pos u * (r13 u) ^ (16 : ℕ))

lemma poly_deriv_identity {u : ℝ} (hu : 0 < u) :
    21 * S10 u * uN_Hp u + 4 * uN_Rp u * N_H u = uP_pos u - uP_neg u ∧
    (-20 * c0) * C_u u * uN_Rp u = uQ_pos u := by
  have hne : u ≠ 0 := ne_of_gt hu
  constructor
  · unfold S10 uN_Hp uN_Rp N_H uP_pos uP_neg
    field_simp [hne]; ring
  · unfold c0 C_u uN_Rp uQ_pos
    field_simp [hne]; ring

lemma hasDerivAt_G13 {u : ℝ} (hu : 0 < u) : HasDerivAt G13 (G13' u) u := by
  have hune : u ≠ 0 := ne_of_gt hu
  have hCne : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  have hRne : R13 u ≠ 0 := ne_of_gt (R13_pos hu)
  have hr4 := hasDerivAt_r13_pow hu 4
  have hr20 := hasDerivAt_r13_pow hu 20
  have htot : HasDerivAt G13
      (0 + (((4 : ℝ) * (R13' u / (21 * R13 u)) * (r13 u) ^ (4 : ℕ)) * H13 u +
        (r13 u) ^ (4 : ℕ) * H13' u) +
        c0 * ((20 : ℝ) * (R13' u / (21 * R13 u)) * (r13 u) ^ (20 : ℕ))) u :=
    ((hasDerivAt_const u p2).add (hr4.mul (hasDerivAt_H13 hu))).add (hr20.const_mul c0)
  refine htot.congr_deriv ?_
  obtain ⟨hP, hQ⟩ := poly_deriv_identity hu
  unfold G13'
  rw [← hP, ← hQ]
  unfold R13 H13 R13' H13'
  have hSne : S10 u ≠ 0 := ne_of_gt (S10_pos hu)
  field_simp [hune, hCne, hSne]
  ring

lemma continuousOn_G13 {a b : ℝ} (ha : 0 < a) : ContinuousOn G13 (Set.Icc a b) := by
  intro u hu
  exact (hasDerivAt_G13 (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt

/-- Exact log-Jacobian nondegeneracy along the 1D curve `(w13 u * t13 u, w13 u / t13 u)`. -/
lemma det_curve_ne_zero {u : ℝ} (hu : 1 < u)
    (hG : G13 u = 0) (hG' : G13' u ≠ 0) :
    L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
    L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hw0 : 0 < w13 u := w13_pos hu0
  have ht0 : 0 < t13 u := t13_pos hu0
  have hr0 : 0 < r13 u := r13_pos hu0
  have hx0 : 0 < w13 u * t13 u := mul_pos hw0 ht0
  have hy0 : 0 < w13 u / t13 u := div_pos hw0 ht0
  have hxne : w13 u * t13 u ≠ 0 := ne_of_gt hx0
  have hyne : w13 u / t13 u ≠ 0 := ne_of_gt hy0
  have hF1 : F1 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
    have h := F1_curve_eq hu0; rw [hG] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt hr0))
  have hx_d := (hasDerivAt_w13 hu0).mul (hasDerivAt_t13 hu0)
  have hy_d := (hasDerivAt_w13 hu0).div (hasDerivAt_t13 hu0) (ne_of_gt ht0)
  set x' := R13' u / (84 * R13 u) * w13 u * t13 u + w13 u * (t13 u / (10 * u))
  set y' := (R13' u / (84 * R13 u) * w13 u * t13 u - w13 u * (t13 u / (10 * u))) / (t13 u) ^ 2
  set α := x' / (w13 u * t13 u)
  set β := y' / (w13 u / t13 u)
  have hαx : (w13 u * t13 u) * α = x' := mul_div_cancel₀ _ hxne
  have hβy : (w13 u / t13 u) * β = y' := mul_div_cancel₀ _ hyne
  have hm_x20 := hasDerivAt_zpow_mul_zpow (x := fun s => w13 s * t13 s) (y := fun s => w13 s / t13 s)
    20 0 hx0 hy0 hx_d hy_d
  have hm_y20 := hasDerivAt_zpow_mul_zpow (x := fun s => w13 s * t13 s) (y := fun s => w13 s / t13 s)
    0 20 hx0 hy0 hx_d hy_d
  have hm_3 := hasDerivAt_zpow_mul_zpow (x := fun s => w13 s * t13 s) (y := fun s => w13 s / t13 s)
    (-87) 23 hx0 hy0 hx_d hy_d
  have hm_4 := hasDerivAt_zpow_mul_zpow (x := fun s => w13 s * t13 s) (y := fun s => w13 s / t13 s)
    23 (-87) hx0 hy0 hx_d hy_d
  have hm_5 := hasDerivAt_zpow_mul_zpow (x := fun s => w13 s * t13 s) (y := fun s => w13 s / t13 s)
    (-40) (-40) hx0 hy0 hx_d hy_d
  have hx20_d : HasDerivAt (fun s => (w13 s * t13 s) ^ (20 : ℤ))
      ((20 : ℝ) * α * (w13 u * t13 u) ^ (20 : ℤ)) u := by
    have heq : (fun s => (w13 s * t13 s) ^ (20 : ℤ)) =
        fun s => (w13 s * t13 s) ^ (20 : ℤ) * (w13 s / t13 s) ^ (0 : ℤ) := by
      funext s; simp
    rw [heq]; refine hm_x20.congr_deriv ?_; simp [α, x']
  have hy20_d : HasDerivAt (fun s => (w13 s / t13 s) ^ (20 : ℤ))
      ((20 : ℝ) * β * (w13 u / t13 u) ^ (20 : ℤ)) u := by
    have heq : (fun s => (w13 s / t13 s) ^ (20 : ℤ)) =
        fun s => (w13 s * t13 s) ^ (0 : ℤ) * (w13 s / t13 s) ^ (20 : ℤ) := by
      funext s; simp
    rw [heq]; refine hm_y20.congr_deriv ?_; simp [β, y']
  have hF1_d : HasDerivAt (fun s => F1 (w13 s * t13 s) (w13 s / t13 s))
      (L11 (w13 u * t13 u) (w13 u / t13 u) * α + L12 (w13 u * t13 u) (w13 u / t13 u) * β) u := by
    unfold F1
    have hcomb := ((((hasDerivAt_const u c0).add hx20_d).add hy20_d).add
      ((hm_3.add hm_4).const_mul p1)).add (hm_5.const_mul p2)
    refine hcomb.congr_deriv ?_
    unfold L11 L12
    rw [show x' / (w13 u * t13 u) = α from rfl, show y' / (w13 u / t13 u) = β from rfl]
    push_cast; ring
  have hF2_d : HasDerivAt (fun s => F2 (w13 s * t13 s) (w13 s / t13 s))
      (L21 (w13 u * t13 u) (w13 u / t13 u) * α + L22 (w13 u * t13 u) (w13 u / t13 u) * β) u := by
    unfold F2
    have hcomb := (hx20_d.sub hy20_d).add (hm_3.sub hm_4)
    refine hcomb.congr_deriv ?_
    unfold L21 L22
    rw [show x' / (w13 u * t13 u) = α from rfl, show y' / (w13 u / t13 u) = β from rfl]
    push_cast; ring
  have hF2_zero_d : HasDerivAt (fun s => F2 (w13 s * t13 s) (w13 s / t13 s)) 0 u := by
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hu0] with s hs
    exact F2_curve_eq_zero hs
  have h0 : L21 (w13 u * t13 u) (w13 u / t13 u) * α +
      L22 (w13 u * t13 u) (w13 u / t13 u) * β = 0 := hF2_d.unique hF2_zero_d
  -- Along F₂ = 0: L₂₁ + L₂₂ = 84 * (x²⁰ - y²⁰) = 84 * r⁵ * (u² - u⁻²) > 0!
  have hsum : L21 (w13 u * t13 u) (w13 u / t13 u) + L22 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
    have hF20 := F2_curve_eq_zero hu0
    have hid : L21 (w13 u * t13 u) (w13 u / t13 u) + L22 (w13 u * t13 u) (w13 u / t13 u) =
        84 * ((w13 u * t13 u) ^ (20 : ℤ) - (w13 u / t13 u) ^ (20 : ℤ)) -
        64 * F2 (w13 u * t13 u) (w13 u / t13 u) := by
      unfold L21 L22 F2; ring
    rw [hid, hF20, mul_zero, sub_zero]
    obtain ⟨hp1, hp2, _, _, _⟩ := curve_powers hu0
    rw [hp1, hp2]
    have hu2 : u ^ (-2 : ℤ) < u ^ (2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      have h1 : 1 < u ^ 2 := by nlinarith
      have h2 : (u ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hr5 : 0 < (r13 u) ^ (5 : ℕ) := pow_pos hr0 5
    have hpos : 0 < 84 * ((r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) - (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ)) := by
      have : (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ) < (r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) :=
        mul_lt_mul_of_pos_left hu2 hr5
      linarith
    exact ne_of_gt hpos
  -- Differentiate r13(s)²⁰ * F1(x(s), y(s)) = G13(s) at u to see F1'(u) ≠ 0!
  have hgnz : L11 (w13 u * t13 u) (w13 u / t13 u) * α +
      L12 (w13 u * t13 u) (w13 u / t13 u) * β ≠ 0 := by
    have hprod := (hasDerivAt_r13_pow hu0 20).mul hF1_d
    have hev : (fun s => (r13 s) ^ (20 : ℕ) * F1 (w13 s * t13 s) (w13 s / t13 s)) =ᶠ[nhds u] G13 := by
      filter_upwards [eventually_gt_nhds hu0] with s hs
      exact F1_curve_eq hs
    have huniq := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_G13 hu0)
    rw [hF1, mul_zero, zero_add] at huniq
    intro hzero
    rw [hzero, mul_zero] at huniq
    exact hG' huniq.symm
  exact det_ne_zero_of_curve_deriv rfl h0 hsum hgnz

/-! ## Section 5: Monotonicity & Exact Interval Certification Lemmas -/

private lemma odd_zpow_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    a ^ (n : ℤ) - a ^ (-(n : ℤ)) ≤ b ^ (n : ℤ) - b ^ (-(n : ℤ)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  simp only [zpow_neg, zpow_natCast]
  have h1 : a ^ n ≤ b ^ n := pow_le_pow_left₀ (le_of_lt ha) hab n
  have h2 : (b ^ n)⁻¹ ≤ (a ^ n)⁻¹ :=
    inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ (le_of_lt ha) hab n)
  linarith

private lemma odd_zpow_pos {u : ℝ} (hu : 1 < u) (n : ℕ) (hn : 0 < n) :
    0 < u ^ (n : ℤ) - u ^ (-(n : ℤ)) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  simp only [zpow_neg, zpow_natCast]
  have h1 : 1 < u ^ n := one_lt_pow₀ hu (Nat.ne_of_gt hn)
  have h2 : (u ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

lemma R13'_pos {u : ℝ} (hu : 1 < u) : 0 < R13' u := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  unfold R13' uN_Rp
  have hden : 0 < u * (C_u u) ^ (2 : ℕ) := mul_pos hu0 (pow_pos (C_u_pos hu0) 2)
  have h1 := odd_zpow_pos hu 1 (by omega)
  have h3 := odd_zpow_pos hu 3 (by omega)
  have h5 := odd_zpow_pos hu 5 (by omega)
  have h7 := odd_zpow_pos hu 7 (by omega)
  have h9 := odd_zpow_pos hu 9 (by omega)
  have h11 := odd_zpow_pos hu 11 (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7 h9 h11
  exact div_pos (by linarith) hden

lemma R13_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : R13 a ≤ R13 b := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hasDerivAt_R13 (lt_of_lt_of_le ha0 hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hasDerivAt_R13 (lt_trans ha0 hx.1)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_R13 (lt_trans ha0 hx.1)).deriv]
      exact le_of_lt (R13'_pos (lt_trans ha hx.1)))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma r13_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : r13 a ≤ r13 b := by
  unfold r13
  exact Real.rpow_le_rpow (le_of_lt (R13_pos (lt_trans zero_lt_one ha))) (R13_mono ha hab) (by norm_num)

lemma uP_pos_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : uP_pos a ≤ uP_pos b := by
  unfold uP_pos
  have h1 := odd_zpow_mono ha hab 1
  have h3 := odd_zpow_mono ha hab 3
  have h5 := odd_zpow_mono ha hab 5
  have h7 := odd_zpow_mono ha hab 7
  have h9 := odd_zpow_mono ha hab 9
  have h11 := odd_zpow_mono ha hab 11
  have h13 := odd_zpow_mono ha hab 13
  have h15 := odd_zpow_mono ha hab 15
  have h17 := odd_zpow_mono ha hab 17
  have h19 := odd_zpow_mono ha hab 19
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7 h9 h11 h13 h15 h17 h19
  linarith

lemma uP_neg_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : uP_neg a ≤ uP_neg b := by
  unfold uP_neg
  have h21 := odd_zpow_mono ha hab 21
  have h23 := odd_zpow_mono ha hab 23
  simp only [Nat.cast_ofNat] at h21 h23
  linarith

lemma uQ_pos_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : uQ_pos a ≤ uQ_pos b := by
  unfold uQ_pos
  have h2 := odd_zpow_mono ha hab 2
  have h4 := odd_zpow_mono ha hab 4
  have h6 := odd_zpow_mono ha hab 6
  have h8 := odd_zpow_mono ha hab 8
  have h10 := odd_zpow_mono ha hab 10
  have h12 := odd_zpow_mono ha hab 12
  simp only [Nat.cast_ofNat] at h2 h4 h6 h8 h10 h12
  linarith

lemma uQ_pos_nonneg {u : ℝ} (hu : 1 < u) : 0 ≤ uQ_pos u := by
  unfold uQ_pos
  have h2 := odd_zpow_pos hu 2 (by omega)
  have h4 := odd_zpow_pos hu 4 (by omega)
  have h6 := odd_zpow_pos hu 6 (by omega)
  have h8 := odd_zpow_pos hu 8 (by omega)
  have h10 := odd_zpow_pos hu 10 (by omega)
  have h12 := odd_zpow_pos hu 12 (by omega)
  simp only [Nat.cast_ofNat] at h2 h4 h6 h8 h10 h12
  linarith

/-- Certify an off-diagonal root of `G13` in `(a, b)` where `G13(a) < 0 < G13(b)` and `G13' > 0`. -/
lemma certify_root_pos {a b ra_lo ra_hi rb_lo rb_hi : ℝ}
    (ha1 : 1 < a) (hab : a < b)
    (hra_l_pos : 0 < ra_lo) (hra_u_pos : 0 < ra_hi)
    (hrb_l_pos : 0 < rb_lo) (hrb_u_pos : 0 < rb_hi)
    (hra_l : ra_lo ^ (21 : ℕ) ≤ R13 a) (hra_u : R13 a ≤ ra_hi ^ (21 : ℕ))
    (hrb_l : rb_lo ^ (21 : ℕ) ≤ R13 b) (hrb_u : R13 b ≤ rb_hi ^ (21 : ℕ))
    (hHa_pos : 0 ≤ H13 a) (hHb_pos : 0 ≤ H13 b)
    (hGa : p2 + ra_hi ^ (4 : ℕ) * H13 a + c0 * ra_lo ^ (20 : ℕ) < 0)
    (hGb : 0 < p2 + rb_lo ^ (4 : ℕ) * H13 b + c0 * rb_hi ^ (20 : ℕ))
    (hD : 0 < uP_pos a - uP_neg b - uQ_pos b * rb_hi ^ (16 : ℕ)) :
    ∃ u ∈ Set.Ioo a b, G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hra_le : ra_lo ≤ r13 a := rpow_ge_of_pow_le (le_of_lt (R13_pos ha0)) (le_of_lt hra_l_pos) (by norm_num) hra_l
  have hra_ub : r13 a ≤ ra_hi := rpow_le_of_pow_ge (le_of_lt (R13_pos ha0)) (le_of_lt hra_u_pos) (by norm_num) hra_u
  have hrb_le : rb_lo ≤ r13 b := rpow_ge_of_pow_le (le_of_lt (R13_pos hb0)) (le_of_lt hrb_l_pos) (by norm_num) hrb_l
  have hrb_ub : r13 b ≤ rb_hi := rpow_le_of_pow_ge (le_of_lt (R13_pos hb0)) (le_of_lt hrb_u_pos) (by norm_num) hrb_u
  have hGa' : G13 a < 0 := by
    unfold G13
    have h4 : (r13 a) ^ (4 : ℕ) ≤ ra_hi ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (r13_pos ha0)) hra_ub 4
    have h20 : ra_lo ^ (20 : ℕ) ≤ (r13 a) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hra_l_pos) hra_le 20
    have hm1 : (r13 a) ^ (4 : ℕ) * H13 a ≤ ra_hi ^ (4 : ℕ) * H13 a :=
      mul_le_mul_of_nonneg_right h4 hHa_pos
    have hc0_neg : c0 < 0 := by unfold c0; norm_num
    nlinarith
  have hGb' : 0 < G13 b := by
    unfold G13
    have h4 : rb_lo ^ (4 : ℕ) ≤ (r13 b) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hrb_l_pos) hrb_le 4
    have h20 : (r13 b) ^ (20 : ℕ) ≤ rb_hi ^ (20 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (r13_pos hb0)) hrb_ub 20
    have hm1 : rb_lo ^ (4 : ℕ) * H13 b ≤ (r13 b) ^ (4 : ℕ) * H13 b :=
      mul_le_mul_of_nonneg_right h4 hHb_pos
    have hc0_neg : c0 < 0 := by unfold c0; norm_num
    nlinarith
  obtain ⟨u, hu, hGu, hG'ne⟩ := exists_root_of_sign_change_and_deriv_pos hab
    (continuousOn_G13 ha0) hGa' hGb' (f' := G13')
    (fun u hu => by
      have hu1 : 1 < u := lt_trans ha1 hu.1
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hfac : 0 < (r13 u) ^ (4 : ℕ) / (21 * u * (C_u u) ^ (3 : ℕ) * R13 u) := by
        positivity [r13_pos hu0, C_u_pos hu0, R13_pos hu0]
      have hr_le : r13 u ≤ rb_hi := le_trans (r13_mono hu1 (le_of_lt hu.2)) hrb_ub
      have hr16 : (r13 u) ^ (16 : ℕ) ≤ rb_hi ^ (16 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (r13_pos hu0)) hr_le 16
      have hPp := uP_pos_mono ha0 (le_of_lt hu.1)
      have hPn := uP_neg_mono hu0 (le_of_lt hu.2)
      have hQ := uQ_pos_mono hu0 (le_of_lt hu.2)
      have hQnn := uQ_pos_nonneg hu1
      have hprod : uQ_pos u * (r13 u) ^ (16 : ℕ) ≤ uQ_pos b * rb_hi ^ (16 : ℕ) :=
        mul_le_mul hQ hr16 (pow_nonneg (le_of_lt (r13_pos hu0)) 16) (le_trans hQnn hQ)
      unfold G13'
      exact mul_pos hfac (by linarith))
  exact ⟨u, hu, hGu, det_curve_ne_zero (lt_trans ha1 hu.1) hGu hG'ne⟩

/-- Certify an off-diagonal root of `G13` in `(a, b)` where `G13(a) > 0 > G13(b)` and `G13' < 0`. -/
lemma certify_root_neg {a b ra_lo ra_hi rb_lo rb_hi : ℝ}
    (ha1 : 1 < a) (hab : a < b)
    (hra_l_pos : 0 < ra_lo) (hra_u_pos : 0 < ra_hi)
    (hrb_l_pos : 0 < rb_lo) (hrb_u_pos : 0 < rb_hi)
    (hra_l : ra_lo ^ (21 : ℕ) ≤ R13 a) (hra_u : R13 a ≤ ra_hi ^ (21 : ℕ))
    (hrb_l : rb_lo ^ (21 : ℕ) ≤ R13 b) (hrb_u : R13 b ≤ rb_hi ^ (21 : ℕ))
    (hHa_pos : 0 ≤ H13 a) (hHb_pos : 0 ≤ H13 b)
    (hGa : 0 < p2 + ra_lo ^ (4 : ℕ) * H13 a + c0 * ra_hi ^ (20 : ℕ))
    (hGb : p2 + rb_hi ^ (4 : ℕ) * H13 b + c0 * rb_lo ^ (20 : ℕ) < 0)
    (hD : uP_pos b - uP_neg a - uQ_pos a * ra_lo ^ (16 : ℕ) < 0) :
    ∃ u ∈ Set.Ioo a b, G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hra_le : ra_lo ≤ r13 a := rpow_ge_of_pow_le (le_of_lt (R13_pos ha0)) (le_of_lt hra_l_pos) (by norm_num) hra_l
  have hra_ub : r13 a ≤ ra_hi := rpow_le_of_pow_ge (le_of_lt (R13_pos ha0)) (le_of_lt hra_u_pos) (by norm_num) hra_u
  have hrb_le : rb_lo ≤ r13 b := rpow_ge_of_pow_le (le_of_lt (R13_pos hb0)) (le_of_lt hrb_l_pos) (by norm_num) hrb_l
  have hrb_ub : r13 b ≤ rb_hi := rpow_le_of_pow_ge (le_of_lt (R13_pos hb0)) (le_of_lt hrb_u_pos) (by norm_num) hrb_u
  have hGa' : 0 < G13 a := by
    unfold G13
    have h4 : ra_lo ^ (4 : ℕ) ≤ (r13 a) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hra_l_pos) hra_le 4
    have h20 : (r13 a) ^ (20 : ℕ) ≤ ra_hi ^ (20 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (r13_pos ha0)) hra_ub 20
    have hm1 : ra_lo ^ (4 : ℕ) * H13 a ≤ (r13 a) ^ (4 : ℕ) * H13 a :=
      mul_le_mul_of_nonneg_right h4 hHa_pos
    have hc0_neg : c0 < 0 := by unfold c0; norm_num
    nlinarith
  have hGb' : G13 b < 0 := by
    unfold G13
    have h4 : (r13 b) ^ (4 : ℕ) ≤ rb_hi ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (r13_pos hb0)) hrb_ub 4
    have h20 : rb_lo ^ (20 : ℕ) ≤ (r13 b) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hrb_l_pos) hrb_le 20
    have hm1 : (r13 b) ^ (4 : ℕ) * H13 b ≤ rb_hi ^ (4 : ℕ) * H13 b :=
      mul_le_mul_of_nonneg_right h4 hHb_pos
    have hc0_neg : c0 < 0 := by unfold c0; norm_num
    nlinarith
  obtain ⟨u, hu, hGu, hG'ne⟩ := exists_root_of_sign_change_and_deriv_neg hab
    (continuousOn_G13 ha0) hGa' hGb' (f' := G13')
    (fun u hu => by
      have hu1 : 1 < u := lt_trans ha1 hu.1
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hfac : 0 < (r13 u) ^ (4 : ℕ) / (21 * u * (C_u u) ^ (3 : ℕ) * R13 u) := by
        positivity [r13_pos hu0, C_u_pos hu0, R13_pos hu0]
      have hr_ge : ra_lo ≤ r13 u := le_trans hra_le (r13_mono ha1 (le_of_lt hu.1))
      have hr16 : ra_lo ^ (16 : ℕ) ≤ (r13 u) ^ (16 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hra_l_pos) hr_ge 16
      have hPp := uP_pos_mono hu0 (le_of_lt hu.2)
      have hPn := uP_neg_mono ha0 (le_of_lt hu.1)
      have hQ := uQ_pos_mono ha0 (le_of_lt hu.1)
      have hQnn := uQ_pos_nonneg ha1
      have hprod : uQ_pos a * ra_lo ^ (16 : ℕ) ≤ uQ_pos u * (r13 u) ^ (16 : ℕ) :=
        mul_le_mul hQ hr16 (pow_nonneg (le_of_lt hra_l_pos) 16) (le_trans hQnn hQ)
      unfold G13'
      exact mul_neg_of_pos_of_neg hfac (by linarith))
  exact ⟨u, hu, hGu, det_curve_ne_zero (lt_trans ha1 hu.1) hGu hG'ne⟩

/-! ## Section 6: Exact Certification of All 6 Off-Diagonal Pairs & 1 Diagonal Root -/

lemma offdiag_root1 :
    ∃ u ∈ Set.Ioo ((47343 : ℝ) / 46423) ((65251 : ℝ) / 63983), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_pos
    (ra_lo := (5006235291 : ℝ) / 4614247009) (ra_hi := (9632671750 : ℝ) / 8878433439)
    (rb_lo := (9353707904 : ℝ) / 8621312465) (rb_hi := (2177008817 : ℝ) / 2006549001)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

lemma offdiag_root2 :
    ∃ u ∈ Set.Ioo ((124161 : ℝ) / 116608) ((86122 : ℝ) / 80883), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_neg
    (ra_lo := (6013072579 : ℝ) / 5524308269) (ra_hi := (8865633493 : ℝ) / 8145002704)
    (rb_lo := (6209487946 : ℝ) / 5704758283) (rb_hi := (10110844729 : ℝ) / 9288998661)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

lemma offdiag_root3 :
    ∃ u ∈ Set.Ioo ((82030 : ℝ) / 74289) ((39346 : ℝ) / 35633), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_pos
    (ra_lo := (4145545765 : ℝ) / 3788916672) (ra_hi := (9956413843 : ℝ) / 9099892883)
    (rb_lo := (6679842701 : ℝ) / 6105195505) (rb_hi := (5566450979 : ℝ) / 5087585594)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

lemma offdiag_root4 :
    ∃ u ∈ Set.Ioo ((7563 : ℝ) / 6740) ((31658 : ℝ) / 28213), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_neg
    (ra_lo := (1000078548 : ℝ) / 911370923) (ra_hi := (309614243 : ℝ) / 282151256)
    (rb_lo := (626125712 : ℝ) / 570587949) (rb_hi := (547297109 : ℝ) / 498751495)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

lemma offdiag_root5 :
    ∃ u ∈ Set.Ioo ((9821 : ℝ) / 7622) ((14698 : ℝ) / 11407), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_pos
    (ra_lo := (8151774 : ℝ) / 7158643) (ra_hi := (7643131 : ℝ) / 6711968)
    (rb_lo := (3058071 : ℝ) / 2685506) (rb_hi := (9252527 : ℝ) / 8125291)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

lemma offdiag_root6 :
    ∃ u ∈ Set.Ioo ((4070 : ℝ) / 1983) ((3754 : ℝ) / 1829), G13 u = 0 ∧
      L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
      L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0 := by
  refine certify_root_neg
    (ra_lo := (27269 : ℝ) / 19982) (ra_hi := (113720 : ℝ) / 83331)
    (rb_lo := (127069 : ℝ) / 93112) (rb_hi := (129071 : ℝ) / 94579)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold R13 S10 C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold H13 N_H C_u c0 p2; norm_num
  · unfold uP_pos uP_neg uQ_pos; norm_num

private noncomputable def P_diag (z : ℝ) : ℝ :=
  2 * z ^ (25 : ℕ) + c0 * z ^ (20 : ℕ) + 2 * p1 * z ^ (4 : ℕ) + p2

private lemma P_diag_lo : P_diag ((203281 : ℝ) / 187431) < 0 := by
  unfold P_diag c0 p1 p2; norm_num

private lemma P_diag_hi : 0 < P_diag ((3 : ℝ) / 2) := by
  unfold P_diag c0 p1 p2; norm_num

private lemma z_lo_pow21 : (11 : ℝ) / 2 < ((203281 : ℝ) / 187431) ^ (21 : ℕ) := by
  norm_num

lemma diag_root :
    ∃ w : ℝ, 0 < w ∧ F1 w w = 0 ∧ F2 w w = 0 ∧
      L11 w w * L22 w w - L12 w w * L21 w w ≠ 0 := by
  have hcont : ContinuousOn P_diag (Set.Icc ((203281 : ℝ) / 187431) ((3 : ℝ) / 2)) := by
    unfold P_diag; exact (by fun_prop : Continuous _).continuousOn
  obtain ⟨z, hz, hPz⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨P_diag_lo, P_diag_hi⟩
  have hz0 : 0 < z := by linarith [hz.1]
  have hzne : z ≠ 0 := ne_of_gt hz0
  generalize hw_eq : z ^ ((1 : ℝ) / 4) = w
  have hw0 : 0 < w := by rw [← hw_eq]; exact Real.rpow_pos_of_pos hz0 _
  have hwne : w ≠ 0 := ne_of_gt hw0
  have hw4 : w ^ (4 : ℤ) = z := by
    rw [← hw_eq, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact rpow_one_div_pow_self (le_of_lt hz0) (by norm_num)
  have hw_zpow : ∀ (k : ℤ), w ^ (4 * k) = z ^ k := fun k => by rw [zpow_mul, hw4]
  have hm20 : w ^ (20 : ℤ) = z ^ (5 : ℕ) := by
    rw [show (20 : ℤ) = 4 * 5 by omega, hw_zpow]; norm_cast
  have hm64a : w ^ (-87 : ℤ) * w ^ (23 : ℤ) = z ^ (-16 : ℤ) := by
    rw [← zpow_add₀ hwne, show (-87 : ℤ) + 23 = 4 * (-16) by omega, hw_zpow]
  have hm64b : w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) := by
    rw [← zpow_add₀ hwne, show (23 : ℤ) + (-87) = 4 * (-16) by omega, hw_zpow]
  have hm80 : w ^ (-40 : ℤ) * w ^ (-40 : ℤ) = z ^ (-20 : ℤ) := by
    rw [← zpow_add₀ hwne, show (-40 : ℤ) + (-40) = 4 * (-20) by omega, hw_zpow]
  refine ⟨w, hw0, ?_, ?_, ?_⟩
  · have hmul : z ^ (20 : ℕ) * F1 w w = P_diag z := by
      unfold F1 P_diag
      rw [hm20, hm64a, hm64b, hm80]
      have h4 : z ^ (20 : ℕ) * z ^ (-16 : ℤ) = z ^ (4 : ℕ) := by
        rw [← zpow_natCast, ← zpow_add₀ hzne,
            show ((20 : ℕ) : ℤ) + (-16 : ℤ) = ((4 : ℕ) : ℤ) by omega, zpow_natCast]
      have hinv : z ^ (20 : ℕ) * z ^ (-20 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hzne]; simp
      calc z ^ (20 : ℕ) * (c0 + z ^ (5 : ℕ) + z ^ (5 : ℕ) + p1 * (z ^ (-16 : ℤ) + z ^ (-16 : ℤ)) +
            p2 * z ^ (-20 : ℤ))
          = 2 * z ^ (25 : ℕ) + c0 * z ^ (20 : ℕ) + 2 * p1 * (z ^ (20 : ℕ) * z ^ (-16 : ℤ)) +
            p2 * (z ^ (20 : ℕ) * z ^ (-20 : ℤ)) := by ring
        _ = 2 * z ^ (25 : ℕ) + c0 * z ^ (20 : ℕ) + 2 * p1 * z ^ (4 : ℕ) + p2 := by
            rw [h4, hinv, mul_one]
    rw [hPz] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 20 hzne)
  · unfold F2; rw [hm64a, hm64b]; ring
  · refine det_ne_zero_of_sym_diag (by unfold L11 L12; rw [hm64a, hm64b]; ring)
      (by unfold L21 L22; rw [hm64a, hm64b]; ring) ?_ ?_
    · -- L11(w, w) = 20 z^5 - 64 p1 z^-16 - 40 p2 z^-20 > 0 (all 3 terms positive!)
      have heq : L11 w w = 20 * z ^ (5 : ℕ) + ((64 : ℝ) * 5016667 / 5000000) * z ^ (-16 : ℤ) +
          ((40 : ℝ) * 3449251 / 2500000) * z ^ (-20 : ℤ) := by
        unfold L11 p1 p2; rw [hm20, hm64a, hm64b, hm80]; ring
      rw [heq]
      exact ne_of_gt (by positivity)
    · -- z^16 * L21(w, w) = 20 * (z^21 - 11/2) > 0 since z > 203281/187431!
      have hmul : z ^ (16 : ℕ) * L21 w w = 20 * (z ^ (21 : ℕ) - (11 : ℝ) / 2) := by
        unfold L21
        rw [hm20, hm64a, hm64b]
        have hinv : z ^ (16 : ℕ) * z ^ (-16 : ℤ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hzne]; simp
        calc z ^ (16 : ℕ) * (20 * z ^ (5 : ℕ) + ((-87 : ℝ) * z ^ (-16 : ℤ) - (23 : ℝ) * z ^ (-16 : ℤ)))
            = 20 * z ^ (21 : ℕ) - 110 * (z ^ (16 : ℕ) * z ^ (-16 : ℤ)) := by ring
          _ = 20 * (z ^ (21 : ℕ) - (11 : ℝ) / 2) := by rw [hinv]; ring
      have h21 : ((203281 : ℝ) / 187431) ^ (21 : ℕ) < z ^ (21 : ℕ) :=
        pow_lt_pow_left₀ hz.1 (by norm_num) (by norm_num)
      intro h0
      rw [h0, mul_zero] at hmul
      linarith only [hmul, h21, z_lo_pow21]

/-! ## Section 7: Assembly of `HasLaurentSystem 2 3 13` -/

private lemma ratio_of_curve {u : ℝ} (hu : 0 < u) :
    (w13 u * t13 u) / (w13 u / t13 u) = (t13 u) ^ (2 : ℕ) := by
  have hwne : w13 u ≠ 0 := ne_of_gt (w13_pos hu)
  have htne : t13 u ≠ 0 := ne_of_gt (t13_pos hu)
  field_simp [hwne, htne]

private lemma ratio_of_curve_swap {u : ℝ} (hu : 0 < u) :
    (w13 u / t13 u) / (w13 u * t13 u) = ((t13 u) ^ (2 : ℕ))⁻¹ := by
  have hwne : w13 u ≠ 0 := ne_of_gt (w13_pos hu)
  have htne : t13 u ≠ 0 := ne_of_gt (t13_pos hu)
  field_simp [hwne, htne]

private lemma t13_sq_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (t13 a) ^ (2 : ℕ) < (t13 b) ^ (2 : ℕ) := by
  have ht : t13 a < t13 b := Real.rpow_lt_rpow (le_of_lt ha) hab (by norm_num)
  exact pow_lt_pow_left₀ ht (le_of_lt (t13_pos ha)) (by norm_num)

private lemma one_lt_t13_sq {u : ℝ} (hu : 1 < u) : 1 < (t13 u) ^ (2 : ℕ) := by
  have ht : 1 < t13 u := by
    unfold t13; exact Real.one_lt_rpow hu (by norm_num)
  nlinarith

end WitnessB23

/-- **Main Theorem (Witness 2):** Elementary, zero-tropical, 100% pure Lean 4 proof of
    `HasLaurentSystem 2 3 13` (13 distinct nondegenerate positive roots for a 2-variable,
    6-monomial system). -/
theorem hasLaurent_B23_13 : HasLaurentSystem 2 3 13 := by
  open WitnessB23 in
  have he0 : e0 = 0 := by funext i; fin_cases i <;> rfl
  refine ⟨sysB23, supp1, ?_, ?_, supp1_card_le, ?_⟩
  · intro i; fin_cases i
    · exact Finset.Subset.rfl
    · intro α hα
      simp only [sysB23] at hα
      rw [ite_eq_right (by decide)] at hα
      simp only [poly2, supp2, supp1, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
      tauto
  · rw [← he0]; simp [supp1]
  · obtain ⟨u1, hu1, hG1, hD1⟩ := offdiag_root1
    obtain ⟨u2, hu2, hG2, hD2⟩ := offdiag_root2
    obtain ⟨u3, hu3, hG3, hD3⟩ := offdiag_root3
    obtain ⟨u4, hu4, hG4, hD4⟩ := offdiag_root4
    obtain ⟨u5, hu5, hG5, hD5⟩ := offdiag_root5
    obtain ⟨u6, hu6, hG6, hD6⟩ := offdiag_root6
    obtain ⟨wd, hwd0, hFd1, hFd2, hDd⟩ := diag_root
    have hu1_1 : 1 < u1 := by linarith [hu1.1]
    have hu2_1 : 1 < u2 := by linarith [hu2.1]
    have hu3_1 : 1 < u3 := by linarith [hu3.1]
    have hu4_1 : 1 < u4 := by linarith [hu4.1]
    have hu5_1 : 1 < u5 := by linarith [hu5.1]
    have hu6_1 : 1 < u6 := by linarith [hu6.1]
    have h12 : u1 < u2 := by linarith [hu1.2, hu2.1]
    have h23 : u2 < u3 := by linarith [hu2.2, hu3.1]
    have h34 : u3 < u4 := by linarith [hu3.2, hu4.1]
    have h45 : u4 < u5 := by linarith [hu4.2, hu5.1]
    have h56 : u5 < u6 := by linarith [hu5.2, hu6.1]
    let roots : Fin 13 → (Fin 2 → ℝ) := fun i =>
      match i.1 with
      | 0  => ![w13 u6 / t13 u6, w13 u6 * t13 u6]
      | 1  => ![w13 u5 / t13 u5, w13 u5 * t13 u5]
      | 2  => ![w13 u4 / t13 u4, w13 u4 * t13 u4]
      | 3  => ![w13 u3 / t13 u3, w13 u3 * t13 u3]
      | 4  => ![w13 u2 / t13 u2, w13 u2 * t13 u2]
      | 5  => ![w13 u1 / t13 u1, w13 u1 * t13 u1]
      | 6  => ![wd, wd]
      | 7  => ![w13 u1 * t13 u1, w13 u1 / t13 u1]
      | 8  => ![w13 u2 * t13 u2, w13 u2 / t13 u2]
      | 9  => ![w13 u3 * t13 u3, w13 u3 / t13 u3]
      | 10 => ![w13 u4 * t13 u4, w13 u4 / t13 u4]
      | 11 => ![w13 u5 * t13 u5, w13 u5 / t13 u5]
      | _  => ![w13 u6 * t13 u6, w13 u6 / t13 u6]
    refine ⟨roots, ?_, ?_⟩
    · -- Prove injectivity of all 13 roots via strict monotonicity of `p 0 / p 1`!
      have hmono : StrictMono (fun i : Fin 13 => roots i 0 / roots i 1) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        · change (w13 u6 / t13 u6) / (w13 u6 * t13 u6) < (w13 u5 / t13 u5) / (w13 u5 * t13 u5)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu6_1),
              ratio_of_curve_swap (lt_trans zero_lt_one hu5_1)]
          exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu5_1)) 2)
            (t13_sq_strictMono (lt_trans zero_lt_one hu5_1) h56)
        · change (w13 u5 / t13 u5) / (w13 u5 * t13 u5) < (w13 u4 / t13 u4) / (w13 u4 * t13 u4)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu5_1),
              ratio_of_curve_swap (lt_trans zero_lt_one hu4_1)]
          exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu4_1)) 2)
            (t13_sq_strictMono (lt_trans zero_lt_one hu4_1) h45)
        · change (w13 u4 / t13 u4) / (w13 u4 * t13 u4) < (w13 u3 / t13 u3) / (w13 u3 * t13 u3)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu4_1),
              ratio_of_curve_swap (lt_trans zero_lt_one hu3_1)]
          exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu3_1)) 2)
            (t13_sq_strictMono (lt_trans zero_lt_one hu3_1) h34)
        · change (w13 u3 / t13 u3) / (w13 u3 * t13 u3) < (w13 u2 / t13 u2) / (w13 u2 * t13 u2)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu3_1),
              ratio_of_curve_swap (lt_trans zero_lt_one hu2_1)]
          exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu2_1)) 2)
            (t13_sq_strictMono (lt_trans zero_lt_one hu2_1) h23)
        · change (w13 u2 / t13 u2) / (w13 u2 * t13 u2) < (w13 u1 / t13 u1) / (w13 u1 * t13 u1)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu2_1),
              ratio_of_curve_swap (lt_trans zero_lt_one hu1_1)]
          exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu1_1)) 2)
            (t13_sq_strictMono (lt_trans zero_lt_one hu1_1) h12)
        · change (w13 u1 / t13 u1) / (w13 u1 * t13 u1) < wd / wd
          rw [ratio_of_curve_swap (lt_trans zero_lt_one hu1_1), div_self (ne_of_gt hwd0)]
          exact inv_lt_one_of_one_lt₀ (one_lt_t13_sq hu1_1)
        · change wd / wd < (w13 u1 * t13 u1) / (w13 u1 / t13 u1)
          rw [div_self (ne_of_gt hwd0), ratio_of_curve (lt_trans zero_lt_one hu1_1)]
          exact one_lt_t13_sq hu1_1
        · change (w13 u1 * t13 u1) / (w13 u1 / t13 u1) < (w13 u2 * t13 u2) / (w13 u2 / t13 u2)
          rw [ratio_of_curve (lt_trans zero_lt_one hu1_1),
              ratio_of_curve (lt_trans zero_lt_one hu2_1)]
          exact t13_sq_strictMono (lt_trans zero_lt_one hu1_1) h12
        · change (w13 u2 * t13 u2) / (w13 u2 / t13 u2) < (w13 u3 * t13 u3) / (w13 u3 / t13 u3)
          rw [ratio_of_curve (lt_trans zero_lt_one hu2_1),
              ratio_of_curve (lt_trans zero_lt_one hu3_1)]
          exact t13_sq_strictMono (lt_trans zero_lt_one hu2_1) h23
        · change (w13 u3 * t13 u3) / (w13 u3 / t13 u3) < (w13 u4 * t13 u4) / (w13 u4 / t13 u4)
          rw [ratio_of_curve (lt_trans zero_lt_one hu3_1),
              ratio_of_curve (lt_trans zero_lt_one hu4_1)]
          exact t13_sq_strictMono (lt_trans zero_lt_one hu3_1) h34
        · change (w13 u4 * t13 u4) / (w13 u4 / t13 u4) < (w13 u5 * t13 u5) / (w13 u5 / t13 u5)
          rw [ratio_of_curve (lt_trans zero_lt_one hu4_1),
              ratio_of_curve (lt_trans zero_lt_one hu5_1)]
          exact t13_sq_strictMono (lt_trans zero_lt_one hu4_1) h45
        · change (w13 u5 * t13 u5) / (w13 u5 / t13 u5) < (w13 u6 * t13 u6) / (w13 u6 / t13 u6)
          rw [ratio_of_curve (lt_trans zero_lt_one hu5_1),
              ratio_of_curve (lt_trans zero_lt_one hu6_1)]
          exact t13_sq_strictMono (lt_trans zero_lt_one hu5_1) h56
      intro i j hij
      exact hmono.injective (by simp only [hij])
    · have mk_pair : ∀ {u : ℝ}, 1 < u → G13 u = 0 →
          (L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
           L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0) →
          IsNondegenPosLaurentRoot sysB23 ![w13 u * t13 u, w13 u / t13 u] ∧
          IsNondegenPosLaurentRoot sysB23 ![w13 u / t13 u, w13 u * t13 u] := by
        intro u hu hG hD
        have hu0 : 0 < u := lt_trans zero_lt_one hu
        have hw0 : 0 < w13 u := w13_pos hu0
        have ht0 : 0 < t13 u := t13_pos hu0
        have hr0 : 0 < r13 u := r13_pos hu0
        have hF1 : F1 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
          have h := F1_curve_eq hu0; rw [hG] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt hr0))
        have hF2 := F2_curve_eq_zero hu0
        refine ⟨isRoot_sysB23 (mul_pos hw0 ht0) (div_pos hw0 ht0) hF1 hF2 hD,
          isRoot_sysB23 (div_pos hw0 ht0) (mul_pos hw0 ht0) ?_ ?_ ?_⟩
        · rw [F1_swap]; exact hF1
        · rw [F2_swap, hF2, neg_zero]
        · rw [det_swap]; exact hD
      have hp1 := mk_pair hu1_1 hG1 hD1
      have hp2 := mk_pair hu2_1 hG2 hD2
      have hp3 := mk_pair hu3_1 hG3 hD3
      have hp4 := mk_pair hu4_1 hG4 hD4
      have hp5 := mk_pair hu5_1 hG5 hD5
      have hp6 := mk_pair hu6_1 hG6 hD6
      have hpd : IsNondegenPosLaurentRoot sysB23 ![wd, wd] :=
        isRoot_sysB23 hwd0 hwd0 hFd1 hFd2 hDd
      intro r
      fin_cases r
      · exact hp6.2
      · exact hp5.2
      · exact hp4.2
      · exact hp3.2
      · exact hp2.2
      · exact hp1.2
      · exact hpd
      · exact hp1.1
      · exact hp2.1
      · exact hp3.1
      · exact hp4.1
      · exact hp5.1
      · exact hp6.1

/-- `B(2, 3) ≥ 13`, 100% machine-checked in Lean 4. -/
theorem bound_B23_ge_13 : AttainsFewnomialBound 2 3 13 :=
  hasLaurent_B23_13.toSparseSystem

end FewnomialElevator
