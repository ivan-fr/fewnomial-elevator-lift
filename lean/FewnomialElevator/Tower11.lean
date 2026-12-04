import FewnomialElevator.SymmetricReduction
import FewnomialElevator.NestedTower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators

namespace FewnomialElevator

/-! # Small-Exponent 2D Nested Tower `1 → 3 → 7 → 11` & Infinite `+3`-Root Tail

We construct an explicit 2-variable, 6-monomial symmetric-antisymmetric Laurent system with
small integer exponents and 4-digit rational coefficients:
```
  e₁ = (4, 0),  e₂ = (0, 4),  e₃ = (-37, 5),  e₄ = (5, -37),  e₀ = (0, 0),  e₅ = (-14, -14),
  p₁ = -10021 / 10000,   c₀ = -21389 / 10000,   p₂ = -261 / 200.
```
Its prefix systems on `3, 4, 5, 6` monomials have `1, 3, 7, 11` distinct nondegenerate positive
roots respectively, giving `NestedTower 2 2 ![1, 3, 7]` and `NestedTower 2 3 ![1, 3, 7, 11]`.

Furthermore, appending diagonal monomials `(6, 6), (8, 8), (10, 10), ...` with alternating tiny
coefficients yields an infinite nested tower `1 → 3 → 7 → 11 → 13 → 16 → 19 → 22 → ...`
(adding `+2` roots at 7 monomials, then `+3` roots at every step thereafter).
-/

namespace Tower11

/-! ## Section 1: Exact Parameters & Curve Reduction (`r(u) = R(u)^(1/9)`) -/

noncomputable abbrev p1 : ℝ := -(10021 : ℝ) / 10000
noncomputable abbrev c0 : ℝ := -(21389 : ℝ) / 10000
noncomputable abbrev p2 : ℝ := -(261 : ℝ) / 200

def e1 : Fin 2 → ℤ := ![4, 0]
def e2 : Fin 2 → ℤ := ![0, 4]
def e3 : Fin 2 → ℤ := ![-37, 5]
def e4 : Fin 2 → ℤ := ![5, -37]
def e0 : Fin 2 → ℤ := ![0, 0]
def e5 : Fin 2 → ℤ := ![-14, -14]

/-- Diagonal tail monomials `e_{6 + j} = (2(j + 3), 2(j + 3))` (`(6,6), (8,8), (10,10), ...`). -/
def eTail (j : ℕ) : Fin 2 → ℤ := ![2 * (j + 3 : ℤ), 2 * (j + 3 : ℤ)]

/-- Ordered exponent table for `6 + m` monomials (`codimension k = 3 + m`). -/
def towerExps (m : ℕ) : Fin (2 + (3 + m) + 1) → (Fin 2 → ℤ) := fun idx =>
  match idx.val with
  | 0 => e1
  | 1 => e2
  | 2 => e3
  | 3 => e4
  | 4 => e0
  | 5 => e5
  | k + 6 => eTail k

lemma towerExps_inj (m : ℕ) : Function.Injective (towerExps m) := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  match av, bv with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 4, 4 => rfl
  | 5, 5 => rfl
  | j + 6, k + 6 =>
    simp only [towerExps, eTail, Matrix.cons_val_zero] at h0
    have hjk : j = k := by push_cast at h0; omega
    exact Fin.ext (by dsimp; omega)
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp [towerExps, e1, e2, e3, e4, e0, e5] at h0 h1
  | 0, k + 6 | 1, k + 6 | 2, k + 6 | 3, k + 6 | 4, k + 6 | 5, k + 6 =>
    simp only [towerExps, e1, e2, e3, e4, e0, e5, eTail, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  | j + 6, 0 | j + 6, 1 | j + 6, 2 | j + 6, 3 | j + 6, 4 | j + 6, 5 =>
    simp only [towerExps, e1, e2, e3, e4, e0, e5, eTail, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega

/-- Coefficient table parameterized by tail coefficients `a : Fin m → ℝ`. -/
noncomputable def towerCoeffs {m : ℕ} (a : Fin m → ℝ) : Fin 2 → Fin (2 + (3 + m) + 1) → ℝ :=
  fun i idx =>
    if i = 0 then
      match idx.val with
      | 0 => 1
      | 1 => 1
      | 2 => p1
      | 3 => p1
      | 4 => c0
      | 5 => p2
      | j + 6 => if h : j < m then a ⟨j, h⟩ else 0
    else
      match idx.val with
      | 0 => 1
      | 1 => -1
      | 2 => 1
      | 3 => -1
      | _ => 0

/-! ### 1D Curve Functions for `F₂ = (x⁴ - y⁴) + (x⁻³⁷ y⁵ - x⁵ y⁻³⁷) = 0` -/

noncomputable def S20 (u : ℝ) : ℝ :=
  1 + (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + (u ^ (4 : ℤ) + u ^ (-4 : ℤ)) +
      (u ^ (6 : ℤ) + u ^ (-6 : ℤ)) + (u ^ (8 : ℤ) + u ^ (-8 : ℤ)) +
      (u ^ (10 : ℤ) + u ^ (-10 : ℤ)) + (u ^ (12 : ℤ) + u ^ (-12 : ℤ)) +
      (u ^ (14 : ℤ) + u ^ (-14 : ℤ)) + (u ^ (16 : ℤ) + u ^ (-16 : ℤ)) +
      (u ^ (18 : ℤ) + u ^ (-18 : ℤ)) + (u ^ (20 : ℤ) + u ^ (-20 : ℤ))

noncomputable def C_u (u : ℝ) : ℝ := u + u⁻¹
noncomputable def R_u (u : ℝ) : ℝ := S20 u / C_u u
noncomputable def r_u (u : ℝ) : ℝ := (R_u u) ^ ((1 : ℝ) / 9)
noncomputable def w_u (u : ℝ) : ℝ := (R_u u) ^ ((1 : ℝ) / 36)
noncomputable def t_u (u : ℝ) : ℝ := u ^ ((1 : ℝ) / 2)

noncomputable def N_H (u : ℝ) : ℝ :=
  2 + 2 * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + 2 * (u ^ (4 : ℤ) + u ^ (-4 : ℤ)) +
      2 * (u ^ (6 : ℤ) + u ^ (-6 : ℤ)) + 2 * (u ^ (8 : ℤ) + u ^ (-8 : ℤ)) +
      2 * (u ^ (10 : ℤ) + u ^ (-10 : ℤ)) + 2 * (u ^ (12 : ℤ) + u ^ (-12 : ℤ)) +
      2 * (u ^ (14 : ℤ) + u ^ (-14 : ℤ)) + 2 * (u ^ (16 : ℤ) + u ^ (-16 : ℤ)) +
      2 * (u ^ (18 : ℤ) + u ^ (-18 : ℤ)) -
      (21 : ℝ) / 10000 * (u ^ (20 : ℤ) + u ^ (-20 : ℤ)) -
      (21 : ℝ) / 10000 * (u ^ (22 : ℤ) + u ^ (-22 : ℤ))

noncomputable def H_u (u : ℝ) : ℝ := N_H u / C_u u

/-- `u * C_u(u)² * R_u'(u)` — all 11 terms strictly positive and strictly increasing on `u > 1`! -/
noncomputable def uN_Rp (u : ℝ) : ℝ :=
  2 * (u ^ (1 : ℤ) - u ^ (-1 : ℤ)) + 6 * (u ^ (3 : ℤ) - u ^ (-3 : ℤ)) +
  10 * (u ^ (5 : ℤ) - u ^ (-5 : ℤ)) + 14 * (u ^ (7 : ℤ) - u ^ (-7 : ℤ)) +
  18 * (u ^ (9 : ℤ) - u ^ (-9 : ℤ)) + 22 * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) +
  26 * (u ^ (13 : ℤ) - u ^ (-13 : ℤ)) + 30 * (u ^ (15 : ℤ) - u ^ (-15 : ℤ)) +
  34 * (u ^ (17 : ℤ) - u ^ (-17 : ℤ)) + 38 * (u ^ (19 : ℤ) - u ^ (-19 : ℤ)) +
  19 * (u ^ (21 : ℤ) - u ^ (-21 : ℤ))

/-- Positive increasing part of `u * C_u(u)² * H_u'(u)`. -/
noncomputable def Hp_pos (u : ℝ) : ℝ :=
  4 * (u ^ (1 : ℤ) - u ^ (-1 : ℤ)) + 12 * (u ^ (3 : ℤ) - u ^ (-3 : ℤ)) +
  20 * (u ^ (5 : ℤ) - u ^ (-5 : ℤ)) + 28 * (u ^ (7 : ℤ) - u ^ (-7 : ℤ)) +
  36 * (u ^ (9 : ℤ) - u ^ (-9 : ℤ)) + 44 * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) +
  52 * (u ^ (13 : ℤ) - u ^ (-13 : ℤ)) + 60 * (u ^ (15 : ℤ) - u ^ (-15 : ℤ)) +
  68 * (u ^ (17 : ℤ) - u ^ (-17 : ℤ)) + (339559 : ℝ) / 10000 * (u ^ (19 : ℤ) - u ^ (-19 : ℤ))

/-- Negative increasing part of `u * C_u(u)² * H_u'(u)`. -/
noncomputable def Hp_neg (u : ℝ) : ℝ :=
  (441 : ℝ) / 5000 * (u ^ (21 : ℤ) - u ^ (-21 : ℤ)) +
  (441 : ℝ) / 10000 * (u ^ (23 : ℤ) - u ^ (-23 : ℤ))

noncomputable def uN_Hp (u : ℝ) : ℝ := Hp_pos u - Hp_neg u

noncomputable def R_u' (u : ℝ) : ℝ := uN_Rp u / (u * (C_u u) ^ (2 : ℕ))
noncomputable def H_u' (u : ℝ) : ℝ := uN_Hp u / (u * (C_u u) ^ (2 : ℕ))

/-- Unified reduced 1D equation `G_gen c8 c1 tail u = H_u u + c8 * r_u(u)^8 + c1 * r_u(u) + ∑ a_j r_u(u)^{j+11}`. -/
noncomputable def G_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (u : ℝ) : ℝ :=
  H_u u + c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u + ∑ j : Fin m, a j * (r_u u) ^ (j.val + 11)

/-- Unified derivative of `G_gen`. -/
noncomputable def G_gen' {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (u : ℝ) : ℝ :=
  H_u' u + (8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u +
    ∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * (r_u u) ^ (j.val + 11)) *
    (R_u' u / (9 * R_u u))

/-- Unified diagonal polynomial in `s = w⁴ > 0`. -/
noncomputable def D_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (s : ℝ) : ℝ :=
  2 * s ^ (9 : ℕ) + c8 * s ^ (8 : ℕ) + c1 * s + 2 * p1 + ∑ j : Fin m, a j * s ^ (j.val + 11)

noncomputable def D_gen' {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (s : ℝ) : ℝ :=
  18 * s ^ (8 : ℕ) + 8 * c8 * s ^ (7 : ℕ) + c1 +
    ∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * s ^ (j.val + 10)

/-! ## Section 2: Positivity, Monotonicity & Exact Derivatives -/

lemma C_u_pos {u : ℝ} (hu : 0 < u) : 0 < C_u u := by unfold C_u; positivity
lemma S20_pos {u : ℝ} (hu : 0 < u) : 0 < S20 u := by unfold S20; positivity
lemma R_u_pos {u : ℝ} (hu : 0 < u) : 0 < R_u u := div_pos (S20_pos hu) (C_u_pos hu)
lemma r_u_pos {u : ℝ} (hu : 0 < u) : 0 < r_u u := Real.rpow_pos_of_pos (R_u_pos hu) _
lemma w_u_pos {u : ℝ} (hu : 0 < u) : 0 < w_u u := Real.rpow_pos_of_pos (R_u_pos hu) _
lemma t_u_pos {u : ℝ} (hu : 0 < u) : 0 < t_u u := Real.rpow_pos_of_pos hu _

lemma r_u_pow_9 {u : ℝ} (hu : 0 < u) : (r_u u) ^ (9 : ℕ) = R_u u :=
  rpow_one_div_pow_self (le_of_lt (R_u_pos hu)) (by norm_num)

lemma w_u_pow_4 {u : ℝ} (hu : 0 < u) : (w_u u) ^ (4 : ℕ) = r_u u := by
  unfold w_u r_u
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (R_u_pos hu))]
  norm_num

lemma w_u_pow_36 {u : ℝ} (hu : 0 < u) : (w_u u) ^ (36 : ℕ) = R_u u :=
  rpow_one_div_pow_self (le_of_lt (R_u_pos hu)) (by norm_num)

lemma t_u_sq {u : ℝ} (hu : 0 < u) : (t_u u) ^ (2 : ℕ) = u :=
  rpow_one_div_pow_self (le_of_lt hu) (by norm_num)

lemma sym_add_strictMono (k : ℤ) (hk : 0 < k) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    a ^ k + a ^ (-k) < b ^ k + b ^ (-k) := by
  have hkn : k = (k.toNat : ℤ) := by omega
  have hkp : 0 < k.toNat := by omega
  rw [hkn]
  set n := k.toNat
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have h1 : a ^ n < b ^ n := pow_lt_pow_left₀ hab (le_of_lt ha0) (ne_of_gt hkp)
  have h2 : (1 : ℝ) ≤ a ^ n := one_le_pow₀ ha
  have h3 : 1 < a ^ n * b ^ n := by nlinarith
  have h4 : (b ^ n - a ^ n) * (a ^ n * b ^ n - 1) > 0 := mul_pos (by linarith) (by linarith)
  simp only [zpow_natCast, zpow_neg]
  have ha_ne : a ^ n ≠ 0 := pow_ne_zero n (ne_of_gt ha0)
  have hb_ne : b ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hb0)
  rw [← sub_pos]
  have hid : (b ^ n + (b ^ n)⁻¹) - (a ^ n + (a ^ n)⁻¹) =
      (b ^ n - a ^ n) * (a ^ n * b ^ n - 1) / (a ^ n * b ^ n) := by
    field_simp [ha_ne, hb_ne]; ring
  rw [hid]
  exact div_pos h4 (mul_pos (pow_pos ha0 n) (pow_pos hb0 n))

lemma sym_sub_strictMono (k : ℤ) (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a ^ k - a ^ (-k) < b ^ k - b ^ (-k) := by
  have hkn : k = (k.toNat : ℤ) := by omega
  have hkp : 0 < k.toNat := by omega
  rw [hkn]
  set n := k.toNat
  have hb : 0 < b := lt_trans ha hab
  simp only [zpow_natCast, zpow_neg]
  have h1 : a ^ n < b ^ n := pow_lt_pow_left₀ hab (le_of_lt ha) (ne_of_gt hkp)
  have h2 : (b ^ n)⁻¹ < (a ^ n)⁻¹ := inv_strictAnti₀ (pow_pos ha n) h1
  linarith

lemma sym_sub_pos (k : ℤ) (hk : 0 < k) {u : ℝ} (hu : 1 < u) :
    0 < u ^ k - u ^ (-k) := by
  have h := sym_sub_strictMono k hk zero_lt_one hu
  simpa using h

lemma C_u_strictMono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : C_u a < C_u b := by
  have h := sym_add_strictMono 1 one_pos ha hab
  simpa [C_u] using h

lemma S20_strictMono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : S20 a < S20 b := by
  unfold S20
  have h2 := sym_add_strictMono 2 (by norm_num) ha hab
  have h4 := sym_add_strictMono 4 (by norm_num) ha hab
  have h6 := sym_add_strictMono 6 (by norm_num) ha hab
  have h8 := sym_add_strictMono 8 (by norm_num) ha hab
  have h10 := sym_add_strictMono 10 (by norm_num) ha hab
  have h12 := sym_add_strictMono 12 (by norm_num) ha hab
  have h14 := sym_add_strictMono 14 (by norm_num) ha hab
  have h16 := sym_add_strictMono 16 (by norm_num) ha hab
  have h18 := sym_add_strictMono 18 (by norm_num) ha hab
  have h20 := sym_add_strictMono 20 (by norm_num) ha hab
  linarith

lemma uN_Rp_pos {u : ℝ} (hu : 1 < u) : 0 < uN_Rp u := by
  unfold uN_Rp
  have h1 := sym_sub_pos 1 (by norm_num) hu
  have h3 := sym_sub_pos 3 (by norm_num) hu
  have h5 := sym_sub_pos 5 (by norm_num) hu
  have h7 := sym_sub_pos 7 (by norm_num) hu
  have h9 := sym_sub_pos 9 (by norm_num) hu
  have h11 := sym_sub_pos 11 (by norm_num) hu
  have h13 := sym_sub_pos 13 (by norm_num) hu
  have h15 := sym_sub_pos 15 (by norm_num) hu
  have h17 := sym_sub_pos 17 (by norm_num) hu
  have h19 := sym_sub_pos 19 (by norm_num) hu
  have h21 := sym_sub_pos 21 (by norm_num) hu
  linarith

lemma uN_Rp_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) : uN_Rp a < uN_Rp b := by
  unfold uN_Rp
  have h1 := sym_sub_strictMono 1 (by norm_num) ha hab
  have h3 := sym_sub_strictMono 3 (by norm_num) ha hab
  have h5 := sym_sub_strictMono 5 (by norm_num) ha hab
  have h7 := sym_sub_strictMono 7 (by norm_num) ha hab
  have h9 := sym_sub_strictMono 9 (by norm_num) ha hab
  have h11 := sym_sub_strictMono 11 (by norm_num) ha hab
  have h13 := sym_sub_strictMono 13 (by norm_num) ha hab
  have h15 := sym_sub_strictMono 15 (by norm_num) ha hab
  have h17 := sym_sub_strictMono 17 (by norm_num) ha hab
  have h19 := sym_sub_strictMono 19 (by norm_num) ha hab
  have h21 := sym_sub_strictMono 21 (by norm_num) ha hab
  linarith

lemma Hp_pos_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) : Hp_pos a < Hp_pos b := by
  unfold Hp_pos
  have h1 := sym_sub_strictMono 1 (by norm_num) ha hab
  have h3 := sym_sub_strictMono 3 (by norm_num) ha hab
  have h5 := sym_sub_strictMono 5 (by norm_num) ha hab
  have h7 := sym_sub_strictMono 7 (by norm_num) ha hab
  have h9 := sym_sub_strictMono 9 (by norm_num) ha hab
  have h11 := sym_sub_strictMono 11 (by norm_num) ha hab
  have h13 := sym_sub_strictMono 13 (by norm_num) ha hab
  have h15 := sym_sub_strictMono 15 (by norm_num) ha hab
  have h17 := sym_sub_strictMono 17 (by norm_num) ha hab
  have h19 := sym_sub_strictMono 19 (by norm_num) ha hab
  linarith

lemma Hp_pos_pos {u : ℝ} (hu : 1 < u) : 0 < Hp_pos u := by
  have h := Hp_pos_strictMono zero_lt_one hu
  simpa [Hp_pos] using h

lemma Hp_neg_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) : Hp_neg a < Hp_neg b := by
  unfold Hp_neg
  have h21 := sym_sub_strictMono 21 (by norm_num) ha hab
  have h23 := sym_sub_strictMono 23 (by norm_num) ha hab
  linarith

lemma Hp_neg_pos {u : ℝ} (hu : 1 < u) : 0 < Hp_neg u := by
  have h := Hp_neg_strictMono zero_lt_one hu
  simpa [Hp_neg] using h

private lemma hasDerivAt_zpow_sym_add (k : ℤ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t => t ^ k + t ^ (-k))
      (((k : ℝ) * (u ^ k - u ^ (-k))) / u) u := by
  have h1 := hasDerivAt_zpow k u (Or.inl hu)
  have h2 := hasDerivAt_zpow (-k) u (Or.inl hu)
  convert h1.add h2 using 1
  have hz1 : u ^ (k - 1) = u ^ k / u := by
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_neg_one]; field_simp [hu]
  have hz2 : u ^ (-k - 1) = u ^ (-k) / u := by
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_neg_one]; field_simp [hu]
  rw [hz1, hz2]; simp only [Int.cast_neg]; field_simp [hu]; ring

set_option maxHeartbeats 800000 in
lemma hasDerivAt_R_u {u : ℝ} (hu : 0 < u) : HasDerivAt R_u (R_u' u) u := by
  have hune : u ≠ 0 := ne_of_gt hu
  have hCne : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  have hC : HasDerivAt C_u ((u - u⁻¹) / u) u := by
    have h := hasDerivAt_zpow_sym_add 1 hune
    convert h using 1
    · funext t; simp [C_u]
    · simp
  have hS : HasDerivAt S20
      ((2 * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) + 4 * (u ^ (4 : ℤ) - u ^ (-4 : ℤ)) +
        6 * (u ^ (6 : ℤ) - u ^ (-6 : ℤ)) + 8 * (u ^ (8 : ℤ) - u ^ (-8 : ℤ)) +
        10 * (u ^ (10 : ℤ) - u ^ (-10 : ℤ)) + 12 * (u ^ (12 : ℤ) - u ^ (-12 : ℤ)) +
        14 * (u ^ (14 : ℤ) - u ^ (-14 : ℤ)) + 16 * (u ^ (16 : ℤ) - u ^ (-16 : ℤ)) +
        18 * (u ^ (18 : ℤ) - u ^ (-18 : ℤ)) + 20 * (u ^ (20 : ℤ) - u ^ (-20 : ℤ))) / u) u := by
    have h2 := hasDerivAt_zpow_sym_add 2 hune
    have h4 := hasDerivAt_zpow_sym_add 4 hune
    have h6 := hasDerivAt_zpow_sym_add 6 hune
    have h8 := hasDerivAt_zpow_sym_add 8 hune
    have h10 := hasDerivAt_zpow_sym_add 10 hune
    have h12 := hasDerivAt_zpow_sym_add 12 hune
    have h14 := hasDerivAt_zpow_sym_add 14 hune
    have h16 := hasDerivAt_zpow_sym_add 16 hune
    have h18 := hasDerivAt_zpow_sym_add 18 hune
    have h20 := hasDerivAt_zpow_sym_add 20 hune
    have hall := ((((((((((hasDerivAt_const u (1 : ℝ)).add h2).add h4).add h6).add h8).add h10).add h12).add h14).add h16).add h18).add h20
    convert hall using 1
    · funext t; rfl
    · simp only [Int.cast_ofNat]; ring
  have hq := hS.div hC hCne
  have hfun : (S20 / C_u) = R_u := rfl
  rw [hfun] at hq
  convert hq using 1
  unfold R_u' uN_Rp S20 C_u
  simp only [zpow_neg, zpow_natCast, zpow_one]
  field_simp [hune, hCne]
  ring

set_option maxHeartbeats 800000 in
lemma hasDerivAt_H_u {u : ℝ} (hu : 0 < u) : HasDerivAt H_u (H_u' u) u := by
  have hune : u ≠ 0 := ne_of_gt hu
  have hCne : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  have hC : HasDerivAt C_u ((u - u⁻¹) / u) u := by
    have h := hasDerivAt_zpow_sym_add 1 hune
    convert h using 1
    · funext t; simp [C_u]
    · simp
  have hN : HasDerivAt N_H
      ((4 * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) + 8 * (u ^ (4 : ℤ) - u ^ (-4 : ℤ)) +
        12 * (u ^ (6 : ℤ) - u ^ (-6 : ℤ)) + 16 * (u ^ (8 : ℤ) - u ^ (-8 : ℤ)) +
        20 * (u ^ (10 : ℤ) - u ^ (-10 : ℤ)) + 24 * (u ^ (12 : ℤ) - u ^ (-12 : ℤ)) +
        28 * (u ^ (14 : ℤ) - u ^ (-14 : ℤ)) + 32 * (u ^ (16 : ℤ) - u ^ (-16 : ℤ)) +
        36 * (u ^ (18 : ℤ) - u ^ (-18 : ℤ)) -
        (21 : ℝ) / 500 * (u ^ (20 : ℤ) - u ^ (-20 : ℤ)) -
        (231 : ℝ) / 5000 * (u ^ (22 : ℤ) - u ^ (-22 : ℤ))) / u) u := by
    have h2 := (hasDerivAt_zpow_sym_add 2 hune).const_mul 2
    have h4 := (hasDerivAt_zpow_sym_add 4 hune).const_mul 2
    have h6 := (hasDerivAt_zpow_sym_add 6 hune).const_mul 2
    have h8 := (hasDerivAt_zpow_sym_add 8 hune).const_mul 2
    have h10 := (hasDerivAt_zpow_sym_add 10 hune).const_mul 2
    have h12 := (hasDerivAt_zpow_sym_add 12 hune).const_mul 2
    have h14 := (hasDerivAt_zpow_sym_add 14 hune).const_mul 2
    have h16 := (hasDerivAt_zpow_sym_add 16 hune).const_mul 2
    have h18 := (hasDerivAt_zpow_sym_add 18 hune).const_mul 2
    have h20 := (hasDerivAt_zpow_sym_add 20 hune).const_mul ((21 : ℝ) / 10000)
    have h22 := (hasDerivAt_zpow_sym_add 22 hune).const_mul ((21 : ℝ) / 10000)
    have hall := (((((((((((hasDerivAt_const u (2 : ℝ)).add h2).add h4).add h6).add h8).add h10).add h12).add h14).add h16).add h18).sub h20).sub h22
    convert hall using 1
    · funext t; rfl
    · simp only [Int.cast_ofNat]; ring
  have hq := hN.div hC hCne
  have hfun : (N_H / C_u) = H_u := rfl
  rw [hfun] at hq
  convert hq using 1
  unfold H_u' uN_Hp Hp_pos Hp_neg N_H C_u
  simp only [zpow_neg, zpow_natCast, zpow_one]
  field_simp [hune, hCne]
  ring

lemma R_u'_pos {u : ℝ} (hu : 1 < u) : 0 < R_u' u := by
  unfold R_u'
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  exact div_pos (uN_Rp_pos hu) (mul_pos hu0 (pow_pos (C_u_pos hu0) 2))

lemma R_u_strictMono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : R_u a < R_u b := by
  have hd : ∀ x ∈ Set.Ioo a b, 0 < R_u' x := fun x hx => R_u'_pos (lt_of_le_of_lt ha hx.1)
  have hcont : ContinuousOn R_u (Set.Icc a b) := fun x hx =>
    (hasDerivAt_R_u (lt_of_lt_of_le zero_lt_one (le_trans ha hx.1))).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt R_u (R_u' x) x := fun x hx =>
    hasDerivAt_R_u (lt_trans zero_lt_one (lt_of_le_of_lt ha hx.1))
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    (fun x hx => by
      have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
      rw [(hdiff x hx').deriv]; exact hd x hx')
    (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) hab

lemma r_u_strictMono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : r_u a < r_u b :=
  Real.rpow_lt_rpow (le_of_lt (R_u_pos (lt_of_lt_of_le zero_lt_one ha)))
    (R_u_strictMono ha hab) (by norm_num)

lemma hasDerivAt_r_u_pow (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => (r_u t) ^ k) ((k : ℝ) * (r_u u) ^ k * (R_u' u / (9 * R_u u))) u := by
  have hRpos : 0 < R_u u := R_u_pos hu
  have hRne : R_u u ≠ 0 := ne_of_gt hRpos
  have hr : HasDerivAt r_u (r_u u * (R_u' u / (9 * R_u u))) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 9) (Or.inl hRne)).comp u (hasDerivAt_R_u hu)
    have hfun : ((fun x : ℝ => x ^ ((1 : ℝ) / 9)) ∘ R_u) = r_u := rfl
    rw [hfun] at h
    convert h using 1
    unfold r_u
    have hpow : (R_u u) ^ ((1 : ℝ) / 9 - 1) = (R_u u) ^ ((1 : ℝ) / 9) / R_u u := by
      rw [Real.rpow_sub hRpos, Real.rpow_one]
    rw [hpow]; ring
  have hpk := hr.pow k
  convert hpk using 1
  cases k with
  | zero => simp
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hpow : (r_u u) ^ m * r_u u = (r_u u) ^ (m + 1) := by rw [pow_succ]
    calc ((m + 1 : ℕ) : ℝ) * (r_u u) ^ (m + 1) * (R_u' u / (9 * R_u u))
        = ((m + 1 : ℕ) : ℝ) * ((r_u u) ^ m * r_u u) * (R_u' u / (9 * R_u u)) := by rw [hpow]
      _ = ((m + 1 : ℕ) : ℝ) * (r_u u) ^ m * (r_u u * (R_u' u / (9 * R_u u))) := by ring

lemma hasDerivAt_G_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G_gen c8 c1 a) (G_gen' c8 c1 a u) u := by
  have hH := hasDerivAt_H_u hu
  have hr8 := (hasDerivAt_r_u_pow 8 hu).const_mul c8
  have hr1 : HasDerivAt (fun t => c1 * r_u t) (c1 * (r_u u * (R_u' u / (9 * R_u u)))) u := by
    have h := (hasDerivAt_r_u_pow 1 hu).const_mul c1
    simpa only [pow_one, Nat.cast_one, one_mul] using h
  have hsum : HasDerivAt (fun t => ∑ j : Fin m, a j * (r_u t) ^ (j.val + 11))
      (∑ j : Fin m, a j * (((j.val + 11 : ℕ) : ℝ) * (r_u u) ^ (j.val + 11) * (R_u' u / (9 * R_u u)))) u :=
    HasDerivAt.fun_sum (fun j _ => (hasDerivAt_r_u_pow (j.val + 11) hu).const_mul (a j))
  have hall := ((hH.add hr8).add hr1).add hsum
  convert hall using 1
  · funext t; rfl
  · unfold G_gen'
    simp only [Nat.cast_ofNat]
    rw [add_mul, add_mul, Finset.sum_mul]
    have hsc : ∑ j : Fin m, a j * (((j.val + 11 : ℕ) : ℝ) * (r_u u) ^ (j.val + 11) * (R_u' u / (9 * R_u u))) =
        ∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * (r_u u) ^ (j.val + 11) * (R_u' u / (9 * R_u u)) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsc]; ring

lemma hasDerivAt_D_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (D_gen c8 c1 a) (D_gen' c8 c1 a s) s := by
  have h1 := ((hasDerivAt_pow 9 s).const_mul (2 : ℝ))
  have h2 := ((hasDerivAt_pow 8 s).const_mul c8)
  have h3 := (hasDerivAt_id s).const_mul c1
  have h4 := hasDerivAt_const s (2 * p1)
  have hsum : HasDerivAt (fun t => ∑ j : Fin m, a j * t ^ (j.val + 11))
      (∑ j : Fin m, a j * (((j.val + 11 : ℕ) : ℝ) * s ^ (j.val + 10))) s :=
    HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow (j.val + 11) s).const_mul (a j))
  have hall := (((h1.add h2).add h3).add h4).add hsum
  convert hall using 1
  · funext t; unfold D_gen; simp only [Pi.add_apply, id_eq]
  · unfold D_gen'
    have hsc : ∑ j : Fin m, a j * (((j.val + 11 : ℕ) : ℝ) * s ^ (j.val + 10)) =
        ∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * s ^ (j.val + 10) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsc]; ring

/-! ## Section 3: Curve & Diagonal Embedding into `towerPrefixSys` -/

/-- Explicit bivariate evaluation of the `l`-th prefix (`l ≥ 1`, i.e. ≥ 4 monomials, up to `6 + m` mons). -/
noncomputable def F1_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (x y : ℝ) : ℝ :=
  x ^ (4 : ℤ) + y ^ (4 : ℤ) + p1 * (x ^ (-37 : ℤ) * y ^ (5 : ℤ) + x ^ (5 : ℤ) * y ^ (-37 : ℤ)) +
    c8 + c1 * (x ^ (-14 : ℤ) * y ^ (-14 : ℤ)) +
    ∑ j : Fin m, a j * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))

noncomputable def F2_sym (x y : ℝ) : ℝ :=
  (x ^ (4 : ℤ) - y ^ (4 : ℤ)) + (x ^ (-37 : ℤ) * y ^ (5 : ℤ) - x ^ (5 : ℤ) * y ^ (-37 : ℤ))

noncomputable def L11_gen {m : ℕ} (c1 : ℝ) (a : Fin m → ℝ) (x y : ℝ) : ℝ :=
  4 * x ^ (4 : ℤ) + p1 * ((-37 : ℝ) * (x ^ (-37 : ℤ) * y ^ (5 : ℤ)) + (5 : ℝ) * (x ^ (5 : ℤ) * y ^ (-37 : ℤ))) +
    c1 * ((-14 : ℝ) * (x ^ (-14 : ℤ) * y ^ (-14 : ℤ))) +
    ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))

noncomputable def L12_gen {m : ℕ} (c1 : ℝ) (a : Fin m → ℝ) (x y : ℝ) : ℝ :=
  4 * y ^ (4 : ℤ) + p1 * ((5 : ℝ) * (x ^ (-37 : ℤ) * y ^ (5 : ℤ)) + (-37 : ℝ) * (x ^ (5 : ℤ) * y ^ (-37 : ℤ))) +
    c1 * ((-14 : ℝ) * (x ^ (-14 : ℤ) * y ^ (-14 : ℤ))) +
    ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))

noncomputable def L21_sym (x y : ℝ) : ℝ :=
  4 * x ^ (4 : ℤ) + ((-37 : ℝ) * (x ^ (-37 : ℤ) * y ^ (5 : ℤ)) - (5 : ℝ) * (x ^ (5 : ℤ) * y ^ (-37 : ℤ)))

noncomputable def L22_sym (x y : ℝ) : ℝ :=
  -4 * y ^ (4 : ℤ) + ((5 : ℝ) * (x ^ (-37 : ℤ) * y ^ (5 : ℤ)) - (-37 : ℝ) * (x ^ (5 : ℤ) * y ^ (-37 : ℤ)))

lemma F1_gen_swap {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) (x y : ℝ) :
    F1_gen c8 c1 a y x = F1_gen c8 c1 a x y := by
  unfold F1_gen
  have hs : ∑ j : Fin m, a j * (y ^ (2 * (j.val + 3 : ℤ)) * x ^ (2 * (j.val + 3 : ℤ))) =
      ∑ j : Fin m, a j * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ))) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [hs]; ring

lemma F2_sym_swap (x y : ℝ) : F2_sym y x = -F2_sym x y := by unfold F2_sym; ring

lemma det_gen_swap {m : ℕ} (c1 : ℝ) (a : Fin m → ℝ) (x y : ℝ) :
    L11_gen c1 a y x * L22_sym y x - L12_gen c1 a y x * L21_sym y x =
    L11_gen c1 a x y * L22_sym x y - L12_gen c1 a x y * L21_sym x y := by
  have h1 : L11_gen c1 a y x = L12_gen c1 a x y := by
    unfold L11_gen L12_gen
    have hs : ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) *
          (y ^ (2 * (j.val + 3 : ℤ)) * x ^ (2 * (j.val + 3 : ℤ))) =
        ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) *
          (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ))) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]; ring
  have h2 : L12_gen c1 a y x = L11_gen c1 a x y := by
    unfold L11_gen L12_gen
    have hs : ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) *
          (y ^ (2 * (j.val + 3 : ℤ)) * x ^ (2 * (j.val + 3 : ℤ))) =
        ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) *
          (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ))) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]; ring
  have h3 : L21_sym y x = -L22_sym x y := by unfold L21_sym L22_sym; ring
  have h4 : L22_sym y x = -L21_sym x y := by unfold L21_sym L22_sym; ring
  rw [h1, h2, h3, h4]; ring

lemma S20_mul_diff (u : ℝ) (hu : u ≠ 0) :
    S20 u * (u - u⁻¹) = u ^ (21 : ℤ) - u ^ (-21 : ℤ) := by
  unfold S20
  simp only [zpow_neg, zpow_natCast]
  field_simp [hu]; ring

lemma N_H_eq (u : ℝ) (hu : u ≠ 0) :
    N_H u = S20 u * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + p1 * (u ^ (21 : ℤ) + u ^ (-21 : ℤ)) * C_u u := by
  unfold N_H S20 C_u p1
  simp only [zpow_neg, zpow_natCast]
  field_simp [hu]; ring

lemma curve_monomials {u : ℝ} (hu : 0 < u) :
    let x := w_u u * t_u u
    let y := w_u u / t_u u
    x ^ (4 : ℤ) = r_u u * u ^ (2 : ℤ) ∧
    y ^ (4 : ℤ) = r_u u * u ^ (-2 : ℤ) ∧
    x ^ (-37 : ℤ) * y ^ (5 : ℤ) = (r_u u) ^ (-8 : ℤ) * u ^ (-21 : ℤ) ∧
    x ^ (5 : ℤ) * y ^ (-37 : ℤ) = (r_u u) ^ (-8 : ℤ) * u ^ (21 : ℤ) ∧
    x ^ (-14 : ℤ) * y ^ (-14 : ℤ) = (r_u u) ^ (-7 : ℤ) := by
  intro x y
  have hw0 : 0 < w_u u := w_u_pos hu
  have ht0 : 0 < t_u u := t_u_pos hu
  have hr0 : 0 < r_u u := r_u_pos hu
  have hw4 : (w_u u) ^ (4 : ℤ) = r_u u := by simpa using w_u_pow_4 hu
  have ht2 : (t_u u) ^ (2 : ℤ) = u := by simpa using t_u_sq hu
  have h1 : x ^ (4 : ℤ) = r_u u * u ^ (2 : ℤ) := by
    simp only [x, mul_zpow, hw4]
    have : (t_u u) ^ (4 : ℤ) = ((t_u u) ^ (2 : ℤ)) ^ (2 : ℤ) := by rw [← zpow_mul]; rfl
    rw [this, ht2]
  have h2 : y ^ (4 : ℤ) = r_u u * u ^ (-2 : ℤ) := by
    simp only [y, div_zpow, hw4]
    have : (t_u u) ^ (4 : ℤ) = ((t_u u) ^ (2 : ℤ)) ^ (2 : ℤ) := by rw [← zpow_mul]; rfl
    rw [this, ht2, div_eq_mul_inv, ← zpow_neg]
  have h3 : x ^ (-37 : ℤ) * y ^ (5 : ℤ) = (r_u u) ^ (-8 : ℤ) * u ^ (-21 : ℤ) := by
    simp only [x, y, mul_zpow, div_zpow]
    have hw32 : (w_u u) ^ (-37 : ℤ) * (w_u u) ^ (5 : ℤ) = (r_u u) ^ (-8 : ℤ) := by
      rw [← zpow_add₀ (ne_of_gt hw0)]
      have : (-37 : ℤ) + 5 = 4 * (-8 : ℤ) := by norm_num
      rw [this, zpow_mul, hw4]
    have ht42 : (t_u u) ^ (-37 : ℤ) / (t_u u) ^ (5 : ℤ) = u ^ (-21 : ℤ) := by
      rw [← zpow_sub₀ (ne_of_gt ht0)]
      have : (-37 : ℤ) - 5 = 2 * (-21 : ℤ) := by norm_num
      rw [this, zpow_mul, ht2]
    calc (w_u u) ^ (-37 : ℤ) * (t_u u) ^ (-37 : ℤ) * ((w_u u) ^ (5 : ℤ) / (t_u u) ^ (5 : ℤ))
        = ((w_u u) ^ (-37 : ℤ) * (w_u u) ^ (5 : ℤ)) * ((t_u u) ^ (-37 : ℤ) / (t_u u) ^ (5 : ℤ)) := by ring
      _ = (r_u u) ^ (-8 : ℤ) * u ^ (-21 : ℤ) := by rw [hw32, ht42]
  have h4 : x ^ (5 : ℤ) * y ^ (-37 : ℤ) = (r_u u) ^ (-8 : ℤ) * u ^ (21 : ℤ) := by
    simp only [x, y, mul_zpow, div_zpow]
    have hw32 : (w_u u) ^ (5 : ℤ) * (w_u u) ^ (-37 : ℤ) = (r_u u) ^ (-8 : ℤ) := by
      rw [← zpow_add₀ (ne_of_gt hw0)]
      have : (5 : ℤ) + (-37) = 4 * (-8 : ℤ) := by norm_num
      rw [this, zpow_mul, hw4]
    have ht42 : (t_u u) ^ (5 : ℤ) / (t_u u) ^ (-37 : ℤ) = u ^ (21 : ℤ) := by
      rw [← zpow_sub₀ (ne_of_gt ht0)]
      have : (5 : ℤ) - (-37) = 2 * (21 : ℤ) := by norm_num
      rw [this, zpow_mul, ht2]
    calc (w_u u) ^ (5 : ℤ) * (t_u u) ^ (5 : ℤ) * ((w_u u) ^ (-37 : ℤ) / (t_u u) ^ (-37 : ℤ))
        = ((w_u u) ^ (5 : ℤ) * (w_u u) ^ (-37 : ℤ)) * ((t_u u) ^ (5 : ℤ) / (t_u u) ^ (-37 : ℤ)) := by ring
      _ = (r_u u) ^ (-8 : ℤ) * u ^ (21 : ℤ) := by rw [hw32, ht42]
  have h5 : x ^ (-14 : ℤ) * y ^ (-14 : ℤ) = (r_u u) ^ (-7 : ℤ) := by
    have hxy : x * y = (w_u u) ^ (2 : ℕ) := by
      simp only [x, y]; field_simp [ne_of_gt ht0]
    rw [← mul_zpow, hxy, ← zpow_natCast, ← zpow_mul]
    have : ((2 : ℕ) : ℤ) * (-14) = 4 * (-7 : ℤ) := by norm_num
    rw [this, zpow_mul, hw4]
  exact ⟨h1, h2, h3, h4, h5⟩

lemma curve_tail_mono {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (w_u u * t_u u) ^ (2 * (k : ℤ)) * (w_u u / t_u u) ^ (2 * (k : ℤ)) = (r_u u) ^ k := by
  have ht0 : 0 < t_u u := t_u_pos hu
  have hxy : (w_u u * t_u u) * (w_u u / t_u u) = (w_u u) ^ (2 : ℕ) := by
    field_simp [ne_of_gt ht0]
  rw [← mul_zpow, hxy, ← zpow_natCast, ← zpow_mul]
  have : ((2 : ℕ) : ℤ) * (2 * (k : ℤ)) = 4 * (k : ℤ) := by push_cast; ring
  rw [this, zpow_mul]
  have hw4 : (w_u u) ^ (4 : ℤ) = r_u u := by simpa using w_u_pow_4 hu
  rw [hw4, zpow_natCast]

lemma F2_sym_curve_eq_zero {u : ℝ} (hu : 0 < u) :
    F2_sym (w_u u * t_u u) (w_u u / t_u u) = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := curve_monomials hu
  unfold F2_sym
  rw [h1, h2, h3, h4]
  have hrne : r_u u ≠ 0 := ne_of_gt (r_u_pos hu)
  have hune : u ≠ 0 := ne_of_gt hu
  have hCne : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  have hdiff : u ^ (2 : ℤ) - u ^ (-2 : ℤ) = C_u u * (u - u⁻¹) := by
    unfold C_u; simp only [zpow_neg]; field_simp [hune]; ring
  have hR9 : r_u u = R_u u * (r_u u) ^ (-8 : ℤ) := by
    rw [← r_u_pow_9 hu, ← zpow_natCast, ← zpow_add₀ hrne]
    simp only [show ((9 : ℕ) : ℤ) + (-8 : ℤ) = 1 by norm_num, zpow_one]
  have hterm1 : r_u u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) =
      (r_u u) ^ (-8 : ℤ) * (u ^ (21 : ℤ) - u ^ (-21 : ℤ)) := by
    have hstep : r_u u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) =
        R_u u * (r_u u) ^ (-8 : ℤ) * (C_u u * (u - u⁻¹)) := congrArg₂ (· * ·) hR9 hdiff
    rw [hstep]; unfold R_u
    have hmul : S20 u / C_u u * (r_u u) ^ (-8 : ℤ) * (C_u u * (u - u⁻¹)) =
        (r_u u) ^ (-8 : ℤ) * (S20 u * (u - u⁻¹)) := by field_simp [hCne]
    rw [hmul, S20_mul_diff u hune]
  calc r_u u * u ^ (2 : ℤ) - r_u u * u ^ (-2 : ℤ) +
        ((r_u u) ^ (-8 : ℤ) * u ^ (-21 : ℤ) - (r_u u) ^ (-8 : ℤ) * u ^ (21 : ℤ))
      = r_u u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) -
          (r_u u) ^ (-8 : ℤ) * (u ^ (21 : ℤ) - u ^ (-21 : ℤ)) := by ring
    _ = 0 := by rw [hterm1, sub_self]

lemma F1_gen_curve_eq {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {u : ℝ} (hu : 0 < u) :
    (r_u u) ^ (8 : ℕ) * F1_gen c8 c1 a (w_u u * t_u u) (w_u u / t_u u) = G_gen c8 c1 a u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curve_monomials hu
  have hrne : r_u u ≠ 0 := ne_of_gt (r_u_pos hu)
  have hune : u ≠ 0 := ne_of_gt hu
  have hCne : C_u u ≠ 0 := ne_of_gt (C_u_pos hu)
  unfold F1_gen G_gen
  rw [h1, h2, h3, h4, h5]
  have htail : ∀ j : Fin m,
      (w_u u * t_u u) ^ (2 * (j.val + 3 : ℤ)) * (w_u u / t_u u) ^ (2 * (j.val + 3 : ℤ)) =
        (r_u u) ^ (j.val + 3) := by
    intro j
    have h := curve_tail_mono hu (j.val + 3)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  simp_rw [htail]
  have hr9 : (r_u u) ^ (8 : ℕ) * r_u u = R_u u := by
    rw [← pow_succ, r_u_pow_9 hu]
  have hr0 : (r_u u) ^ (8 : ℕ) * (r_u u) ^ (-8 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hrne]; norm_num
  have hr1 : (r_u u) ^ (8 : ℕ) * (r_u u) ^ (-7 : ℤ) = r_u u := by
    rw [← zpow_natCast, ← zpow_add₀ hrne]; norm_num
  have hsum : (r_u u) ^ (8 : ℕ) * ∑ j : Fin m, a j * (r_u u) ^ (j.val + 3) =
      ∑ j : Fin m, a j * (r_u u) ^ (j.val + 11) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hp : (r_u u) ^ (8 : ℕ) * (r_u u) ^ (j.val + 3) = (r_u u) ^ (j.val + 11) := by
      rw [← pow_add]; congr 1; omega
    calc (r_u u) ^ (8 : ℕ) * (a j * (r_u u) ^ (j.val + 3))
        = a j * ((r_u u) ^ (8 : ℕ) * (r_u u) ^ (j.val + 3)) := by ring
      _ = a j * (r_u u) ^ (j.val + 11) := by rw [hp]
  have hH_id : R_u u * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + p1 * (u ^ (21 : ℤ) + u ^ (-21 : ℤ)) = H_u u := by
    unfold H_u R_u
    rw [N_H_eq u hune]
    field_simp [hCne]
  calc (r_u u) ^ (8 : ℕ) * (r_u u * u ^ (2 : ℤ) + r_u u * u ^ (-2 : ℤ) +
          p1 * ((r_u u) ^ (-8 : ℤ) * u ^ (-21 : ℤ) + (r_u u) ^ (-8 : ℤ) * u ^ (21 : ℤ)) +
          c8 + c1 * (r_u u) ^ (-7 : ℤ) + ∑ j : Fin m, a j * (r_u u) ^ (j.val + 3))
      = ((r_u u) ^ (8 : ℕ) * r_u u) * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) +
          p1 * (((r_u u) ^ (8 : ℕ) * (r_u u) ^ (-8 : ℤ)) * (u ^ (21 : ℤ) + u ^ (-21 : ℤ))) +
          c8 * (r_u u) ^ (8 : ℕ) + c1 * ((r_u u) ^ (8 : ℕ) * (r_u u) ^ (-7 : ℤ)) +
          (r_u u) ^ (8 : ℕ) * ∑ j : Fin m, a j * (r_u u) ^ (j.val + 3) := by ring
    _ = R_u u * (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) + p1 * (u ^ (21 : ℤ) + u ^ (-21 : ℤ)) +
          c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u + ∑ j : Fin m, a j * (r_u u) ^ (j.val + 11) := by
        rw [hr9, hr0, hr1, hsum, one_mul]
    _ = H_u u + c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u + ∑ j : Fin m, a j * (r_u u) ^ (j.val + 11) := by
        rw [hH_id]

lemma L21_add_L22_curve_ne_zero {u : ℝ} (hu : 1 < u) :
    L21_sym (w_u u * t_u u) (w_u u / t_u u) + L22_sym (w_u u * t_u u) (w_u u / t_u u) ≠ 0 := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  obtain ⟨h1, h2, h3, h4, _⟩ := curve_monomials hu0
  have hsum : L21_sym (w_u u * t_u u) (w_u u / t_u u) + L22_sym (w_u u * t_u u) (w_u u / t_u u) =
      4 * (r_u u * (u ^ (2 : ℤ) - u ^ (-2 : ℤ))) + 32 * ((r_u u) ^ (-8 : ℤ) * (u ^ (21 : ℤ) - u ^ (-21 : ℤ))) := by
    unfold L21_sym L22_sym; rw [h1, h2, h3, h4]; ring
  rw [hsum]
  have hr0 : 0 < r_u u := r_u_pos hu0
  have hr8 : 0 < (r_u u) ^ (-8 : ℤ) := zpow_pos hr0 _
  have hd2 : 0 < u ^ (2 : ℤ) - u ^ (-2 : ℤ) := sym_sub_pos 2 (by norm_num) hu
  have hd21 : 0 < u ^ (21 : ℤ) - u ^ (-21 : ℤ) := sym_sub_pos 21 (by norm_num) hu
  exact ne_of_gt (by nlinarith [mul_pos hr0 hd2, mul_pos hr8 hd21])

lemma det_ne_zero_of_G_gen_deriv {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {u : ℝ} (hu : 1 < u)
    (hG0 : G_gen c8 c1 a u = 0) (hGp : G_gen' c8 c1 a u ≠ 0) :
    let x := w_u u * t_u u
    let y := w_u u / t_u u
    L11_gen c1 a x y * L22_sym x y - L12_gen c1 a x y * L21_sym x y ≠ 0 := by
  intro x y
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hRpos : 0 < R_u u := R_u_pos hu0
  have hw0 : 0 < w_u u := w_u_pos hu0
  have ht0 : 0 < t_u u := t_u_pos hu0
  have hr0 : 0 < r_u u := r_u_pos hu0
  have hx0 : 0 < x := mul_pos hw0 ht0
  have hy0 : 0 < y := div_pos hw0 ht0
  have hw_d : HasDerivAt w_u (w_u u * (R_u' u / (36 * R_u u))) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 36) (Or.inl (ne_of_gt hRpos))).comp u (hasDerivAt_R_u hu0)
    have hfun : ((fun x : ℝ => x ^ ((1 : ℝ) / 36)) ∘ R_u) = w_u := rfl
    rw [hfun] at h
    convert h using 1
    unfold w_u
    rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
  have ht_d : HasDerivAt t_u (t_u u / (2 * u)) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (ne_of_gt hu0)))
    have hfun : (fun x : ℝ => x ^ ((1 : ℝ) / 2)) = t_u := rfl
    rw [hfun] at h
    convert h using 1
    unfold t_u
    rw [Real.rpow_sub hu0, Real.rpow_one]; ring
  set α := R_u' u / (36 * R_u u) + 1 / (2 * u)
  set β := R_u' u / (36 * R_u u) - 1 / (2 * u)
  have hx_d : HasDerivAt (fun s => w_u s * t_u s) (x * α) u := by
    convert hw_d.mul ht_d using 1; simp only [x, α]; field_simp [ne_of_gt hu0, ne_of_gt hRpos]
  have hy_d : HasDerivAt (fun s => w_u s / t_u s) (y * β) u := by
    convert hw_d.div ht_d (ne_of_gt ht0) using 1; simp only [y, β]; field_simp [ne_of_gt hu0, ne_of_gt hRpos, ne_of_gt ht0]
  have hα : x * α / x = α := mul_div_cancel_left₀ α (ne_of_gt hx0)
  have hβ : y * β / y = β := mul_div_cancel_left₀ β (ne_of_gt hy0)
  have hmono : ∀ p q : ℤ, HasDerivAt (fun s => (w_u s * t_u s) ^ p * (w_u s / t_u s) ^ q)
      (((p : ℝ) * α + (q : ℝ) * β) * (x ^ p * y ^ q)) u := fun p q => by
    have h := hasDerivAt_zpow_mul_zpow p q hx0 hy0 hx_d hy_d
    rwa [hα, hβ] at h
  -- Derivative of F2 along curve is 0:
  have hF2_d : HasDerivAt (fun s => F2_sym (w_u s * t_u s) (w_u s / t_u s))
      (L21_sym x y * α + L22_sym x y * β) u := by
    have hm1 := hmono 4 0
    have hm2 := hmono 0 4
    have hm3 := hmono (-37) 5
    have hm4 := hmono 5 (-37)
    have hall := (hm1.sub hm2).add (hm3.sub hm4)
    convert hall using 1
    · funext s; unfold F2_sym; simp only [Pi.add_apply, Pi.sub_apply, zpow_zero, mul_one, one_mul]
    · unfold L21_sym L22_sym; simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]; ring
  have hF2_zero : HasDerivAt (fun s => F2_sym (w_u s * t_u s) (w_u s / t_u s)) 0 u := by
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu0] with s hs
    exact F2_sym_curve_eq_zero hs
  have h0_eq : L21_sym x y * α + L22_sym x y * β = 0 := hF2_d.unique hF2_zero
  -- Derivative of F1 along curve is G_gen' / r_u^8:
  have hF1_d : HasDerivAt (fun s => F1_gen c8 c1 a (w_u s * t_u s) (w_u s / t_u s))
      (L11_gen c1 a x y * α + L12_gen c1 a x y * β) u := by
    have hm1 := hmono 4 0
    have hm2 := hmono 0 4
    have hm3 := (hm1.add hm2).add (((hmono (-37) 5).add (hmono 5 (-37))).const_mul p1)
    have hm4 := (hm3.add (hasDerivAt_const u c8)).add ((hmono (-14) (-14)).const_mul c1)
    have hmsum : HasDerivAt (fun s => ∑ j : Fin m, a j * ((w_u s * t_u s) ^ (2 * (j.val + 3 : ℤ)) *
          (w_u s / t_u s) ^ (2 * (j.val + 3 : ℤ))))
        (∑ j : Fin m, a j * ((((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * α + ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * β) *
          (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ))))) u :=
      HasDerivAt.fun_sum (fun j _ => (hmono (2 * (j.val + 3 : ℤ)) (2 * (j.val + 3 : ℤ))).const_mul (a j))
    have hall := hm4.add hmsum
    convert hall using 1
    · funext s; unfold F1_gen; simp only [Pi.add_apply, zpow_zero, mul_one, one_mul]
    · unfold L11_gen L12_gen
      simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]
      have hs : ∑ j : Fin m, a j * ((((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * α + ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * β) *
            (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))) =
          (∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))) * α +
          (∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * (x ^ (2 * (j.val + 3 : ℤ)) * y ^ (2 * (j.val + 3 : ℤ)))) * β := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hs]; ring
  have hF1_zero : F1_gen c8 c1 a x y = 0 := by
    have h := F1_gen_curve_eq c8 c1 a hu0
    rw [hG0] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 (ne_of_gt hr0))
  have hprod_d : HasDerivAt (fun s => (r_u s) ^ (8 : ℕ) * F1_gen c8 c1 a (w_u s * t_u s) (w_u s / t_u s))
      ((r_u u) ^ (8 : ℕ) * (L11_gen c1 a x y * α + L12_gen c1 a x y * β)) u := by
    have h := (hasDerivAt_r_u_pow 8 hu0).mul hF1_d
    rwa [hF1_zero, mul_zero, zero_add] at h
  have hG_d : HasDerivAt (fun s => (r_u s) ^ (8 : ℕ) * F1_gen c8 c1 a (w_u s * t_u s) (w_u s / t_u s))
      (G_gen' c8 c1 a u) u := by
    refine (hasDerivAt_G_gen c8 c1 a hu0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu0] with s hs
    exact F1_gen_curve_eq c8 c1 a hs
  have hrel : (r_u u) ^ (8 : ℕ) * (L11_gen c1 a x y * α + L12_gen c1 a x y * β) = G_gen' c8 c1 a u :=
    hprod_d.unique hG_d
  have hgnz : L11_gen c1 a x y * α + L12_gen c1 a x y * β ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrel; exact hGp hrel.symm
  exact det_ne_zero_of_curve_deriv rfl h0_eq (L21_add_L22_curve_ne_zero hu) hgnz

lemma diag_to_F_and_det {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {s : ℝ} (hs : 0 < s)
    (hs9 : s ^ (9 : ℕ) ≠ 21 / 2)
    (hD0 : D_gen c8 c1 a s = 0) (hDp : D_gen' c8 c1 a s ≠ 0) :
    let w := s ^ ((1 : ℝ) / 4)
    0 < w ∧ F1_gen c8 c1 a w w = 0 ∧ F2_sym w w = 0 ∧
      L11_gen c1 a w w * L22_sym w w - L12_gen c1 a w w * L21_sym w w ≠ 0 := by
  intro w
  have hw0 : 0 < w := Real.rpow_pos_of_pos hs _
  have hw4 : w ^ (4 : ℤ) = s := by
    have h := rpow_one_div_pow_self (le_of_lt hs) (show (4 : ℕ) ≠ 0 by norm_num)
    simpa [w] using h
  have hsne : s ≠ 0 := ne_of_gt hs
  have hw32 : w ^ (-37 : ℤ) * w ^ (5 : ℤ) = s ^ (-8 : ℤ) := by
    rw [← zpow_add₀ (ne_of_gt hw0)]
    have : (-37 : ℤ) + 5 = 4 * (-8 : ℤ) := by norm_num
    rw [this, zpow_mul, hw4]
  have hw28 : w ^ (-14 : ℤ) * w ^ (-14 : ℤ) = s ^ (-7 : ℤ) := by
    rw [← zpow_add₀ (ne_of_gt hw0)]
    have : (-14 : ℤ) + (-14) = 4 * (-7 : ℤ) := by norm_num
    rw [this, zpow_mul, hw4]
  have hwt : ∀ j : Fin m, w ^ (2 * (j.val + 3 : ℤ)) * w ^ (2 * (j.val + 3 : ℤ)) = s ^ (j.val + 3) := by
    intro j
    rw [← zpow_add₀ (ne_of_gt hw0)]
    have : 2 * (j.val + 3 : ℤ) + 2 * (j.val + 3 : ℤ) = 4 * ((j.val + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_mul, hw4, zpow_natCast]
  have hF1 : F1_gen c8 c1 a w w = 0 := by
    have hmul : s ^ (8 : ℕ) * F1_gen c8 c1 a w w = D_gen c8 c1 a s := by
      unfold F1_gen D_gen
      rw [hw4, hw32, show w ^ (5 : ℤ) * w ^ (-37 : ℤ) = s ^ (-8 : ℤ) by rw [mul_comm]; exact hw32, hw28]
      simp_rw [hwt]
      have hs0 : s ^ (8 : ℕ) * s ^ (-8 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ hsne]; norm_num
      have hs1 : s ^ (8 : ℕ) * s ^ (-7 : ℤ) = s := by rw [← zpow_natCast, ← zpow_add₀ hsne]; norm_num
      have hsum : s ^ (8 : ℕ) * ∑ j : Fin m, a j * s ^ (j.val + 3) =
          ∑ j : Fin m, a j * s ^ (j.val + 11) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hp : s ^ (8 : ℕ) * s ^ (j.val + 3) = s ^ (j.val + 11) := by rw [← pow_add]; congr 1; omega
        calc s ^ (8 : ℕ) * (a j * s ^ (j.val + 3)) = a j * (s ^ (8 : ℕ) * s ^ (j.val + 3)) := by ring
          _ = a j * s ^ (j.val + 11) := by rw [hp]
      calc s ^ (8 : ℕ) * (s + s + p1 * (s ^ (-8 : ℤ) + s ^ (-8 : ℤ)) + c8 + c1 * s ^ (-7 : ℤ) +
              ∑ j : Fin m, a j * s ^ (j.val + 3))
          = 2 * s ^ (9 : ℕ) + c8 * s ^ (8 : ℕ) + c1 * (s ^ (8 : ℕ) * s ^ (-7 : ℤ)) +
            2 * p1 * (s ^ (8 : ℕ) * s ^ (-8 : ℤ)) + s ^ (8 : ℕ) * ∑ j : Fin m, a j * s ^ (j.val + 3) := by ring
        _ = 2 * s ^ (9 : ℕ) + c8 * s ^ (8 : ℕ) + c1 * s + 2 * p1 +
            ∑ j : Fin m, a j * s ^ (j.val + 11) := by rw [hs0, hs1, hsum, mul_one]
    rw [hD0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 8 hsne)
  have hF2 : F2_sym w w = 0 := by unfold F2_sym; ring
  have hsym : L12_gen c1 a w w = L11_gen c1 a w w := by unfold L11_gen L12_gen; ring
  have hanti : L22_sym w w = -L21_sym w w := by unfold L21_sym L22_sym; ring
  have hL11 : L11_gen c1 a w w ≠ 0 := by
    have hmul : s ^ (8 : ℕ) * L11_gen c1 a w w = 2 * s * D_gen' c8 c1 a s - 16 * D_gen c8 c1 a s := by
      unfold L11_gen D_gen' D_gen
      rw [hw4, hw32, show w ^ (5 : ℤ) * w ^ (-37 : ℤ) = s ^ (-8 : ℤ) by rw [mul_comm]; exact hw32, hw28]
      simp_rw [hwt]
      have hs0 : s ^ (8 : ℕ) * s ^ (-8 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ hsne]; norm_num
      have hs1 : s ^ (8 : ℕ) * s ^ (-7 : ℤ) = s := by rw [← zpow_natCast, ← zpow_add₀ hsne]; norm_num
      have hsum : s ^ (8 : ℕ) * ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * s ^ (j.val + 3) =
          2 * s * (∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * s ^ (j.val + 10)) -
          16 * (∑ j : Fin m, a j * s ^ (j.val + 11)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hp1 : s ^ (8 : ℕ) * s ^ (j.val + 3) = s ^ (j.val + 11) := by rw [← pow_add]; congr 1; omega
        have hp2 : s * s ^ (j.val + 10) = s ^ (j.val + 11) := by rw [← pow_succ']
        push_cast
        calc s ^ (8 : ℕ) * (a j * (2 * ((j.val : ℝ) + 3)) * s ^ (j.val + 3))
            = (2 * (j.val : ℝ) + 6) * a j * (s ^ (8 : ℕ) * s ^ (j.val + 3)) := by ring
          _ = (2 * (j.val : ℝ) + 6) * a j * s ^ (j.val + 11) := by rw [hp1]
          _ = 2 * (((j.val : ℝ) + 11) * a j * (s * s ^ (j.val + 10))) - 16 * (a j * s ^ (j.val + 11)) := by
              rw [hp2]; ring
          _ = 2 * s * (((j.val : ℝ) + 11) * a j * s ^ (j.val + 10)) - 16 * (a j * s ^ (j.val + 11)) := by ring
      calc s ^ (8 : ℕ) * (4 * s + p1 * (-37 * s ^ (-8 : ℤ) + 5 * s ^ (-8 : ℤ)) +
              c1 * (-14 * s ^ (-7 : ℤ)) +
              ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * s ^ (j.val + 3))
          = 4 * s ^ (9 : ℕ) - 32 * p1 * (s ^ (8 : ℕ) * s ^ (-8 : ℤ)) -
            14 * c1 * (s ^ (8 : ℕ) * s ^ (-7 : ℤ)) +
            s ^ (8 : ℕ) * ∑ j : Fin m, a j * ((2 * (j.val + 3 : ℤ) : ℤ) : ℝ) * s ^ (j.val + 3) := by ring
        _ = 4 * s ^ (9 : ℕ) - 32 * p1 - 14 * c1 * s +
            (2 * s * (∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * s ^ (j.val + 10)) -
             16 * (∑ j : Fin m, a j * s ^ (j.val + 11))) := by rw [hs0, hs1, hsum, mul_one]
        _ = _ := by ring
    rw [hD0, mul_zero, sub_zero] at hmul
    intro h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsne) hDp hmul.symm
  have hL21 : L21_sym w w ≠ 0 := by
    have hmul : s ^ (8 : ℕ) * L21_sym w w = 4 * (s ^ (9 : ℕ) - 21 / 2) := by
      unfold L21_sym
      rw [hw4, hw32, show w ^ (5 : ℤ) * w ^ (-37 : ℤ) = s ^ (-8 : ℤ) by rw [mul_comm]; exact hw32]
      have hs0 : s ^ (8 : ℕ) * s ^ (-8 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ hsne]; norm_num
      calc s ^ (8 : ℕ) * (4 * s + (-37 * s ^ (-8 : ℤ) - 5 * s ^ (-8 : ℤ)))
          = 4 * s ^ (9 : ℕ) - 42 * (s ^ (8 : ℕ) * s ^ (-8 : ℤ)) := by ring
        _ = 4 * s ^ (9 : ℕ) - 42 * 1 := by rw [hs0]
        _ = 4 * (s ^ (9 : ℕ) - 21 / 2) := by ring
    intro h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs9) hmul.symm
  exact ⟨hw0, hF1, hF2, det_ne_zero_of_sym_diag hsym hanti hL11 hL21⟩

/-! ### Bridge to `towerPrefixSys` -/

private lemma eval_mono_two (a b : ℤ) (x y : ℝ) :
    evalLaurentMono (![a, b] : Fin 2 → ℤ) ![x, y] = x ^ a * y ^ b := by
  unfold evalLaurentMono; rw [Fin.prod_univ_two]; rfl

lemma prefixSys_eval_ge1 {m r : ℕ} (hr : r ≤ m) (a : Fin m → ℝ)
    (l : Fin (3 + m + 1)) (c8 c1 : ℝ)
    (hl_case : (l.val = 1 ∧ c8 = 0 ∧ c1 = 0 ∧ r = 0) ∨
               (l.val = 2 ∧ c8 = c0 ∧ c1 = 0 ∧ r = 0) ∨
               (l.val = 3 + r ∧ c8 = c0 ∧ c1 = p2))
    (x y : ℝ) :
    let a_sub : Fin r → ℝ := fun j => a ⟨j.val, by omega⟩
    evalLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 0) ![x, y] = F1_gen c8 c1 a_sub x y ∧
    evalLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 1) ![x, y] = F2_sym x y ∧
    logDerivLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 0) 0 ![x, y] = L11_gen c1 a_sub x y ∧
    logDerivLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 0) 1 ![x, y] = L12_gen c1 a_sub x y ∧
    logDerivLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 1) 0 ![x, y] = L21_sym x y ∧
    logDerivLaurent (towerPrefixSys (towerExps m) (towerCoeffs a) l 1) 1 ![x, y] = L22_sym x y := by
  intro a_sub
  unfold towerPrefixSys prefixIdx
  rw [evalLaurent_indexedLaurentPoly _ (towerExps_inj m),
      evalLaurent_indexedLaurentPoly _ (towerExps_inj m),
      logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
      logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
      logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
      logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m)]
  -- Helper to split a sum over {j : Fin (6+m) | j.val ≤ N} into base terms + optional tail
  have hsum_fin : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ) (N : ℕ) (hN : N < 2 + (3 + m) + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + (3 + m) + 1) => j.val ≤ N), f j =
        ∑ k : Fin (N + 1), f ⟨k.val, by omega⟩ := by
    intro f N hN
    refine Finset.sum_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
    · intro k _
      exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
    · intro j _; rfl
  have hsplit3 : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + (3 + m) + 1) => j.val ≤ 3), f j =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f; rw [hsum_fin f 3 (by omega)]; simp [Fin.sum_univ_four]
  have hsplit4 : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + (3 + m) + 1) => j.val ≤ 4), f j =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
    intro f; rw [hsum_fin f 4 (by omega)]; simp [Fin.sum_univ_five]
  have hbase6 : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ) (q : ℕ) (hq : q ≤ m),
      ∑ k : Fin (6 + q), f ⟨k.val, by omega⟩ =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
        f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + ∑ j : Fin q, f ⟨j.val + 6, by omega⟩ := by
    intro f q hq
    induction q with
    | zero => simp [Fin.sum_univ_six]
    | succ q ih =>
      have hlhs : ∑ k : Fin (6 + (q + 1)), f ⟨k.val, by omega⟩ =
          (∑ k : Fin (6 + q), f ⟨k.val, by omega⟩) + f ⟨6 + q, by omega⟩ :=
        Fin.sum_univ_castSucc (n := 6 + q) (f := fun k : Fin ((6 + q) + 1) => f ⟨k.val, by omega⟩)
      have hrhs : ∑ j : Fin (q + 1), f ⟨j.val + 6, by omega⟩ =
          (∑ j : Fin q, f ⟨j.val + 6, by omega⟩) + f ⟨q + 6, by omega⟩ :=
        Fin.sum_univ_castSucc (n := q) (f := fun j : Fin (q + 1) => f ⟨j.val + 6, by omega⟩)
      rw [hlhs, hrhs, ih (by omega)]
      have hidx : (⟨6 + q, by omega⟩ : Fin (2 + (3 + m) + 1)) = ⟨q + 6, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; ring
  rcases hl_case with ⟨hl1, hc8, hc1, hr0⟩ | ⟨hl2, hc8, hc1, hr0⟩ | ⟨hl3, hc8, hc1⟩
  · subst hc8 hc1 hr0
    simp only [hl1, show 2 + 1 = 3 by rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, F1_gen, Fin.sum_univ_zero]
      simp only [zpow_zero]; ring
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, F2_sym]
      simp only [zpow_zero]; ring
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, L11_gen, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, L12_gen, Fin.sum_univ_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, L21_sym,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit3]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, eval_mono_two, L22_sym,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
  · subst hc8 hc1 hr0
    simp only [hl2, show 2 + 2 = 4 by rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, F1_gen, Fin.sum_univ_zero]
      simp only [zpow_zero]; ring
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, F2_sym]
      simp only [zpow_zero]; ring
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, L11_gen, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, L12_gen, Fin.sum_univ_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, L21_sym,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
    · rw [hsplit4]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, eval_mono_two, L22_sym,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring
  · subst hc8 hc1
    have hsplit6r : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + (3 + m) + 1) => j.val ≤ 2 + l.val), f j =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
          f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + ∑ j : Fin r, f ⟨j.val + 6, by omega⟩ := by
      intro f
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + (3 + m) + 1) => j.val ≤ 2 + l.val), f j =
          ∑ k : Fin (6 + r), f ⟨k.val, by omega⟩ := by
        refine Finset.sum_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (6 + r))) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
        · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
        · intro j _; rfl
      rw [h1, hbase6 f r hr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, e5, eTail, eval_mono_two, F1_gen, a_sub]
      have hts : ∑ j : Fin r, (if h : j.val < m then a ⟨j.val, h⟩ else 0) *
          (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) =
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) :=
        Finset.sum_congr rfl (fun j _ => by rw [dite_eq_left (by omega)])
      rw [hts]; simp only [zpow_zero]; ring
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, e5, eval_mono_two, F2_sym]
      have hts : ∑ j : Fin r, (0 : ℝ) * evalLaurentMono (eTail j.val) ![x, y] = 0 :=
        Finset.sum_eq_zero (fun _ _ => zero_mul _)
      rw [hts]; simp only [zpow_zero]; ring
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, e5, eTail, eval_mono_two, L11_gen, a_sub,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
      have hts : ∑ j : Fin r, (if h : j.val < m then a ⟨j.val, h⟩ else 0) * ((2 * ((j.val : ℤ) + 3) : ℤ) : ℝ) *
          (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) =
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * ((2 * ((j.val : ℤ) + 3) : ℤ) : ℝ) *
          (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) :=
        Finset.sum_congr rfl (fun j _ => by rw [dite_eq_left (by omega)])
      rw [hts]; ring
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, e4, e0, e5, eTail, eval_mono_two, L12_gen, a_sub,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
      have hts : ∑ j : Fin r, (if h : j.val < m then a ⟨j.val, h⟩ else 0) * ((2 * ((j.val : ℤ) + 3) : ℤ) : ℝ) *
          (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) =
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * ((2 * ((j.val : ℤ) + 3) : ℤ) : ℝ) *
          (x ^ (2 * ((j.val : ℤ) + 3)) * y ^ (2 * ((j.val : ℤ) + 3))) :=
        Finset.sum_congr rfl (fun j _ => by rw [dite_eq_left (by omega)])
      rw [hts]; ring
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, e5, eval_mono_two, L21_sym,
        Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
      have hts : ∑ j : Fin r, (0 : ℝ) * (eTail j.val 0 : ℝ) * evalLaurentMono (eTail j.val) ![x, y] = 0 :=
        Finset.sum_eq_zero (fun _ _ => by ring)
      rw [hts]; ring
    · rw [hsplit6r]
      simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, e4, e0, e5, eval_mono_two, L22_sym,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
      have hts : ∑ j : Fin r, (0 : ℝ) * (eTail j.val 1 : ℝ) * evalLaurentMono (eTail j.val) ![x, y] = 0 :=
        Finset.sum_eq_zero (fun _ _ => by ring)
      rw [hts]; ring

/-- Assemble `2 * k_off + k_diag` distinct nondegenerate positive roots of `towerPrefixSys`
    from `k_off` strictly increasing off-diagonal roots `1 < u_0 < ...` of `G_gen` and
    `k_diag` strictly increasing diagonal roots `0 < s_0 < ...` of `D_gen` (avoiding `s^9 = 21/2`). -/
lemma assemble_sym_roots {m r k_off k_diag : ℕ} (hr : r ≤ m) (a : Fin m → ℝ)
    (l : Fin (3 + m + 1)) (c8 c1 : ℝ)
    (hl_case : (l.val = 1 ∧ c8 = 0 ∧ c1 = 0 ∧ r = 0) ∨
               (l.val = 2 ∧ c8 = c0 ∧ c1 = 0 ∧ r = 0) ∨
               (l.val = 3 + r ∧ c8 = c0 ∧ c1 = p2))
    (u_pts : Fin k_off → ℝ)
    (hu_gt1 : ∀ i, 1 < u_pts i)
    (hu_mono : StrictMono u_pts)
    (hu_ok : ∀ i, G_gen c8 c1 (fun j : Fin r => a ⟨j.val, by omega⟩) (u_pts i) = 0 ∧
                  G_gen' c8 c1 (fun j : Fin r => a ⟨j.val, by omega⟩) (u_pts i) ≠ 0)
    (s_pts : Fin k_diag → ℝ)
    (hs_pos : ∀ j, 0 < s_pts j)
    (hs_mono : StrictMono s_pts)
    (hs_ne : ∀ j, (s_pts j) ^ (9 : ℕ) ≠ 21 / 2)
    (hs_ok : ∀ j, D_gen c8 c1 (fun j : Fin r => a ⟨j.val, by omega⟩) (s_pts j) = 0 ∧
                  D_gen' c8 c1 (fun j : Fin r => a ⟨j.val, by omega⟩) (s_pts j) ≠ 0) :
    ∃ roots : Fin (2 * k_off + k_diag) → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (towerExps m) (towerCoeffs a) l) (roots q) := by
  let a_sub : Fin r → ℝ := fun j => a ⟨j.val, by omega⟩
  let roots : Fin (2 * k_off + k_diag) → (Fin 2 → ℝ) := fun q =>
    if h1 : q.val < k_off then
      let u := u_pts ⟨q.val, h1⟩
      ![w_u u * t_u u, w_u u / t_u u]
    else if h2 : q.val < 2 * k_off then
      let u := u_pts ⟨q.val - k_off, by omega⟩
      ![w_u u / t_u u, w_u u * t_u u]
    else
      let w := (s_pts ⟨q.val - 2 * k_off, by omega⟩) ^ ((1 : ℝ) / 4)
      ![w, w]
  have hratio_gt1 : ∀ {u : ℝ}, 1 < u → (w_u u * t_u u) / (w_u u / t_u u) = u := by
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hw0 : w_u u ≠ 0 := ne_of_gt (w_u_pos hu0)
    have ht0 : t_u u ≠ 0 := ne_of_gt (t_u_pos hu0)
    have hid : (w_u u * t_u u) / (w_u u / t_u u) = (t_u u) ^ (2 : ℕ) := by field_simp [hw0, ht0]
    rw [hid, t_u_sq hu0]
  have hratio_lt1 : ∀ {u : ℝ}, 1 < u → (w_u u / t_u u) / (w_u u * t_u u) = u⁻¹ := by
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hw0 : w_u u ≠ 0 := ne_of_gt (w_u_pos hu0)
    have ht0 : t_u u ≠ 0 := ne_of_gt (t_u_pos hu0)
    have hid : (w_u u / t_u u) / (w_u u * t_u u) = ((t_u u) ^ (2 : ℕ))⁻¹ := by field_simp [hw0, ht0]
    rw [hid, t_u_sq hu0]
  have hinj : Function.Injective roots := by
    intro q1 q2 heq
    have hrat : roots q1 0 / roots q1 1 = roots q2 0 / roots q2 1 := by rw [heq]
    by_cases h11 : q1.val < k_off
    · by_cases h21 : q2.val < k_off
      · simp only [roots, dif_pos h11, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
        rw [hratio_gt1 (hu_gt1 _), hratio_gt1 (hu_gt1 _)] at hrat
        have hi := hu_mono.injective hrat
        exact Fin.ext (by simpa using congrArg Fin.val hi)
      · by_cases h22 : q2.val < 2 * k_off
        · simp only [roots, dif_pos h11, dif_neg h21, dif_pos h22, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
          rw [hratio_gt1 (hu_gt1 _), hratio_lt1 (hu_gt1 _)] at hrat
          have hgt := hu_gt1 ⟨q1.val, h11⟩
          have hlt : (u_pts ⟨q2.val - k_off, by omega⟩)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hu_gt1 _)
          linarith
        · simp only [roots, dif_pos h11, dif_neg h21, dif_neg h22, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
          rw [hratio_gt1 (hu_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos (hs_pos _) _))] at hrat
          linarith [hu_gt1 ⟨q1.val, h11⟩]
    · by_cases h12 : q1.val < 2 * k_off
      · by_cases h21 : q2.val < k_off
        · simp only [roots, dif_neg h11, dif_pos h12, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
          rw [hratio_lt1 (hu_gt1 _), hratio_gt1 (hu_gt1 _)] at hrat
          have hgt := hu_gt1 ⟨q2.val, h21⟩
          have hlt : (u_pts ⟨q1.val - k_off, by omega⟩)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hu_gt1 _)
          linarith
        · by_cases h22 : q2.val < 2 * k_off
          · simp only [roots, dif_neg h11, dif_pos h12, dif_neg h21, dif_pos h22, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
            rw [hratio_lt1 (hu_gt1 _), hratio_lt1 (hu_gt1 _)] at hrat
            have hi := hu_mono.injective (inv_injective hrat)
            have hv := congrArg Fin.val hi
            exact Fin.ext (by simp at hv; omega)
          · simp only [roots, dif_neg h11, dif_pos h12, dif_neg h21, dif_neg h22, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
            rw [hratio_lt1 (hu_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos (hs_pos _) _))] at hrat
            have hlt : (u_pts ⟨q1.val - k_off, by omega⟩)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hu_gt1 _)
            linarith
      · by_cases h21 : q2.val < k_off
        · simp only [roots, dif_neg h11, dif_neg h12, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
          rw [div_self (ne_of_gt (Real.rpow_pos_of_pos (hs_pos _) _)), hratio_gt1 (hu_gt1 _)] at hrat
          linarith [hu_gt1 ⟨q2.val, h21⟩]
        · by_cases h22 : q2.val < 2 * k_off
          · simp only [roots, dif_neg h11, dif_neg h12, dif_neg h21, dif_pos h22, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
            rw [div_self (ne_of_gt (Real.rpow_pos_of_pos (hs_pos _) _)), hratio_lt1 (hu_gt1 _)] at hrat
            have hlt : (u_pts ⟨q2.val - k_off, by omega⟩)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hu_gt1 _)
            linarith
          · have h0 := congrFun heq 0
            simp only [roots, dif_neg h11, dif_neg h12, dif_neg h21, dif_neg h22, Matrix.cons_val_zero] at h0
            have hpow : s_pts ⟨q1.val - 2 * k_off, by omega⟩ = s_pts ⟨q2.val - 2 * k_off, by omega⟩ := by
              have h4 := congrArg (fun z : ℝ => z ^ (4 : ℕ)) h0
              have hr1 : (s_pts ⟨q1.val - 2 * k_off, by omega⟩ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = s_pts ⟨q1.val - 2 * k_off, by omega⟩ :=
                rpow_one_div_pow_self (le_of_lt (hs_pos _)) (by norm_num)
              have hr2 : (s_pts ⟨q2.val - 2 * k_off, by omega⟩ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = s_pts ⟨q2.val - 2 * k_off, by omega⟩ :=
                rpow_one_div_pow_self (le_of_lt (hs_pos _)) (by norm_num)
              simpa only [hr1, hr2] using h4
            have hj := hs_mono.injective hpow
            have hv := congrArg Fin.val hj
            exact Fin.ext (by simp at hv; omega)
  refine ⟨roots, hinj, fun q => ?_⟩
  by_cases h1 : q.val < k_off
  · simp only [roots, dif_pos h1]
    set u := u_pts ⟨q.val, h1⟩
    have hu1 : 1 < u := hu_gt1 _
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hF1 : F1_gen c8 c1 a_sub (w_u u * t_u u) (w_u u / t_u u) = 0 := by
      have h := F1_gen_curve_eq c8 c1 a_sub hu0
      rw [(hu_ok _).1] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 (ne_of_gt (r_u_pos hu0)))
    have hF2 := F2_sym_curve_eq_zero hu0
    have hD := det_ne_zero_of_G_gen_deriv c8 c1 a_sub hu1 (hu_ok _).1 (hu_ok _).2
    obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 hr a l c8 c1 hl_case (w_u u * t_u u) (w_u u / t_u u)
    exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (mul_pos (w_u_pos hu0) (t_u_pos hu0))
      (div_pos (w_u_pos hu0) (t_u_pos hu0)) (by rw [he0, hF1]) (by rw [he1, hF2])
      (by rw [hl11, hl12, hl21, hl22]; exact hD)
  · by_cases h2 : q.val < 2 * k_off
    · simp only [roots, dif_neg h1, dif_pos h2]
      set u := u_pts ⟨q.val - k_off, by omega⟩
      have hu1 : 1 < u := hu_gt1 _
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hF1 : F1_gen c8 c1 a_sub (w_u u * t_u u) (w_u u / t_u u) = 0 := by
        have h := F1_gen_curve_eq c8 c1 a_sub hu0
        rw [(hu_ok _).1] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 (ne_of_gt (r_u_pos hu0)))
      have hF2 := F2_sym_curve_eq_zero hu0
      have hD := det_ne_zero_of_G_gen_deriv c8 c1 a_sub hu1 (hu_ok _).1 (hu_ok _).2
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 hr a l c8 c1 hl_case (w_u u / t_u u) (w_u u * t_u u)
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (div_pos (w_u_pos hu0) (t_u_pos hu0))
        (mul_pos (w_u_pos hu0) (t_u_pos hu0))
        (by rw [he0, F1_gen_swap, hF1]) (by rw [he1, F2_sym_swap, hF2, neg_zero])
        (by rw [hl11, hl12, hl21, hl22, det_gen_swap]; exact hD)
    · simp only [roots, dif_neg h1, dif_neg h2]
      set s := s_pts ⟨q.val - 2 * k_off, by omega⟩
      obtain ⟨hw0, hF1, hF2, hD⟩ := diag_to_F_and_det c8 c1 a_sub (hs_pos _) (hs_ne _) (hs_ok _).1 (hs_ok _).2
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 hr a l c8 c1 hl_case (s ^ ((1 : ℝ) / 4)) (s ^ ((1 : ℝ) / 4))
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hw0 hw0
        (by rw [he0, hF1]) (by rw [he1, hF2]) (by rw [hl11, hl12, hl21, hl22]; exact hD)

/-! ## Section 4: Exact Certification of Floors 0, 1, 2, 3 (`1 → 3 → 7 → 11`) -/

/-- **Floor 0 (`3` monomials `{e₁, e₂, e₃}`):** 1 exact closed-form nondegenerate positive root! -/
lemma floor0_roots (m : ℕ) (a : Fin m → ℝ) :
    ∃ roots : Fin 1 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (towerExps m) (towerCoeffs a) ⟨0, by omega⟩) (roots q) := by
  set lam : ℝ := ((20021 : ℝ) / 21) ^ ((1 : ℝ) / 4)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam4 : lam ^ (4 : ℕ) = 20021 / 21 :=
    rpow_one_div_pow_self (by norm_num) (by norm_num)
  have hlam4_gt1 : 0 < lam ^ (4 : ℕ) - 1 := by rw [hlam4]; norm_num
  set x0 : ℝ := (lam ^ (5 : ℕ) / (lam ^ (4 : ℕ) - 1)) ^ ((1 : ℝ) / 36)
  set y0 : ℝ := lam * x0
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos (div_pos (pow_pos hlam_pos 5) hlam4_gt1) _
  have hy0_pos : 0 < y0 := mul_pos hlam_pos hx0_pos
  have hx36 : x0 ^ (36 : ℕ) = lam ^ (5 : ℕ) / (lam ^ (4 : ℕ) - 1) :=
    rpow_one_div_pow_self (le_of_lt (div_pos (pow_pos hlam_pos 5) hlam4_gt1)) (by norm_num)
  have hmono3 : x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ) = y0 ^ (4 : ℤ) - x0 ^ (4 : ℤ) := by
    have h1 : x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ) = x0 ^ (-32 : ℤ) * lam ^ (5 : ℕ) := by
      simp only [y0, mul_zpow, zpow_natCast]
      have hx : x0 ^ (-37 : ℤ) * x0 ^ (5 : ℕ) = x0 ^ (-32 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hx0_pos)]; norm_num
      calc x0 ^ (-37 : ℤ) * (lam ^ (5 : ℕ) * x0 ^ (5 : ℕ))
          = (x0 ^ (-37 : ℤ) * x0 ^ (5 : ℕ)) * lam ^ (5 : ℕ) := by ring
        _ = x0 ^ (-32 : ℤ) * lam ^ (5 : ℕ) := by rw [hx]
    have h2 : y0 ^ (4 : ℤ) - x0 ^ (4 : ℤ) = x0 ^ (4 : ℕ) * (lam ^ (4 : ℕ) - 1) := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
      simp only [y0, mul_pow]; ring
    rw [h1, h2]
    have h3 : x0 ^ (-32 : ℤ) * x0 ^ (36 : ℕ) = x0 ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hx0_pos),
        show (-32 : ℤ) + ((36 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    rw [← h3, hx36]
    field_simp [ne_of_gt hlam4_gt1]
  have hF1 : x0 ^ (4 : ℤ) + y0 ^ (4 : ℤ) + p1 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ)) = 0 := by
    rw [hmono3]
    have hy4 : y0 ^ (4 : ℤ) = (20021 / 21) * x0 ^ (4 : ℤ) := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
      simp only [y0, mul_pow, hlam4]
    rw [hy4]; unfold p1; ring
  have hF2 : x0 ^ (4 : ℤ) - y0 ^ (4 : ℤ) + x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ) = 0 := by
    rw [hmono3]; ring
  have hsum3 : ∀ (f : Fin (2 + (3 + m) + 1) → ℝ),
      ∑ j ∈ prefixIdx 2 (3 + m) 0, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
    intro f
    have h1 : ∑ j ∈ prefixIdx 2 (3 + m) 0, f j = ∑ k : Fin 3, f ⟨k.val, by omega⟩ := by
      unfold prefixIdx
      refine Finset.sum_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin 3)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
      · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
      · intro j _; rfl
    rw [h1]; simp [Fin.sum_univ_three]
  refine ⟨fun _ => ![x0, y0], fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
  refine isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hx0_pos hy0_pos ?_ ?_ ?_
  · unfold towerPrefixSys; rw [evalLaurent_indexedLaurentPoly _ (towerExps_inj m), hsum3]
    simp only [towerCoeffs, towerExps, ↓reduceIte, e1, e2, e3, eval_mono_two, zpow_zero]
    linarith [hF1]
  · unfold towerPrefixSys; rw [evalLaurent_indexedLaurentPoly _ (towerExps_inj m), hsum3]
    simp only [towerCoeffs, towerExps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, eval_mono_two, zpow_zero]
    linarith [hF2]
  · unfold towerPrefixSys
    rw [logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
        logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
        logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
        logDerivLaurent_indexedLaurentPoly _ (towerExps_inj m),
        hsum3, hsum3, hsum3, hsum3]
    simp only [towerCoeffs, towerExps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1, e2, e3, eval_mono_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
    have hpc : p1 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ)) = -(x0 ^ (4 : ℤ) + y0 ^ (4 : ℤ)) := by linarith [hF1]
    have hdet :
        (1 * 4 * (x0 ^ (4 : ℤ) * 1) + 1 * 0 * (1 * y0 ^ (4 : ℤ)) + p1 * -37 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) *
          (1 * 0 * (x0 ^ (4 : ℤ) * 1) + -1 * 4 * (1 * y0 ^ (4 : ℤ)) + 1 * 5 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) -
        (1 * 0 * (x0 ^ (4 : ℤ) * 1) + 1 * 4 * (1 * y0 ^ (4 : ℤ)) + p1 * 5 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) *
          (1 * 4 * (x0 ^ (4 : ℤ) * 1) + -1 * 0 * (1 * y0 ^ (4 : ℤ)) + 1 * -37 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) =
        -288 * (x0 ^ (4 : ℤ) * y0 ^ (4 : ℤ)) := by
      have h1 : p1 * -37 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ)) = -37 * (p1 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) := by ring
      have h2 : p1 * 5 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ)) = 5 * (p1 * (x0 ^ (-37 : ℤ) * y0 ^ (5 : ℤ))) := by ring
      rw [h1, h2, hpc, hmono3]; ring
    rw [hdet]
    exact ne_of_lt (by have := mul_pos (zpow_pos hx0_pos (4 : ℤ)) (zpow_pos hy0_pos (4 : ℤ)); linarith)

/-! ### Helper: Monotone Derivative Sign Certificate for `G_gen c8 c1 Fin.elim0` -/

lemma G_gen_deriv_neg_on {c8 c1 a b r_a_lo : ℝ}
    (ha : 1 < a) (hab : a < b) (hc8 : c8 ≤ 0) (hc1 : c1 ≤ 0)
    (hr_lo_pos : 0 < r_a_lo) (hr_lo : r_a_lo < r_u a)
    (hnum : 9 * S20 b * Hp_pos b - 9 * S20 a * Hp_neg a +
      (8 * c8 * r_a_lo ^ (8 : ℕ) + c1 * r_a_lo) * C_u a * uN_Rp a < 0) :
    ∀ u ∈ Set.Ioo a b, G_gen' c8 c1 Fin.elim0 u < 0 := by
  intro u hu
  have hu1 : 1 < u := lt_trans ha hu.1
  have hu0 : 0 < u := lt_trans zero_lt_one hu1
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hS_pos : 0 < S20 u := S20_pos hu0
  have hC_pos : 0 < C_u u := C_u_pos hu0
  have hR_pos : 0 < R_u u := R_u_pos hu0
  have hden : 0 < 9 * u * (C_u u) ^ (3 : ℕ) * R_u u := by positivity
  have hmul : 9 * u * (C_u u) ^ (3 : ℕ) * R_u u * G_gen' c8 c1 Fin.elim0 u =
      9 * S20 u * Hp_pos u - 9 * S20 u * Hp_neg u +
        (8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u) * C_u u * uN_Rp u := by
    unfold G_gen' H_u' uN_Hp R_u' R_u
    simp only [Fin.sum_univ_zero, add_zero]
    field_simp [ne_of_gt hu0, ne_of_gt hC_pos, ne_of_gt hS_pos]
  have hS_le : S20 u ≤ S20 b := le_of_lt (S20_strictMono (le_of_lt hu1) hu.2)
  have hS_ge : S20 a ≤ S20 u := le_of_lt (S20_strictMono (le_of_lt ha) hu.1)
  have hHp_le : Hp_pos u ≤ Hp_pos b := le_of_lt (Hp_pos_strictMono hu0 hu.2)
  have hHn_ge : Hp_neg a ≤ Hp_neg u := le_of_lt (Hp_neg_strictMono ha0 hu.1)
  have hC_ge : C_u a ≤ C_u u := le_of_lt (C_u_strictMono (le_of_lt ha) hu.1)
  have hRp_ge : uN_Rp a ≤ uN_Rp u := le_of_lt (uN_Rp_strictMono ha0 hu.1)
  have hr_ge : r_a_lo ≤ r_u u := le_of_lt (lt_trans hr_lo (r_u_strictMono (le_of_lt ha) hu.1))
  have ht1 : 9 * S20 u * Hp_pos u ≤ 9 * S20 b * Hp_pos b := by
    have hp1 : 0 < Hp_pos u := Hp_pos_pos hu1
    have hp2 : 0 < S20 b := S20_pos (lt_trans hu0 hu.2)
    nlinarith
  have ht2 : 9 * S20 a * Hp_neg a ≤ 9 * S20 u * Hp_neg u := by
    have hp1 : 0 < Hp_neg a := Hp_neg_pos ha
    have hp2 : 0 < S20 a := S20_pos ha0
    nlinarith
  have ht3 : (8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u) * C_u u * uN_Rp u ≤
      (8 * c8 * r_a_lo ^ (8 : ℕ) + c1 * r_a_lo) * C_u a * uN_Rp a := by
    have hr8 : r_a_lo ^ (8 : ℕ) ≤ (r_u u) ^ (8 : ℕ) := pow_le_pow_left₀ (le_of_lt hr_lo_pos) hr_ge 8
    have hc_le : 8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u ≤ 8 * c8 * r_a_lo ^ (8 : ℕ) + c1 * r_a_lo := by
      nlinarith
    have hc_nonpos : 8 * c8 * r_a_lo ^ (8 : ℕ) + c1 * r_a_lo ≤ 0 := by
      have : 0 ≤ r_a_lo ^ (8 : ℕ) := by positivity
      nlinarith
    have hCR_ge : C_u a * uN_Rp a ≤ C_u u * uN_Rp u := by
      have hCa : 0 < C_u a := C_u_pos ha0
      have hRa : 0 < uN_Rp a := uN_Rp_pos ha
      nlinarith
    have hCR_pos : 0 < C_u u * uN_Rp u := mul_pos hC_pos (uN_Rp_pos hu1)
    nlinarith
  have hprod_neg : 9 * u * (C_u u) ^ (3 : ℕ) * R_u u * G_gen' c8 c1 Fin.elim0 u < 0 := by
    rw [hmul]; linarith
  nlinarith

lemma G_gen_deriv_pos_on {c8 c1 a b r_b_hi : ℝ}
    (ha : 1 < a) (hab : a < b) (hc8 : c8 ≤ 0) (hc1 : c1 ≤ 0)
    (hr_hi : r_u b < r_b_hi)
    (hnum : 0 < 9 * S20 a * Hp_pos a - 9 * S20 b * Hp_neg b +
      (8 * c8 * r_b_hi ^ (8 : ℕ) + c1 * r_b_hi) * C_u b * uN_Rp b) :
    ∀ u ∈ Set.Ioo a b, 0 < G_gen' c8 c1 Fin.elim0 u := by
  intro u hu
  have hu1 : 1 < u := lt_trans ha hu.1
  have hu0 : 0 < u := lt_trans zero_lt_one hu1
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hb0 : 0 < b := lt_trans hu0 hu.2
  have hS_pos : 0 < S20 u := S20_pos hu0
  have hC_pos : 0 < C_u u := C_u_pos hu0
  have hR_pos : 0 < R_u u := R_u_pos hu0
  have hden : 0 < 9 * u * (C_u u) ^ (3 : ℕ) * R_u u := by positivity
  have hmul : 9 * u * (C_u u) ^ (3 : ℕ) * R_u u * G_gen' c8 c1 Fin.elim0 u =
      9 * S20 u * Hp_pos u - 9 * S20 u * Hp_neg u +
        (8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u) * C_u u * uN_Rp u := by
    unfold G_gen' H_u' uN_Hp R_u' R_u
    simp only [Fin.sum_univ_zero, add_zero]
    field_simp [ne_of_gt hu0, ne_of_gt hC_pos, ne_of_gt hS_pos]
  have hS_ge : S20 a ≤ S20 u := le_of_lt (S20_strictMono (le_of_lt ha) hu.1)
  have hS_le : S20 u ≤ S20 b := le_of_lt (S20_strictMono (le_of_lt hu1) hu.2)
  have hHp_ge : Hp_pos a ≤ Hp_pos u := le_of_lt (Hp_pos_strictMono ha0 hu.1)
  have hHn_le : Hp_neg u ≤ Hp_neg b := le_of_lt (Hp_neg_strictMono hu0 hu.2)
  have hC_le : C_u u ≤ C_u b := le_of_lt (C_u_strictMono (le_of_lt hu1) hu.2)
  have hRp_le : uN_Rp u ≤ uN_Rp b := le_of_lt (uN_Rp_strictMono hu0 hu.2)
  have hr_le : r_u u ≤ r_b_hi := le_of_lt (lt_trans (r_u_strictMono (le_of_lt hu1) hu.2) hr_hi)
  have ht1 : 9 * S20 a * Hp_pos a ≤ 9 * S20 u * Hp_pos u := by
    have hp1 : 0 < Hp_pos a := Hp_pos_pos ha
    have hp2 : 0 < S20 a := S20_pos ha0
    nlinarith
  have ht2 : 9 * S20 u * Hp_neg u ≤ 9 * S20 b * Hp_neg b := by
    have hp1 : 0 < Hp_neg u := Hp_neg_pos hu1
    have hp2 : 0 < S20 b := S20_pos hb0
    nlinarith
  have ht3 : (8 * c8 * r_b_hi ^ (8 : ℕ) + c1 * r_b_hi) * C_u b * uN_Rp b ≤
      (8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u) * C_u u * uN_Rp u := by
    have hr0 : 0 < r_u u := r_u_pos hu0
    have hr8 : (r_u u) ^ (8 : ℕ) ≤ r_b_hi ^ (8 : ℕ) := pow_le_pow_left₀ (le_of_lt hr0) hr_le 8
    have hc_ge : 8 * c8 * r_b_hi ^ (8 : ℕ) + c1 * r_b_hi ≤ 8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u := by
      nlinarith
    have hc_nonpos : 8 * c8 * (r_u u) ^ (8 : ℕ) + c1 * r_u u ≤ 0 := by
      have : 0 ≤ (r_u u) ^ (8 : ℕ) := by positivity
      nlinarith
    have hCR_le : C_u u * uN_Rp u ≤ C_u b * uN_Rp b := by
      have hCu : 0 < C_u u := hC_pos
      have hRu : 0 < uN_Rp u := uN_Rp_pos hu1
      nlinarith
    have hCR_pos : 0 < C_u b * uN_Rp b := mul_pos (C_u_pos hb0) (uN_Rp_pos (lt_trans hu1 hu.2))
    nlinarith
  have hprod_pos : 0 < 9 * u * (C_u u) ^ (3 : ℕ) * R_u u * G_gen' c8 c1 Fin.elim0 u := by
    rw [hmul]; linarith
  nlinarith

lemma contOn_G_gen {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {x y : ℝ} (hx : 0 < x) :
    ContinuousOn (G_gen c8 c1 a) (Set.Icc x y) :=
  fun u hu => (hasDerivAt_G_gen c8 c1 a (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt

lemma r_u_gt_of_pow_lt {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (h : a ^ (9 : ℕ) < R_u u) :
    a < r_u u :=
  rpow_gt_of_pow_lt (le_of_lt (R_u_pos hu)) ha (by norm_num) h

lemma r_u_lt_of_pow_gt {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b) (h : R_u u < b ^ (9 : ℕ)) :
    r_u u < b :=
  rpow_lt_of_pow_gt (le_of_lt (R_u_pos hu)) hb (by norm_num) h

/-- **Floor 1 (`4` monomials):** 1 off-diagonal pair in `(111/20, 139/25)` + 1 exact diagonal root = 3 roots! -/
lemma floor1_roots (m : ℕ) (a : Fin m → ℝ) :
    ∃ roots : Fin 3 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (towerExps m) (towerCoeffs a) ⟨1, by omega⟩) (roots q) := by
  have hoff : ∃ u ∈ Set.Ioo ((111 : ℝ) / 20) (139 / 25),
      G_gen 0 0 Fin.elim0 u = 0 ∧ G_gen' 0 0 Fin.elim0 u ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num)) ?_ ?_ ?_
    · unfold G_gen H_u N_H C_u; simp only [Fin.sum_univ_zero]; norm_num
    · unfold G_gen H_u N_H C_u; simp only [Fin.sum_univ_zero]; norm_num
    · refine G_gen_deriv_neg_on (r_a_lo := 1) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) ?_ ?_
      · exact r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
      · unfold S20 Hp_pos Hp_neg; norm_num
  obtain ⟨u4, hu4, hG4, hGp4⟩ := hoff
  set s4 : ℝ := ((10021 : ℝ) / 10000) ^ ((1 : ℝ) / 9)
  have hs4_pos : 0 < s4 := Real.rpow_pos_of_pos (by norm_num) _
  have hs4_pow : s4 ^ (9 : ℕ) = 10021 / 10000 := rpow_one_div_pow_self (by norm_num) (by norm_num)
  have hD4 : D_gen 0 0 Fin.elim0 s4 = 0 := by
    unfold D_gen p1; simp only [Fin.sum_univ_zero]; rw [hs4_pow]; norm_num
  have hDp4 : D_gen' 0 0 Fin.elim0 s4 ≠ 0 := by
    unfold D_gen'; simp only [Fin.sum_univ_zero]
    exact ne_of_gt (by have := pow_pos hs4_pos 8; linarith)
  have ha0 : (fun j : Fin 0 => a ⟨j.val, by omega⟩) = Fin.elim0 := funext (fun j => Fin.elim0 j)
  exact assemble_sym_roots (r := 0) (k_off := 1) (k_diag := 1) (Nat.zero_le m) a ⟨1, by omega⟩ 0 0
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun _ => u4) (fun _ => by linarith [hu4.1]) (fun _ _ h => absurd h (by omega))
    (fun _ => by rw [ha0]; exact ⟨hG4, hGp4⟩)
    (fun _ => s4) (fun _ => hs4_pos) (fun _ _ h => absurd h (by omega))
    (fun _ => by rw [hs4_pow]; norm_num)
    (fun _ => by rw [ha0]; exact ⟨hD4, hDp4⟩)

private lemma floor2_root1 : ∃ u ∈ Set.Ioo ((3547 : ℝ) / 2500) (14189 / 10000),
    G_gen c0 0 Fin.elim0 u = 0 ∧ G_gen' c0 0 Fin.elim0 u ≠ 0 := by
  have hra_lo : (1079861 : ℝ) / 500000 < r_u (3547 / 2500) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hra_hi : r_u (3547 / 2500) < 2159723 / 1000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_lo : (1080011 : ℝ) / 500000 < r_u (14189 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num)) ?_ ?_ ?_
  · have hpow : (r_u (3547 / 2500)) ^ (8 : ℕ) < (2159723 / 1000000 : ℝ) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hra_hi (le_of_lt (r_u_pos (by norm_num))) (by norm_num)
    have hH : 0 < H_u (3547 / 2500) + c0 * (2159723 / 1000000 : ℝ) ^ (8 : ℕ) := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · have hpow : ((1080011 : ℝ) / 500000) ^ (8 : ℕ) < (r_u (14189 / 10000)) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hrb_lo (by norm_num) (by norm_num)
    have hH : H_u (14189 / 10000) + c0 * ((1080011 : ℝ) / 500000) ^ (8 : ℕ) < 0 := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · exact G_gen_deriv_neg_on (by norm_num) (by norm_num) (by unfold c0; norm_num) le_rfl (by norm_num) hra_lo
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0; norm_num)

private lemma floor2_root2 : ∃ u ∈ Set.Ioo ((18677 : ℝ) / 10000) (7471 / 4000),
    G_gen c0 0 Fin.elim0 u = 0 ∧ G_gen' c0 0 Fin.elim0 u ≠ 0 := by
  have hra_lo : (188741579 : ℝ) / 50000000 < r_u (18677 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_hi : r_u (7471 / 4000) < 3775041 / 1000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_pos (by norm_num) (contOn_G_gen _ _ _ (by norm_num)) ?_ ?_ ?_
  · have hpow : ((188741579 : ℝ) / 50000000) ^ (8 : ℕ) < (r_u (18677 / 10000)) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hra_lo (by norm_num) (by norm_num)
    have hH : H_u (18677 / 10000) + c0 * ((188741579 : ℝ) / 50000000) ^ (8 : ℕ) < 0 := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · have hpow : (r_u (7471 / 4000)) ^ (8 : ℕ) < (3775041 / 1000000 : ℝ) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hrb_hi (le_of_lt (r_u_pos (by norm_num))) (by norm_num)
    have hH : 0 < H_u (7471 / 4000) + c0 * (3775041 / 1000000 : ℝ) ^ (8 : ℕ) := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · exact G_gen_deriv_pos_on (by norm_num) (by norm_num) (by unfold c0; norm_num) le_rfl hrb_hi
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0; norm_num)

private lemma floor2_root3 : ∃ u ∈ Set.Ioo ((294 : ℝ) / 125) (23521 / 10000),
    G_gen c0 0 Fin.elim0 u = 0 ∧ G_gen' c0 0 Fin.elim0 u ≠ 0 := by
  have hra_lo : (1221177 : ℝ) / 200000 < r_u (294 / 125) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hra_hi : r_u (294 / 125) < 3052943 / 500000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_lo : (12212859 : ℝ) / 2000000 < r_u (23521 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num)) ?_ ?_ ?_
  · have hpow : (r_u (294 / 125)) ^ (8 : ℕ) < (3052943 / 500000 : ℝ) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hra_hi (le_of_lt (r_u_pos (by norm_num))) (by norm_num)
    have hH : 0 < H_u (294 / 125) + c0 * (3052943 / 500000 : ℝ) ^ (8 : ℕ) := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · have hpow : ((12212859 : ℝ) / 2000000) ^ (8 : ℕ) < (r_u (23521 / 10000)) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hrb_lo (by norm_num) (by norm_num)
    have hH : H_u (23521 / 10000) + c0 * ((12212859 : ℝ) / 2000000) ^ (8 : ℕ) < 0 := by
      unfold H_u N_H C_u c0; norm_num
    unfold G_gen; simp only [Fin.sum_univ_zero, zero_mul, add_zero]
    have hc0 : c0 < 0 := by unfold c0; norm_num
    nlinarith
  · exact G_gen_deriv_neg_on (by norm_num) (by norm_num) (by unfold c0; norm_num) le_rfl (by norm_num) hra_lo
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0; norm_num)

/-- **Floor 2 (`5` monomials):** 3 off-diagonal pairs + 1 diagonal root = 7 roots! -/
lemma floor2_roots (m : ℕ) (a : Fin m → ℝ) :
    ∃ roots : Fin 7 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (towerExps m) (towerCoeffs a) ⟨2, by omega⟩) (roots q) := by
  obtain ⟨u1, hu1, hG1, hGp1⟩ := floor2_root1
  obtain ⟨u2, hu2, hG2, hGp2⟩ := floor2_root2
  obtain ⟨u3, hu3, hG3, hGp3⟩ := floor2_root3
  have hdiag : ∃ s ∈ Set.Ioo ((6 : ℝ) / 5) (129 / 100),
      D_gen c0 0 Fin.elim0 s = 0 ∧ D_gen' c0 0 Fin.elim0 s ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_pos (by norm_num)
      (fun s _ => (hasDerivAt_D_gen c0 0 Fin.elim0 s).continuousAt.continuousWithinAt)
      (by unfold D_gen c0 p1; simp only [Fin.sum_univ_zero]; norm_num)
      (by unfold D_gen c0 p1; simp only [Fin.sum_univ_zero]; norm_num) ?_
    intro s hs
    unfold D_gen' c0; simp only [Fin.sum_univ_zero, add_zero]
    have hs0 : 0 < s := by linarith [hs.1]
    have hfac : 18 * s ^ (8 : ℕ) + 8 * (-(21389 : ℝ) / 10000) * s ^ (7 : ℕ) =
        s ^ (7 : ℕ) * (18 * s - 8 * 21389 / 10000) := by ring
    rw [hfac]
    exact mul_pos (pow_pos hs0 7) (by linarith [hs.1])
  obtain ⟨sd, hsd, hDd, hDpd⟩ := hdiag
  have hsd9 : sd ^ (9 : ℕ) ≠ 21 / 2 := by
    have hlt : sd ^ (9 : ℕ) < (129 / 100 : ℝ) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ hsd.2 (by linarith [hsd.1]) (by norm_num)
    have hnum : (129 / 100 : ℝ) ^ (9 : ℕ) < 21 / 2 := by norm_num
    linarith
  have ha0 : (fun j : Fin 0 => a ⟨j.val, by omega⟩) = Fin.elim0 := funext (fun j => Fin.elim0 j)
  exact assemble_sym_roots (r := 0) (k_off := 3) (k_diag := 1) (Nat.zero_le m) a ⟨2, by omega⟩ c0 0
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    ![u1, u2, u3]
    (fun i => by fin_cases i <;> dsimp <;> linarith [hu1.1, hu2.1, hu3.1])
    (by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp <;> linarith [hu1.2, hu2.1, hu2.2, hu3.1])
    (fun i => by rw [ha0]; fin_cases i; exact ⟨hG1, hGp1⟩; exact ⟨hG2, hGp2⟩; exact ⟨hG3, hGp3⟩)
    (fun _ => sd) (fun _ => by linarith [hsd.1]) (fun _ _ h => absurd h (by omega))
    (fun _ => hsd9)
    (fun _ => by rw [ha0]; exact ⟨hDd, hDpd⟩)

private lemma G6_pos_of_r_lt {u rhi : ℝ} (hu : 0 < u) (hr : r_u u < rhi)
    (hval : 0 < H_u u + c0 * rhi ^ (8 : ℕ) + p2 * rhi) : 0 < G_gen c0 p2 Fin.elim0 u := by
  have hc0 : c0 < 0 := by unfold c0; norm_num
  have hp2 : p2 < 0 := by unfold p2; norm_num
  have hpow : (r_u u) ^ (8 : ℕ) < rhi ^ (8 : ℕ) := pow_lt_pow_left₀ hr (le_of_lt (r_u_pos hu)) (by norm_num)
  unfold G_gen; simp only [Fin.sum_univ_zero, add_zero]; nlinarith

private lemma G6_neg_of_r_gt {u rlo : ℝ} (hu : 0 < u) (hr0 : 0 ≤ rlo) (hr : rlo < r_u u)
    (hval : H_u u + c0 * rlo ^ (8 : ℕ) + p2 * rlo < 0) : G_gen c0 p2 Fin.elim0 u < 0 := by
  have hc0 : c0 < 0 := by unfold c0; norm_num
  have hp2 : p2 < 0 := by unfold p2; norm_num
  have hpow : rlo ^ (8 : ℕ) < (r_u u) ^ (8 : ℕ) := pow_lt_pow_left₀ hr hr0 (by norm_num)
  unfold G_gen; simp only [Fin.sum_univ_zero, add_zero]; nlinarith

private lemma floor3_root1 : ∃ u ∈ Set.Ioo ((837 : ℝ) / 800) (10463 / 10000),
    G_gen c0 p2 Fin.elim0 u = 0 ∧ G_gen' c0 p2 Fin.elim0 u ≠ 0 := by
  have hra_lo : (65980203 : ℝ) / 50000000 < r_u (837 / 800) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hra_hi : r_u (837 / 800) < 131960407 / 100000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_lo : (3299119 : ℝ) / 2500000 < r_u (10463 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num))
    (G6_pos_of_r_lt (by norm_num) hra_hi (by unfold H_u N_H C_u c0 p2; norm_num))
    (G6_neg_of_r_gt (by norm_num) (by norm_num) hrb_lo (by unfold H_u N_H C_u c0 p2; norm_num))
    (G_gen_deriv_neg_on (by norm_num) (by norm_num) (by unfold c0; norm_num) (by unfold p2; norm_num) (by norm_num) hra_lo
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0 p2; norm_num))

private lemma floor3_root2 : ∃ u ∈ Set.Ioo ((11363 : ℝ) / 10000) (3551 / 3125),
    G_gen c0 p2 Fin.elim0 u = 0 ∧ G_gen' c0 p2 Fin.elim0 u ≠ 0 := by
  have hra_lo : (1449175737 : ℝ) / 1000000000 < r_u (11363 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_hi : r_u (3551 / 3125) < 36230329 / 25000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_pos (by norm_num) (contOn_G_gen _ _ _ (by norm_num))
    (G6_neg_of_r_gt (by norm_num) (by norm_num) hra_lo (by unfold H_u N_H C_u c0 p2; norm_num))
    (G6_pos_of_r_lt (by norm_num) hrb_hi (by unfold H_u N_H C_u c0 p2; norm_num))
    (G_gen_deriv_pos_on (by norm_num) (by norm_num) (by unfold c0; norm_num) (by unfold p2; norm_num) hrb_hi
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0 p2; norm_num))

private lemma floor3_root3 : ∃ u ∈ Set.Ioo ((61103 : ℝ) / 50000) (3819 / 3125),
    G_gen c0 p2 Fin.elim0 u = 0 ∧ G_gen' c0 p2 Fin.elim0 u ≠ 0 := by
  have hra_lo : (32627709 : ℝ) / 20000000 < r_u (61103 / 50000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hra_hi : r_u (61103 / 50000) < 81569273 / 50000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_lo : (8157161 : ℝ) / 5000000 < r_u (3819 / 3125) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num))
    (G6_pos_of_r_lt (by norm_num) hra_hi (by unfold H_u N_H C_u c0 p2; norm_num))
    (G6_neg_of_r_gt (by norm_num) (by norm_num) hrb_lo (by unfold H_u N_H C_u c0 p2; norm_num))
    (G_gen_deriv_neg_on (by norm_num) (by norm_num) (by unfold c0; norm_num) (by unfold p2; norm_num) (by norm_num) hra_lo
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0 p2; norm_num))

private lemma floor3_root4 : ∃ u ∈ Set.Ioo ((2341 : ℝ) / 1250) (37457 / 20000),
    G_gen c0 p2 Fin.elim0 u = 0 ∧ G_gen' c0 p2 Fin.elim0 u ≠ 0 := by
  have hra_lo : (9490539 : ℝ) / 2500000 < r_u (2341 / 1250) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_hi : r_u (37457 / 20000) < 1898212841 / 500000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_pos (by norm_num) (contOn_G_gen _ _ _ (by norm_num))
    (G6_neg_of_r_gt (by norm_num) (by norm_num) hra_lo (by unfold H_u N_H C_u c0 p2; norm_num))
    (G6_pos_of_r_lt (by norm_num) hrb_hi (by unfold H_u N_H C_u c0 p2; norm_num))
    (G_gen_deriv_pos_on (by norm_num) (by norm_num) (by unfold c0; norm_num) (by unfold p2; norm_num) hrb_hi
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0 p2; norm_num))

private lemma floor3_root5 : ∃ u ∈ Set.Ioo ((23519 : ℝ) / 10000) (294 / 125),
    G_gen c0 p2 Fin.elim0 u = 0 ∧ G_gen' c0 p2 Fin.elim0 u ≠ 0 := by
  have hra_lo : (15263353 : ℝ) / 2500000 < r_u (23519 / 10000) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hra_hi : r_u (23519 / 10000) < 61053413 / 10000000 :=
    r_u_lt_of_pow_gt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  have hrb_lo : (1221177 : ℝ) / 200000 < r_u (294 / 125) :=
    r_u_gt_of_pow_lt (by norm_num) (by norm_num) (by unfold R_u S20 C_u; norm_num)
  refine exists_root_of_sign_change_and_deriv_neg (by norm_num) (contOn_G_gen _ _ _ (by norm_num))
    (G6_pos_of_r_lt (by norm_num) hra_hi (by unfold H_u N_H C_u c0 p2; norm_num))
    (G6_neg_of_r_gt (by norm_num) (by norm_num) hrb_lo (by unfold H_u N_H C_u c0 p2; norm_num))
    (G_gen_deriv_neg_on (by norm_num) (by norm_num) (by unfold c0; norm_num) (by unfold p2; norm_num) (by norm_num) hra_lo
      (by unfold S20 Hp_pos Hp_neg C_u uN_Rp c0 p2; norm_num))

/-- **Floor 3 (`6` monomials):** 5 off-diagonal pairs + 1 diagonal root = 11 roots! -/
lemma floor3_base_pts :
    ∃ (u_pts : Fin 5 → ℝ) (s_pts : Fin 1 → ℝ),
      (∀ i, 1 < u_pts i) ∧ StrictMono u_pts ∧
      (∀ i, G_gen c0 p2 Fin.elim0 (u_pts i) = 0 ∧ G_gen' c0 p2 Fin.elim0 (u_pts i) ≠ 0) ∧
      (∀ j, 0 < s_pts j) ∧ StrictMono s_pts ∧ (∀ j, (s_pts j) ^ (9 : ℕ) ≠ 21 / 2) ∧
      (∀ j, D_gen c0 p2 Fin.elim0 (s_pts j) = 0 ∧ D_gen' c0 p2 Fin.elim0 (s_pts j) ≠ 0) := by
  obtain ⟨u1, hu1, hG1, hGp1⟩ := floor3_root1
  obtain ⟨u2, hu2, hG2, hGp2⟩ := floor3_root2
  obtain ⟨u3, hu3, hG3, hGp3⟩ := floor3_root3
  obtain ⟨u4, hu4, hG4, hGp4⟩ := floor3_root4
  obtain ⟨u5, hu5, hG5, hGp5⟩ := floor3_root5
  have hdiag : ∃ s ∈ Set.Ioo ((129 : ℝ) / 100) (2597 / 2000),
      D_gen c0 p2 Fin.elim0 s = 0 ∧ D_gen' c0 p2 Fin.elim0 s ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_pos (by norm_num)
      (fun s _ => (hasDerivAt_D_gen c0 p2 Fin.elim0 s).continuousAt.continuousWithinAt)
      (by unfold D_gen c0 p1 p2; simp only [Fin.sum_univ_zero]; norm_num)
      (by unfold D_gen c0 p1 p2; simp only [Fin.sum_univ_zero]; norm_num) ?_
    intro s hs
    unfold D_gen' c0 p2; simp only [Fin.sum_univ_zero, add_zero]
    have hs7 : (129 / 100 : ℝ) ^ (7 : ℕ) < s ^ (7 : ℕ) :=
      pow_lt_pow_left₀ hs.1 (by norm_num) (by norm_num)
    have hfac : 18 * s ^ (8 : ℕ) + 8 * (-(21389 : ℝ) / 10000) * s ^ (7 : ℕ) =
        s ^ (7 : ℕ) * (18 * s - 8 * 21389 / 10000) := by ring
    rw [hfac]
    have h1 : (6 : ℝ) < 18 * s - 8 * 21389 / 10000 := by linarith [hs.1]
    have h2 : (5 : ℝ) < (129 / 100 : ℝ) ^ (7 : ℕ) := by norm_num
    nlinarith
  obtain ⟨sd, hsd, hDd, hDpd⟩ := hdiag
  have hsd9 : sd ^ (9 : ℕ) ≠ 21 / 2 := by
    have hlt : sd ^ (9 : ℕ) < (2597 / 2000 : ℝ) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ hsd.2 (by linarith [hsd.1]) (by norm_num)
    have hnum : (2597 / 2000 : ℝ) ^ (9 : ℕ) < 21 / 2 := by norm_num
    linarith
  refine ⟨![u1, u2, u3, u4, u5], ![sd],
    fun i => by fin_cases i <;> dsimp <;> linarith [hu1.1, hu2.1, hu3.1, hu4.1, hu5.1],
    by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp <;>
        linarith [hu1.2, hu2.1, hu2.2, hu3.1, hu3.2, hu4.1, hu4.2, hu5.1],
    fun i => by fin_cases i; exact ⟨hG1, hGp1⟩; exact ⟨hG2, hGp2⟩; exact ⟨hG3, hGp3⟩; exact ⟨hG4, hGp4⟩; exact ⟨hG5, hGp5⟩,
    fun j => by fin_cases j; dsimp; linarith [hsd.1],
    fun a b h => absurd h (by omega),
    fun j => by fin_cases j; exact hsd9,
    fun j => by fin_cases j; exact ⟨hDd, hDpd⟩⟩

/-- **Explicit 6-Monomial Nested Tower `1 → 3 → 7 → 11`** (`NestedTower 2 3 ![1, 3, 7, 11]`). -/
noncomputable def tower11_base : NestedTower 2 3 ![1, 3, 7, 11] :=
  NestedTower.ofUnshifted (towerExps 0) (towerExps_inj 0) (towerCoeffs Fin.elim0) (fun l => by
    fin_cases l
    · exact floor0_roots 0 Fin.elim0
    · exact floor1_roots 0 Fin.elim0
    · exact floor2_roots 0 Fin.elim0
    · obtain ⟨u_pts, s_pts, hu1, hum, huok, hs0, hsm, hsne, hsok⟩ := floor3_base_pts
      have ha0 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ℝ) ⟨j.val, by omega⟩) = Fin.elim0 :=
        funext (fun j => Fin.elim0 j)
      exact assemble_sym_roots (r := 0) (k_off := 5) (k_diag := 1) le_rfl Fin.elim0 ⟨3, by omega⟩ c0 p2
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) u_pts hu1 hum
        (fun i => by rw [ha0]; exact huok i)
        s_pts hs0 hsm hsne (fun j => by rw [ha0]; exact hsok j))

/-- **Explicit 5-Monomial Prefix Tower `1 → 3 → 7`** (`NestedTower 2 2 ![1, 3, 7]`). -/
noncomputable def tower22_base : NestedTower 2 2 ![1, 3, 7] := by
  let exps5 : Fin (2 + 2 + 1) → (Fin 2 → ℤ) := fun j => towerExps 0 ⟨j.val, by omega⟩
  let coeffs5 : Fin 2 → Fin (2 + 2 + 1) → ℝ := fun i j => towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩
  have hinj5 : Function.Injective exps5 := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (towerExps_inj 0 hab); simpa using this)
  refine NestedTower.ofUnshifted exps5 hinj5 coeffs5 (fun l => ?_)
  obtain ⟨roots, hinj, hok⟩ := (by
    fin_cases l
    · exact floor0_roots 0 Fin.elim0
    · exact floor1_roots 0 Fin.elim0
    · exact floor2_roots 0 Fin.elim0 :
    ∃ roots : Fin (![1, 3, 7] l) → (Fin 2 → ℝ), Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨l.val, by omega⟩) (roots q))
  refine ⟨roots, hinj, fun q => ?_⟩
  have hr := hok q
  have hsame : ∀ (i : Fin 2),
      evalLaurent (towerPrefixSys exps5 coeffs5 l i) (roots q) =
      evalLaurent (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨l.val, by omega⟩ i) (roots q) := by
    intro i; unfold towerPrefixSys prefixIdx
    rw [evalLaurent_indexedLaurentPoly _ hinj5, evalLaurent_indexedLaurentPoly _ (towerExps_inj 0)]
    refine Finset.sum_nbij (fun j : Fin 5 => (⟨j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b hb; have hle := (Finset.mem_filter.mp hb).2; dsimp at hle; have hl := l.isLt
      exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
    · intro j _; rfl
  have hsame_ld : ∀ (i r : Fin 2),
      logDerivLaurent (towerPrefixSys exps5 coeffs5 l i) r (roots q) =
      logDerivLaurent (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨l.val, by omega⟩ i) r (roots q) := by
    intro i r; unfold towerPrefixSys prefixIdx
    rw [logDerivLaurent_indexedLaurentPoly _ hinj5, logDerivLaurent_indexedLaurentPoly _ (towerExps_inj 0)]
    refine Finset.sum_nbij (fun j : Fin 5 => (⟨j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b hb; have hle := (Finset.mem_filter.mp hb).2; dsimp at hle; have hl := l.isLt
      exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
    · intro j _; rfl
  exact ⟨hr.1, fun i => by rw [hsame i]; exact hr.2.1 i,
    fun v hv => hr.2.2 v (fun i => by have hi := hv i; simp_rw [hsame_ld i] at hi; exact hi)⟩

/-- Explicit upper bound `x^(-8) * y^7 < 1400` on the 7 top-floor roots of `tower22_base`. -/
lemma tower22_base_top_roots_ybound :
    ∃ roots : Fin 7 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      (∀ q, IsNondegenPosLaurentRoot
        (towerPrefixSys tower22_base.exps tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩) (roots q)) ∧
      (∀ q, (roots q 0) ^ (-8 : ℤ) * (roots q 1) ^ (7 : ℤ) < 1400) := by
  obtain ⟨u1, hu1, hG1, hGp1⟩ := floor2_root1
  obtain ⟨u2, hu2, hG2, hGp2⟩ := floor2_root2
  obtain ⟨u3, hu3, hG3, hGp3⟩ := floor2_root3
  have hdiag : ∃ s ∈ Set.Ioo ((6 : ℝ) / 5) (129 / 100),
      D_gen c0 0 Fin.elim0 s = 0 ∧ D_gen' c0 0 Fin.elim0 s ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_pos (by norm_num)
      (fun s _ => (hasDerivAt_D_gen c0 0 Fin.elim0 s).continuousAt.continuousWithinAt)
      (by unfold D_gen c0 p1; simp only [Fin.sum_univ_zero]; norm_num)
      (by unfold D_gen c0 p1; simp only [Fin.sum_univ_zero]; norm_num) ?_
    intro s hs
    unfold D_gen' c0; simp only [Fin.sum_univ_zero, add_zero]
    have hs0 : 0 < s := by linarith [hs.1]
    have hfac : 18 * s ^ (8 : ℕ) + 8 * (-(21389 : ℝ) / 10000) * s ^ (7 : ℕ) =
        s ^ (7 : ℕ) * (18 * s - 8 * 21389 / 10000) := by ring
    rw [hfac]
    exact mul_pos (pow_pos hs0 7) (by linarith [hs.1])
  obtain ⟨sd, hsd, hDd, hDpd⟩ := hdiag
  have hsd9 : sd ^ (9 : ℕ) ≠ 21 / 2 := by
    have hlt : sd ^ (9 : ℕ) < (129 / 100 : ℝ) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ hsd.2 (by linarith [hsd.1]) (by norm_num)
    have hnum : (129 / 100 : ℝ) ^ (9 : ℕ) < 21 / 2 := by norm_num
    linarith
  let u_pts : Fin 3 → ℝ := ![u1, u2, u3]
  let roots : Fin 7 → (Fin 2 → ℝ) := fun q =>
    if h1 : q.val < 3 then
      let u := u_pts ⟨q.val, h1⟩
      ![w_u u * t_u u, w_u u / t_u u]
    else if h2 : q.val < 6 then
      let u := u_pts ⟨q.val - 3, by omega⟩
      ![w_u u / t_u u, w_u u * t_u u]
    else
      ![sd ^ ((1 : ℝ) / 4), sd ^ ((1 : ℝ) / 4)]
  -- Show `w_u u > 1` for all `u > 1`
  have hw_gt1 : ∀ u : ℝ, 1 < u → 1 < w_u u := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have hR : 1 < R_u u := by
      unfold R_u S20 C_u
      have hC : 0 < u + u⁻¹ := by positivity
      rw [lt_div_iff₀ hC]
      have h1 : u + u⁻¹ ≤ u ^ (2 : ℤ) + u ^ (-2 : ℤ) := by
        have hpos : 0 ≤ (u - 1) ^ 2 * (u ^ 2 + u + 1) / u ^ 2 := by positivity
        have hid : (u ^ (2 : ℤ) + u ^ (-2 : ℤ)) - (u + u⁻¹) =
            (u - 1) ^ 2 * (u ^ 2 + u + 1) / u ^ 2 := by
          rw [zpow_two, zpow_neg, zpow_two]; field_simp [ne_of_gt hu0]; ring
        linarith
      have hp : ∀ n : ℤ, 0 < u ^ n := fun n => zpow_pos hu0 n
      linarith [hp 4, hp (-4), hp 6, hp (-6), hp 8, hp (-8), hp 10, hp (-10),
        hp 12, hp (-12), hp 14, hp (-14), hp 16, hp (-16), hp 18, hp (-18), hp 20, hp (-20)]
    unfold w_u
    exact Real.one_lt_rpow hR (by norm_num)
  have hu_bounds : ∀ i : Fin 3, 1 < u_pts i ∧ u_pts i < 236 / 100 := by
    intro i; fin_cases i <;> dsimp [u_pts] <;> constructor <;> linarith [hu1.1, hu1.2, hu2.1, hu2.2, hu3.1, hu3.2]
  -- Reuse `assemble_sym_roots` structure: wait, `assemble_sym_roots` is existential, so check directly via `offdiag_root_valid` / `diag_root_valid`!
  -- Actually even cleaner: prove `x^(-8) * y^7 < 1400` for our explicit `roots`, and validate `roots` using the exact same lemmas!
  have hvalid0 : ∀ q : Fin 7,
      IsNondegenPosLaurentRoot (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨2, by omega⟩) (roots q) := by
    intro q
    by_cases h1 : q.val < 3
    · simp only [roots, h1, ↓reduceDIte]
      set u := u_pts ⟨q.val, h1⟩
      have hu1' : 1 < u := (hu_bounds ⟨q.val, h1⟩).1
      have hu0 : 0 < u := lt_trans zero_lt_one hu1'
      have hok : G_gen c0 0 Fin.elim0 u = 0 ∧ G_gen' c0 0 Fin.elim0 u ≠ 0 := by
        fin_cases q <;> simp at h1 <;> dsimp [u, u_pts]
        · exact ⟨hG1, hGp1⟩
        · exact ⟨hG2, hGp2⟩
        · exact ⟨hG3, hGp3⟩
      have hF1 : F1_gen c0 0 Fin.elim0 (w_u u * t_u u) (w_u u / t_u u) = 0 := by
        have h := F1_gen_curve_eq c0 0 Fin.elim0 hu0
        rw [hok.1] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 (ne_of_gt (r_u_pos hu0)))
      have hF2 := F2_sym_curve_eq_zero hu0
      have hD := det_ne_zero_of_G_gen_deriv c0 0 Fin.elim0 hu1' hok.1 hok.2
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 (m := 0) (r := 0) le_rfl Fin.elim0 ⟨2, by omega⟩ c0 0
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (w_u u * t_u u) (w_u u / t_u u)
      have ha0 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ℝ) ⟨j.val, by omega⟩) = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [ha0] at he0 hl11 hl12
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (mul_pos (w_u_pos hu0) (t_u_pos hu0))
        (div_pos (w_u_pos hu0) (t_u_pos hu0)) (by rw [he0, hF1]) (by rw [he1, hF2])
        (by rw [hl11, hl12, hl21, hl22]; exact hD)
    · by_cases h2 : q.val < 6
      · simp only [roots, h1, h2, ↓reduceDIte]
        set u := u_pts ⟨q.val - 3, by omega⟩
        have hu1' : 1 < u := (hu_bounds ⟨q.val - 3, by omega⟩).1
        have hu0 : 0 < u := lt_trans zero_lt_one hu1'
        have hok : G_gen c0 0 Fin.elim0 u = 0 ∧ G_gen' c0 0 Fin.elim0 u ≠ 0 := by
          fin_cases q <;> simp at h1 h2 <;> dsimp [u, u_pts]
          · exact ⟨hG1, hGp1⟩
          · exact ⟨hG2, hGp2⟩
          · exact ⟨hG3, hGp3⟩
        have hF1 : F1_gen c0 0 Fin.elim0 (w_u u * t_u u) (w_u u / t_u u) = 0 := by
          have h := F1_gen_curve_eq c0 0 Fin.elim0 hu0
          rw [hok.1] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 8 (ne_of_gt (r_u_pos hu0)))
        have hF2 := F2_sym_curve_eq_zero hu0
        have hD := det_ne_zero_of_G_gen_deriv c0 0 Fin.elim0 hu1' hok.1 hok.2
        obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 (m := 0) (r := 0) le_rfl Fin.elim0 ⟨2, by omega⟩ c0 0
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (w_u u / t_u u) (w_u u * t_u u)
        have ha0 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ℝ) ⟨j.val, by omega⟩) = Fin.elim0 := funext fun j => Fin.elim0 j
        rw [ha0] at he0 hl11 hl12
        exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (div_pos (w_u_pos hu0) (t_u_pos hu0))
          (mul_pos (w_u_pos hu0) (t_u_pos hu0))
          (by rw [he0, F1_gen_swap, hF1]) (by rw [he1, F2_sym_swap, hF2, neg_zero])
          (by rw [hl11, hl12, hl21, hl22, det_gen_swap]; exact hD)
      · simp only [roots, h1, h2, ↓reduceDIte]
        obtain ⟨hw0, hF1, hF2, hD⟩ := diag_to_F_and_det c0 0 Fin.elim0 (by linarith [hsd.1]) hsd9 hDd hDpd
        obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_eval_ge1 (m := 0) (r := 0) le_rfl Fin.elim0 ⟨2, by omega⟩ c0 0
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (sd ^ ((1 : ℝ) / 4)) (sd ^ ((1 : ℝ) / 4))
        have ha0 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ℝ) ⟨j.val, by omega⟩) = Fin.elim0 := funext fun j => Fin.elim0 j
        rw [ha0] at he0 hl11 hl12
        exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hw0 hw0
          (by rw [he0, hF1]) (by rw [he1, hF2]) (by rw [hl11, hl12, hl21, hl22]; exact hD)
  have hinj : Function.Injective roots := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have hu_mono : StrictMono u_pts := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp [u_pts] <;> linarith [hu1.2, hu2.1, hu2.2, hu3.1]
    have hratio : ∀ u : ℝ, 1 < u → (w_u u * t_u u) / (w_u u / t_u u) = u := by
      intro u hu
      have hw : 0 < w_u u := lt_trans zero_lt_one (hw_gt1 u hu)
      have ht : 0 < t_u u := Real.rpow_pos_of_pos (by linarith) _
      have ht2 : t_u u * t_u u = u := by unfold t_u; rw [← Real.rpow_add (by linarith)]; norm_num
      field_simp [ne_of_gt hw, ne_of_gt ht]
      linarith
    have hratio_sw : ∀ u : ℝ, 1 < u → (w_u u / t_u u) / (w_u u * t_u u) = u⁻¹ := by
      intro u hu
      have hw : 0 < w_u u := lt_trans zero_lt_one (hw_gt1 u hu)
      have ht : 0 < t_u u := Real.rpow_pos_of_pos (by linarith) _
      have ht2 : t_u u * t_u u = u := by unfold t_u; rw [← Real.rpow_add (by linarith)]; norm_num
      field_simp [ne_of_gt hw, ne_of_gt ht, ne_of_gt (by linarith : 0 < u)]
      linarith
    by_cases ha1 : a.val < 3 <;> by_cases hb1 : b.val < 3
    · simp only [roots, ha1, hb1, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hr : u_pts ⟨a.val, ha1⟩ = u_pts ⟨b.val, hb1⟩ := by
        rw [← hratio _ (hu_bounds ⟨a.val, ha1⟩).1, ← hratio _ (hu_bounds ⟨b.val, hb1⟩).1, h0, h1]
      have hfin := hu_mono.injective hr
      exact Fin.ext (by have := congrArg Fin.val hfin; exact this)
    · by_cases hb2 : b.val < 6
      · simp only [roots, ha1, hb1, hb2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hgt : 1 < (w_u (u_pts ⟨a.val, ha1⟩) * t_u (u_pts ⟨a.val, ha1⟩)) / (w_u (u_pts ⟨a.val, ha1⟩) / t_u (u_pts ⟨a.val, ha1⟩)) := by
          rw [hratio _ (hu_bounds _).1]; exact (hu_bounds _).1
        have hlt : (w_u (u_pts ⟨b.val - 3, by omega⟩) / t_u (u_pts ⟨b.val - 3, by omega⟩)) /
            (w_u (u_pts ⟨b.val - 3, by omega⟩) * t_u (u_pts ⟨b.val - 3, by omega⟩)) < 1 := by
          rw [hratio_sw _ (hu_bounds _).1]; exact inv_lt_one_of_one_lt₀ (hu_bounds _).1
        rw [h0, h1] at hgt; linarith
      · simp only [roots, ha1, hb1, hb2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hgt : 1 < (w_u (u_pts ⟨a.val, ha1⟩) * t_u (u_pts ⟨a.val, ha1⟩)) / (w_u (u_pts ⟨a.val, ha1⟩) / t_u (u_pts ⟨a.val, ha1⟩)) := by
          rw [hratio _ (hu_bounds _).1]; exact (hu_bounds _).1
        rw [h0, h1, div_self (ne_of_gt (Real.rpow_pos_of_pos (by linarith [hsd.1]) _))] at hgt; linarith
    · by_cases ha2 : a.val < 6
      · simp only [roots, ha1, ha2, hb1, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hgt : 1 < (w_u (u_pts ⟨b.val, hb1⟩) * t_u (u_pts ⟨b.val, hb1⟩)) / (w_u (u_pts ⟨b.val, hb1⟩) / t_u (u_pts ⟨b.val, hb1⟩)) := by
          rw [hratio _ (hu_bounds _).1]; exact (hu_bounds _).1
        have hlt : (w_u (u_pts ⟨a.val - 3, by omega⟩) / t_u (u_pts ⟨a.val - 3, by omega⟩)) /
            (w_u (u_pts ⟨a.val - 3, by omega⟩) * t_u (u_pts ⟨a.val - 3, by omega⟩)) < 1 := by
          rw [hratio_sw _ (hu_bounds _).1]; exact inv_lt_one_of_one_lt₀ (hu_bounds _).1
        rw [h0, h1] at hlt; linarith
      · simp only [roots, ha1, ha2, hb1, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hgt : 1 < (w_u (u_pts ⟨b.val, hb1⟩) * t_u (u_pts ⟨b.val, hb1⟩)) / (w_u (u_pts ⟨b.val, hb1⟩) / t_u (u_pts ⟨b.val, hb1⟩)) := by
          rw [hratio _ (hu_bounds _).1]; exact (hu_bounds _).1
        rw [← h0, ← h1, div_self (ne_of_gt (Real.rpow_pos_of_pos (by linarith [hsd.1]) _))] at hgt; linarith
    · by_cases ha2 : a.val < 6 <;> by_cases hb2 : b.val < 6
      · simp only [roots, ha1, ha2, hb1, hb2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hr : (u_pts ⟨a.val - 3, by omega⟩)⁻¹ = (u_pts ⟨b.val - 3, by omega⟩)⁻¹ := by
          rw [← hratio_sw _ (hu_bounds ⟨a.val - 3, by omega⟩).1, ← hratio_sw _ (hu_bounds ⟨b.val - 3, by omega⟩).1, h0, h1]
        have heq := hu_mono.injective (inv_injective hr)
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · simp only [roots, ha1, ha2, hb1, hb2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hlt : (w_u (u_pts ⟨a.val - 3, by omega⟩) / t_u (u_pts ⟨a.val - 3, by omega⟩)) /
            (w_u (u_pts ⟨a.val - 3, by omega⟩) * t_u (u_pts ⟨a.val - 3, by omega⟩)) < 1 := by
          rw [hratio_sw _ (hu_bounds _).1]; exact inv_lt_one_of_one_lt₀ (hu_bounds _).1
        rw [h0, h1, div_self (ne_of_gt (Real.rpow_pos_of_pos (by linarith [hsd.1]) _))] at hlt; linarith
      · simp only [roots, ha1, ha2, hb1, hb2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hlt : (w_u (u_pts ⟨b.val - 3, by omega⟩) / t_u (u_pts ⟨b.val - 3, by omega⟩)) /
            (w_u (u_pts ⟨b.val - 3, by omega⟩) * t_u (u_pts ⟨b.val - 3, by omega⟩)) < 1 := by
          rw [hratio_sw _ (hu_bounds _).1]; exact inv_lt_one_of_one_lt₀ (hu_bounds _).1
        rw [← h0, ← h1, div_self (ne_of_gt (Real.rpow_pos_of_pos (by linarith [hsd.1]) _))] at hlt; linarith
      · exact Fin.ext (by omega)
  -- Transfer `hvalid0` to `tower22_base` (via the exact same unshift + prefix-5 equivalence!)
  have hvalid22 : ∀ q : Fin 7,
      IsNondegenPosLaurentRoot (towerPrefixSys tower22_base.exps tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩) (roots q) := by
    intro q
    have hr := hvalid0 q
    have hxpos := hr.1
    set x := roots q
    set cx : ℝ := (x 0) ^ (-4 : ℤ)
    have hcx_pos : 0 < cx := zpow_pos (hxpos 0) _
    have hexp_eq : ∀ j : Fin 5, ∀ r : Fin 2,
        tower22_base.exps j r = towerExps 0 ⟨j.val, by omega⟩ r - e1 r := by
      intro j r; fin_cases j <;> fin_cases r <;> rfl
    have hcoeff_eq : ∀ i : Fin 2, ∀ j : Fin 5,
        tower22_base.coeffs i j = towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩ := by
      intro i j; rfl
    have hmono : ∀ j : Fin 5,
        evalLaurentMono (tower22_base.exps j) x = cx * evalLaurentMono (towerExps 0 ⟨j.val, by omega⟩) x := by
      intro j
      unfold evalLaurentMono
      rw [Fin.prod_univ_two, Fin.prod_univ_two, hexp_eq j 0, hexp_eq j 1]
      simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, cx]
      rw [sub_eq_add_neg, zpow_add₀ (ne_of_gt (hxpos 0))]; ring
    have hev : ∀ i : Fin 2,
        evalLaurent (towerPrefixSys tower22_base.exps tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩ i) x =
          cx * evalLaurent (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨2, by omega⟩ i) x := by
      intro i; unfold towerPrefixSys prefixIdx
      rw [evalLaurent_indexedLaurentPoly _ tower22_base.exps_inj,
          evalLaurent_indexedLaurentPoly _ (towerExps_inj 0), Finset.mul_sum]
      refine Finset.sum_nbij (fun j : Fin 5 => (⟨j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; have hle := (Finset.mem_filter.mp hb).2; dsimp at hle
        exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
      · intro j _; rw [hcoeff_eq i j, hmono j]; ring
    have hld : ∀ i r : Fin 2,
        logDerivLaurent (towerPrefixSys tower22_base.exps tower22_base.coeffs ⟨2, Nat.lt_succ_self 2⟩ i) r x =
          cx * logDerivLaurent (towerPrefixSys (towerExps 0) (towerCoeffs Fin.elim0) ⟨2, by omega⟩ i) r x := by
      intro i r; unfold towerPrefixSys
      rw [logDerivLaurent_indexedLaurentPoly _ tower22_base.exps_inj,
          logDerivLaurent_indexedLaurentPoly _ (towerExps_inj 0)]
      have hzi : ∑ j ∈ prefixIdx 2 2 2, towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩ *
          evalLaurentMono (towerExps 0 ⟨j.val, by omega⟩) x = 0 := by
        have h := hr.2.1 i
        unfold towerPrefixSys at h
        rw [evalLaurent_indexedLaurentPoly _ (towerExps_inj 0)] at h
        rw [← h]
        refine Finset.sum_nbij (fun j : Fin 5 => (⟨j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro a _ b _ h'; exact Fin.ext (by simpa using congrArg Fin.val h')
        · intro b hb; have hle := (Finset.mem_filter.mp hb).2; dsimp at hle
          exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
        · intro j _; rfl
      have hsum5 : ∑ j ∈ prefixIdx 2 3 2,
          towerCoeffs (m := 0) Fin.elim0 i j * (towerExps 0 j r : ℝ) * evalLaurentMono (towerExps 0 j) x =
          ∑ j ∈ prefixIdx 2 2 2,
          towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩ * (towerExps 0 ⟨j.val, by omega⟩ r : ℝ) *
            evalLaurentMono (towerExps 0 ⟨j.val, by omega⟩) x := by
        symm
        refine Finset.sum_nbij (fun j : Fin 5 => (⟨j.val, by omega⟩ : Fin 6)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro a _ b _ h'; exact Fin.ext (by simpa using congrArg Fin.val h')
        · intro b hb; have hle := (Finset.mem_filter.mp hb).2; dsimp at hle
          exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, Fin.ext rfl⟩
        · intro j _; rfl
      rw [hsum5]
      have hsplit :
          ∑ j ∈ prefixIdx 2 2 2, tower22_base.coeffs i j * (tower22_base.exps j r : ℝ) * evalLaurentMono (tower22_base.exps j) x =
          cx * (∑ j ∈ prefixIdx 2 2 2, towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩ *
              (towerExps 0 ⟨j.val, by omega⟩ r : ℝ) * evalLaurentMono (towerExps 0 ⟨j.val, by omega⟩) x) -
          cx * (e1 r : ℝ) * (∑ j ∈ prefixIdx 2 2 2, towerCoeffs (m := 0) Fin.elim0 i ⟨j.val, by omega⟩ *
              evalLaurentMono (towerExps 0 ⟨j.val, by omega⟩) x) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hcoeff_eq i j, hexp_eq j r, hmono j]
        simp only [Int.cast_sub]; ring
      rw [hsplit, hzi, mul_zero, sub_zero]
    refine ⟨hxpos, fun i => by rw [hev i, hr.2.1 i, mul_zero], fun v hv => hr.2.2 v fun i => ?_⟩
    have hi := hv i
    simp_rw [hld i, mul_assoc, ← Finset.mul_sum] at hi
    exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hcx_pos)
  -- Bound `(roots q 0)^(-8) * (roots q 1)^7 < 1400` for all `q : Fin 7`!
  refine ⟨roots, hinj, hvalid22, fun q => ?_⟩
  by_cases h1 : q.val < 3
  · simp only [roots, h1, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := u_pts ⟨q.val, h1⟩
    have hu : 1 < u := (hu_bounds ⟨q.val, h1⟩).1
    have hw : 1 < w_u u := hw_gt1 u hu
    have ht : 1 < t_u u := Real.one_lt_rpow hu (by norm_num)
    have hw0 : 0 < w_u u := by linarith
    have ht0 : 0 < t_u u := by linarith
    have hrew : (w_u u * t_u u) ^ (-8 : ℤ) * (w_u u / t_u u) ^ (7 : ℤ) =
        (w_u u)⁻¹ * (t_u u) ^ (-15 : ℤ) := by
      rw [mul_zpow, div_zpow, zpow_neg, zpow_neg, zpow_neg]
      norm_cast
      field_simp [ne_of_gt hw0, ne_of_gt ht0]
    rw [hrew]
    have hwi : (w_u u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
    have hti : (t_u u) ^ (-15 : ℤ) < 1 := by
      rw [zpow_neg]; exact inv_lt_one_of_one_lt₀ (one_lt_zpow₀ ht (by norm_num))
    nlinarith [inv_pos.mpr hw0, zpow_pos ht0 (-15)]
  · by_cases h2 : q.val < 6
    · simp only [roots, h1, h2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      set u := u_pts ⟨q.val - 3, by omega⟩
      have hu : 1 < u := (hu_bounds ⟨q.val - 3, by omega⟩).1
      have hult : u < 236 / 100 := (hu_bounds ⟨q.val - 3, by omega⟩).2
      have hw : 1 < w_u u := hw_gt1 u hu
      have hw0 : 0 < w_u u := by linarith
      have ht0 : 0 < t_u u := Real.rpow_pos_of_pos (by linarith) _
      have ht_sq : (t_u u) ^ (2 : ℕ) = u := by
        unfold t_u; rw [sq, ← Real.rpow_add (by linarith)]; norm_num
      have hval_pos : 0 < (w_u u / t_u u) ^ (-8 : ℤ) * (w_u u * t_u u) ^ (7 : ℤ) := by positivity
      have hsq : ((w_u u / t_u u) ^ (-8 : ℤ) * (w_u u * t_u u) ^ (7 : ℤ)) ^ (2 : ℕ) < 1400 ^ (2 : ℕ) := by
        have hrew : ((w_u u / t_u u) ^ (-8 : ℤ) * (w_u u * t_u u) ^ (7 : ℤ)) ^ (2 : ℕ) =
            ((w_u u)⁻¹) ^ (2 : ℕ) * u ^ (15 : ℕ) := by
          have h15 : (t_u u) ^ (30 : ℕ) = u ^ (15 : ℕ) := by
            rw [show (30 : ℕ) = 2 * 15 by rfl, pow_mul, ht_sq]
          rw [← h15, div_zpow, mul_zpow, zpow_neg, zpow_neg]
          norm_cast
          field_simp [ne_of_gt hw0, ne_of_gt ht0]
        rw [hrew]
        have hwi : ((w_u u)⁻¹) ^ (2 : ℕ) < 1 := by
          have := inv_lt_one_of_one_lt₀ hw; nlinarith [inv_pos.mpr hw0]
        have hu15 : u ^ (15 : ℕ) < (236 / 100 : ℝ) ^ (15 : ℕ) :=
          pow_lt_pow_left₀ hult (by linarith) (by norm_num)
        have hnum : (236 / 100 : ℝ) ^ (15 : ℕ) < 1400 ^ (2 : ℕ) := by norm_num
        nlinarith [pow_pos (by linarith : 0 < u) 15]
      nlinarith
    · simp only [roots, h1, h2, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsd1 : 1 < sd := by linarith [hsd.1]
      have hx1 : 1 < sd ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hsd1 (by norm_num)
      have hx0 : 0 < sd ^ ((1 : ℝ) / 4) := by linarith
      have hrew : (sd ^ ((1 : ℝ) / 4)) ^ (-8 : ℤ) * (sd ^ ((1 : ℝ) / 4)) ^ (7 : ℤ) = (sd ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← zpow_add₀ (ne_of_gt hx0)]; norm_num
      rw [hrew]
      linarith [inv_lt_one_of_one_lt₀ hx1]

/-! ## Section 5: Infinite `+3`-Root Asymptotic Tail (`1 → 3 → 7 → 11 → 13 → 16 → 19 → ...`) -/

/-- Elementary 1D persistence of a finite set of simple zeros under tiny `C¹` perturbation. -/
lemma persist_1d_roots {N : ℕ} {f f' g g' : ℝ → ℝ} {a_lo : ℝ}
    (pts : Fin N → ℝ) (hpts_gt : ∀ i, a_lo < pts i) (hpts_mono : StrictMono pts)
    (hf_d : ∀ x > a_lo, HasDerivAt f (f' x) x)
    (hf'_c : ∀ x > a_lo, ContinuousAt f' x)
    (hg_d : ∀ x > a_lo, HasDerivAt g (g' x) x)
    (hg'_c : ∀ x > a_lo, ContinuousAt g' x)
    (hzero : ∀ i, f (pts i) = 0) (hderiv : ∀ i, f' (pts i) ≠ 0)
    (hB : ℝ) (hpts_lt : ∀ i, pts i < hB) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ pts' : Fin N → ℝ,
        (∀ i, a_lo < pts' i) ∧ (∀ i, pts' i < hB) ∧ StrictMono pts' ∧
        (∀ i, f (pts' i) + ε * g (pts' i) = 0 ∧ f' (pts' i) + ε * g' (pts' i) ≠ 0) := by
  -- For each i, pick δ_i > 0 so [pts i - δ_i, pts i + δ_i] stays in (a_lo, hB), disjoint from neighbors,
  -- and |f'(x)| ≥ |f'(pts i)| / 2 on [pts i - δ_i, pts i + δ_i] with constant sign!
  have hloc : ∀ i : Fin N, ∃ δ > 0,
      a_lo < pts i - δ ∧ pts i + δ < hB ∧
      (∀ j : Fin N, i < j → pts i + δ < pts j - δ) ∧
      (∀ j : Fin N, j < i → pts j + δ < pts i - δ) ∧
      ∃ η > 0, ∀ ε : ℝ, |ε| < η →
        ∃ x ∈ Set.Ioo (pts i - δ) (pts i + δ),
          f x + ε * g x = 0 ∧ f' x + ε * g' x ≠ 0 := by
    intro i
    -- Distance to boundary and neighbors
    have hneigh : ∃ d_sep > 0, a_lo < pts i - d_sep ∧ pts i + d_sep < hB ∧
        (∀ j : Fin N, i < j → pts i + 2 * d_sep < pts j) ∧
        (∀ j : Fin N, j < i → pts j + 2 * d_sep < pts i) := by
      let S_hi := Finset.univ.filter (fun j : Fin N => i < j)
      let S_lo := Finset.univ.filter (fun j : Fin N => j < i)
      have hmin_pos : ∃ m > 0, (∀ j ∈ S_hi, m < pts j - pts i) ∧ (∀ j ∈ S_lo, m < pts i - pts j) := by
        let gaps : Finset ℝ :=
          insert 1 ((S_hi.image (fun j => pts j - pts i)) ∪ (S_lo.image (fun j => pts i - pts j)))
        have hne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        have hpos : ∀ z ∈ gaps, 0 < z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact zero_lt_one
          · rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
              exact sub_pos.mpr (hpts_mono (Finset.mem_filter.mp hj).2)
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
              exact sub_pos.mpr (hpts_mono (Finset.mem_filter.mp hj).2)
        refine ⟨gaps.min' hne / 2, half_pos (hpos _ (Finset.min'_mem gaps hne)), ?_, ?_⟩
        · intro j hj
          have hmem : pts j - pts i ∈ gaps :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
          have hle := Finset.min'_le gaps _ hmem
          have hgt := hpos _ (Finset.min'_mem gaps hne)
          linarith
        · intro j hj
          have hmem : pts i - pts j ∈ gaps :=
            Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
          have hle := Finset.min'_le gaps _ hmem
          have hgt := hpos _ (Finset.min'_mem gaps hne)
          linarith
      obtain ⟨m, hm, hm_hi, hm_lo⟩ := hmin_pos
      refine ⟨min (min ((pts i - a_lo) / 2) ((hB - pts i) / 2)) (m / 3),
        lt_min (lt_min (half_pos (sub_pos.mpr (hpts_gt i))) (half_pos (sub_pos.mpr (hpts_lt i)))) (by linarith),
        ?_, ?_, ?_, ?_⟩
      · have : min (min ((pts i - a_lo) / 2) ((hB - pts i) / 2)) (m / 3) ≤ (pts i - a_lo) / 2 :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [hpts_gt i]
      · have : min (min ((pts i - a_lo) / 2) ((hB - pts i) / 2)) (m / 3) ≤ (hB - pts i) / 2 :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [hpts_lt i]
      · intro j hij
        have h1 : min (min ((pts i - a_lo) / 2) ((hB - pts i) / 2)) (m / 3) ≤ m / 3 := min_le_right _ _
        have h2 := hm_hi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        linarith
      · intro j hji
        have h1 : min (min ((pts i - a_lo) / 2) ((hB - pts i) / 2)) (m / 3) ≤ m / 3 := min_le_right _ _
        have h2 := hm_lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
        linarith
    obtain ⟨d_sep, hd_sep, hsep_lo, hsep_hi, hsep_r, hsep_l⟩ := hneigh
    -- Continuity of f' at pts i gives δ ≤ d_sep with f' having same sign and |f'(x)| ≥ |f'(pts i)|/2 on [pts i - δ, pts i + δ]
    set c := |f' (pts i)| / 2
    have hc : 0 < c := half_pos (abs_pos.mpr (hderiv i))
    have hcont := Metric.continuousAt_iff.mp (hf'_c (pts i) (hpts_gt i)) c hc
    obtain ⟨δ₁, hδ₁, hδ₁_ok⟩ := hcont
    set δ := min d_sep (δ₁ / 2)
    have hδ : 0 < δ := lt_min hd_sep (half_pos hδ₁)
    have hδ_le_sep : δ ≤ d_sep := min_le_left _ _
    have hδ_lt_d1 : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    -- Uniform bounds on |g| and |g'| on compact [pts i - δ, pts i + δ]
    have hcomp : IsCompact (Set.Icc (pts i - δ) (pts i + δ)) := isCompact_Icc
    have hne : (Set.Icc (pts i - δ) (pts i + δ)).Nonempty := ⟨pts i, by linarith, by linarith⟩
    have hg_cont : ContinuousOn (fun x => |g x|) (Set.Icc (pts i - δ) (pts i + δ)) :=
      fun x hx => ((hg_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).continuousAt.abs).continuousWithinAt
    have hgp_cont : ContinuousOn (fun x => |g' x|) (Set.Icc (pts i - δ) (pts i + δ)) :=
      fun x hx => ((hg'_c x (by linarith [hx.1, hsep_lo, hδ_le_sep])).abs).continuousWithinAt
    obtain ⟨xg, _, hxg⟩ := hcomp.exists_isMaxOn hne hg_cont
    obtain ⟨xgp, _, hxgp⟩ := hcomp.exists_isMaxOn hne hgp_cont
    set Mg := |g xg| + 1
    set Mgp := |g' xgp| + 1
    have hMg : 0 < Mg := by positivity
    have hMgp : 0 < Mgp := by positivity
    -- Sign of f'(pts i): either > 0 or < 0
    refine ⟨δ, hδ, by linarith, by linarith,
      fun j hij => by linarith [hsep_r j hij], fun j hji => by linarith [hsep_l j hji],
      min (c * δ / (2 * Mg)) (c / (2 * Mgp)),
      lt_min (div_pos (mul_pos hc hδ) (by positivity)) (div_pos hc (by positivity)), ?_⟩
    intro ε hε
    have hε1 : |ε| * Mg < c * δ / 2 := by
      have h1 : |ε| < c * δ / (2 * Mg) := lt_of_lt_of_le hε (min_le_left _ _)
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mg)).mp h1
      linarith
    have hε2 : |ε| * Mgp < c / 2 := by
      have h1 : |ε| < c / (2 * Mgp) := lt_of_lt_of_le hε (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mgp)).mp h1
      linarith
    have hcont_tot : ContinuousOn (fun x => f x + ε * g x) (Set.Icc (pts i - δ) (pts i + δ)) :=
      fun x hx => ((hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).add
        ((hg_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).const_mul ε)).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (hderiv i) with hneg | hpos
    · -- f'(pts i) < 0 => f' ≤ -c on [pts i - δ, pts i + δ]
      have hfp_le : ∀ x ∈ Set.Icc (pts i - δ) (pts i + δ), f' x ≤ -c := by
        intro x hx
        have hdist : dist x (pts i) < δ₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
        have hsub := Real.dist_eq (f' x) (f' (pts i)) ▸ hδ₁_ok hdist
        have hc_eq : c = -f' (pts i) / 2 := by simp only [c, abs_of_neg hneg]
        linarith [(abs_lt.mp hsub).2]
      have hfa : c * δ ≤ f (pts i - δ) := by
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : pts i - δ < pts i)
          (fun x hx => (hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).continuousAt.continuousWithinAt)
          (fun x hx => hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep]))
        have hfp := hfp_le ξ ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) (by linarith)⟩
        rw [hzero i] at hmv
        have hmul : (0 - f (pts i - δ)) = f' ξ * (pts i - (pts i - δ)) := by
          rw [hmv]; field_simp [ne_of_gt hδ]
        nlinarith
      have hfb : f (pts i + δ) ≤ -(c * δ) := by
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : pts i < pts i + δ)
          (fun x hx => (hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).continuousAt.continuousWithinAt)
          (fun x hx => hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep]))
        have hfp := hfp_le ξ ⟨le_trans (by linarith) (le_of_lt hξ.1), le_of_lt hξ.2⟩
        rw [hzero i] at hmv
        have hmul : (f (pts i + δ) - 0) = f' ξ * ((pts i + δ) - pts i) := by
          rw [hmv]; field_simp [ne_of_gt hδ]
        nlinarith
      refine exists_root_of_sign_change_and_deriv_neg (by linarith) hcont_tot ?_ ?_ ?_
      · have hga : |g (pts i - δ)| ≤ Mg := le_trans (hxg ⟨le_rfl, by linarith⟩) (by linarith)
        have h1 : |ε * g (pts i - δ)| ≤ |ε| * Mg := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hga (abs_nonneg _)
        have hcd : 0 < c * δ := mul_pos hc hδ
        linarith [(abs_le.mp h1).1]
      · have hgb : |g (pts i + δ)| ≤ Mg := le_trans (hxg ⟨by linarith, le_rfl⟩) (by linarith)
        have h1 : |ε * g (pts i + δ)| ≤ |ε| * Mg := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
        have hcd : 0 < c * δ := mul_pos hc hδ
        linarith [(abs_le.mp h1).2]
      · intro x hx
        have hfp := hfp_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hgp : |g' x| ≤ Mgp := le_trans (hxgp ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (by linarith)
        have h1 : |ε * g' x| ≤ |ε| * Mgp := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgp (abs_nonneg _)
        linarith [(abs_le.mp h1).2]
    · -- f'(pts i) > 0 => f' ≥ c on [pts i - δ, pts i + δ]
      have hfp_ge : ∀ x ∈ Set.Icc (pts i - δ) (pts i + δ), c ≤ f' x := by
        intro x hx
        have hdist : dist x (pts i) < δ₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
        have hsub := Real.dist_eq (f' x) (f' (pts i)) ▸ hδ₁_ok hdist
        have hc_eq : c = f' (pts i) / 2 := by simp only [c, abs_of_pos hpos]
        linarith [(abs_lt.mp hsub).1]
      have hfa : f (pts i - δ) ≤ -(c * δ) := by
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : pts i - δ < pts i)
          (fun x hx => (hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).continuousAt.continuousWithinAt)
          (fun x hx => hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep]))
        have hfp := hfp_ge ξ ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) (by linarith)⟩
        rw [hzero i] at hmv
        have hmul : (0 - f (pts i - δ)) = f' ξ * (pts i - (pts i - δ)) := by
          rw [hmv]; field_simp [ne_of_gt hδ]
        nlinarith
      have hfb : c * δ ≤ f (pts i + δ) := by
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : pts i < pts i + δ)
          (fun x hx => (hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep])).continuousAt.continuousWithinAt)
          (fun x hx => hf_d x (by linarith [hx.1, hsep_lo, hδ_le_sep]))
        have hfp := hfp_ge ξ ⟨le_trans (by linarith) (le_of_lt hξ.1), le_of_lt hξ.2⟩
        rw [hzero i] at hmv
        have hmul : (f (pts i + δ) - 0) = f' ξ * ((pts i + δ) - pts i) := by
          rw [hmv]; field_simp [ne_of_gt hδ]
        nlinarith
      refine exists_root_of_sign_change_and_deriv_pos (by linarith) hcont_tot ?_ ?_ ?_
      · have hga : |g (pts i - δ)| ≤ Mg := le_trans (hxg ⟨le_rfl, by linarith⟩) (by linarith)
        have h1 : |ε * g (pts i - δ)| ≤ |ε| * Mg := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hga (abs_nonneg _)
        have hcd : 0 < c * δ := mul_pos hc hδ
        linarith [(abs_le.mp h1).2]
      · have hgb : |g (pts i + δ)| ≤ Mg := le_trans (hxg ⟨by linarith, le_rfl⟩) (by linarith)
        have h1 : |ε * g (pts i + δ)| ≤ |ε| * Mg := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
        have hcd : 0 < c * δ := mul_pos hc hδ
        linarith [(abs_le.mp h1).1]
      · intro x hx
        have hfp := hfp_ge x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hgp : |g' x| ≤ Mgp := le_trans (hxgp ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (by linarith)
        have h1 : |ε * g' x| ≤ |ε| * Mgp := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgp (abs_nonneg _)
        linarith [(abs_le.mp h1).1]
  -- Choose uniform ε₀ = min over Fin N (or 1 if N = 0)
  choose δ hδ hδ_lo hδ_hi hδ_r hδ_l η hη hη_ok using hloc
  let S_η : Finset ℝ := insert 1 (Finset.univ.image η)
  have hS_ne : S_η.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hS_pos : ∀ z ∈ S_η, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hη i
  refine ⟨S_η.min' hS_ne, hS_pos _ (Finset.min'_mem S_η hS_ne), fun ε hε => ?_⟩
  have hε_i : ∀ i, |ε| < η i := fun i =>
    lt_of_lt_of_le hε (Finset.min'_le S_η _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  choose pts' hpts'_mem hpts'_ok using (fun i => hη_ok i ε (hε_i i))
  refine ⟨pts', fun i => lt_trans (hδ_lo i) (hpts'_mem i).1,
    fun i => lt_trans (hpts'_mem i).2 (hδ_hi i), ?_, hpts'_ok⟩
  intro i j hij
  have h1 := (hpts'_mem i).2
  have h2 := (hpts'_mem j).1
  have h3 := hδ_r i j hij
  have h4 := hδ_l j i hij
  -- Note: pts i + δ i < pts j - δ i AND pts i + δ j < pts j - δ j; taking max of δ i, δ j gives pts i + δ i < pts j - δ j!
  by_cases hle : δ i ≤ δ j
  · linarith
  · linarith

/-! ### Asymptotics of `R_u`, `r_u`, `H_u`, `G_gen`, `D_gen` as `u, s → ∞` -/

lemma tendsto_zpow_div_pow_zero (a : ℤ) (b : ℕ) (hab : a < (b : ℤ)) :
    Filter.Tendsto (fun u : ℝ => u ^ a / u ^ b) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ u : ℝ in Filter.atTop, u ^ a / u ^ b = (u ^ (b - a).toNat)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← zpow_natCast u b, ← zpow_sub₀ (ne_of_gt hu), ← zpow_natCast u (b - a).toNat, ← zpow_neg]
    congr 1; omega
  rw [Filter.tendsto_congr' hev]
  have hpos : 0 < (b - a).toNat := by omega
  exact tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (ne_of_gt hpos))

lemma tendsto_R_u_div_pow19 :
    Filter.Tendsto (fun u : ℝ => R_u u / u ^ (19 : ℕ)) Filter.atTop (nhds 1) := by
  have hS : Filter.Tendsto (fun u : ℝ => S20 u / u ^ (20 : ℕ)) Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, S20 u / u ^ (20 : ℕ) =
        1 + ((1 : ℝ) / u ^ (20 : ℕ) +
          (u ^ (2 : ℤ) / u ^ (20 : ℕ) + u ^ (-2 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (4 : ℤ) / u ^ (20 : ℕ) + u ^ (-4 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (6 : ℤ) / u ^ (20 : ℕ) + u ^ (-6 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (8 : ℤ) / u ^ (20 : ℕ) + u ^ (-8 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (10 : ℤ) / u ^ (20 : ℕ) + u ^ (-10 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (12 : ℤ) / u ^ (20 : ℕ) + u ^ (-12 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (14 : ℤ) / u ^ (20 : ℕ) + u ^ (-14 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (16 : ℤ) / u ^ (20 : ℕ) + u ^ (-16 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (18 : ℤ) / u ^ (20 : ℕ) + u ^ (-18 : ℤ) / u ^ (20 : ℕ)) +
          u ^ (-20 : ℤ) / u ^ (20 : ℕ)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold S20; field_simp [ne_of_gt hu]; ring
    rw [Filter.tendsto_congr' heq]
    have h0 := tendsto_zpow_div_pow_zero 0 20 (by norm_num)
    have h2 := tendsto_zpow_div_pow_zero 2 20 (by norm_num)
    have hm2 := tendsto_zpow_div_pow_zero (-2) 20 (by norm_num)
    have h4 := tendsto_zpow_div_pow_zero 4 20 (by norm_num)
    have hm4 := tendsto_zpow_div_pow_zero (-4) 20 (by norm_num)
    have h6 := tendsto_zpow_div_pow_zero 6 20 (by norm_num)
    have hm6 := tendsto_zpow_div_pow_zero (-6) 20 (by norm_num)
    have h8 := tendsto_zpow_div_pow_zero 8 20 (by norm_num)
    have hm8 := tendsto_zpow_div_pow_zero (-8) 20 (by norm_num)
    have h10 := tendsto_zpow_div_pow_zero 10 20 (by norm_num)
    have hm10 := tendsto_zpow_div_pow_zero (-10) 20 (by norm_num)
    have h12 := tendsto_zpow_div_pow_zero 12 20 (by norm_num)
    have hm12 := tendsto_zpow_div_pow_zero (-12) 20 (by norm_num)
    have h14 := tendsto_zpow_div_pow_zero 14 20 (by norm_num)
    have hm14 := tendsto_zpow_div_pow_zero (-14) 20 (by norm_num)
    have h16 := tendsto_zpow_div_pow_zero 16 20 (by norm_num)
    have hm16 := tendsto_zpow_div_pow_zero (-16) 20 (by norm_num)
    have h18 := tendsto_zpow_div_pow_zero 18 20 (by norm_num)
    have hm18 := tendsto_zpow_div_pow_zero (-18) 20 (by norm_num)
    have hm20 := tendsto_zpow_div_pow_zero (-20) 20 (by norm_num)
    have hsum : Filter.Tendsto (fun u : ℝ => (1 : ℝ) / u ^ (20 : ℕ) +
          (u ^ (2 : ℤ) / u ^ (20 : ℕ) + u ^ (-2 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (4 : ℤ) / u ^ (20 : ℕ) + u ^ (-4 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (6 : ℤ) / u ^ (20 : ℕ) + u ^ (-6 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (8 : ℤ) / u ^ (20 : ℕ) + u ^ (-8 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (10 : ℤ) / u ^ (20 : ℕ) + u ^ (-10 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (12 : ℤ) / u ^ (20 : ℕ) + u ^ (-12 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (14 : ℤ) / u ^ (20 : ℕ) + u ^ (-14 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (16 : ℤ) / u ^ (20 : ℕ) + u ^ (-16 : ℤ) / u ^ (20 : ℕ)) +
          (u ^ (18 : ℤ) / u ^ (20 : ℕ) + u ^ (-18 : ℤ) / u ^ (20 : ℕ)) +
          u ^ (-20 : ℤ) / u ^ (20 : ℕ)) Filter.atTop (nhds 0) := by
      have h0' : Filter.Tendsto (fun u : ℝ => (1 : ℝ) / u ^ (20 : ℕ)) Filter.atTop (nhds 0) := by
        simpa using h0
      simpa using ((((((((((h0'.add (h2.add hm2)).add (h4.add hm4)).add (h6.add hm6)).add
        (h8.add hm8)).add (h10.add hm10)).add (h12.add hm12)).add (h14.add hm14)).add
        (h16.add hm16)).add (h18.add hm18)).add hm20)
    simpa using tendsto_const_nhds.add hsum
  have hC : Filter.Tendsto (fun u : ℝ => C_u u / u) Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, C_u u / u = 1 + (u ^ (2 : ℕ))⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold C_u; field_simp [ne_of_gt hu]
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)))
  have hq : ∀ᶠ u : ℝ in Filter.atTop, R_u u / u ^ (19 : ℕ) = (S20 u / u ^ (20 : ℕ)) / (C_u u / u) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    unfold R_u; field_simp [ne_of_gt hu]
  rw [Filter.tendsto_congr' hq]
  simpa [Pi.div_def] using hS.div hC one_ne_zero

lemma tendsto_r_u_atTop : Filter.Tendsto r_u Filter.atTop Filter.atTop := by
  have hR_atTop : Filter.Tendsto R_u Filter.atTop Filter.atTop := by
    have hev : ∀ᶠ u : ℝ in Filter.atTop, (1 / 2 : ℝ) * u ^ (19 : ℕ) ≤ R_u u := by
      filter_upwards [tendsto_R_u_div_pow19.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        Filter.eventually_gt_atTop (0 : ℝ)] with u h1 hu
      have := (lt_div_iff₀ (pow_pos hu 19)).mp h1; linarith
    refine Filter.tendsto_atTop_mono' Filter.atTop hev ?_
    exact (Filter.tendsto_pow_atTop (by norm_num : (19 : ℕ) ≠ 0)).const_mul_atTop (by norm_num)
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp hR_atTop

lemma tendsto_u_mul_R'_div_R :
    Filter.Tendsto (fun u : ℝ => u * R_u' u / R_u u) Filter.atTop (nhds 19) := by
  have hnum : Filter.Tendsto (fun u : ℝ => uN_Rp u / u ^ (21 : ℕ)) Filter.atTop (nhds 19) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, uN_Rp u / u ^ (21 : ℕ) =
        19 + (2 * (u ^ (1 : ℤ) / u ^ (21 : ℕ) - u ^ (-1 : ℤ) / u ^ (21 : ℕ)) +
          6 * (u ^ (3 : ℤ) / u ^ (21 : ℕ) - u ^ (-3 : ℤ) / u ^ (21 : ℕ)) +
          10 * (u ^ (5 : ℤ) / u ^ (21 : ℕ) - u ^ (-5 : ℤ) / u ^ (21 : ℕ)) +
          14 * (u ^ (7 : ℤ) / u ^ (21 : ℕ) - u ^ (-7 : ℤ) / u ^ (21 : ℕ)) +
          18 * (u ^ (9 : ℤ) / u ^ (21 : ℕ) - u ^ (-9 : ℤ) / u ^ (21 : ℕ)) +
          22 * (u ^ (11 : ℤ) / u ^ (21 : ℕ) - u ^ (-11 : ℤ) / u ^ (21 : ℕ)) +
          26 * (u ^ (13 : ℤ) / u ^ (21 : ℕ) - u ^ (-13 : ℤ) / u ^ (21 : ℕ)) +
          30 * (u ^ (15 : ℤ) / u ^ (21 : ℕ) - u ^ (-15 : ℤ) / u ^ (21 : ℕ)) +
          34 * (u ^ (17 : ℤ) / u ^ (21 : ℕ) - u ^ (-17 : ℤ) / u ^ (21 : ℕ)) +
          38 * (u ^ (19 : ℤ) / u ^ (21 : ℕ) - u ^ (-19 : ℤ) / u ^ (21 : ℕ)) -
          19 * (u ^ (-21 : ℤ) / u ^ (21 : ℕ))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold uN_Rp; field_simp [ne_of_gt hu]; ring
    rw [Filter.tendsto_congr' heq]
    have ht : ∀ (k : ℤ), k < 21 → Filter.Tendsto (fun u : ℝ => u ^ k / u ^ (21 : ℕ)) Filter.atTop (nhds 0) :=
      fun k hk => tendsto_zpow_div_pow_zero k 21 hk
    have hp : ∀ (c : ℝ) (k : ℕ), (k : ℤ) < 21 →
        Filter.Tendsto (fun u : ℝ => c * (u ^ (k : ℤ) / u ^ (21 : ℕ) - u ^ (-(k : ℤ)) / u ^ (21 : ℕ)))
          Filter.atTop (nhds 0) := fun c k hk => by
      simpa using ((ht k hk).sub (ht (-k) (by omega))).const_mul c
    have htot := ((((((((((hp 2 1 (by norm_num)).add (hp 6 3 (by norm_num))).add (hp 10 5 (by norm_num))).add
      (hp 14 7 (by norm_num))).add (hp 18 9 (by norm_num))).add (hp 22 11 (by norm_num))).add
      (hp 26 13 (by norm_num))).add (hp 30 15 (by norm_num))).add (hp 34 17 (by norm_num))).add
      (hp 38 19 (by norm_num))).sub ((ht (-21) (by norm_num)).const_mul 19)
    simpa using tendsto_const_nhds.add htot
  have hden : Filter.Tendsto (fun u : ℝ => C_u u * S20 u / u ^ (21 : ℕ)) Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, C_u u * S20 u / u ^ (21 : ℕ) =
        (C_u u / u) * (C_u u / u) * (R_u u / u ^ (19 : ℕ)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold R_u; field_simp [ne_of_gt hu, ne_of_gt (C_u_pos hu)]
    have hC : Filter.Tendsto (fun u : ℝ => C_u u / u) Filter.atTop (nhds 1) := by
      have he : ∀ᶠ u : ℝ in Filter.atTop, C_u u / u = 1 + (u ^ (2 : ℕ))⁻¹ := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        unfold C_u; field_simp [ne_of_gt hu]
      rw [Filter.tendsto_congr' he]
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)))
    rw [Filter.tendsto_congr' heq]
    simpa using (hC.mul hC).mul tendsto_R_u_div_pow19
  have hq : ∀ᶠ u : ℝ in Filter.atTop, u * R_u' u / R_u u = (uN_Rp u / u ^ (21 : ℕ)) / (C_u u * S20 u / u ^ (21 : ℕ)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    unfold R_u' R_u; field_simp [ne_of_gt hu, ne_of_gt (C_u_pos hu), ne_of_gt (S20_pos hu)]
  rw [Filter.tendsto_congr' hq]
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

lemma tendsto_H_u_div_pow21 :
    Filter.Tendsto (fun u : ℝ => H_u u / u ^ (21 : ℕ)) Filter.atTop (nhds (-(21 : ℝ) / 10000)) := by
  have hN : Filter.Tendsto (fun u : ℝ => N_H u / u ^ (22 : ℕ)) Filter.atTop (nhds (-(21 : ℝ) / 10000)) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, N_H u / u ^ (22 : ℕ) =
        -(21 : ℝ) / 10000 + (2 * (u ^ (0 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (2 : ℤ) / u ^ (22 : ℕ) + u ^ (-2 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (4 : ℤ) / u ^ (22 : ℕ) + u ^ (-4 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (6 : ℤ) / u ^ (22 : ℕ) + u ^ (-6 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (8 : ℤ) / u ^ (22 : ℕ) + u ^ (-8 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (10 : ℤ) / u ^ (22 : ℕ) + u ^ (-10 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (12 : ℤ) / u ^ (22 : ℕ) + u ^ (-12 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (14 : ℤ) / u ^ (22 : ℕ) + u ^ (-14 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (16 : ℤ) / u ^ (22 : ℕ) + u ^ (-16 : ℤ) / u ^ (22 : ℕ)) +
          2 * (u ^ (18 : ℤ) / u ^ (22 : ℕ) + u ^ (-18 : ℤ) / u ^ (22 : ℕ)) -
          (21 : ℝ) / 10000 * (u ^ (20 : ℤ) / u ^ (22 : ℕ) + u ^ (-20 : ℤ) / u ^ (22 : ℕ)) -
          (21 : ℝ) / 10000 * (u ^ (-22 : ℤ) / u ^ (22 : ℕ))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold N_H; field_simp [ne_of_gt hu]; ring
    rw [Filter.tendsto_congr' heq]
    have ht : ∀ (k : ℤ), k < 22 → Filter.Tendsto (fun u : ℝ => u ^ k / u ^ (22 : ℕ)) Filter.atTop (nhds 0) :=
      fun k hk => tendsto_zpow_div_pow_zero k 22 hk
    have hp : ∀ (c : ℝ) (k : ℕ), (k : ℤ) < 22 →
        Filter.Tendsto (fun u : ℝ => c * (u ^ (k : ℤ) / u ^ (22 : ℕ) + u ^ (-(k : ℤ)) / u ^ (22 : ℕ)))
          Filter.atTop (nhds 0) := fun c k hk => by
      simpa using ((ht k hk).add (ht (-k) (by omega))).const_mul c
    have htot := (((((((((((ht 0 (by norm_num)).const_mul 2).add (hp 2 2 (by norm_num))).add
      (hp 2 4 (by norm_num))).add (hp 2 6 (by norm_num))).add (hp 2 8 (by norm_num))).add
      (hp 2 10 (by norm_num))).add (hp 2 12 (by norm_num))).add (hp 2 14 (by norm_num))).add
      (hp 2 16 (by norm_num))).add (hp 2 18 (by norm_num))).sub (hp (21 / 10000) 20 (by norm_num)) |>.sub
      ((ht (-22) (by norm_num)).const_mul (21 / 10000))
    simpa using tendsto_const_nhds.add htot
  have hC : Filter.Tendsto (fun u : ℝ => C_u u / u) Filter.atTop (nhds 1) := by
    have he : ∀ᶠ u : ℝ in Filter.atTop, C_u u / u = 1 + (u ^ (2 : ℕ))⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold C_u; field_simp [ne_of_gt hu]
    rw [Filter.tendsto_congr' he]
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)))
  have hq : ∀ᶠ u : ℝ in Filter.atTop, H_u u / u ^ (21 : ℕ) = (N_H u / u ^ (22 : ℕ)) / (C_u u / u) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    unfold H_u; field_simp [ne_of_gt hu]
  rw [Filter.tendsto_congr' hq]
  simpa [Pi.div_def] using hN.div hC one_ne_zero

lemma tendsto_H'_div_pow20 :
    Filter.Tendsto (fun u : ℝ => H_u' u / u ^ (20 : ℕ)) Filter.atTop (nhds (-(441 : ℝ) / 10000)) := by
  have hnum : Filter.Tendsto (fun u : ℝ => uN_Hp u / u ^ (23 : ℕ)) Filter.atTop (nhds (-(441 : ℝ) / 10000)) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, uN_Hp u / u ^ (23 : ℕ) =
        -(441 : ℝ) / 10000 + (4 * (u ^ (1 : ℤ) / u ^ (23 : ℕ) - u ^ (-1 : ℤ) / u ^ (23 : ℕ)) +
          12 * (u ^ (3 : ℤ) / u ^ (23 : ℕ) - u ^ (-3 : ℤ) / u ^ (23 : ℕ)) +
          20 * (u ^ (5 : ℤ) / u ^ (23 : ℕ) - u ^ (-5 : ℤ) / u ^ (23 : ℕ)) +
          28 * (u ^ (7 : ℤ) / u ^ (23 : ℕ) - u ^ (-7 : ℤ) / u ^ (23 : ℕ)) +
          36 * (u ^ (9 : ℤ) / u ^ (23 : ℕ) - u ^ (-9 : ℤ) / u ^ (23 : ℕ)) +
          44 * (u ^ (11 : ℤ) / u ^ (23 : ℕ) - u ^ (-11 : ℤ) / u ^ (23 : ℕ)) +
          52 * (u ^ (13 : ℤ) / u ^ (23 : ℕ) - u ^ (-13 : ℤ) / u ^ (23 : ℕ)) +
          60 * (u ^ (15 : ℤ) / u ^ (23 : ℕ) - u ^ (-15 : ℤ) / u ^ (23 : ℕ)) +
          68 * (u ^ (17 : ℤ) / u ^ (23 : ℕ) - u ^ (-17 : ℤ) / u ^ (23 : ℕ)) +
          (339559 : ℝ) / 10000 * (u ^ (19 : ℤ) / u ^ (23 : ℕ) - u ^ (-19 : ℤ) / u ^ (23 : ℕ)) -
          (441 : ℝ) / 5000 * (u ^ (21 : ℤ) / u ^ (23 : ℕ) - u ^ (-21 : ℤ) / u ^ (23 : ℕ)) +
          (441 : ℝ) / 10000 * (u ^ (-23 : ℤ) / u ^ (23 : ℕ))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold uN_Hp Hp_pos Hp_neg; field_simp [ne_of_gt hu]; ring
    rw [Filter.tendsto_congr' heq]
    have ht : ∀ (k : ℤ), k < 23 → Filter.Tendsto (fun u : ℝ => u ^ k / u ^ (23 : ℕ)) Filter.atTop (nhds 0) :=
      fun k hk => tendsto_zpow_div_pow_zero k 23 hk
    have hp : ∀ (c : ℝ) (k : ℕ), (k : ℤ) < 23 →
        Filter.Tendsto (fun u : ℝ => c * (u ^ (k : ℤ) / u ^ (23 : ℕ) - u ^ (-(k : ℤ)) / u ^ (23 : ℕ)))
          Filter.atTop (nhds 0) := fun c k hk => by
      simpa using ((ht k hk).sub (ht (-k) (by omega))).const_mul c
    have htot := ((((((((((hp 4 1 (by norm_num)).add (hp 12 3 (by norm_num))).add (hp 20 5 (by norm_num))).add
      (hp 28 7 (by norm_num))).add (hp 36 9 (by norm_num))).add (hp 44 11 (by norm_num))).add
      (hp 52 13 (by norm_num))).add (hp 60 15 (by norm_num))).add (hp 68 17 (by norm_num))).add
      (hp (339559 / 10000) 19 (by norm_num))).sub (hp (441 / 5000) 21 (by norm_num)) |>.add
      ((ht (-23) (by norm_num)).const_mul (441 / 10000))
    simpa using tendsto_const_nhds.add htot
  have hC : Filter.Tendsto (fun u : ℝ => C_u u / u) Filter.atTop (nhds 1) := by
    have he : ∀ᶠ u : ℝ in Filter.atTop, C_u u / u = 1 + (u ^ (2 : ℕ))⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      unfold C_u; field_simp [ne_of_gt hu]
    rw [Filter.tendsto_congr' he]
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)))
  have hq : ∀ᶠ u : ℝ in Filter.atTop, H_u' u / u ^ (20 : ℕ) = (uN_Hp u / u ^ (23 : ℕ)) / ((C_u u / u) * (C_u u / u)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    unfold H_u'; field_simp [ne_of_gt hu, ne_of_gt (C_u_pos hu)]
  rw [Filter.tendsto_congr' hq]
  simpa [Pi.div_def] using hnum.div (hC.mul hC) (by norm_num)

lemma tendsto_r_pow_div_pow21 (k : ℕ) (hk : 11 ≤ k) :
    Filter.Tendsto (fun u : ℝ => u ^ (21 : ℕ) / (r_u u) ^ k) Filter.atTop (nhds 0) := by
  have h9 : Filter.Tendsto (fun u : ℝ => (u ^ (21 : ℕ) / (r_u u) ^ k) ^ (9 : ℕ)) Filter.atTop (nhds 0) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, (u ^ (21 : ℕ) / (r_u u) ^ k) ^ (9 : ℕ) =
        ((R_u u / u ^ (19 : ℕ)) ^ k)⁻¹ * (u ^ (19 * k - 189))⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hr9 : ((r_u u) ^ k) ^ (9 : ℕ) = (R_u u) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul, r_u_pow_9 hu]
      rw [div_pow, hr9, ← pow_mul]
      have h189 : 21 * 9 = 189 := by norm_num
      have hexp : 189 + (19 * k - 189) = 19 * k := by omega
      rw [h189, div_pow, inv_div, ← pow_mul]
      have hne1 : u ^ (19 * k - 189) ≠ 0 := pow_ne_zero _ (ne_of_gt hu)
      have hne2 : (R_u u) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt (R_u_pos hu))
      have hmul : u ^ (189 : ℕ) * u ^ (19 * k - 189) = u ^ (19 * k) := by rw [← pow_add, hexp]
      field_simp [hne1, hne2]
      rw [hmul]
    rw [Filter.tendsto_congr' heq]
    have h1 : Filter.Tendsto (fun u : ℝ => ((R_u u / u ^ (19 : ℕ)) ^ k)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_R_u_div_pow19.pow k).inv₀ (by norm_num)
    have h2 : Filter.Tendsto (fun u : ℝ => (u ^ (19 * k - 189))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega))
    simpa using h1.mul h2
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 9)) 0 :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 9)).continuousAt
  have hlim := (hcont.tendsto.comp h9)
  have h0 : (0 : ℝ) ^ ((1 : ℝ) / 9) = 0 := Real.zero_rpow (by norm_num)
  rw [h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
  have hnn : 0 ≤ u ^ (21 : ℕ) / (r_u u) ^ k := div_nonneg (pow_nonneg (le_of_lt hu) _) (pow_nonneg (le_of_lt (r_u_pos hu)) _)
  change ((u ^ (21 : ℕ) / (r_u u) ^ k) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = u ^ (21 : ℕ) / (r_u u) ^ k
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma tendsto_r_pow_div_r_pow_zero (j k : ℕ) (hjk : j < k) :
    Filter.Tendsto (fun u : ℝ => (r_u u) ^ j / (r_u u) ^ k) Filter.atTop (nhds 0) := by
  have heq : ∀ᶠ u : ℝ in Filter.atTop, (r_u u) ^ j / (r_u u) ^ k = ((r_u u) ^ (k - j))⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hrne : r_u u ≠ 0 := ne_of_gt (r_u_pos hu)
    have hpow : (r_u u) ^ k = (r_u u) ^ j * (r_u u) ^ (k - j) := by rw [← pow_add, show j + (k - j) = k by omega]
    rw [hpow]; field_simp [hrne]
  rw [Filter.tendsto_congr' heq]
  exact tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega : k - j ≠ 0)).comp tendsto_r_u_atTop)

lemma tendsto_r_pow_div_pow21_zero (j : ℕ) (hj : j ≤ 8) :
    Filter.Tendsto (fun u : ℝ => (r_u u) ^ j / u ^ (21 : ℕ)) Filter.atTop (nhds 0) := by
  have h9 : Filter.Tendsto (fun u : ℝ => ((r_u u) ^ j / u ^ (21 : ℕ)) ^ (9 : ℕ)) Filter.atTop (nhds 0) := by
    have heq : ∀ᶠ u : ℝ in Filter.atTop, ((r_u u) ^ j / u ^ (21 : ℕ)) ^ (9 : ℕ) =
        (R_u u / u ^ (19 : ℕ)) ^ j * (u ^ (189 - 19 * j))⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hr9 : ((r_u u) ^ j) ^ (9 : ℕ) = (R_u u) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul, r_u_pow_9 hu]
      rw [div_pow, hr9, ← pow_mul, div_pow, ← pow_mul]
      have h189 : 21 * 9 = 189 := by norm_num
      have hexp : 19 * j + (189 - 19 * j) = 189 := by omega
      have hmul : u ^ (19 * j) * u ^ (189 - 19 * j) = u ^ (189 : ℕ) := by rw [← pow_add, hexp]
      rw [h189]; field_simp [ne_of_gt hu]; rw [mul_assoc, hmul]
    rw [Filter.tendsto_congr' heq]
    have h1 := tendsto_R_u_div_pow19.pow j
    have h2 : Filter.Tendsto (fun u : ℝ => (u ^ (189 - 19 * j))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega))
    simpa using h1.mul h2
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 9)) 0 :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 9)).continuousAt
  have hlim := hcont.tendsto.comp h9
  rw [Real.zero_rpow (by norm_num)] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
  have hnn : 0 ≤ (r_u u) ^ j / u ^ (21 : ℕ) := div_nonneg (pow_nonneg (le_of_lt (r_u_pos hu)) _) (pow_nonneg (le_of_lt hu) _)
  change (((r_u u) ^ j / u ^ (21 : ℕ)) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = (r_u u) ^ j / u ^ (21 : ℕ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

set_option maxHeartbeats 800000 in
/-- Asymptotic profile of `G_gen c0 p2 a` and `D_gen c0 p2 a` at step `m` (`0`: `G_6`, `m = r+1`: `a (Fin.last r) ≠ 0`). -/
lemma G_gen_asymp (m : ℕ) (a : Fin m → ℝ)
    (hlast : ∀ (r : ℕ) (hm : m = r + 1), (-1 : ℝ) ^ r * a ⟨r, by omega⟩ > 0) :
    let sgn : ℝ := (-1 : ℝ) ^ m
    Filter.Tendsto (fun u : ℝ => G_gen c0 p2 a u / (r_u u) ^ (m + 11)) Filter.atTop (nhds 0) ∧
    (∀ᶠ u : ℝ in Filter.atTop,
      sgn * G_gen c0 p2 a u < 0 ∧
      |G_gen' c0 p2 a u| ≤ ((m : ℝ) + 10.5) * |G_gen c0 p2 a u| * (R_u' u / (9 * R_u u))) := by
  intro sgn
  cases m with
  | zero =>
    -- m = 0: sgn = +1, G_6 / u^21 -> -21/10000 < 0, u * G_6' / u^21 -> -441/10000, ratio -> 21 / (19/9) = 189/19 < 10.5!
    have hG_u21 : Filter.Tendsto (fun u : ℝ => G_gen c0 p2 a u / u ^ (21 : ℕ)) Filter.atTop (nhds (-(21 : ℝ) / 10000)) := by
      have heq : ∀ u : ℝ, G_gen c0 p2 a u / u ^ (21 : ℕ) =
          H_u u / u ^ (21 : ℕ) + c0 * ((r_u u) ^ (8 : ℕ) / u ^ (21 : ℕ)) + p2 * ((r_u u) ^ (1 : ℕ) / u ^ (21 : ℕ)) := by
        intro u; unfold G_gen; simp only [Fin.sum_univ_zero, add_zero, pow_one]; ring
      simp_rw [heq]
      have h8 := (tendsto_r_pow_div_pow21_zero 8 (by norm_num)).const_mul c0
      have h1 := (tendsto_r_pow_div_pow21_zero 1 (by norm_num)).const_mul p2
      simpa using (tendsto_H_u_div_pow21.add h8).add h1
    have hGp_u20 : Filter.Tendsto (fun u : ℝ => G_gen' c0 p2 a u / u ^ (20 : ℕ)) Filter.atTop (nhds (-(441 : ℝ) / 10000)) := by
      have heq : ∀ᶠ u : ℝ in Filter.atTop, G_gen' c0 p2 a u / u ^ (20 : ℕ) =
          H_u' u / u ^ (20 : ℕ) +
          (8 * c0 * ((r_u u) ^ (8 : ℕ) / u ^ (21 : ℕ)) + p2 * ((r_u u) ^ (1 : ℕ) / u ^ (21 : ℕ))) *
            ((u * R_u' u / R_u u) / 9) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        unfold G_gen'; simp only [Fin.sum_univ_zero, add_zero, pow_one]
        field_simp [ne_of_gt hu, ne_of_gt (R_u_pos hu)]
      rw [Filter.tendsto_congr' heq]
      have h8 := (tendsto_r_pow_div_pow21_zero 8 (by norm_num)).const_mul (8 * c0)
      have h1 := (tendsto_r_pow_div_pow21_zero 1 (by norm_num)).const_mul p2
      have hfac := tendsto_u_mul_R'_div_R.div_const 9
      simpa using tendsto_H'_div_pow20.add ((h8.add h1).mul hfac)
    constructor
    · have heq : ∀ᶠ u : ℝ in Filter.atTop, G_gen c0 p2 a u / (r_u u) ^ (0 + 11) =
          (G_gen c0 p2 a u / u ^ (21 : ℕ)) * (u ^ (21 : ℕ) / (r_u u) ^ (11 : ℕ)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        field_simp [ne_of_gt hu, ne_of_gt (r_u_pos hu)]
      rw [Filter.tendsto_congr' heq]
      simpa using hG_u21.mul (tendsto_r_pow_div_pow21 11 le_rfl)
    · -- Ratio |G_6'| / (|G_6| * R'/(9R)) = |G_6'/u^20| / (|G_6/u^21| * (u*R'/R)/9) -> 21 / (19/9) = 189/19 < 10.5
      have hrat : Filter.Tendsto (fun u : ℝ =>
          |G_gen' c0 p2 a u / u ^ (20 : ℕ)| / (|G_gen c0 p2 a u / u ^ (21 : ℕ)| * ((u * R_u' u / R_u u) / 9)))
          Filter.atTop (nhds ((441 / 10000 : ℝ) / ((21 / 10000 : ℝ) * (19 / 9)))) := by
        have h1 : Filter.Tendsto (fun u : ℝ => |G_gen' c0 p2 a u / u ^ (20 : ℕ)|) Filter.atTop (nhds (441 / 10000)) := by
          simpa [show |-(441 : ℝ) / 10000| = 441 / 10000 by norm_num] using hGp_u20.abs
        have h2 : Filter.Tendsto (fun u : ℝ => |G_gen c0 p2 a u / u ^ (21 : ℕ)|) Filter.atTop (nhds (21 / 10000)) := by
          simpa [show |-(21 : ℝ) / 10000| = 21 / 10000 by norm_num] using hG_u21.abs
        simpa [Pi.div_def] using h1.div (h2.mul (tendsto_u_mul_R'_div_R.div_const 9)) (by norm_num)
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
        hG_u21.eventually (Iio_mem_nhds (by norm_num : -(21 : ℝ) / 10000 < 0)),
        hrat.eventually (Iio_mem_nhds (by norm_num : (441 / 10000 : ℝ) / ((21 / 10000 : ℝ) * (19 / 9)) < 10.5))] with u hu hGneg hlt
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hGu_neg : G_gen c0 p2 a u < 0 := by
        have := (div_lt_iff₀ (pow_pos hu0 21)).mp hGneg; linarith
      refine ⟨by simpa [sgn] using hGu_neg, ?_⟩
      have hden_pos : 0 < |G_gen c0 p2 a u / u ^ (21 : ℕ)| * ((u * R_u' u / R_u u) / 9) :=
        mul_pos (abs_pos.mpr (div_ne_zero (ne_of_lt hGu_neg) (pow_ne_zero 21 (ne_of_gt hu0))))
          (div_pos (div_pos (mul_pos hu0 (R_u'_pos hu)) (R_u_pos hu0)) (by norm_num))
      have h1 := (div_lt_iff₀ hden_pos).mp hlt
      have he1 : |G_gen' c0 p2 a u / u ^ (20 : ℕ)| = |G_gen' c0 p2 a u| / u ^ (20 : ℕ) := by
        rw [abs_div, abs_of_pos (pow_pos hu0 20)]
      have he2 : |G_gen c0 p2 a u / u ^ (21 : ℕ)| = |G_gen c0 p2 a u| / u ^ (21 : ℕ) := by
        rw [abs_div, abs_of_pos (pow_pos hu0 21)]
      rw [he1, he2] at h1
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hu0 20)
      have h3 : |G_gen' c0 p2 a u| / u ^ (20 : ℕ) * u ^ (20 : ℕ) = |G_gen' c0 p2 a u| :=
        div_mul_cancel₀ _ (pow_ne_zero 20 (ne_of_gt hu0))
      have h4 : 10.5 * (|G_gen c0 p2 a u| / u ^ (21 : ℕ) * (u * R_u' u / R_u u / 9)) * u ^ (20 : ℕ) =
          ((0 : ℕ) + 10.5) * |G_gen c0 p2 a u| * (R_u' u / (9 * R_u u)) := by
        simp only [Nat.cast_zero, zero_add]; field_simp [ne_of_gt hu0, ne_of_gt (R_u_pos hu0)]
      rw [h3, h4] at h2; exact le_of_lt h2
  | succ r =>
    -- m = r + 1: leading term is a_r * r_u^{r+11}, sign (-1)^r (opposite to sgn = (-1)^{r+1})!
    set ar := a ⟨r, by omega⟩
    have har_sgn : (-1 : ℝ) ^ r * ar > 0 := hlast r rfl
    have har_ne : ar ≠ 0 := fun h => by rw [h, mul_zero] at har_sgn; linarith
    -- G_gen / r_u^{r+11} -> ar
    have hG_lead : Filter.Tendsto (fun u : ℝ => G_gen c0 p2 a u / (r_u u) ^ (r + 11)) Filter.atTop (nhds ar) := by
      have heq : ∀ᶠ u : ℝ in Filter.atTop, G_gen c0 p2 a u / (r_u u) ^ (r + 11) =
          ar + ((H_u u / u ^ (21 : ℕ)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)) +
          c0 * ((r_u u) ^ (8 : ℕ) / (r_u u) ^ (r + 11)) +
          p2 * ((r_u u) ^ (1 : ℕ) / (r_u u) ^ (r + 11)) +
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11))) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        unfold G_gen
        rw [Fin.sum_univ_castSucc]
        have hlast_eq : (Fin.last r : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext rfl
        rw [hlast_eq]
        simp only [Fin.val_castSucc, pow_one, add_div, Finset.sum_div]
        have hself : ar * (r_u u) ^ (r + 11) / (r_u u) ^ (r + 11) = ar :=
          mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt (r_u_pos hu)))
        have hHsplit : H_u u / (r_u u) ^ (r + 11) = (H_u u / u ^ (21 : ℕ)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)) := by
          field_simp [ne_of_gt hu, ne_of_gt (r_u_pos hu)]
        have hsum_eq : ∑ j : Fin r, a (Fin.castSucc j) * (r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11) =
            ∑ j : Fin r, a ⟨j.val, by omega⟩ * ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11)) :=
          Finset.sum_congr rfl (fun j _ => by rw [mul_div_assoc]; rfl)
        rw [hself, hHsplit, hsum_eq, mul_div_assoc, mul_div_assoc]; ring
      rw [Filter.tendsto_congr' heq]
      have hH0 : Filter.Tendsto (fun u : ℝ => (H_u u / u ^ (21 : ℕ)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_H_u_div_pow21.mul (tendsto_r_pow_div_pow21 (r + 11) (by omega))
      have h8 := (tendsto_r_pow_div_r_pow_zero 8 (r + 11) (by omega)).const_mul c0
      have h1 := (tendsto_r_pow_div_r_pow_zero 1 (r + 11) (by omega)).const_mul p2
      have hsum0 : Filter.Tendsto (fun u : ℝ => ∑ j : Fin r, a ⟨j.val, by omega⟩ *
          ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11))) Filter.atTop (nhds 0) := by
        have h := tendsto_finset_sum (Finset.univ : Finset (Fin r))
          (fun j _ => (tendsto_r_pow_div_r_pow_zero (j.val + 11) (r + 11) (by omega)).const_mul (a ⟨j.val, by omega⟩))
        simpa using h
      simpa using tendsto_const_nhds.add (((hH0.add h8).add h1).add hsum0)
    -- G_gen' / (r_u^{r+11} * R'/(9R)) -> (r + 11) * ar
    have hGp_lead : Filter.Tendsto (fun u : ℝ => G_gen' c0 p2 a u / ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))))
        Filter.atTop (nhds (((r + 11 : ℕ) : ℝ) * ar)) := by
      have heq : ∀ᶠ u : ℝ in Filter.atTop,
          G_gen' c0 p2 a u / ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))) =
          ((r + 11 : ℕ) : ℝ) * ar +
          (((H_u' u / u ^ (20 : ℕ)) / ((u * R_u' u / R_u u) / 9)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)) +
          8 * c0 * ((r_u u) ^ (8 : ℕ) / (r_u u) ^ (r + 11)) +
          p2 * ((r_u u) ^ (1 : ℕ) / (r_u u) ^ (r + 11)) +
          ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ *
            ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11))) := by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := lt_trans zero_lt_one hu
        have hRp : 0 < R_u' u := R_u'_pos hu
        have hR : 0 < R_u u := R_u_pos hu0
        have hrp : 0 < (r_u u) ^ (r + 11) := pow_pos (r_u_pos hu0) _
        unfold G_gen'
        rw [Fin.sum_univ_castSucc]
        have hlast_eq : (Fin.last r : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext rfl
        rw [hlast_eq]
        simp only [Fin.val_castSucc, pow_one]
        have hfac_ne : R_u' u / (9 * R_u u) ≠ 0 := ne_of_gt (div_pos hRp (by linarith))
        have h1 : (H_u' u + (8 * c0 * (r_u u) ^ (8 : ℕ) + p2 * r_u u +
            ((∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a (Fin.castSucc j) * (r_u u) ^ (j.val + 11)) +
              ((r + 11 : ℕ) : ℝ) * ar * (r_u u) ^ (r + 11))) * (R_u' u / (9 * R_u u))) /
            ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))) =
            H_u' u / ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))) +
            (8 * c0 * (r_u u) ^ (8 : ℕ) + p2 * r_u u +
              ((∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a (Fin.castSucc j) * (r_u u) ^ (j.val + 11)) +
                ((r + 11 : ℕ) : ℝ) * ar * (r_u u) ^ (r + 11))) / (r_u u) ^ (r + 11) := by
          rw [add_div, mul_div_mul_right _ _ hfac_ne]
        rw [h1]
        have hH' : H_u' u / ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))) =
            ((H_u' u / u ^ (20 : ℕ)) / ((u * R_u' u / R_u u) / 9)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)) := by
          field_simp [ne_of_gt hu0, ne_of_gt hRp, ne_of_gt hR, ne_of_gt hrp]
        rw [hH']
        simp only [add_div, Finset.sum_div]
        have hself : ((r + 11 : ℕ) : ℝ) * ar * (r_u u) ^ (r + 11) / (r_u u) ^ (r + 11) = ((r + 11 : ℕ) : ℝ) * ar :=
          mul_div_cancel_right₀ _ (ne_of_gt hrp)
        have hsum_eq : ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a (Fin.castSucc j) * (r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11) =
            ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ * ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11)) :=
          Finset.sum_congr rfl (fun j _ => by rw [mul_div_assoc]; rfl)
        rw [hself, hsum_eq, mul_div_assoc, mul_div_assoc]; ring
      rw [Filter.tendsto_congr' heq]
      have hH'0 : Filter.Tendsto (fun u : ℝ =>
          ((H_u' u / u ^ (20 : ℕ)) / ((u * R_u' u / R_u u) / 9)) * (u ^ (21 : ℕ) / (r_u u) ^ (r + 11)))
          Filter.atTop (nhds 0) := by
        simpa [Pi.div_def] using (tendsto_H'_div_pow20.div (tendsto_u_mul_R'_div_R.div_const 9) (by norm_num)).mul
          (tendsto_r_pow_div_pow21 (r + 11) (by omega))
      have h8 := (tendsto_r_pow_div_r_pow_zero 8 (r + 11) (by omega)).const_mul (8 * c0)
      have h1 := (tendsto_r_pow_div_r_pow_zero 1 (r + 11) (by omega)).const_mul p2
      have hsum0 : Filter.Tendsto (fun u : ℝ => ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ *
          ((r_u u) ^ (j.val + 11) / (r_u u) ^ (r + 11))) Filter.atTop (nhds 0) := by
        have h := tendsto_finset_sum (Finset.univ : Finset (Fin r))
          (fun j _ => (tendsto_r_pow_div_r_pow_zero (j.val + 11) (r + 11) (by omega)).const_mul
            (((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩))
        simpa using h
      simpa using tendsto_const_nhds.add (((hH'0.add h8).add h1).add hsum0)
    constructor
    · have heq : ∀ᶠ u : ℝ in Filter.atTop, G_gen c0 p2 a u / (r_u u) ^ (r + 1 + 11) =
          (G_gen c0 p2 a u / (r_u u) ^ (r + 11)) * ((r_u u) ^ (r + 11) / (r_u u) ^ (r + 1 + 11)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        field_simp [ne_of_gt (r_u_pos hu)]
      rw [Filter.tendsto_congr' heq]
      simpa using hG_lead.mul (tendsto_r_pow_div_r_pow_zero (r + 11) (r + 1 + 11) (by omega))
    · have hrat : Filter.Tendsto (fun u : ℝ =>
          |G_gen' c0 p2 a u / ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u)))| /
            |G_gen c0 p2 a u / (r_u u) ^ (r + 11)|)
          Filter.atTop (nhds ((r : ℝ) + 11)) := by
        have hlim : |((r + 11 : ℕ) : ℝ) * ar| / |ar| = (r : ℝ) + 11 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((r + 11 : ℕ) : ℝ)),
            mul_div_cancel_right₀ _ (abs_ne_zero.mpr har_ne)]
          push_cast; ring
        rw [← hlim]
        simpa [Pi.div_def] using hGp_lead.abs.div hG_lead.abs (abs_ne_zero.mpr har_ne)
      have hsgn_neg : Filter.Tendsto (fun u : ℝ => sgn * (G_gen c0 p2 a u / (r_u u) ^ (r + 11)))
          Filter.atTop (nhds (sgn * ar)) := hG_lead.const_mul sgn
      have hsgn_ar : sgn * ar < 0 := by
        have : sgn * ar = -((-1 : ℝ) ^ r * ar) := by simp only [sgn, pow_succ]; ring
        linarith
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
        hsgn_neg.eventually (Iio_mem_nhds hsgn_ar),
        hrat.eventually (Iio_mem_nhds (by push_cast; linarith : (r : ℝ) + 11 < ((r + 1 : ℕ) : ℝ) + 10.5))] with u hu hneg hlt
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hrp : 0 < (r_u u) ^ (r + 11) := pow_pos (r_u_pos hu0) _
      have hfac : 0 < R_u' u / (9 * R_u u) := div_pos (R_u'_pos hu) (by linarith [R_u_pos hu0])
      have hGu_sgn : sgn * G_gen c0 p2 a u < 0 := by
        have : sgn * (G_gen c0 p2 a u / (r_u u) ^ (r + 11)) = (sgn * G_gen c0 p2 a u) / (r_u u) ^ (r + 11) := by ring
        rw [this] at hneg
        have := (div_lt_iff₀ hrp).mp hneg; linarith
      have hGu_ne : G_gen c0 p2 a u ≠ 0 := fun h => by rw [h, mul_zero] at hGu_sgn; linarith
      refine ⟨hGu_sgn, ?_⟩
      have h1 := (div_lt_iff₀ (abs_pos.mpr (div_ne_zero hGu_ne (ne_of_gt hrp)))).mp hlt
      rw [abs_div, abs_div, abs_of_pos (mul_pos hrp hfac), abs_of_pos hrp] at h1
      have h2 := (div_lt_iff₀ (mul_pos hrp hfac)).mp h1
      have h3 : ((r + 1 : ℕ) : ℝ) + 10.5 = ((r + 1 : ℕ) : ℝ) + 10.5 := rfl
      calc |G_gen' c0 p2 a u|
          ≤ (((r + 1 : ℕ) : ℝ) + 10.5) * (|G_gen c0 p2 a u| / (r_u u) ^ (r + 11)) * ((r_u u) ^ (r + 11) * (R_u' u / (9 * R_u u))) := le_of_lt h2
        _ = (((r + 1 : ℕ) : ℝ) + 10.5) * |G_gen c0 p2 a u| * (R_u' u / (9 * R_u u)) := by
            field_simp [ne_of_gt hrp]

set_option maxHeartbeats 800000 in
/-- Asymptotic profile of the diagonal polynomial `D_gen c0 p2 a` for `m ≥ 1` (`m = r + 1`). -/
lemma D_gen_asymp (r : ℕ) (a : Fin (r + 1) → ℝ)
    (hlast : (-1 : ℝ) ^ r * a ⟨r, by omega⟩ > 0) :
    let sgn : ℝ := (-1 : ℝ) ^ (r + 1)
    Filter.Tendsto (fun s : ℝ => D_gen c0 p2 a s / s ^ (r + 1 + 11)) Filter.atTop (nhds 0) ∧
    (∀ᶠ s : ℝ in Filter.atTop,
      sgn * D_gen c0 p2 a s < 0 ∧
      |D_gen' c0 p2 a s| ≤ (((r + 1 : ℕ) : ℝ) + 10.5) * |D_gen c0 p2 a s| / s) := by
  intro sgn
  set ar := a ⟨r, by omega⟩
  have har_ne : ar ≠ 0 := fun h => by rw [h, mul_zero] at hlast; linarith
  have hpow0 : ∀ (j k : ℕ), j < k → Filter.Tendsto (fun s : ℝ => s ^ j / s ^ k) Filter.atTop (nhds 0) :=
    fun j k hjk => by
      have h := tendsto_zpow_div_pow_zero (j : ℤ) k (by omega)
      simpa only [zpow_natCast] using h
  have hD_lead : Filter.Tendsto (fun s : ℝ => D_gen c0 p2 a s / s ^ (r + 11)) Filter.atTop (nhds ar) := by
    have heq : ∀ᶠ s : ℝ in Filter.atTop, D_gen c0 p2 a s / s ^ (r + 11) =
        ar + (2 * (s ^ (9 : ℕ) / s ^ (r + 11)) + c0 * (s ^ (8 : ℕ) / s ^ (r + 11)) +
          p2 * (s ^ (1 : ℕ) / s ^ (r + 11)) + 2 * p1 * (s ^ (0 : ℕ) / s ^ (r + 11)) +
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * (s ^ (j.val + 11) / s ^ (r + 11))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      unfold D_gen
      rw [Fin.sum_univ_castSucc]
      have hlast_eq : (Fin.last r : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext rfl
      rw [hlast_eq]
      simp only [Fin.val_castSucc, pow_one, pow_zero, add_div, Finset.sum_div]
      have hself : ar * s ^ (r + 11) / s ^ (r + 11) = ar :=
        mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt hs))
      have hsum_eq : ∑ j : Fin r, a (Fin.castSucc j) * s ^ (j.val + 11) / s ^ (r + 11) =
          ∑ j : Fin r, a ⟨j.val, by omega⟩ * (s ^ (j.val + 11) / s ^ (r + 11)) :=
        Finset.sum_congr rfl (fun j _ => by rw [mul_div_assoc]; rfl)
      rw [hself, hsum_eq, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]; ring
    rw [Filter.tendsto_congr' heq]
    have hsum0 : Filter.Tendsto (fun s : ℝ => ∑ j : Fin r, a ⟨j.val, by omega⟩ *
        (s ^ (j.val + 11) / s ^ (r + 11))) Filter.atTop (nhds 0) := by
      have h := tendsto_finset_sum (Finset.univ : Finset (Fin r))
        (fun j _ => (hpow0 (j.val + 11) (r + 11) (by omega)).const_mul (a ⟨j.val, by omega⟩))
      simpa using h
    have hrest := ((((hpow0 9 (r + 11) (by omega)).const_mul 2).add
      ((hpow0 8 (r + 11) (by omega)).const_mul c0)).add
      ((hpow0 1 (r + 11) (by omega)).const_mul p2)).add
      ((hpow0 0 (r + 11) (by omega)).const_mul (2 * p1)) |>.add hsum0
    simpa using tendsto_const_nhds.add hrest
  have hDp_lead : Filter.Tendsto (fun s : ℝ => D_gen' c0 p2 a s / s ^ (r + 10)) Filter.atTop (nhds (((r + 11 : ℕ) : ℝ) * ar)) := by
    have heq : ∀ᶠ s : ℝ in Filter.atTop, D_gen' c0 p2 a s / s ^ (r + 10) =
        ((r + 11 : ℕ) : ℝ) * ar + (18 * (s ^ (8 : ℕ) / s ^ (r + 10)) +
          8 * c0 * (s ^ (7 : ℕ) / s ^ (r + 10)) + p2 * (s ^ (0 : ℕ) / s ^ (r + 10)) +
          ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ * (s ^ (j.val + 10) / s ^ (r + 10))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      unfold D_gen'
      rw [Fin.sum_univ_castSucc]
      have hlast_eq : (Fin.last r : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext rfl
      rw [hlast_eq]
      simp only [Fin.val_castSucc, pow_zero, add_div, Finset.sum_div]
      have hself : ((r + 11 : ℕ) : ℝ) * ar * s ^ (r + 10) / s ^ (r + 10) = ((r + 11 : ℕ) : ℝ) * ar :=
        mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt hs))
      have hsum_eq : ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a (Fin.castSucc j) * s ^ (j.val + 10) / s ^ (r + 10) =
          ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ * (s ^ (j.val + 10) / s ^ (r + 10)) :=
        Finset.sum_congr rfl (fun j _ => by rw [mul_div_assoc]; rfl)
      rw [hself, hsum_eq, mul_div_assoc, mul_div_assoc]; ring
    rw [Filter.tendsto_congr' heq]
    have hsum0 : Filter.Tendsto (fun s : ℝ => ∑ j : Fin r, ((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩ *
        (s ^ (j.val + 10) / s ^ (r + 10))) Filter.atTop (nhds 0) := by
      have h := tendsto_finset_sum (Finset.univ : Finset (Fin r))
        (fun j _ => (hpow0 (j.val + 10) (r + 10) (by omega)).const_mul (((j.val + 11 : ℕ) : ℝ) * a ⟨j.val, by omega⟩))
      simpa using h
    have hrest := (((hpow0 8 (r + 10) (by omega)).const_mul 18).add
      ((hpow0 7 (r + 10) (by omega)).const_mul (8 * c0))).add
      ((hpow0 0 (r + 10) (by omega)).const_mul p2) |>.add hsum0
    simpa using tendsto_const_nhds.add hrest
  constructor
  · have heq : ∀ᶠ s : ℝ in Filter.atTop, D_gen c0 p2 a s / s ^ (r + 1 + 11) =
        (D_gen c0 p2 a s / s ^ (r + 11)) * (s ^ (r + 11) / s ^ (r + 1 + 11)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [ne_of_gt hs]
    rw [Filter.tendsto_congr' heq]
    simpa using hD_lead.mul (hpow0 (r + 11) (r + 1 + 11) (by omega))
  · have hrat : Filter.Tendsto (fun s : ℝ => |D_gen' c0 p2 a s / s ^ (r + 10)| / |D_gen c0 p2 a s / s ^ (r + 11)|)
        Filter.atTop (nhds ((r : ℝ) + 11)) := by
      have hlim : |((r + 11 : ℕ) : ℝ) * ar| / |ar| = (r : ℝ) + 11 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((r + 11 : ℕ) : ℝ)),
          mul_div_cancel_right₀ _ (abs_ne_zero.mpr har_ne)]
        push_cast; ring
      rw [← hlim]
      simpa [Pi.div_def] using hDp_lead.abs.div hD_lead.abs (abs_ne_zero.mpr har_ne)
    have hsgn_neg : Filter.Tendsto (fun s : ℝ => sgn * (D_gen c0 p2 a s / s ^ (r + 11)))
        Filter.atTop (nhds (sgn * ar)) := hD_lead.const_mul sgn
    have hsgn_ar : sgn * ar < 0 := by
      have : sgn * ar = -((-1 : ℝ) ^ r * ar) := by simp only [sgn, pow_succ]; ring
      linarith
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ),
      hsgn_neg.eventually (Iio_mem_nhds hsgn_ar),
      hrat.eventually (Iio_mem_nhds (by push_cast; linarith : (r : ℝ) + 11 < ((r + 1 : ℕ) : ℝ) + 10.5))] with s hs hneg hlt
    have hs0 : 0 < s := by linarith
    have hsp : 0 < s ^ (r + 11) := pow_pos hs0 _
    have hsp10 : 0 < s ^ (r + 10) := pow_pos hs0 _
    have hDs_sgn : sgn * D_gen c0 p2 a s < 0 := by
      have : sgn * (D_gen c0 p2 a s / s ^ (r + 11)) = (sgn * D_gen c0 p2 a s) / s ^ (r + 11) := by ring
      rw [this] at hneg
      have := (div_lt_iff₀ hsp).mp hneg; linarith
    have hDs_ne : D_gen c0 p2 a s ≠ 0 := fun h => by rw [h, mul_zero] at hDs_sgn; linarith
    refine ⟨hDs_sgn, ?_⟩
    have h1 := (div_lt_iff₀ (abs_pos.mpr (div_ne_zero hDs_ne (ne_of_gt hsp)))).mp hlt
    rw [abs_div, abs_div, abs_of_pos hsp10, abs_of_pos hsp] at h1
    have h2 := (div_lt_iff₀ hsp10).mp h1
    have hpow_rel : s ^ (r + 11) = s * s ^ (r + 10) := by rw [← pow_succ']
    calc |D_gen' c0 p2 a s|
        ≤ (((r + 1 : ℕ) : ℝ) + 10.5) * (|D_gen c0 p2 a s| / s ^ (r + 11)) * s ^ (r + 10) := le_of_lt h2
      _ = (((r + 1 : ℕ) : ℝ) + 10.5) * |D_gen c0 p2 a s| / s := by
          rw [hpow_rel]; field_simp [ne_of_gt hs0, ne_of_gt hsp10]

/-- Floor root count function for the infinite `+3`-root tail tower:
    `1, 3, 7, 11, 13, 16, 19, 22, 25, ...` -/
def tailOffCount (r : ℕ) : ℕ := 5 + r
def tailDiagCount (r : ℕ) : ℕ := if r = 0 then 1 else r

def tailFloorCount (m : ℕ) (l : Fin (3 + m + 1)) : ℕ :=
  match l.val with
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | r + 3 => 2 * tailOffCount r + tailDiagCount r

private lemma continuousAt_C_u {u : ℝ} (hu : 0 < u) : ContinuousAt C_u u :=
  continuousAt_id.add (continuousAt_inv₀ (ne_of_gt hu))

private lemma continuousAt_zpow_pos {u : ℝ} (hu : 0 < u) (k : ℤ) :
    ContinuousAt (fun t : ℝ => t ^ k) u :=
  continuousAt_zpow₀ u k (Or.inl (ne_of_gt hu))

private lemma continuousAt_sym_add {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ContinuousAt (fun t : ℝ => t ^ (k : ℤ) + t ^ (-(k : ℤ))) u :=
  (continuousAt_zpow_pos hu k).add (continuousAt_zpow_pos hu (-k))

private lemma continuousAt_sym_sub {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ContinuousAt (fun t : ℝ => t ^ (k : ℤ) - t ^ (-(k : ℤ))) u :=
  (continuousAt_zpow_pos hu k).sub (continuousAt_zpow_pos hu (-k))

private lemma continuousAt_S20 {u : ℝ} (hu : 0 < u) : ContinuousAt S20 u := by
  unfold S20
  exact ((((((((((continuousAt_const.add (continuousAt_sym_add hu 2)).add (continuousAt_sym_add hu 4)).add
    (continuousAt_sym_add hu 6)).add (continuousAt_sym_add hu 8)).add (continuousAt_sym_add hu 10)).add
    (continuousAt_sym_add hu 12)).add (continuousAt_sym_add hu 14)).add (continuousAt_sym_add hu 16)).add
    (continuousAt_sym_add hu 18)).add (continuousAt_sym_add hu 20))

private lemma continuousAt_R_u {u : ℝ} (hu : 0 < u) : ContinuousAt R_u u :=
  (continuousAt_S20 hu).div (continuousAt_C_u hu) (ne_of_gt (C_u_pos hu))

private lemma continuousAt_r_u {u : ℝ} (hu : 0 < u) : ContinuousAt r_u u :=
  (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (R_u_pos hu)))).comp (continuousAt_R_u hu)

private lemma continuousAt_R_u' {u : ℝ} (hu : 0 < u) : ContinuousAt R_u' u := by
  have huN : ContinuousAt uN_Rp u := by
    unfold uN_Rp
    exact (((((((((((continuousAt_sym_sub hu 1).const_mul 2).add ((continuousAt_sym_sub hu 3).const_mul 6)).add
      ((continuousAt_sym_sub hu 5).const_mul 10)).add ((continuousAt_sym_sub hu 7).const_mul 14)).add
      ((continuousAt_sym_sub hu 9).const_mul 18)).add ((continuousAt_sym_sub hu 11).const_mul 22)).add
      ((continuousAt_sym_sub hu 13).const_mul 26)).add ((continuousAt_sym_sub hu 15).const_mul 30)).add
      ((continuousAt_sym_sub hu 17).const_mul 34)).add ((continuousAt_sym_sub hu 19).const_mul 38)).add
      ((continuousAt_sym_sub hu 21).const_mul 19)
  exact huN.div (continuousAt_id.mul ((continuousAt_C_u hu).pow 2))
    (ne_of_gt (mul_pos hu (pow_pos (C_u_pos hu) 2)))

private lemma continuousAt_H_u' {u : ℝ} (hu : 0 < u) : ContinuousAt H_u' u := by
  have hpos : ContinuousAt Hp_pos u := by
    unfold Hp_pos
    exact ((((((((((continuousAt_sym_sub hu 1).const_mul 4).add ((continuousAt_sym_sub hu 3).const_mul 12)).add
      ((continuousAt_sym_sub hu 5).const_mul 20)).add ((continuousAt_sym_sub hu 7).const_mul 28)).add
      ((continuousAt_sym_sub hu 9).const_mul 36)).add ((continuousAt_sym_sub hu 11).const_mul 44)).add
      ((continuousAt_sym_sub hu 13).const_mul 52)).add ((continuousAt_sym_sub hu 15).const_mul 60)).add
      ((continuousAt_sym_sub hu 17).const_mul 68)).add ((continuousAt_sym_sub hu 19).const_mul ((339559 : ℝ) / 10000))
  have hneg : ContinuousAt Hp_neg u := by
    unfold Hp_neg
    exact ((continuousAt_sym_sub hu 21).const_mul ((441 : ℝ) / 5000)).add
      ((continuousAt_sym_sub hu 23).const_mul ((441 : ℝ) / 10000))
  exact (hpos.sub hneg).div (continuousAt_id.mul ((continuousAt_C_u hu).pow 2))
    (ne_of_gt (mul_pos hu (pow_pos (C_u_pos hu) 2)))

private lemma continuousAt_G_gen' {m : ℕ} (c8 c1 : ℝ) (a : Fin m → ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (G_gen' c8 c1 a) u := by
  have hr := continuousAt_r_u hu
  have hsum : ContinuousAt (fun t => ∑ j : Fin m, ((j.val + 11 : ℕ) : ℝ) * a j * (r_u t) ^ (j.val + 11)) u :=
    (HasDerivAt.fun_sum (fun j _ => (hasDerivAt_r_u_pow (j.val + 11) hu).const_mul (((j.val + 11 : ℕ) : ℝ) * a j))).continuousAt
  have hfac : ContinuousAt (fun t => R_u' t / (9 * R_u t)) u :=
    (continuousAt_R_u' hu).div ((continuousAt_R_u hu).const_mul 9) (ne_of_gt (by linarith [R_u_pos hu]))
  exact (continuousAt_H_u' hu).add
    (((((hr.pow 8).const_mul (8 * c8)).add (hr.const_mul c1)).add hsum).mul hfac)

private lemma continuousAt_r_u_pow_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun t => (k : ℝ) * (r_u t) ^ k * (R_u' t / (9 * R_u t))) u := by
  have hfac : ContinuousAt (fun t => R_u' t / (9 * R_u t)) u :=
    (continuousAt_R_u' hu).div ((continuousAt_R_u hu).const_mul 9) (ne_of_gt (by linarith [R_u_pos hu]))
  exact (((continuousAt_r_u hu).pow k).const_mul (k : ℝ)).mul hfac

set_option maxHeartbeats 2400000 in
/-- Inductive construction of tail coefficients `a : Fin m → ℝ` such that EVERY prefix `r ≤ m`
    has `5 + r` off-diagonal pairs and `max 1 r` diagonal roots (all nondegenerate!). -/
theorem exists_tail_coeffs (m : ℕ) :
    ∃ a : Fin m → ℝ,
      (∀ (r : ℕ) (hr : r < m), (-1 : ℝ) ^ r * a ⟨r, hr⟩ > 0) ∧
      ∀ (r : ℕ) (hr : r ≤ m),
        let a_sub : Fin r → ℝ := fun j => a ⟨j.val, by omega⟩
        ∃ (u_pts : Fin (tailOffCount r) → ℝ) (s_pts : Fin (tailDiagCount r) → ℝ),
          (∀ i, 1 < u_pts i) ∧ StrictMono u_pts ∧
          (∀ i, G_gen c0 p2 a_sub (u_pts i) = 0 ∧ G_gen' c0 p2 a_sub (u_pts i) ≠ 0) ∧
          (∀ j, 0 < s_pts j) ∧ StrictMono s_pts ∧ (∀ j, (s_pts j) ^ (9 : ℕ) ≠ 21 / 2) ∧
          (∀ j, D_gen c0 p2 a_sub (s_pts j) = 0 ∧ D_gen' c0 p2 a_sub (s_pts j) ≠ 0) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun r hr => absurd hr (Nat.not_lt_zero r), fun r hr => ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨u_pts, s_pts, h1, h2, h3, h4, h5, h6, h7⟩ := floor3_base_pts
    have ha0 : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ℝ) ⟨j.val, by omega⟩) = Fin.elim0 :=
      funext (fun j => Fin.elim0 j)
    refine ⟨u_pts, s_pts, h1, h2, fun i => ?_, h4, h5, h6, fun j => ?_⟩
    · rw [ha0]; exact h3 i
    · rw [ha0]; exact h7 j
  | succ m ih =>
    obtain ⟨a_prev, hlast_prev, hroots_prev⟩ := ih
    obtain ⟨u_old, s_old, hu_gt1, hu_mono, hu_ok, hs_pos, hs_mono, hs_ne, hs_ok⟩ := hroots_prev m le_rfl
    set sgn : ℝ := (-1 : ℝ) ^ m
    have hsgn_sq : sgn * sgn = 1 := by simp only [sgn, ← mul_pow]; norm_num
    -- Asymptotics of G_old as u -> ∞
    obtain ⟨hG_div0, hG_ev⟩ := G_gen_asymp m a_prev (fun r hm => by
      subst hm; exact hlast_prev r (Nat.lt_succ_self r))
    -- Pick U0 > max(1, max_i u_old i + 1) where hG_ev holds for all u ≥ U0
    obtain ⟨U_ev, hU_ev⟩ := Filter.eventually_atTop.mp hG_ev
    set U_max : ℝ := 2 + ∑ i : Fin (tailOffCount m), |u_old i|
    set U0 : ℝ := max U_ev U_max
    have hU0_gt1 : 1 < U0 := lt_of_lt_of_le (by
      have : (0 : ℝ) ≤ ∑ i : Fin (tailOffCount m), |u_old i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith) (le_max_right _ _)
    have hu_lt_U0 : ∀ i, u_old i < U0 := fun i => by
      have h1 : u_old i ≤ ∑ j : Fin (tailOffCount m), |u_old j| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |u_old j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h2 : U_max ≤ U0 := le_max_right _ _
      linarith
    -- Persist existing off-diagonal roots in (1, U0)
    have hpers_u := persist_1d_roots (a_lo := 1) (hB := U0)
      (f := G_gen c0 p2 a_prev) (f' := G_gen' c0 p2 a_prev)
      (g := fun u => (r_u u) ^ (m + 11))
      (g' := fun u => ((m + 11 : ℕ) : ℝ) * (r_u u) ^ (m + 11) * (R_u' u / (9 * R_u u)))
      u_old hu_gt1 hu_mono
      (fun u hu => hasDerivAt_G_gen c0 p2 a_prev (lt_trans zero_lt_one hu))
      (fun u hu => continuousAt_G_gen' c0 p2 a_prev (lt_trans zero_lt_one hu))
      (fun u hu => hasDerivAt_r_u_pow (m + 11) (lt_trans zero_lt_one hu))
      (fun u hu => continuousAt_r_u_pow_deriv (m + 11) (lt_trans zero_lt_one hu))
      (fun i => (hu_ok i).1) (fun i => (hu_ok i).2) hu_lt_U0
    obtain ⟨ε_u, hε_u, hpers_u_ok⟩ := hpers_u
    -- Also keep sgn * G_new(U0) < 0: need δ * r_u(U0)^{m+11} < |G_old(U0)|
    have hU0_ev := hU_ev U0 (le_max_left _ _)
    have hGU0_pos : 0 < -(sgn * G_gen c0 p2 a_prev U0) := by linarith [hU0_ev.1]
    set ε_U0 : ℝ := -(sgn * G_gen c0 p2 a_prev U0) / (2 * (r_u U0) ^ (m + 11))
    have hε_U0 : 0 < ε_U0 := div_pos hGU0_pos (mul_pos two_pos (pow_pos (r_u_pos (lt_trans zero_lt_one hU0_gt1)) _))
    -- Handle diagonal roots: case m = 0 (just persist 1 diag root away from (21/2)^{1/9}) vs m = r + 1 (persist + 1 new diag root!)
    -- Notice: for ALL m, we want s_old roots to persist AND stay away from (21/2)^{1/9}!
    -- To guarantee s'^9 ≠ 21/2, pick tiny open interval around each s_old j not containing (21/2)^{1/9},
    -- OR simply split into m = 0 (s_old 0 < (21/2)^{1/9}!) and m = r + 1!
    have hdiag_step : ∃ ε_d > 0, ∀ δ : ℝ, 0 < δ → δ < ε_d →
        let a_new : Fin (m + 1) → ℝ := Fin.snoc a_prev (sgn * δ)
        ∃ s_pts : Fin (tailDiagCount (m + 1)) → ℝ,
          (∀ j, 0 < s_pts j) ∧ StrictMono s_pts ∧ (∀ j, (s_pts j) ^ (9 : ℕ) ≠ 21 / 2) ∧
          (∀ j, D_gen c0 p2 a_new (s_pts j) = 0 ∧ D_gen' c0 p2 a_new (s_pts j) ≠ 0) := by
      -- For any s_old j, s_old j ^ 9 ≠ 21/2; we shrink a_lo / hB or check directly:
      -- Even cleaner: for m = 0, D_6 has 1 root in (129/100, 2597/2000), and persist_1d_roots with a_lo = 0, hB = 2597/2000
      -- ALREADY guarantees s' < 2597/2000 => s'^9 < 21/2!
      -- Wait: in general, for ANY m, ALL existing diag roots satisfy either s_old j < (21/2)^(1/9) (only j=0, in fact!)
      -- or s_old j > (21/2)^(1/9)! Wait: we didn't track s_old j < or > (21/2)^(1/9) in IH, just s_old j^9 ≠ 21/2!
      -- Let's make a tiny 10-line observation: in persist_1d_roots, if we choose ε small enough,
      -- every s_new j is within δ_avoid of s_old j so s_new j ^ 9 ≠ 21/2!
      -- Actually, even simpler: let c_bad = (21/2 : ℝ)^(1/9). Since s_old j ≠ c_bad for all j,
      -- split s_old into {< c_bad} and {> c_bad}, or even simpler: apply persist_1d_roots separately on (0, c_bad) and (c_bad, S0)!
      set c_bad : ℝ := ((21 : ℝ) / 2) ^ ((1 : ℝ) / 9)
      have hc_bad_pos : 0 < c_bad := Real.rpow_pos_of_pos (by norm_num) _
      have hc_bad_pow : c_bad ^ (9 : ℕ) = 21 / 2 := rpow_one_div_pow_self (by norm_num) (by norm_num)
      have hs_ne_c : ∀ j, s_old j ≠ c_bad := fun j h => hs_ne j (by rw [h, hc_bad_pow])
      -- Helper to persist all s_old inside (0, S_cap) while avoiding c_bad!
      have hpers_s : ∀ (S_cap : ℝ), (∀ j, s_old j < S_cap) → c_bad < S_cap →
          ∃ ε_s > 0, ∀ ε : ℝ, |ε| < ε_s →
            ∃ s' : Fin (tailDiagCount m) → ℝ,
              (∀ j, 0 < s' j) ∧ (∀ j, s' j < S_cap) ∧ StrictMono s' ∧ (∀ j, (s' j) ^ (9 : ℕ) ≠ 21 / 2) ∧
              (∀ j, D_gen c0 p2 a_prev (s' j) + ε * (s' j) ^ (m + 11) = 0 ∧
                    D_gen' c0 p2 a_prev (s' j) + ε * (((m + 11 : ℕ) : ℝ) * (s' j) ^ (m + 10)) ≠ 0) := by
        intro S_cap hScap hc_lt
        -- Partition s_old into indices with s_old j < c_bad and s_old j > c_bad;
        -- since s_old is StrictMono, there is a cut index k_cut such that j < k_cut ↔ s_old j < c_bad!
        let S_lt := Finset.univ.filter (fun j : Fin (tailDiagCount m) => s_old j < c_bad)
        set k_cut := S_lt.card
        have hk_le : k_cut ≤ tailDiagCount m := by simpa [Fintype.card_fin] using Finset.card_le_univ S_lt
        have hcut_lt : ∀ j : Fin (tailDiagCount m), j.val < k_cut ↔ s_old j < c_bad := by
          -- Every j with s_old j < c_bad has all i ≤ j also in S_lt, so S_lt = {j | j.val < k_cut}!
          have hdown : ∀ a b : Fin (tailDiagCount m), a ≤ b → b ∈ S_lt → a ∈ S_lt := by
            intro a b hab hb
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact hb
            · exact lt_trans (hs_mono hlt) hb
          have hS_eq : S_lt = Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < k_cut) := by
            by_contra hne
            have hnot_sub : ¬ (Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < k_cut) ⊆ S_lt) := by
              intro hsub
              have hcard_eq : (Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < k_cut)).card = S_lt.card := by
                have hc : (Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < k_cut)).card = k_cut := by
                  rw [show Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < k_cut) =
                      (Finset.range k_cut).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                    constructor
                    · intro h; exact ⟨j.val, h, Fin.ext rfl⟩
                    · rintro ⟨x, hx, rfl⟩; exact hx]
                  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using congrArg Fin.val h))]
                  simp
                exact hc
              exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨j0, hj0_lt, hj0_nm⟩ := hnot_sub
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0_lt
            -- Since j0 ∉ S_lt and S_lt is downward closed, every b ∈ S_lt has b.val < j0.val!
            have hsub2 : S_lt ⊆ Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < j0.val) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hge; push_neg at hge
              exact hj0_nm (hdown j0 b hge hb)
            have hcard2 := Finset.card_le_card hsub2
            have hc2 : (Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < j0.val)).card = j0.val := by
              rw [show Finset.univ.filter (fun j : Fin (tailDiagCount m) => j.val < j0.val) =
                  (Finset.range j0.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                constructor
                · intro h; exact ⟨j.val, h, Fin.ext rfl⟩
                · rintro ⟨x, hx, rfl⟩; exact hx]
              rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using congrArg Fin.val h))]
              simp
            omega
          intro j
          have hmem : j ∈ S_lt ↔ j.val < k_cut := by rw [hS_eq]; simp
          simpa [S_lt] using hmem.symm
        -- Persist low part in (0, c_bad) and high part in (c_bad, S_cap)!
        have hp_lo := persist_1d_roots (a_lo := 0) (hB := c_bad)
          (f := D_gen c0 p2 a_prev) (f' := D_gen' c0 p2 a_prev)
          (g := fun s => s ^ (m + 11)) (g' := fun s => ((m + 11 : ℕ) : ℝ) * s ^ (m + 10))
          (fun j : Fin k_cut => s_old ⟨j.val, by omega⟩)
          (fun j => hs_pos _)
          (fun a b hab => hs_mono (Fin.lt_def.mpr (Fin.lt_def.mp hab)))
          (fun s _ => hasDerivAt_D_gen c0 p2 a_prev s)
          (fun s _ => by unfold D_gen'; fun_prop)
          (fun s _ => hasDerivAt_pow (m + 11) s)
          (fun s _ => by fun_prop)
          (fun j => (hs_ok _).1) (fun j => (hs_ok _).2)
          (fun j => (hcut_lt ⟨j.val, by omega⟩).mp j.isLt)
        have hp_hi := persist_1d_roots (a_lo := c_bad) (hB := S_cap)
          (f := D_gen c0 p2 a_prev) (f' := D_gen' c0 p2 a_prev)
          (g := fun s => s ^ (m + 11)) (g' := fun s => ((m + 11 : ℕ) : ℝ) * s ^ (m + 10))
          (fun j : Fin (tailDiagCount m - k_cut) => s_old ⟨k_cut + j.val, by omega⟩)
          (fun j => by
            have hnot : ¬ s_old ⟨k_cut + j.val, by omega⟩ < c_bad :=
              mt (hcut_lt ⟨k_cut + j.val, by omega⟩).mpr (by dsimp; omega)
            exact lt_of_le_of_ne (not_lt.mp hnot) (hs_ne_c _).symm)
          (fun a b hab => hs_mono (by simp only [Fin.lt_def]; omega))
          (fun s _ => hasDerivAt_D_gen c0 p2 a_prev s)
          (fun s _ => by unfold D_gen'; fun_prop)
          (fun s _ => hasDerivAt_pow (m + 11) s)
          (fun s _ => by fun_prop)
          (fun j => (hs_ok _).1) (fun j => (hs_ok _).2)
          (fun j => hScap _)
        obtain ⟨ε_lo, hε_lo, hok_lo⟩ := hp_lo
        obtain ⟨ε_hi, hε_hi, hok_hi⟩ := hp_hi
        refine ⟨min ε_lo ε_hi, lt_min hε_lo hε_hi, fun ε hε => ?_⟩
        obtain ⟨s_lo, hlo_pos, hlo_lt, hlo_mono, hlo_ok⟩ := hok_lo ε (lt_of_lt_of_le hε (min_le_left _ _))
        obtain ⟨s_hi, hhi_gt, hhi_lt, hhi_mono, hhi_ok⟩ := hok_hi ε (lt_of_lt_of_le hε (min_le_right _ _))
        let s' : Fin (tailDiagCount m) → ℝ := fun j =>
          if h : j.val < k_cut then s_lo ⟨j.val, h⟩ else s_hi ⟨j.val - k_cut, by omega⟩
        refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases h : j.val < k_cut
          · simp only [s', dif_pos h]; exact hlo_pos _
          · simp only [s', dif_neg h]; exact lt_trans hc_bad_pos (hhi_gt _)
        · intro j
          by_cases h : j.val < k_cut
          · simp only [s', dif_pos h]; exact lt_trans (hlo_lt _) hc_lt
          · simp only [s', dif_neg h]; exact hhi_lt _
        · intro a b hab
          by_cases ha : a.val < k_cut <;> by_cases hb : b.val < k_cut
          · simp only [s', dif_pos ha, dif_pos hb]; exact hlo_mono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
          · simp only [s', dif_pos ha, dif_neg hb]; exact lt_trans (hlo_lt _) (hhi_gt _)
          · exfalso; have := Fin.lt_def.mp hab; omega
          · simp only [s', dif_neg ha, dif_neg hb]; exact hhi_mono (by simp only [Fin.lt_def]; omega)
        · intro j
          by_cases h : j.val < k_cut
          · simp only [s', dif_pos h]
            have hlt : (s_lo ⟨j.val, h⟩) ^ (9 : ℕ) < c_bad ^ (9 : ℕ) :=
              pow_lt_pow_left₀ (hlo_lt _) (le_of_lt (hlo_pos _)) (by norm_num)
            rw [hc_bad_pow] at hlt; exact ne_of_lt hlt
          · simp only [s', dif_neg h]
            have hgt : c_bad ^ (9 : ℕ) < (s_hi ⟨j.val - k_cut, by omega⟩) ^ (9 : ℕ) :=
              pow_lt_pow_left₀ (hhi_gt _) (le_of_lt hc_bad_pos) (by norm_num)
            rw [hc_bad_pow] at hgt; exact ne_of_gt hgt
        · intro j
          by_cases h : j.val < k_cut
          · simp only [s', dif_pos h]; exact hlo_ok _
          · simp only [s', dif_neg h]; exact hhi_ok _
      -- Now split m = 0 (tailDiagCount 1 = 1 = tailDiagCount 0) vs m = r + 1 (tailDiagCount (r+2) = tailDiagCount (r+1) + 1)!
      cases m with
      | zero =>
        set S_cap : ℝ := c_bad + 1 + ∑ j : Fin (tailDiagCount 0), |s_old j|
        have hScap : ∀ j, s_old j < S_cap := fun j => by
          have h1 : s_old j ≤ ∑ i : Fin (tailDiagCount 0), |s_old i| :=
            (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |s_old i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
          linarith
        have hc_lt : c_bad < S_cap := by
          have : (0 : ℝ) ≤ ∑ i : Fin (tailDiagCount 0), |s_old i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        obtain ⟨ε_s, hε_s, hok_s⟩ := hpers_s S_cap hScap hc_lt
        refine ⟨ε_s, hε_s, fun δ hδ0 hδlt => ?_⟩
        have hδ_abs : |sgn * δ| < ε_s := by
          have : |sgn * δ| = δ := by simp only [sgn, pow_zero, one_mul, abs_of_pos hδ0]
          rwa [this]
        obtain ⟨s', hs'_pos, _, hs'_mono, hs'_ne, hs'_ok⟩ := hok_s (sgn * δ) hδ_abs
        refine ⟨s', hs'_pos, hs'_mono, hs'_ne, fun j => ?_⟩
        have hDeq : D_gen c0 p2 (Fin.snoc a_prev (sgn * δ)) (s' j) =
            D_gen c0 p2 a_prev (s' j) + (sgn * δ) * (s' j) ^ (0 + 11) := by
          unfold D_gen; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]; ring
        have hDpeq : D_gen' c0 p2 (Fin.snoc a_prev (sgn * δ)) (s' j) =
            D_gen' c0 p2 a_prev (s' j) + (sgn * δ) * (((0 + 11 : ℕ) : ℝ) * (s' j) ^ (0 + 10)) := by
          unfold D_gen'; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]; ring
        rw [hDeq, hDpeq]; exact hs'_ok j
      | succ r =>
        -- m = r + 1: persist r + 1 roots in (0, S0) AND create 1 new diagonal root in (S0, S1)!
        obtain ⟨hD_div0, hD_ev⟩ := D_gen_asymp r a_prev (hlast_prev r (Nat.lt_succ_self r))
        obtain ⟨S_ev, hS_ev⟩ := Filter.eventually_atTop.mp hD_ev
        set S_max : ℝ := c_bad + 2 + ∑ j : Fin (tailDiagCount (r + 1)), |s_old j|
        set S0 : ℝ := max S_ev S_max
        have hS0_gt : c_bad < S0 := lt_of_lt_of_le (by
          have : (0 : ℝ) ≤ ∑ j : Fin (tailDiagCount (r + 1)), |s_old j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith) (le_max_right _ _)
        have hS0_pos : 0 < S0 := lt_trans hc_bad_pos hS0_gt
        have hs_lt_S0 : ∀ j, s_old j < S0 := fun j => by
          have h1 : s_old j ≤ ∑ i : Fin (tailDiagCount (r + 1)), |s_old i| :=
            (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |s_old i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
          have h2 : S_max ≤ S0 := le_max_right _ _
          linarith
        obtain ⟨ε_s, hε_s, hok_s⟩ := hpers_s S0 hs_lt_S0 hS0_gt
        have hS0_ev := hS_ev S0 (le_max_left _ _)
        have hDS0_pos : 0 < -(sgn * D_gen c0 p2 a_prev S0) := by linarith [hS0_ev.1]
        set ε_S0 : ℝ := -(sgn * D_gen c0 p2 a_prev S0) / (2 * S0 ^ (r + 1 + 11))
        have hε_S0 : 0 < ε_S0 := div_pos hDS0_pos (mul_pos two_pos (pow_pos hS0_pos _))
        refine ⟨min ε_s ε_S0, lt_min hε_s hε_S0, fun δ hδ0 hδlt => ?_⟩
        have hδ_abs : |sgn * δ| < ε_s := by
          have h1 : |sgn * δ| = δ := by rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul, abs_of_pos hδ0]
          rw [h1]; exact lt_of_lt_of_le hδlt (min_le_left _ _)
        have hδ_S0 : δ < ε_S0 := lt_of_lt_of_le hδlt (min_le_right _ _)
        obtain ⟨s_pers, hsp_pos, hsp_lt, hsp_mono, hsp_ne, hsp_ok⟩ := hok_s (sgn * δ) hδ_abs
        -- Find 1 new diagonal root s_new > S0!
        let a_new : Fin (r + 1 + 1) → ℝ := Fin.snoc a_prev (sgn * δ)
        have hDeq : ∀ s, D_gen c0 p2 a_new s = D_gen c0 p2 a_prev s + (sgn * δ) * s ^ (r + 1 + 11) := by
          intro s; unfold D_gen a_new; rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; ring
        have hDpeq : ∀ s, D_gen' c0 p2 a_new s = D_gen' c0 p2 a_prev s + (sgn * δ) * (((r + 1 + 11 : ℕ) : ℝ) * s ^ (r + 1 + 10)) := by
          intro s; unfold D_gen' a_new; rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; ring
        -- At S0: sgn * D_new(S0) < 0
        have hD_S0 : sgn * D_gen c0 p2 a_new S0 < 0 := by
          rw [hDeq S0]
          have h1 : sgn * (D_gen c0 p2 a_prev S0 + sgn * δ * S0 ^ (r + 1 + 11)) =
              sgn * D_gen c0 p2 a_prev S0 + δ * S0 ^ (r + 1 + 11) := by
            calc _ = sgn * D_gen c0 p2 a_prev S0 + (sgn * sgn) * δ * S0 ^ (r + 1 + 11) := by ring
              _ = _ := by rw [hsgn_sq, one_mul]
          rw [h1]
          have h2 := (lt_div_iff₀ (mul_pos two_pos (pow_pos hS0_pos (r + 1 + 11)))).mp hδ_S0
          linarith
        -- For large S1 > S0: sgn * D_new(S1) > 0
        have hS1_ev : ∀ᶠ s : ℝ in Filter.atTop, S0 < s ∧ 0 < sgn * D_gen c0 p2 a_new s := by
          filter_upwards [Filter.eventually_gt_atTop S0,
            (hD_div0.const_mul sgn).eventually (Ioi_mem_nhds (by linarith : -(δ / 2) < sgn * 0))] with s hs hgt
          refine ⟨hs, ?_⟩
          have hs0 : 0 < s := lt_trans hS0_pos hs
          have hsp : 0 < s ^ (r + 1 + 11) := pow_pos hs0 _
          rw [hDeq s]
          have h1 : sgn * (D_gen c0 p2 a_prev s + sgn * δ * s ^ (r + 1 + 11)) =
              (sgn * (D_gen c0 p2 a_prev s / s ^ (r + 1 + 11)) + δ) * s ^ (r + 1 + 11) := by
            have : sgn * sgn = 1 := hsgn_sq
            field_simp [ne_of_gt hsp]; linear_combination δ * s ^ (r + 1 + 11) * this
          rw [h1]
          exact mul_pos (by linarith) hsp
        obtain ⟨S1, hS01, hD_S1⟩ := hS1_ev.exists
        have hcont_D : ContinuousOn (fun s => sgn * D_gen c0 p2 a_new s) (Set.Icc S0 S1) :=
          fun s _ => ((hasDerivAt_D_gen c0 p2 a_new s).const_mul sgn).continuousAt.continuousWithinAt
        obtain ⟨s_new, hs_new_mem, hs_new_z⟩ := intermediate_value_Ioo (le_of_lt hS01) hcont_D ⟨hD_S0, hD_S1⟩
        have hs_new_0 : D_gen c0 p2 a_new s_new = 0 :=
          (mul_eq_zero.mp hs_new_z).resolve_left (by intro h; rw [h, zero_mul] at hsgn_sq; norm_num at hsgn_sq)
        -- Nondegeneracy of s_new from hS_ev!
        have hs_new_d : D_gen' c0 p2 a_new s_new ≠ 0 := by
          have hev := hS_ev s_new (le_trans (le_max_left _ _) (le_of_lt hs_new_mem.1))
          have hs0 : 0 < s_new := lt_trans hS0_pos hs_new_mem.1
          have hbal : (sgn * δ) * s_new ^ (r + 1 + 11) = -D_gen c0 p2 a_prev s_new := by
            have := hDeq s_new; linarith
          have hpow_rel : s_new ^ (r + 1 + 11) = s_new * s_new ^ (r + 1 + 10) := by rw [← pow_succ']
          have hterm : (sgn * δ) * (((r + 1 + 11 : ℕ) : ℝ) * s_new ^ (r + 1 + 10)) =
              -(((r + 1 + 11 : ℕ) : ℝ) * D_gen c0 p2 a_prev s_new / s_new) := by
            rw [hpow_rel] at hbal
            have hsc := congrArg (fun t => ((r + 1 + 11 : ℕ) : ℝ) * t) hbal
            field_simp [ne_of_gt hs0]; linarith
          have hmul_sgn : sgn * D_gen' c0 p2 a_new s_new =
              sgn * D_gen' c0 p2 a_prev s_new +
              ((r + 1 + 11 : ℕ) : ℝ) * (-(sgn * D_gen c0 p2 a_prev s_new)) / s_new := by
            rw [hDpeq s_new, hterm]; ring
          have habs_D : -(sgn * D_gen c0 p2 a_prev s_new) = |D_gen c0 p2 a_prev s_new| := by
            have h1 : |sgn * D_gen c0 p2 a_prev s_new| = -(sgn * D_gen c0 p2 a_prev s_new) := abs_of_neg hev.1
            rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul] at h1; exact h1.symm
          have habs_Dp : |sgn * D_gen' c0 p2 a_prev s_new| ≤ (((r + 1 : ℕ) : ℝ) + 10.5) * |D_gen c0 p2 a_prev s_new| / s_new := by
            rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul]; exact hev.2
          have hDpos : 0 < |D_gen c0 p2 a_prev s_new| / s_new :=
            div_pos (by linarith [hev.1, habs_D]) hs0
          have hpos_tot : 0 < sgn * D_gen' c0 p2 a_new s_new := by
            rw [hmul_sgn, habs_D]
            have hlow := (abs_le.mp habs_Dp).1
            have hcast : ((r + 1 + 11 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 11 := by push_cast; ring
            rw [hcast]
            have hdiff_id : (((r + 1 : ℕ) : ℝ) + 11) * |D_gen c0 p2 a_prev s_new| / s_new -
                (((r + 1 : ℕ) : ℝ) + 10.5) * |D_gen c0 p2 a_prev s_new| / s_new =
                (1 / 2 : ℝ) * (|D_gen c0 p2 a_prev s_new| / s_new) := by ring
            linarith
          intro h0; rw [h0, mul_zero] at hpos_tot; linarith
        have hs_new_ne : s_new ^ (9 : ℕ) ≠ 21 / 2 := by
          have hgt : c_bad ^ (9 : ℕ) < s_new ^ (9 : ℕ) :=
            pow_lt_pow_left₀ (lt_trans hS0_gt hs_new_mem.1) (le_of_lt hc_bad_pos) (by norm_num)
          rw [hc_bad_pow] at hgt; exact ne_of_gt hgt
        -- Combine s_pers (length r + 1) and s_new into Fin (tailDiagCount (r + 1 + 1))!
        let s_all : Fin (tailDiagCount (r + 1 + 1)) → ℝ := fun j =>
          if h : j.val < r + 1 then s_pers ⟨j.val, h⟩ else s_new
        refine ⟨s_all, ?_, ?_, ?_, ?_⟩
        · intro j; by_cases h : j.val < r + 1
          · simp only [s_all, dite_eq_left h]; exact hsp_pos _
          · simp only [s_all, dite_eq_right h]; exact lt_trans hS0_pos hs_new_mem.1
        · intro a b hab
          by_cases ha : a.val < r + 1 <;> by_cases hb : b.val < r + 1
          · simp only [s_all, dite_eq_left ha, dite_eq_left hb]
            exact hsp_mono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
          · simp only [s_all, dite_eq_left ha, dite_eq_right hb]
            exact lt_trans (hsp_lt _) hs_new_mem.1
          · exfalso; have := Fin.lt_def.mp hab; omega
          · exfalso
            have h1 := a.isLt; have h2 := b.isLt; have h3 := Fin.lt_def.mp hab
            have hcnt : tailDiagCount (r + 1 + 1) = r + 2 := rfl
            omega
        · intro j; by_cases h : j.val < r + 1
          · simp only [s_all, dite_eq_left h]; exact hsp_ne _
          · simp only [s_all, dite_eq_right h]; exact hs_new_ne
        · intro j; by_cases h : j.val < r + 1
          · simp only [s_all, dite_eq_left h]; rw [hDeq, hDpeq]; exact hsp_ok _
          · simp only [s_all, dite_eq_right h]; exact ⟨hs_new_0, hs_new_d⟩
    -- Pick ONE tiny δ > 0 satisfying ALL of: δ < ε_u, δ < ε_U0, δ < ε_d!
    obtain ⟨ε_d, hε_d, hdiag_ok⟩ := hdiag_step
    set δ := min (min ε_u ε_U0) ε_d / 2
    have hδ0 : 0 < δ := half_pos (lt_min (lt_min hε_u hε_U0) hε_d)
    have hδ_u : |sgn * δ| < ε_u := by
      rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul, abs_of_pos hδ0]
      exact lt_of_lt_of_le (half_lt_self (lt_min (lt_min hε_u hε_U0) hε_d)) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_U0 : δ < ε_U0 :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min hε_u hε_U0) hε_d)) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_d : δ < ε_d :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min hε_u hε_U0) hε_d)) (min_le_right _ _)
    let a_new : Fin (m + 1) → ℝ := Fin.snoc a_prev (sgn * δ)
    have hGeq : ∀ u, G_gen c0 p2 a_new u = G_gen c0 p2 a_prev u + (sgn * δ) * (r_u u) ^ (m + 11) := by
      intro u; unfold G_gen a_new; rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; ring
    have hGpeq : ∀ u, G_gen' c0 p2 a_new u = G_gen' c0 p2 a_prev u +
        (sgn * δ) * (((m + 11 : ℕ) : ℝ) * (r_u u) ^ (m + 11) * (R_u' u / (9 * R_u u))) := by
      intro u; unfold G_gen' a_new; rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]; ring
    -- Persist off-diagonal roots in (1, U0)
    obtain ⟨u_pers, hup_gt1, hup_lt, hup_mono, hup_ok⟩ := hpers_u_ok (sgn * δ) hδ_u
    -- Find 1 new off-diagonal root u_new > U0!
    have hG_U0 : sgn * G_gen c0 p2 a_new U0 < 0 := by
      rw [hGeq U0]
      have h1 : sgn * (G_gen c0 p2 a_prev U0 + sgn * δ * (r_u U0) ^ (m + 11)) =
          sgn * G_gen c0 p2 a_prev U0 + δ * (r_u U0) ^ (m + 11) := by
        calc _ = sgn * G_gen c0 p2 a_prev U0 + (sgn * sgn) * δ * (r_u U0) ^ (m + 11) := by ring
          _ = _ := by rw [hsgn_sq, one_mul]
      rw [h1]
      have h2 := (lt_div_iff₀ (mul_pos two_pos (pow_pos (r_u_pos (lt_trans zero_lt_one hU0_gt1)) (m + 11)))).mp hδ_U0
      linarith
    have hU1_ev : ∀ᶠ u : ℝ in Filter.atTop, U0 < u ∧ 0 < sgn * G_gen c0 p2 a_new u := by
      filter_upwards [Filter.eventually_gt_atTop U0,
        (hG_div0.const_mul sgn).eventually (Ioi_mem_nhds (by linarith : -(δ / 2) < sgn * 0))] with u hu hgt
      refine ⟨hu, ?_⟩
      have hu0 : 0 < u := lt_trans zero_lt_one (lt_trans hU0_gt1 hu)
      have hrp : 0 < (r_u u) ^ (m + 11) := pow_pos (r_u_pos hu0) _
      rw [hGeq u]
      have h1 : sgn * (G_gen c0 p2 a_prev u + sgn * δ * (r_u u) ^ (m + 11)) =
          (sgn * (G_gen c0 p2 a_prev u / (r_u u) ^ (m + 11)) + δ) * (r_u u) ^ (m + 11) := by
        have : sgn * sgn = 1 := hsgn_sq
        field_simp [ne_of_gt hrp]; linear_combination δ * (r_u u) ^ (m + 11) * this
      rw [h1]
      exact mul_pos (by linarith) hrp
    obtain ⟨U1, hU01, hG_U1⟩ := hU1_ev.exists
    have hcont_G : ContinuousOn (fun u => sgn * G_gen c0 p2 a_new u) (Set.Icc U0 U1) :=
      fun u hu => ((hasDerivAt_G_gen c0 p2 a_new (lt_trans zero_lt_one (lt_of_lt_of_le hU0_gt1 hu.1))).const_mul sgn).continuousAt.continuousWithinAt
    obtain ⟨u_new, hu_new_mem, hu_new_z⟩ := intermediate_value_Ioo (le_of_lt hU01) hcont_G ⟨hG_U0, hG_U1⟩
    have hu_new_0 : G_gen c0 p2 a_new u_new = 0 :=
      (mul_eq_zero.mp hu_new_z).resolve_left (by intro h; rw [h, zero_mul] at hsgn_sq; norm_num at hsgn_sq)
    have hu_new_gt1 : 1 < u_new := lt_trans hU0_gt1 hu_new_mem.1
    have hu_new_d : G_gen' c0 p2 a_new u_new ≠ 0 := by
      have hev := hU_ev u_new (le_trans (le_max_left _ _) (le_of_lt hu_new_mem.1))
      have hbal : (sgn * δ) * (r_u u_new) ^ (m + 11) = -G_gen c0 p2 a_prev u_new := by
        have := hGeq u_new; linarith
      have hterm : (sgn * δ) * (((m + 11 : ℕ) : ℝ) * (r_u u_new) ^ (m + 11) * (R_u' u_new / (9 * R_u u_new))) =
          -(((m + 11 : ℕ) : ℝ) * G_gen c0 p2 a_prev u_new * (R_u' u_new / (9 * R_u u_new))) := by
        calc _ = ((sgn * δ) * (r_u u_new) ^ (m + 11)) * (((m + 11 : ℕ) : ℝ) * (R_u' u_new / (9 * R_u u_new))) := by ring
          _ = (-G_gen c0 p2 a_prev u_new) * (((m + 11 : ℕ) : ℝ) * (R_u' u_new / (9 * R_u u_new))) := by rw [hbal]
          _ = _ := by ring
      have hmul_sgn : sgn * G_gen' c0 p2 a_new u_new =
          sgn * G_gen' c0 p2 a_prev u_new +
          ((m + 11 : ℕ) : ℝ) * (-(sgn * G_gen c0 p2 a_prev u_new)) * (R_u' u_new / (9 * R_u u_new)) := by
        rw [hGpeq u_new, hterm]; ring
      have habs_G : -(sgn * G_gen c0 p2 a_prev u_new) = |G_gen c0 p2 a_prev u_new| := by
        have h1 : |sgn * G_gen c0 p2 a_prev u_new| = -(sgn * G_gen c0 p2 a_prev u_new) := abs_of_neg hev.1
        rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul] at h1; exact h1.symm
      have habs_Gp : |sgn * G_gen' c0 p2 a_prev u_new| ≤ ((m : ℝ) + 10.5) * |G_gen c0 p2 a_prev u_new| * (R_u' u_new / (9 * R_u u_new)) := by
        rw [abs_mul, show |sgn| = 1 by simp [sgn], one_mul]; exact hev.2
      have hfac_pos : 0 < |G_gen c0 p2 a_prev u_new| * (R_u' u_new / (9 * R_u u_new)) :=
        mul_pos (by linarith [hev.1, habs_G]) (div_pos (R_u'_pos hu_new_gt1) (by linarith [R_u_pos (lt_trans zero_lt_one hu_new_gt1)]))
      have hpos_tot : 0 < sgn * G_gen' c0 p2 a_new u_new := by
        rw [hmul_sgn, habs_G]
        have hlow := (abs_le.mp habs_Gp).1
        have hcast : ((m + 11 : ℕ) : ℝ) = (m : ℝ) + 11 := by push_cast; ring
        rw [hcast]; nlinarith
      intro h0; rw [h0, mul_zero] at hpos_tot; linarith
    obtain ⟨s_all, hsa_pos, hsa_mono, hsa_ne, hsa_ok⟩ := hdiag_ok δ hδ0 hδ_d
    -- Assemble a_new and verify all prefixes r ≤ m + 1!
    refine ⟨a_new, ?_, ?_⟩
    · intro r hr
      by_cases hrm : r < m
      · have h1 : a_new ⟨r, hr⟩ = a_prev ⟨r, hrm⟩ := by
          have : (⟨r, hr⟩ : Fin (m + 1)) = Fin.castSucc ⟨r, hrm⟩ := Fin.ext rfl
          rw [this]; exact Fin.snoc_castSucc _ _ _
        rw [h1]; exact hlast_prev r hrm
      · have hreq : r = m := by omega
        subst hreq
        have h1 : a_new ⟨r, hr⟩ = sgn * δ := by
          have : (⟨r, hr⟩ : Fin (r + 1)) = Fin.last r := Fin.ext rfl
          rw [this]; exact Fin.snoc_last _ _
        rw [h1]
        have h2 : (-1 : ℝ) ^ r * (sgn * δ) = δ := by
          calc (-1 : ℝ) ^ r * (sgn * δ) = (sgn * sgn) * δ := by simp only [sgn]; ring
            _ = δ := by rw [hsgn_sq, one_mul]
        rw [h2]; exact hδ0
    · intro r hr
      by_cases hrm : r ≤ m
      · obtain ⟨up, sp, h1, h2, h3, h4, h5, h6, h7⟩ := hroots_prev r hrm
        have ha_eq : (fun j : Fin r => a_new ⟨j.val, by omega⟩) = (fun j : Fin r => a_prev ⟨j.val, by omega⟩) := by
          funext j
          have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [this]; exact Fin.snoc_castSucc _ _ _
        rw [ha_eq]
        exact ⟨up, sp, h1, h2, h3, h4, h5, h6, h7⟩
      · have hreq : r = m + 1 := by omega
        subst hreq
        have ha_id : (fun j : Fin (m + 1) => a_new ⟨j.val, by omega⟩) = a_new := by
          funext j; rfl
        rw [ha_id]
        let u_all : Fin (tailOffCount (m + 1)) → ℝ := fun i =>
          if h : i.val < 5 + m then u_pers ⟨i.val, h⟩ else u_new
        refine ⟨u_all, s_all, ?_, ?_, ?_, hsa_pos, hsa_mono, hsa_ne, hsa_ok⟩
        · intro i; by_cases h : i.val < 5 + m
          · simp only [u_all, dite_eq_left h]; exact hup_gt1 _
          · simp only [u_all, dite_eq_right h]; exact hu_new_gt1
        · intro a b hab
          by_cases ha : a.val < 5 + m <;> by_cases hb : b.val < 5 + m
          · simp only [u_all, dite_eq_left ha, dite_eq_left hb]
            exact hup_mono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
          · simp only [u_all, dite_eq_left ha, dite_eq_right hb]
            exact lt_trans (hup_lt _) hu_new_mem.1
          · exfalso; have := Fin.lt_def.mp hab; omega
          · exfalso
            have h1 := a.isLt; have h2 := b.isLt; have h3 := Fin.lt_def.mp hab
            have hcnt : tailOffCount (m + 1) = 5 + m + 1 := rfl
            omega
        · intro i; by_cases h : i.val < 5 + m
          · simp only [u_all, dite_eq_left h]; rw [hGeq, hGpeq]; exact hup_ok _
          · simp only [u_all, dite_eq_right h]; exact ⟨hu_new_0, hu_new_d⟩

/-- **Infinite `+3`-Root 2D Nested Tower** for ANY `m : ℕ` (`k = 3 + m`):
    floor counts `1, 3, 7, 11, 13, 16, 19, 22, 25, ...`! -/
theorem tower11_inf (m : ℕ) :
    Nonempty (NestedTower 2 (3 + m) (tailFloorCount m)) := by
  obtain ⟨a, _, hroots⟩ := exists_tail_coeffs m
  refine ⟨NestedTower.ofUnshifted (towerExps m) (towerExps_inj m) (towerCoeffs a) (fun l => ?_)⟩
  rcases l with ⟨lv, hlv⟩
  match lv with
  | 0 => exact floor0_roots m a
  | 1 => exact floor1_roots m a
  | 2 => exact floor2_roots m a
  | r + 3 =>
    have hr : r ≤ m := by omega
    obtain ⟨u_pts, s_pts, hu1, hum, huok, hs0, hsm, hsne, hsok⟩ := hroots r hr
    exact assemble_sym_roots hr a ⟨r + 3, hlv⟩ c0 p2 (Or.inr (Or.inr ⟨by dsimp; omega, rfl, rfl⟩))
      u_pts hu1 hum huok s_pts hs0 hsm hsne hsok

/-- Explicit specialization `m = 3` (`k = 6`): `1 → 3 → 7 → 11 → 13 → 16 → 19`! -/
theorem tower11_k6 : Nonempty (NestedTower 2 6 ![1, 3, 7, 11, 13, 16, 19]) := by
  obtain ⟨T⟩ := tower11_inf 3
  have hR : tailFloorCount 3 = ![1, 3, 7, 11, 13, 16, 19] := by
    funext l; fin_cases l <;> rfl
  rw [hR] at T
  exact ⟨T⟩

end Tower11
end FewnomialElevator
