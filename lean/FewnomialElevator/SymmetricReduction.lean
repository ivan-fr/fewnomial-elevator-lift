import FewnomialElevator.PrimalSystem
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators

namespace FewnomialElevator

/-! # General 1D Symmetric Reduction, Log-Jacobian Factorization & Exact Power Bounds

This module provides reusable, purely elementary analytic tools for certifying nondegenerate
positive roots of symmetric bivariate Laurent systems:

1. `isNondegenPosLaurentRoot_two_of_det_ne_zero`: reduces 2D kernel triviality to
   `L₁₁ L₂₂ - L₁₂ L₂₁ ≠ 0`.
2. `det_logDeriv_ne_zero_of_curve_deriv`: the exact 1-line algebraic chain-rule identity
   `(L₂₁ + L₂₂) * g'(u) = (L₁₁ L₂₂ - L₁₂ L₂₁) * (x'/x - y'/y)`,
   showing `L₂₁ + L₂₂ ≠ 0` and `g'(u) ≠ 0` immediately force `det J_log ≠ 0`.
3. `det_logDeriv_ne_zero_of_symmetric_diag`: at a symmetric diagonal point `(w, w)` where
   `L₁₁ = L₁₂` and `L₂₁ = -L₂₂`, `L₁₁ ≠ 0` and `L₂₁ ≠ 0` force `det J_log ≠ 0`.
4. `exists_root_of_sign_change_and_deriv_pos` / `_neg`: 1D IVT + strict derivative sign.
5. Exact rational-power bounds (`rpow_gt_of_pow_lt`, `rpow_lt_of_pow_gt`) requiring zero
   untrusted kernel reflection and zero approximate floats.
-/

/-! ## Section 1: 2D Log-Jacobian Nondegeneracy & Curve Chain-Rule Identity -/

/-- For a 2-variable Laurent system, nonvanishing of the `2 × 2` log-Jacobian determinant
    implies `IsNondegenPosLaurentRoot`. -/
lemma isNondegenPosLaurentRoot_two_of_det_ne_zero (lsys : LaurentSystem 2) (x : Fin 2 → ℝ)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (heval0 : evalLaurent (lsys 0) x = 0) (heval1 : evalLaurent (lsys 1) x = 0)
    (hdet :
      logDerivLaurent (lsys 0) 0 x * logDerivLaurent (lsys 1) 1 x -
      logDerivLaurent (lsys 0) 1 x * logDerivLaurent (lsys 1) 0 x ≠ 0) :
    IsNondegenPosLaurentRoot lsys x := by
  refine ⟨fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption, ?_⟩
  intro v hv
  have h0 : logDerivLaurent (lsys 0) 0 x * v 0 + logDerivLaurent (lsys 0) 1 x * v 1 = 0 := by
    simpa [Fin.sum_univ_two] using hv 0
  have h1 : logDerivLaurent (lsys 1) 0 x * v 0 + logDerivLaurent (lsys 1) 1 x * v 1 = 0 := by
    simpa [Fin.sum_univ_two] using hv 1
  set a := logDerivLaurent (lsys 0) 0 x
  set b := logDerivLaurent (lsys 0) 1 x
  set c := logDerivLaurent (lsys 1) 0 x
  set d := logDerivLaurent (lsys 1) 1 x
  have hv0 : (a * d - b * c) * v 0 = 0 := by linear_combination d * h0 - b * h1
  have hv1 : (a * d - b * c) * v 1 = 0 := by linear_combination -c * h0 + a * h1
  funext j
  fin_cases j
  · exact (mul_eq_zero.mp hv0).resolve_left hdet
  · exact (mul_eq_zero.mp hv1).resolve_left hdet

/-- Exact algebraic chain-rule factorization for a 1D curve `(x(u), y(u))` lying on `F₂ = 0`.
    If `g'(u) = L₁₁ α + L₁₂ β` and `0 = L₂₁ α + L₂₂ β`, then
    `(L₂₁ + L₂₂) * g'(u) = (L₁₁ L₂₂ - L₁₂ L₂₁) * (α - β)`. -/
lemma det_ne_zero_of_curve_deriv {L11 L12 L21 L22 α β g' : ℝ}
    (hg' : g' = L11 * α + L12 * β)
    (h0 : L21 * α + L22 * β = 0)
    (hsum : L21 + L22 ≠ 0)
    (hgnz : g' ≠ 0) :
    L11 * L22 - L12 * L21 ≠ 0 := by
  have hid : (L11 * L22 - L12 * L21) * (α - β) = (L21 + L22) * g' := by
    rw [hg']
    linear_combination -(L11 + L12) * h0
  have hne : (L11 * L22 - L12 * L21) * (α - β) ≠ 0 := by
    rw [hid]
    exact mul_ne_zero hsum hgnz
  exact left_ne_zero_of_mul hne

/-- Diagonal Jacobian factorization when `F₁` is symmetric (`L₁₁ = L₁₂`) and `F₂` is antisymmetric
    (`L₂₁ = -L₂₂`): `L₁₁ L₂₂ - L₁₂ L₂₁ = -2 L₁₁ L₂₁`. -/
lemma det_ne_zero_of_sym_diag {L11 L12 L21 L22 : ℝ}
    (hsym : L12 = L11) (hanti : L22 = -L21)
    (h1 : L11 ≠ 0) (h2 : L21 ≠ 0) :
    L11 * L22 - L12 * L21 ≠ 0 := by
  rw [hsym, hanti]
  have : L11 * -L21 - L11 * L21 = -2 * (L11 * L21) := by ring
  rw [this]
  exact mul_ne_zero (by norm_num) (mul_ne_zero h1 h2)

/-- Chain rule for a single bivariate Laurent monomial `x(u)^a * y(u)^b` along a differentiable
    positive curve `(x(u), y(u))`. -/
lemma hasDerivAt_zpow_mul_zpow {x y : ℝ → ℝ} {u x' y' : ℝ} (a b : ℤ)
    (hxpos : 0 < x u) (hypos : 0 < y u)
    (hx : HasDerivAt x x' u) (hy : HasDerivAt y y' u) :
    HasDerivAt (fun t => (x t) ^ a * (y t) ^ b)
      (((a : ℝ) * (x' / x u) + (b : ℝ) * (y' / y u)) * ((x u) ^ a * (y u) ^ b)) u := by
  have hxne : x u ≠ 0 := ne_of_gt hxpos
  have hyne : y u ≠ 0 := ne_of_gt hypos
  have h1 : HasDerivAt (fun t => (x t) ^ a) ((a : ℝ) * (x u) ^ (a - 1) * x') u :=
    (hasDerivAt_zpow a (x u) (Or.inl hxne)).comp u hx
  have h2 : HasDerivAt (fun t => (y t) ^ b) ((b : ℝ) * (y u) ^ (b - 1) * y') u :=
    (hasDerivAt_zpow b (y u) (Or.inl hyne)).comp u hy
  have hmul := h1.mul h2
  convert hmul using 1
  have hxa : (x u) ^ (a - 1) * x u = (x u) ^ a := by
    rw [sub_eq_add_neg, zpow_add₀ hxne, zpow_neg_one]
    field_simp [hxne]
  have hyb : (y u) ^ (b - 1) * y u = (y u) ^ b := by
    rw [sub_eq_add_neg, zpow_add₀ hyne, zpow_neg_one]
    field_simp [hyne]
  have hxa' : (x u) ^ (a - 1) = (x u) ^ a / x u := by
    rw [eq_div_iff hxne]; exact hxa
  have hyb' : (y u) ^ (b - 1) = (y u) ^ b / y u := by
    rw [eq_div_iff hyne]; exact hyb
  rw [hxa', hyb']
  field_simp [hxne, hyne]

/-! ## Section 2: 1D Intermediate Value + Strict Nondegeneracy -/

lemma exists_root_of_sign_change_and_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b)
    (hd : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    ∃ x ∈ Set.Ioo a b, f x = 0 ∧ f' x ≠ 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (f a) (f b) := ⟨ha, hb⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (le_of_lt hab) hcont hmem
  exact ⟨x, hx, hfx, ne_of_gt (hd x hx)⟩

lemma exists_root_of_sign_change_and_deriv_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0)
    (hd : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 ∧ f' x ≠ 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (f b) (f a) := ⟨hb, ha⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' (le_of_lt hab) hcont hmem
  exact ⟨x, hx, hfx, ne_of_lt (hd x hx)⟩

/-! ## Section 3: Exact Rational-Power Bounding Lemmas -/

lemma rpow_one_div_pow_self {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [one_div_mul_cancel hnR, Real.rpow_one]

lemma rpow_gt_of_pow_lt {x a : ℝ} {n : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : a ^ n < x) :
    a < x ^ ((1 : ℝ) / (n : ℝ)) := by
  by_contra hle
  push_neg at hle
  have hpow : (x ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤ a ^ n :=
    pow_le_pow_left₀ (Real.rpow_nonneg hx _) hle n
  rw [rpow_one_div_pow_self hx hn] at hpow
  linarith

lemma rpow_lt_of_pow_gt {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : n ≠ 0)
    (h : x < b ^ n) :
    x ^ ((1 : ℝ) / (n : ℝ)) < b := by
  by_contra hge
  push_neg at hge
  have hpow : b ^ n ≤ (x ^ ((1 : ℝ) / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ hb hge n
  rw [rpow_one_div_pow_self hx hn] at hpow
  linarith

lemma rpow_ge_of_pow_le {x a : ℝ} {n : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : a ^ n ≤ x) :
    a ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
  by_contra hlt
  push_neg at hlt
  have hpow : (x ^ ((1 : ℝ) / (n : ℝ))) ^ n < a ^ n :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx _) hn
  rw [rpow_one_div_pow_self hx hn] at hpow
  linarith

lemma rpow_le_of_pow_ge {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : n ≠ 0)
    (h : x ≤ b ^ n) :
    x ^ ((1 : ℝ) / (n : ℝ)) ≤ b := by
  by_contra hgt
  push_neg at hgt
  have hpow : b ^ n < (x ^ ((1 : ℝ) / (n : ℝ))) ^ n :=
    pow_lt_pow_left₀ hgt hb hn
  rw [rpow_one_div_pow_self hx hn] at hpow
  linarith

end FewnomialElevator
