import FewnomialElevator.WitnessB23
import FewnomialElevator.NestedTower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators

namespace FewnomialElevator

/-! # Nested Tower `1 → 3 → 3 → 13 → 16` & Origin-Spike Records `B(2, 4) ≥ 16`, `B(3, 4) ≥ 36`

We embed the 6-monomial `WitnessB23` system (`B(2, 3) ≥ 13`) as Floors `0..3` of a nested tower
with prefix root counts `1 → 3 → 3 → 13`, and prove the **Origin-Spike `+3`-Root Extension
Theorem**: appending a single diagonal monomial `+ p₃ (xy)^(-2K)` with `p₃ = 2 |G₁₃(1)| r₁₃(1)^(K-20)`
for sufficiently large `K : ℕ` creates:
- **+1 new off-diagonal symmetric root pair** near `u = 1⁺` (`+2` roots),
- **+1 new diagonal root** in `(r₁₃(1), 203281/187431)` (`+1` root),
while all `13` roots of `WitnessB23` persist nondegenerately (`6` off-diagonal pairs + `1` diagonal
root in `(203281/187431, 3/2)`).

This yields:
- `towerB23_k4 : Nonempty (NestedTower 2 4 ![1, 3, 3, 13, 16])`
- `bound_B24_ge_16 : AttainsFewnomialBound 2 4 16` (beating Bihan's `C(6, 2) = 15`)
- `bound_B34_ge_36 : AttainsFewnomialBound 3 4 36` (via `elevatorLift`: `1+3+3+13+16 = 36 > 35 = C(7, 3)`!)
-/

namespace WitnessB23Tower

open WitnessB23

/-! ## Section 1: Tower Exponents & Coefficients (`7` Monomials, Parameterized by `K ≥ 41, p3`) -/

def e6 (K : ℕ) : Fin 2 → ℤ := ![-(2 * (K : ℤ)), -(2 * (K : ℤ))]

def b23Exps (K : ℕ) : Fin (2 + 4 + 1) → (Fin 2 → ℤ) := fun idx =>
  match idx.val with
  | 0 => e1
  | 1 => e2
  | 2 => e3
  | 3 => e4
  | 4 => e0
  | 5 => e5
  | _ => e6 K

lemma b23Exps_inj {K : ℕ} (hK : 41 ≤ K) : Function.Injective (b23Exps K) := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  fin_cases a <;> fin_cases b <;>
    (try rfl) <;>
    (simp only [b23Exps, e0, e1, e2, e3, e4, e5, e6, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; omega)

noncomputable def b23Coeffs (p3 : ℝ) : Fin 2 → Fin (2 + 4 + 1) → ℝ := fun i idx =>
  if i = 0 then
    match idx.val with
    | 0 => 1
    | 1 => 1
    | 2 => p1
    | 3 => p1
    | 4 => c0
    | 5 => p2
    | _ => p3
  else
    match idx.val with
    | 0 => 1
    | 1 => -1
    | 2 => 1
    | 3 => -1
    | _ => 0

private lemma eval_mono_two (a b : ℤ) (x y : ℝ) :
    evalLaurentMono (![a, b] : Fin 2 → ℤ) ![x, y] = x ^ a * y ^ b := by
  unfold evalLaurentMono; rw [Fin.prod_univ_two]; rfl

private lemma sum_prefix_fin {N : ℕ} (hN : N < 7) (hN2 : 2 ≤ N) (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 (N - 2), f j = ∑ k : Fin (N + 1), f ⟨k.val, by omega⟩ := by
  unfold prefixIdx
  refine Finset.sum_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
  · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_prefix_0 (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 0, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  have h := sum_prefix_fin (N := 2) (by omega) (by omega) f
  simpa [Fin.sum_univ_three] using h

private lemma sum_prefix_1 (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 1, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  have h := sum_prefix_fin (N := 3) (by omega) (by omega) f
  simpa [Fin.sum_univ_four] using h

private lemma sum_prefix_2 (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 2, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  have h := sum_prefix_fin (N := 4) (by omega) (by omega) f
  simpa [Fin.sum_univ_five] using h

private lemma sum_prefix_3 (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 3, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  have h := sum_prefix_fin (N := 5) (by omega) (by omega) f
  simpa [Fin.sum_univ_six] using h

private lemma sum_prefix_4 (f : Fin 7 → ℝ) :
    ∑ j ∈ prefixIdx 2 4 4, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  have h := sum_prefix_fin (N := 6) (by omega) (by omega) f
  simpa [Fin.sum_univ_seven] using h

/-! ## Section 2: Floor 0 (`1` Root), Floor 1 (`3` Roots), Floor 2 (`3` Roots), Floor 3 (`13` Roots) -/

/-- **Floor 0 (`3` monomials `{e₁, e₂, e₃}`):** 1 exact closed-form nondegenerate positive root! -/
lemma floor0_roots {K : ℕ} (hK : 41 ≤ K) (p3 : ℝ) :
    ∃ roots : Fin 1 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨0, by omega⟩) (roots q) := by
  set lam : ℝ := ((10016667 : ℝ) / 16667) ^ ((1 : ℝ) / 20)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam20 : lam ^ (20 : ℕ) = 10016667 / 16667 :=
    rpow_one_div_pow_self (by norm_num) (by norm_num)
  have hlam20_gt1 : 0 < lam ^ (20 : ℕ) - 1 := by rw [hlam20]; norm_num
  set x0 : ℝ := (lam ^ (23 : ℕ) / (lam ^ (20 : ℕ) - 1)) ^ ((1 : ℝ) / 84)
  set y0 : ℝ := lam * x0
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos (div_pos (pow_pos hlam_pos 23) hlam20_gt1) _
  have hy0_pos : 0 < y0 := mul_pos hlam_pos hx0_pos
  have hx84 : x0 ^ (84 : ℕ) = lam ^ (23 : ℕ) / (lam ^ (20 : ℕ) - 1) :=
    rpow_one_div_pow_self (le_of_lt (div_pos (pow_pos hlam_pos 23) hlam20_gt1)) (by norm_num)
  have hmono3 : x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ) = y0 ^ (20 : ℤ) - x0 ^ (20 : ℤ) := by
    have h1 : x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ) = x0 ^ (-64 : ℤ) * lam ^ (23 : ℕ) := by
      simp only [y0, mul_zpow, zpow_natCast]
      have hx : x0 ^ (-87 : ℤ) * x0 ^ (23 : ℕ) = x0 ^ (-64 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hx0_pos)]; norm_num
      calc x0 ^ (-87 : ℤ) * (lam ^ (23 : ℕ) * x0 ^ (23 : ℕ))
          = (x0 ^ (-87 : ℤ) * x0 ^ (23 : ℕ)) * lam ^ (23 : ℕ) := by ring
        _ = x0 ^ (-64 : ℤ) * lam ^ (23 : ℕ) := by rw [hx]
    have h2 : y0 ^ (20 : ℤ) - x0 ^ (20 : ℤ) = x0 ^ (20 : ℕ) * (lam ^ (20 : ℕ) - 1) := by
      rw [show (20 : ℤ) = ((20 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
      simp only [y0, mul_pow]; ring
    rw [h1, h2]
    have h3 : x0 ^ (-64 : ℤ) * x0 ^ (84 : ℕ) = x0 ^ (20 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hx0_pos),
        show (-64 : ℤ) + ((84 : ℕ) : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast]
    rw [← h3, hx84]; field_simp [ne_of_gt hlam20_gt1]
  have hF1 : x0 ^ (20 : ℤ) + y0 ^ (20 : ℤ) + p1 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ)) = 0 := by
    rw [hmono3]
    have hy20 : y0 ^ (20 : ℤ) = (10016667 / 16667) * x0 ^ (20 : ℤ) := by
      rw [show (20 : ℤ) = ((20 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
      simp only [y0, mul_pow, hlam20]
    rw [hy20]; unfold p1; ring
  have hF2 : x0 ^ (20 : ℤ) - y0 ^ (20 : ℤ) + x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ) = 0 := by
    rw [hmono3]; ring
  refine ⟨fun _ => ![x0, y0], fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
  refine isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hx0_pos hy0_pos ?_ ?_ ?_
  · unfold towerPrefixSys; rw [evalLaurent_indexedLaurentPoly _ (b23Exps_inj hK), sum_prefix_0]
    simp only [b23Coeffs, b23Exps, ↓reduceIte, e1, e2, e3, eval_mono_two, zpow_zero]
    linarith [hF1]
  · unfold towerPrefixSys; rw [evalLaurent_indexedLaurentPoly _ (b23Exps_inj hK), sum_prefix_0]
    simp only [b23Coeffs, b23Exps, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, e1, e2, e3, eval_mono_two, zpow_zero]
    linarith [hF2]
  · unfold towerPrefixSys
    rw [logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
        logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
        logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
        logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
        sum_prefix_0, sum_prefix_0, sum_prefix_0, sum_prefix_0]
    simp only [b23Coeffs, b23Exps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, e1, e2, e3, eval_mono_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]
    have hpc : p1 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ)) = -(x0 ^ (20 : ℤ) + y0 ^ (20 : ℤ)) := by linarith [hF1]
    have hdet :
        (1 * 20 * (x0 ^ (20 : ℤ) * 1) + 1 * 0 * (1 * y0 ^ (20 : ℤ)) + p1 * -87 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) *
          (1 * 0 * (x0 ^ (20 : ℤ) * 1) + -1 * 20 * (1 * y0 ^ (20 : ℤ)) + 1 * 23 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) -
        (1 * 0 * (x0 ^ (20 : ℤ) * 1) + 1 * 20 * (1 * y0 ^ (20 : ℤ)) + p1 * 23 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) *
          (1 * 20 * (x0 ^ (20 : ℤ) * 1) + -1 * 0 * (1 * y0 ^ (20 : ℤ)) + 1 * -87 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) =
        -3360 * (x0 ^ (20 : ℤ) * y0 ^ (20 : ℤ)) := by
      have h1 : p1 * -87 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ)) = -87 * (p1 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) := by ring
      have h2 : p1 * 23 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ)) = 23 * (p1 * (x0 ^ (-87 : ℤ) * y0 ^ (23 : ℤ))) := by ring
      rw [h1, h2, hpc, hmono3]; ring
    rw [hdet]
    exact ne_of_lt (by have := mul_pos (zpow_pos hx0_pos (20 : ℤ)) (zpow_pos hy0_pos (20 : ℤ)); linarith)

/-- Helper: general symmetric `F₁` for `WitnessB23` with arbitrary `c_const, c_m40, p3` at exponent `-2K`. -/
noncomputable def F1_ext (K : ℕ) (c_const c_m40 p3 x y : ℝ) : ℝ :=
  c_const + x ^ (20 : ℤ) + y ^ (20 : ℤ) +
    p1 * (x ^ (-87 : ℤ) * y ^ (23 : ℤ) + x ^ (23 : ℤ) * y ^ (-87 : ℤ)) +
    c_m40 * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ)) +
    p3 * (x ^ (-(2 * (K : ℤ))) * y ^ (-(2 * (K : ℤ))))

noncomputable def L11_ext (K : ℕ) (c_m40 p3 x y : ℝ) : ℝ :=
  20 * x ^ (20 : ℤ) +
    p1 * ((-87 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) + (23 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ))) +
    c_m40 * ((-40 : ℝ) * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ))) +
    p3 * ((-(2 * (K : ℤ) : ℤ) : ℝ) * (x ^ (-(2 * (K : ℤ))) * y ^ (-(2 * (K : ℤ)))))

noncomputable def L12_ext (K : ℕ) (c_m40 p3 x y : ℝ) : ℝ :=
  20 * y ^ (20 : ℤ) +
    p1 * ((23 : ℝ) * (x ^ (-87 : ℤ) * y ^ (23 : ℤ)) + (-87 : ℝ) * (x ^ (23 : ℤ) * y ^ (-87 : ℤ))) +
    c_m40 * ((-40 : ℝ) * (x ^ (-40 : ℤ) * y ^ (-40 : ℤ))) +
    p3 * ((-(2 * (K : ℤ) : ℤ) : ℝ) * (x ^ (-(2 * (K : ℤ))) * y ^ (-(2 * (K : ℤ)))))

lemma F1_ext_swap (K : ℕ) (c_const c_m40 p3 x y : ℝ) :
    F1_ext K c_const c_m40 p3 y x = F1_ext K c_const c_m40 p3 x y := by unfold F1_ext; ring

lemma det_ext_swap (K : ℕ) (c_m40 p3 x y : ℝ) :
    L11_ext K c_m40 p3 y x * L22 y x - L12_ext K c_m40 p3 y x * L21 y x =
    L11_ext K c_m40 p3 x y * L22 x y - L12_ext K c_m40 p3 x y * L21 x y := by
  unfold L11_ext L12_ext L21 L22; ring

lemma curve_e6_eq {K : ℕ} {u : ℝ} (hu : 0 < u) :
    (w13 u * t13 u) ^ (-(2 * (K : ℤ))) * (w13 u / t13 u) ^ (-(2 * (K : ℤ))) = (r13 u) ^ (-(K : ℤ)) := by
  have ht0 : 0 < t13 u := t13_pos hu
  have hw0 : 0 < w13 u := w13_pos hu
  have hxy : (w13 u * t13 u) * (w13 u / t13 u) = (w13 u) ^ (2 : ℕ) := by field_simp [ne_of_gt ht0]
  rw [← mul_zpow, hxy, ← zpow_natCast, ← zpow_mul]
  have hw4 : (w13 u) ^ (4 : ℤ) = r13 u := by
    unfold w13 r13
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt (R13_pos hu))]
    norm_num
  have hexp : ((2 : ℕ) : ℤ) * -(2 * (K : ℤ)) = 4 * -(K : ℤ) := by push_cast; ring
  rw [hexp, zpow_mul, hw4]

/-- Curve identity for `F1_ext`: `r13(u)^20 * F1_ext(x(u), y(u)) = c_m40 + r13(u)^4 * H13(u) + c_const * r13(u)^20 + p3 * r13(u)^(20 - K)`. -/
lemma F1_ext_curve_eq {K : ℕ} (c_const c_m40 p3 : ℝ) {u : ℝ} (hu : 0 < u) :
    (r13 u) ^ (20 : ℕ) * F1_ext K c_const c_m40 p3 (w13 u * t13 u) (w13 u / t13 u) =
      c_m40 + (r13 u) ^ (4 : ℕ) * H13 u + c_const * (r13 u) ^ (20 : ℕ) + p3 * (r13 u) ^ ((20 : ℤ) - K) := by
  have hr0 : 0 < r13 u := r13_pos hu
  have hrne : r13 u ≠ 0 := ne_of_gt hr0
  have hbase := F1_curve_eq hu
  have he6 := curve_e6_eq (K := K) hu
  have hm40 : (w13 u * t13 u) ^ (-40 : ℤ) * (w13 u / t13 u) ^ (-40 : ℤ) = (r13 u) ^ (-20 : ℤ) := by
    simpa using curve_e6_eq (K := 20) hu
  have hdiff : F1_ext K c_const c_m40 p3 (w13 u * t13 u) (w13 u / t13 u) =
      F1 (w13 u * t13 u) (w13 u / t13 u) + (c_const - c0) +
      (c_m40 - p2) * ((w13 u * t13 u) ^ (-40 : ℤ) * (w13 u / t13 u) ^ (-40 : ℤ)) +
      p3 * ((w13 u * t13 u) ^ (-(2 * (K : ℤ))) * (w13 u / t13 u) ^ (-(2 * (K : ℤ)))) := by
    unfold F1_ext F1; ring
  rw [hdiff, mul_add, mul_add, mul_add, hbase, hm40, he6]
  unfold G13
  have hr20 : (r13 u) ^ (20 : ℕ) * (r13 u) ^ (-20 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hrne]; norm_num
  have hrK : (r13 u) ^ (20 : ℕ) * (r13 u) ^ (-(K : ℤ)) = (r13 u) ^ ((20 : ℤ) - K) := by
    rw [← zpow_natCast, ← zpow_add₀ hrne, ← sub_eq_add_neg]; rfl
  calc p2 + (r13 u) ^ (4 : ℕ) * H13 u + c0 * (r13 u) ^ (20 : ℕ) + (r13 u) ^ (20 : ℕ) * (c_const - c0) +
        (r13 u) ^ (20 : ℕ) * ((c_m40 - p2) * (r13 u) ^ (-20 : ℤ)) +
        (r13 u) ^ (20 : ℕ) * (p3 * (r13 u) ^ (-(K : ℤ)))
      = p2 + (r13 u) ^ (4 : ℕ) * H13 u + c0 * (r13 u) ^ (20 : ℕ) + (r13 u) ^ (20 : ℕ) * (c_const - c0) +
        (c_m40 - p2) * ((r13 u) ^ (20 : ℕ) * (r13 u) ^ (-20 : ℤ)) +
        p3 * ((r13 u) ^ (20 : ℕ) * (r13 u) ^ (-(K : ℤ))) := by ring
    _ = _ := by rw [hr20, hrK, mul_one]; ring

/-- Nondegeneracy on the curve for `F1_ext` from nonvanishing derivative of the reduced 1D function. -/
lemma det_ext_curve_ne_zero {K : ℕ} (c_const c_m40 p3 : ℝ) {u g' : ℝ} (hu : 1 < u)
    (hG0 : c_m40 + (r13 u) ^ (4 : ℕ) * H13 u + c_const * (r13 u) ^ (20 : ℕ) + p3 * (r13 u) ^ ((20 : ℤ) - K) = 0)
    (hGd : HasDerivAt (fun s => c_m40 + (r13 s) ^ (4 : ℕ) * H13 s + c_const * (r13 s) ^ (20 : ℕ) + p3 * (r13 s) ^ ((20 : ℤ) - K)) g' u)
    (hg' : g' ≠ 0) :
    let x := w13 u * t13 u
    let y := w13 u / t13 u
    L11_ext K c_m40 p3 x y * L22 x y - L12_ext K c_m40 p3 x y * L21 x y ≠ 0 := by
  intro x y
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hRpos : 0 < R13 u := R13_pos hu0
  have hw0 : 0 < w13 u := w13_pos hu0
  have ht0 : 0 < t13 u := t13_pos hu0
  have hr0 : 0 < r13 u := r13_pos hu0
  have hx0 : 0 < x := mul_pos hw0 ht0
  have hy0 : 0 < y := div_pos hw0 ht0
  have hw_d : HasDerivAt w13 (w13 u * (R13' u / (84 * R13 u))) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 84) (Or.inl (ne_of_gt hRpos))).comp u (hasDerivAt_R13 hu0)
    have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 84)) ∘ R13) = w13 := rfl
    rw [hfun] at h; convert h using 1; unfold w13; rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
  have ht_d : HasDerivAt t13 (t13 u / (10 * u)) u := by
    have h := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 10) (Or.inl (ne_of_gt hu0))
    have hfun : (fun s : ℝ => s ^ ((1 : ℝ) / 10)) = t13 := rfl
    rw [hfun] at h; convert h using 1; unfold t13; rw [Real.rpow_sub hu0, Real.rpow_one]; ring
  set α := R13' u / (84 * R13 u) + 1 / (10 * u)
  set β := R13' u / (84 * R13 u) - 1 / (10 * u)
  have hx_d : HasDerivAt (fun s => w13 s * t13 s) (x * α) u := by
    convert hw_d.mul ht_d using 1; simp only [x, α]; field_simp [ne_of_gt hu0, ne_of_gt hRpos]
  have hy_d : HasDerivAt (fun s => w13 s / t13 s) (y * β) u := by
    convert hw_d.div ht_d (ne_of_gt ht0) using 1; simp only [y, β]; field_simp [ne_of_gt hu0, ne_of_gt hRpos, ne_of_gt ht0]
  have hα : x * α / x = α := mul_div_cancel_left₀ α (ne_of_gt hx0)
  have hβ : y * β / y = β := mul_div_cancel_left₀ β (ne_of_gt hy0)
  have hmono : ∀ a b : ℤ, HasDerivAt (fun s => (w13 s * t13 s) ^ a * (w13 s / t13 s) ^ b)
      (((a : ℝ) * α + (b : ℝ) * β) * (x ^ a * y ^ b)) u := fun a b => by
    have h := hasDerivAt_zpow_mul_zpow a b hx0 hy0 hx_d hy_d
    rwa [hα, hβ] at h
  have hF2_d : HasDerivAt (fun s => F2 (w13 s * t13 s) (w13 s / t13 s)) (L21 x y * α + L22 x y * β) u := by
    have hall := ((hmono 20 0).sub (hmono 0 20)).add ((hmono (-87) 23).sub (hmono 23 (-87)))
    convert hall using 1
    · funext s; unfold F2; simp only [Pi.add_apply, Pi.sub_apply, zpow_zero, mul_one, one_mul]
    · unfold L21 L22; simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]; ring
  have hF2_0 : HasDerivAt (fun s => F2 (w13 s * t13 s) (w13 s / t13 s)) 0 u := by
    refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu0] with s hs; exact F2_curve_eq_zero hs
  have h0_eq : L21 x y * α + L22 x y * β = 0 := hF2_d.unique hF2_0
  have hF1_d : HasDerivAt (fun s => F1_ext K c_const c_m40 p3 (w13 s * t13 s) (w13 s / t13 s))
      (L11_ext K c_m40 p3 x y * α + L12_ext K c_m40 p3 x y * β) u := by
    have hall := (((((hasDerivAt_const u c_const).add (hmono 20 0)).add (hmono 0 20)).add
      (((hmono (-87) 23).add (hmono 23 (-87))).const_mul p1)).add
      ((hmono (-40) (-40)).const_mul c_m40)).add ((hmono (-(2 * (K : ℤ))) (-(2 * (K : ℤ)))).const_mul p3)
    convert hall using 1
    · funext s; unfold F1_ext; simp only [Pi.add_apply, zpow_zero, mul_one, one_mul]
    · unfold L11_ext L12_ext; simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]; ring
  have hF1_zero : F1_ext K c_const c_m40 p3 x y = 0 := by
    have h := F1_ext_curve_eq (K := K) c_const c_m40 p3 hu0
    rw [hG0] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt hr0))
  have hr20_d : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ)) (20 * (r13 u) ^ (19 : ℕ) * (r13 u * R13' u / (21 * R13 u))) u := by
    have hr_d : HasDerivAt r13 (r13 u * R13' u / (21 * R13 u)) u := by
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt hRpos))).comp u (hasDerivAt_R13 hu0)
      have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 21)) ∘ R13) = r13 := rfl
      rw [hfun] at h; convert h using 1; unfold r13; rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
    convert hr_d.pow 20 using 1
  have hprod_d : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ) * F1_ext K c_const c_m40 p3 (w13 s * t13 s) (w13 s / t13 s))
      ((r13 u) ^ (20 : ℕ) * (L11_ext K c_m40 p3 x y * α + L12_ext K c_m40 p3 x y * β)) u := by
    have h := hr20_d.mul hF1_d
    rwa [hF1_zero, mul_zero, zero_add] at h
  have hGd' : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ) * F1_ext K c_const c_m40 p3 (w13 s * t13 s) (w13 s / t13 s)) g' u := by
    refine hGd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu0] with s hs; exact F1_ext_curve_eq (K := K) c_const c_m40 p3 hs
  have hrel : (r13 u) ^ (20 : ℕ) * (L11_ext K c_m40 p3 x y * α + L12_ext K c_m40 p3 x y * β) = g' :=
    hprod_d.unique hGd'
  have hgnz : L11_ext K c_m40 p3 x y * α + L12_ext K c_m40 p3 x y * β ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrel; exact hg' hrel.symm
  -- L21 + L22 ≠ 0 on u > 1: already proved in WitnessB23 (re-verify directly!)
  have hL2sum : L21 x y + L22 x y ≠ 0 := by
    -- Reuse WitnessB23: x^20 = r13^5 * u^2, y^20 = r13^5 * u^-2, x^-87 y^23 = r13^-16 * u^-11, x^23 y^-87 = r13^-16 * u^11
    have ht2 : (t13 u) ^ (20 : ℤ) = u ^ (2 : ℤ) := by
      unfold t13; rw [show (20 : ℤ) = ((20 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hu0)]; norm_num
    have hw20 : (w13 u) ^ (20 : ℤ) = (r13 u) ^ (5 : ℕ) := by
      unfold w13 r13; rw [show (20 : ℤ) = ((20 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hRpos), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRpos),
        show (1 : ℝ) / 84 * ((20 : ℕ) : ℝ) = (1 : ℝ) / 21 * ((5 : ℕ) : ℝ) by norm_num]
    have hx20 : x ^ (20 : ℤ) = (r13 u) ^ (5 : ℕ) * u ^ (2 : ℤ) := by simp only [x, mul_zpow, hw20, ht2]
    have hy20 : y ^ (20 : ℤ) = (r13 u) ^ (5 : ℕ) * u ^ (-2 : ℤ) := by
      simp only [y]; rw [div_zpow, hw20, ht2, div_eq_mul_inv, ← zpow_neg]
    have hhw64 : (w13 u) ^ (-64 : ℤ) = (r13 u) ^ (-16 : ℤ) := by
      have hw4 : (w13 u) ^ (4 : ℤ) = r13 u := by
        unfold w13 r13; rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (le_of_lt hRpos)]; norm_num
      rw [show (-64 : ℤ) = 4 * (-16 : ℤ) by norm_num, zpow_mul, hw4]
    have ht110 : (t13 u) ^ (110 : ℤ) = u ^ (11 : ℤ) := by
      unfold t13; rw [show (110 : ℤ) = ((110 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hu0)]; norm_num
    have hm1 : x ^ (-87 : ℤ) * y ^ (23 : ℤ) = (r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) := by
      simp only [x, y, mul_zpow, div_zpow]
      have h1 : (w13 u) ^ (-87 : ℤ) * (w13 u) ^ (23 : ℤ) = (w13 u) ^ (-64 : ℤ) := by
        rw [← zpow_add₀ (ne_of_gt hw0)]; norm_num
      have h2 : (t13 u) ^ (-87 : ℤ) / (t13 u) ^ (23 : ℤ) = u ^ (-11 : ℤ) := by
        rw [← zpow_sub₀ (ne_of_gt ht0), show (-87 : ℤ) - 23 = -(110 : ℤ) by norm_num, zpow_neg, ht110, ← zpow_neg]
      calc (w13 u) ^ (-87 : ℤ) * (t13 u) ^ (-87 : ℤ) * ((w13 u) ^ (23 : ℤ) / (t13 u) ^ (23 : ℤ))
          = ((w13 u) ^ (-87 : ℤ) * (w13 u) ^ (23 : ℤ)) * ((t13 u) ^ (-87 : ℤ) / (t13 u) ^ (23 : ℤ)) := by ring
        _ = (r13 u) ^ (-16 : ℤ) * u ^ (-11 : ℤ) := by rw [h1, hhw64, h2]
    have hm2 : x ^ (23 : ℤ) * y ^ (-87 : ℤ) = (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ) := by
      simp only [x, y, mul_zpow, div_zpow]
      have h1 : (w13 u) ^ (23 : ℤ) * (w13 u) ^ (-87 : ℤ) = (w13 u) ^ (-64 : ℤ) := by
        rw [← zpow_add₀ (ne_of_gt hw0)]; norm_num
      have h2 : (t13 u) ^ (23 : ℤ) / (t13 u) ^ (-87 : ℤ) = u ^ (11 : ℤ) := by
        rw [← zpow_sub₀ (ne_of_gt ht0), show (23 : ℤ) - (-87) = 110 by norm_num, ht110]
      calc (w13 u) ^ (23 : ℤ) * (t13 u) ^ (23 : ℤ) * ((w13 u) ^ (-87 : ℤ) / (t13 u) ^ (-87 : ℤ))
          = ((w13 u) ^ (23 : ℤ) * (w13 u) ^ (-87 : ℤ)) * ((t13 u) ^ (23 : ℤ) / (t13 u) ^ (-87 : ℤ)) := by ring
        _ = (r13 u) ^ (-16 : ℤ) * u ^ (11 : ℤ) := by rw [h1, hhw64, h2]
    have hs : L21 x y + L22 x y = 20 * (r13 u) ^ (5 : ℕ) * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) +
        64 * (r13 u) ^ (-16 : ℤ) * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) := by
      unfold L21 L22; rw [hx20, hy20, hm1, hm2]; ring
    rw [hs]
    have hu2 : 0 < u ^ (2 : ℤ) - u ^ (-2 : ℤ) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      have h1 : 1 < u ^ (2 : ℕ) := one_lt_pow₀ hu (by norm_num)
      have h2 : (u ^ (2 : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hu11 : 0 < u ^ (11 : ℤ) - u ^ (-11 : ℤ) := by
      rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      have h1 : 1 < u ^ (11 : ℕ) := one_lt_pow₀ hu (by norm_num)
      have h2 : (u ^ (11 : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hpos1 : 0 < 20 * (r13 u) ^ (5 : ℕ) * (u ^ (2 : ℤ) - u ^ (-2 : ℤ)) := by positivity
    have hpos2 : 0 < 64 * (r13 u) ^ (-16 : ℤ) * (u ^ (11 : ℤ) - u ^ (-11 : ℤ)) := by positivity
    exact ne_of_gt (add_pos hpos1 hpos2)
  exact det_ne_zero_of_curve_deriv rfl h0_eq hL2sum hgnz

/-- Bridge from `F1_ext / F2 / L11_ext / ...` to `towerPrefixSys (b23Exps K) (b23Coeffs p3) l` for `l = 1, 2, 3, 4`. -/
lemma prefixSys_b23_eval {K : ℕ} (hK : 41 ≤ K) (p3 : ℝ) (l : Fin 5)
    (c_const c_m40 c_p3 : ℝ)
    (hl : (l.val = 1 ∧ c_const = 0 ∧ c_m40 = 0 ∧ c_p3 = 0) ∨
          (l.val = 2 ∧ c_const = c0 ∧ c_m40 = 0 ∧ c_p3 = 0) ∨
          (l.val = 3 ∧ c_const = c0 ∧ c_m40 = p2 ∧ c_p3 = 0) ∨
          (l.val = 4 ∧ c_const = c0 ∧ c_m40 = p2 ∧ c_p3 = p3))
    (x y : ℝ) :
    evalLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 0) ![x, y] = F1_ext K c_const c_m40 c_p3 x y ∧
    evalLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 1) ![x, y] = F2 x y ∧
    logDerivLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 0) 0 ![x, y] = L11_ext K c_m40 c_p3 x y ∧
    logDerivLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 0) 1 ![x, y] = L12_ext K c_m40 c_p3 x y ∧
    logDerivLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 1) 0 ![x, y] = L21 x y ∧
    logDerivLaurent (towerPrefixSys (b23Exps K) (b23Coeffs p3) l 1) 1 ![x, y] = L22 x y := by
  unfold towerPrefixSys
  rw [evalLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
      evalLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
      logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
      logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
      logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK),
      logDerivLaurent_indexedLaurentPoly _ (b23Exps_inj hK)]
  rcases hl with ⟨hlv, rfl, rfl, rfl⟩ | ⟨hlv, rfl, rfl, rfl⟩ | ⟨hlv, rfl, rfl, rfl⟩ | ⟨hlv, rfl, rfl, rfl⟩
  · rw [hlv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sum_prefix_1]; simp only [b23Coeffs, b23Exps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      e0, e1, e2, e3, e4, e5, e6, eval_mono_two, F1_ext, F2, L11_ext, L12_ext, L21, L22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring)
  · rw [hlv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sum_prefix_2]; simp only [b23Coeffs, b23Exps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      e0, e1, e2, e3, e4, e5, e6, eval_mono_two, F1_ext, F2, L11_ext, L12_ext, L21, L22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring)
  · rw [hlv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sum_prefix_3]; simp only [b23Coeffs, b23Exps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      e0, e1, e2, e3, e4, e5, e6, eval_mono_two, F1_ext, F2, L11_ext, L12_ext, L21, L22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring)
  · rw [hlv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sum_prefix_4]; simp only [b23Coeffs, b23Exps, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      e0, e1, e2, e3, e4, e5, e6, eval_mono_two, F1_ext, F2, L11_ext, L12_ext, L21, L22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zpow_zero]; ring)

/-- **Floor 1 (`4` monomials):** 1 off-diagonal pair in `(49/10, 5)` + 1 exact diagonal root = 3 roots! -/
lemma floor1_roots {K : ℕ} (hK : 41 ≤ K) (p3 : ℝ) :
    ∃ roots : Fin 3 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨1, by omega⟩) (roots q) := by
  -- Off-diagonal root: H13(u) = 0 on (49/10, 5), H13'(u) < 0
  have hoff : ∃ u ∈ Set.Ioo ((49 : ℝ) / 10) 5, H13 u = 0 ∧ H13' u ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_neg (by norm_num)
      (fun u hu => (hasDerivAt_H13 (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (by unfold H13 N_H C_u; norm_num)
      (by unfold H13 N_H C_u; norm_num) ?_
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hden : 0 < u * (C_u u) ^ (2 : ℕ) := mul_pos hu0 (pow_pos (C_u_pos hu0) 2)
    unfold H13'
    refine div_neg_of_neg_of_pos ?_ hden
    -- uN_Hp(u) = pos_part(u) - neg_part(u) ≤ pos_part(5) - neg_part(49/10) < 0!
    have hsub_mono : ∀ (k : ℕ), 0 < k → ∀ {a b : ℝ}, 0 < a → a < b →
        a ^ (k : ℤ) - a ^ (-(k : ℤ)) < b ^ (k : ℤ) - b ^ (-(k : ℤ)) := fun k hk a b ha hab => by
      simp only [zpow_neg, zpow_natCast]
      have h1 : a ^ k < b ^ k := pow_lt_pow_left₀ hab (le_of_lt ha) (ne_of_gt hk)
      have h2 : (b ^ k)⁻¹ < (a ^ k)⁻¹ := inv_strictAnti₀ (pow_pos ha k) h1
      linarith
    have h1 : u ^ (1 : ℤ) - u ^ (-1 : ℤ) < (5 : ℝ) ^ (1 : ℤ) - (5 : ℝ) ^ (-1 : ℤ) := by
      simpa using hsub_mono 1 (by norm_num) hu0 hu.2
    have h3 : u ^ (3 : ℤ) - u ^ (-3 : ℤ) < (5 : ℝ) ^ (3 : ℤ) - (5 : ℝ) ^ (-3 : ℤ) := by
      simpa using hsub_mono 3 (by norm_num) hu0 hu.2
    have h5 : u ^ (5 : ℤ) - u ^ (-5 : ℤ) < (5 : ℝ) ^ (5 : ℤ) - (5 : ℝ) ^ (-5 : ℤ) := by
      simpa using hsub_mono 5 (by norm_num) hu0 hu.2
    have h7 : u ^ (7 : ℤ) - u ^ (-7 : ℤ) < (5 : ℝ) ^ (7 : ℤ) - (5 : ℝ) ^ (-7 : ℤ) := by
      simpa using hsub_mono 7 (by norm_num) hu0 hu.2
    have h9 : u ^ (9 : ℤ) - u ^ (-9 : ℤ) < (5 : ℝ) ^ (9 : ℤ) - (5 : ℝ) ^ (-9 : ℤ) := by
      simpa using hsub_mono 9 (by norm_num) hu0 hu.2
    have h11 : ((49 : ℝ) / 10) ^ (11 : ℤ) - ((49 : ℝ) / 10) ^ (-11 : ℤ) < u ^ (11 : ℤ) - u ^ (-11 : ℤ) := by
      simpa using hsub_mono 11 (by norm_num) (by norm_num) hu.1
    have h13 : ((49 : ℝ) / 10) ^ (13 : ℤ) - ((49 : ℝ) / 10) ^ (-13 : ℤ) < u ^ (13 : ℤ) - u ^ (-13 : ℤ) := by
      simpa using hsub_mono 13 (by norm_num) (by norm_num) hu.1
    have hnum : 4 * ((5 : ℝ) ^ (1 : ℤ) - (5 : ℝ) ^ (-1 : ℤ)) + 12 * ((5 : ℝ) ^ (3 : ℤ) - (5 : ℝ) ^ (-3 : ℤ)) +
        20 * ((5 : ℝ) ^ (5 : ℤ) - (5 : ℝ) ^ (-5 : ℤ)) + 28 * ((5 : ℝ) ^ (7 : ℤ) - (5 : ℝ) ^ (-7 : ℤ)) +
        (69816663 : ℝ) / 5000000 * ((5 : ℝ) ^ (9 : ℤ) - (5 : ℝ) ^ (-9 : ℤ)) -
        (183337 : ℝ) / 2500000 * (((49 : ℝ) / 10) ^ (11 : ℤ) - ((49 : ℝ) / 10) ^ (-11 : ℤ)) -
        (183337 : ℝ) / 5000000 * (((49 : ℝ) / 10) ^ (13 : ℤ) - ((49 : ℝ) / 10) ^ (-13 : ℤ)) < 0 := by norm_num
    unfold uN_Hp
    simp only [zpow_neg, zpow_natCast, zpow_one] at h1 h3 h5 h7 h9 h11 h13 hnum ⊢
    linarith
  obtain ⟨u4, hu4, hH4, hHp4⟩ := hoff
  have hu4_1 : 1 < u4 := by linarith [hu4.1]
  have hu4_0 : 0 < u4 := lt_trans zero_lt_one hu4_1
  -- Derivative of r13^4 * H13 at u4 where H13 u4 = 0 is r13(u4)^4 * H13'(u4) ≠ 0!
  have hGd4 : HasDerivAt (fun s => (0 : ℝ) + (r13 s) ^ (4 : ℕ) * H13 s + 0 * (r13 s) ^ (20 : ℕ) + 0 * (r13 s) ^ ((20 : ℤ) - K))
      ((r13 u4) ^ (4 : ℕ) * H13' u4) u4 := by
    have hr_d : HasDerivAt r13 (r13 u4 * R13' u4 / (21 * R13 u4)) u4 := by
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt (R13_pos hu4_0)))).comp u4 (hasDerivAt_R13 hu4_0)
      have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 21)) ∘ R13) = r13 := rfl
      rw [hfun] at h; convert h using 1; unfold r13; rw [Real.rpow_sub (R13_pos hu4_0), Real.rpow_one]; ring
    have hprod := (hr_d.pow 4).mul (hasDerivAt_H13 hu4_0)
    rw [hH4, mul_zero, zero_add] at hprod
    convert hprod using 1
    funext s; simp only [Pi.mul_apply, Pi.pow_apply]; ring
  have hG0_4 : (0 : ℝ) + (r13 u4) ^ (4 : ℕ) * H13 u4 + 0 * (r13 u4) ^ (20 : ℕ) + 0 * (r13 u4) ^ ((20 : ℤ) - K) = 0 := by
    rw [hH4]; ring
  have hdet4 := det_ext_curve_ne_zero (K := K) 0 0 0 hu4_1 hG0_4 hGd4
    (mul_ne_zero (pow_ne_zero 4 (ne_of_gt (r13_pos hu4_0))) hHp4)
  have hF1_4 : F1_ext K 0 0 0 (w13 u4 * t13 u4) (w13 u4 / t13 u4) = 0 := by
    have h := F1_ext_curve_eq (K := K) 0 0 0 hu4_0; rw [hG0_4] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu4_0)))
  -- Exact diagonal root w = (-p1)^(1/84) (z = w^4 = (-p1)^(1/21))
  set z4 : ℝ := ((5016667 : ℝ) / 5000000) ^ ((1 : ℝ) / 21)
  have hz4_pos : 0 < z4 := Real.rpow_pos_of_pos (by norm_num) _
  have hz4_21 : z4 ^ (21 : ℕ) = 5016667 / 5000000 := rpow_one_div_pow_self (by norm_num) (by norm_num)
  set w4 : ℝ := z4 ^ ((1 : ℝ) / 4)
  have hw4_pos : 0 < w4 := Real.rpow_pos_of_pos hz4_pos _
  have hw4_4 : w4 ^ (4 : ℤ) = z4 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact rpow_one_div_pow_self (le_of_lt hz4_pos) (by norm_num)
  have hm20 : w4 ^ (20 : ℤ) = z4 ^ (5 : ℕ) := by
    rw [show (20 : ℤ) = 4 * ((5 : ℕ) : ℤ) by rfl, zpow_mul, hw4_4, zpow_natCast]
  have hm64 : w4 ^ (-87 : ℤ) * w4 ^ (23 : ℤ) = z4 ^ (-16 : ℤ) := by
    rw [← zpow_add₀ (ne_of_gt hw4_pos), show (-87 : ℤ) + 23 = 4 * (-16) by norm_num, zpow_mul, hw4_4]
  have hF1_d : F1_ext K 0 0 0 w4 w4 = 0 := by
    have hmul : z4 ^ (16 : ℕ) * F1_ext K 0 0 0 w4 w4 = 2 * z4 ^ (21 : ℕ) + 2 * p1 := by
      unfold F1_ext; rw [hm20, hm64, show w4 ^ (23 : ℤ) * w4 ^ (-87 : ℤ) = z4 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]
      have hi : z4 ^ (16 : ℕ) * z4 ^ (-16 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hz4_pos)]; simp
      calc z4 ^ (16 : ℕ) * (0 + z4 ^ (5 : ℕ) + z4 ^ (5 : ℕ) + p1 * (z4 ^ (-16 : ℤ) + z4 ^ (-16 : ℤ)) + _ + _)
          = 2 * z4 ^ (21 : ℕ) + 2 * p1 * (z4 ^ (16 : ℕ) * z4 ^ (-16 : ℤ)) := by ring
        _ = 2 * z4 ^ (21 : ℕ) + 2 * p1 := by rw [hi, mul_one]
    rw [hz4_21] at hmul; unfold p1 at hmul
    have h0 : z4 ^ (16 : ℕ) * F1_ext K 0 0 0 w4 w4 = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 16 (ne_of_gt hz4_pos))
  have hdet_d : L11_ext K 0 0 w4 w4 * L22 w4 w4 - L12_ext K 0 0 w4 w4 * L21 w4 w4 ≠ 0 := by
    refine det_ne_zero_of_sym_diag (by unfold L11_ext L12_ext; rw [hm64, show w4 ^ (23 : ℤ) * w4 ^ (-87 : ℤ) = z4 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring)
      (by unfold L21 L22; rw [hm64, show w4 ^ (23 : ℤ) * w4 ^ (-87 : ℤ) = z4 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring) ?_ ?_
    · have heq : L11_ext K 0 0 w4 w4 = 20 * z4 ^ (5 : ℕ) + (64 * 5016667 / 5000000 : ℝ) * z4 ^ (-16 : ℤ) := by
        unfold L11_ext p1; rw [hm20, hm64, show w4 ^ (23 : ℤ) * w4 ^ (-87 : ℤ) = z4 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring
      rw [heq]; exact ne_of_gt (by positivity)
    · have hmul : z4 ^ (16 : ℕ) * L21 w4 w4 = 20 * (z4 ^ (21 : ℕ) - 11 / 2) := by
        unfold L21; rw [hm20, hm64, show w4 ^ (23 : ℤ) * w4 ^ (-87 : ℤ) = z4 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]
        have hi : z4 ^ (16 : ℕ) * z4 ^ (-16 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hz4_pos)]; simp
        calc z4 ^ (16 : ℕ) * (20 * z4 ^ (5 : ℕ) + (-87 * z4 ^ (-16 : ℤ) - 23 * z4 ^ (-16 : ℤ)))
            = 20 * z4 ^ (21 : ℕ) - 110 * (z4 ^ (16 : ℕ) * z4 ^ (-16 : ℤ)) := by ring
          _ = 20 * (z4 ^ (21 : ℕ) - 11 / 2) := by rw [hi]; ring
      rw [hz4_21] at hmul; intro h0; rw [h0, mul_zero] at hmul; norm_num at hmul
  -- Assemble 3 distinct roots!
  let roots : Fin 3 → (Fin 2 → ℝ) :=
    ![![w13 u4 / t13 u4, w13 u4 * t13 u4], ![w4, w4], ![w13 u4 * t13 u4, w13 u4 / t13 u4]]
  have ht2_gt1 : 1 < (t13 u4) ^ (2 : ℕ) :=
    one_lt_pow₀ (by unfold t13; exact Real.one_lt_rpow hu4_1 (by norm_num)) (by norm_num)
  have hrat_hi : (w13 u4 * t13 u4) / (w13 u4 / t13 u4) = (t13 u4) ^ (2 : ℕ) := by
    field_simp [ne_of_gt (w13_pos hu4_0), ne_of_gt (t13_pos hu4_0)]
  have hrat_lo : (w13 u4 / t13 u4) / (w13 u4 * t13 u4) = ((t13 u4) ^ (2 : ℕ))⁻¹ := by
    field_simp [ne_of_gt (w13_pos hu4_0), ne_of_gt (t13_pos hu4_0)]
  refine ⟨roots, ?_, ?_⟩
  · have hmono : StrictMono (fun i : Fin 3 => roots i 0 / roots i 1) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
      · change (w13 u4 / t13 u4) / (w13 u4 * t13 u4) < w4 / w4
        rw [hrat_lo, div_self (ne_of_gt hw4_pos)]; exact inv_lt_one_of_one_lt₀ ht2_gt1
      · change w4 / w4 < (w13 u4 * t13 u4) / (w13 u4 / t13 u4)
        rw [hrat_hi, div_self (ne_of_gt hw4_pos)]; exact ht2_gt1
    intro a b hab; exact hmono.injective (by simp only [hab])
  · intro q; fin_cases q
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨1, by omega⟩) ![w13 u4 / t13 u4, w13 u4 * t13 u4]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨1, by omega⟩ 0 0 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        (w13 u4 / t13 u4) (w13 u4 * t13 u4)
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (div_pos (w13_pos hu4_0) (t13_pos hu4_0))
        (mul_pos (w13_pos hu4_0) (t13_pos hu4_0))
        (by rw [he0, F1_ext_swap, hF1_4]) (by rw [he1, F2_swap, F2_curve_eq_zero hu4_0, neg_zero])
        (by rw [hl11, hl12, hl21, hl22, det_ext_swap]; exact hdet4)
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨1, by omega⟩) ![w4, w4]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨1, by omega⟩ 0 0 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) w4 w4
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hw4_pos hw4_pos
        (by rw [he0, hF1_d]) (by rw [he1]; unfold F2; ring)
        (by rw [hl11, hl12, hl21, hl22]; exact hdet_d)
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨1, by omega⟩) ![w13 u4 * t13 u4, w13 u4 / t13 u4]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨1, by omega⟩ 0 0 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        (w13 u4 * t13 u4) (w13 u4 / t13 u4)
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (mul_pos (w13_pos hu4_0) (t13_pos hu4_0))
        (div_pos (w13_pos hu4_0) (t13_pos hu4_0))
        (by rw [he0, hF1_4]) (by rw [he1, F2_curve_eq_zero hu4_0])
        (by rw [hl11, hl12, hl21, hl22]; exact hdet4)

set_option maxHeartbeats 800000 in
/-- **Floor 2 (`5` monomials):** 1 off-diagonal pair in `(10587/5000, 10589/5000)` + 1 diagonal root in `(1, 27/25)` = 3 roots! -/
lemma floor2_roots {K : ℕ} (hK : 41 ≤ K) (p3 : ℝ) :
    ∃ roots : Fin 3 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨2, by omega⟩) (roots q) := by
  -- Notice: G5(u) = r13(u)^4 * H13(u) + c0 * r13(u)^20 = G13(u) - p2, so G5'(u) = G13'(u)!!
  have hra_lo : (3456409 : ℝ) / 2500000 ≤ r13 (10587 / 5000) :=
    rpow_ge_of_pow_le (le_of_lt (R13_pos (by norm_num))) (by norm_num) (by norm_num) (by unfold R13 S10 C_u; norm_num)
  have hra_hi : r13 (10587 / 5000) ≤ 13825637 / 10000000 :=
    rpow_le_of_pow_ge (le_of_lt (R13_pos (by norm_num))) (by norm_num) (by norm_num) (by unfold R13 S10 C_u; norm_num)
  have hrb_lo : (1382673 : ℝ) / 1000000 ≤ r13 (10589 / 5000) :=
    rpow_ge_of_pow_le (le_of_lt (R13_pos (by norm_num))) (by norm_num) (by norm_num) (by unfold R13 S10 C_u; norm_num)
  have hrb_hi : r13 (10589 / 5000) ≤ 13826731 / 10000000 :=
    rpow_le_of_pow_ge (le_of_lt (R13_pos (by norm_num))) (by norm_num) (by norm_num) (by unfold R13 S10 C_u; norm_num)
  have hoff : ∃ u ∈ Set.Ioo ((10587 : ℝ) / 5000) (10589 / 5000),
      G13 u - p2 = 0 ∧ G13' u ≠ 0 := by
    refine exists_root_of_sign_change_and_deriv_neg (by norm_num)
      (fun u hu => ((hasDerivAt_G13 (by linarith [hu.1])).sub (hasDerivAt_const u p2)).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · have h4 : ((3456409 : ℝ) / 2500000) ^ (4 : ℕ) ≤ (r13 (10587 / 5000)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hra_lo 4
      have h20 : (r13 (10587 / 5000)) ^ (20 : ℕ) ≤ (13825637 / 10000000 : ℝ) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (r13_pos (by norm_num))) hra_hi 20
      have hHpos : 0 < H13 (10587 / 5000) := by unfold H13 N_H C_u; norm_num
      have hnum : 0 < ((3456409 : ℝ) / 2500000) ^ (4 : ℕ) * H13 (10587 / 5000) +
          c0 * (13825637 / 10000000 : ℝ) ^ (20 : ℕ) := by unfold H13 N_H C_u c0; norm_num
      have hc0 : c0 < 0 := by unfold c0; norm_num
      unfold G13; nlinarith
    · have h4 : (r13 (10589 / 5000)) ^ (4 : ℕ) ≤ (13826731 / 10000000 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (r13_pos (by norm_num))) hrb_hi 4
      have h20 : ((1382673 : ℝ) / 1000000) ^ (20 : ℕ) ≤ (r13 (10589 / 5000)) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hrb_lo 20
      have hHpos : 0 < H13 (10589 / 5000) := by unfold H13 N_H C_u; norm_num
      have hnum : (13826731 / 10000000 : ℝ) ^ (4 : ℕ) * H13 (10589 / 5000) +
          c0 * ((1382673 : ℝ) / 1000000) ^ (20 : ℕ) < 0 := by unfold H13 N_H C_u c0; norm_num
      have hc0 : c0 < 0 := by unfold c0; norm_num
      unfold G13; nlinarith
    · intro u hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hfac : 0 < (r13 u) ^ (4 : ℕ) / (21 * u * (C_u u) ^ (3 : ℕ) * R13 u) := by
        have := r13_pos hu0; have := C_u_pos hu0; have := R13_pos hu0; positivity
      have hr_ge : (3456409 : ℝ) / 2500000 ≤ r13 u := le_trans hra_lo (r13_mono (by norm_num) (le_of_lt hu.1))
      have hr16 : ((3456409 : ℝ) / 2500000) ^ (16 : ℕ) ≤ (r13 u) ^ (16 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hr_ge 16
      have hPp := uP_pos_mono hu0 (le_of_lt hu.2)
      have hPn := uP_neg_mono (by norm_num) (le_of_lt hu.1)
      have hQ := uQ_pos_mono (by norm_num) (le_of_lt hu.1)
      have hQnn := uQ_pos_nonneg (by norm_num : (1 : ℝ) < 10587 / 5000)
      have hprod : uQ_pos (10587 / 5000) * ((3456409 : ℝ) / 2500000) ^ (16 : ℕ) ≤ uQ_pos u * (r13 u) ^ (16 : ℕ) :=
        mul_le_mul hQ hr16 (by positivity) (le_trans hQnn hQ)
      have hnum : uP_pos (10589 / 5000) - uP_neg (10587 / 5000) -
          uQ_pos (10587 / 5000) * ((3456409 : ℝ) / 2500000) ^ (16 : ℕ) < 0 := by
        unfold uP_pos uP_neg uQ_pos; norm_num
      unfold G13'; exact mul_neg_of_pos_of_neg hfac (by linarith)
  obtain ⟨u5, hu5, hG5, hGp5⟩ := hoff
  have hu5_1 : 1 < u5 := by linarith [hu5.1]
  have hu5_0 : 0 < u5 := lt_trans zero_lt_one hu5_1
  have hG0_5 : (0 : ℝ) + (r13 u5) ^ (4 : ℕ) * H13 u5 + c0 * (r13 u5) ^ (20 : ℕ) + 0 * (r13 u5) ^ ((20 : ℤ) - K) = 0 := by
    unfold G13 at hG5; linarith
  have hGd5 : HasDerivAt (fun s => (0 : ℝ) + (r13 s) ^ (4 : ℕ) * H13 s + c0 * (r13 s) ^ (20 : ℕ) + 0 * (r13 s) ^ ((20 : ℤ) - K))
      (G13' u5) u5 := by
    have h := (hasDerivAt_G13 hu5_0).sub (hasDerivAt_const u5 p2)
    convert h using 1
    · funext s; unfold G13; simp only [Pi.sub_apply]; ring
    · ring
  have hdet5 := det_ext_curve_ne_zero (K := K) c0 0 0 hu5_1 hG0_5 hGd5 hGp5
  have hF1_5 : F1_ext K c0 0 0 (w13 u5 * t13 u5) (w13 u5 / t13 u5) = 0 := by
    have h := F1_ext_curve_eq (K := K) c0 0 0 hu5_0; rw [hG0_5] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu5_0)))
  -- Diagonal root on (1, 27/25): D5(z) = 2 z^21 + c0 z^16 + 2 p1
  have hdiag : ∃ z ∈ Set.Ioo (1 : ℝ) (27 / 25), 2 * z ^ (21 : ℕ) + c0 * z ^ (16 : ℕ) + 2 * p1 = 0 := by
    have hcont : ContinuousOn (fun z : ℝ => 2 * z ^ (21 : ℕ) + c0 * z ^ (16 : ℕ) + 2 * p1) (Set.Icc 1 (27 / 25)) :=
      (by fun_prop : Continuous _).continuousOn
    exact intermediate_value_Ioo (by norm_num) hcont ⟨by unfold c0 p1; norm_num, by unfold c0 p1; norm_num⟩
  obtain ⟨z5, hz5, hD5⟩ := hdiag
  have hz5_pos : 0 < z5 := by linarith [hz5.1]
  set w5 : ℝ := z5 ^ ((1 : ℝ) / 4)
  have hw5_pos : 0 < w5 := Real.rpow_pos_of_pos hz5_pos _
  have hw5_4 : w5 ^ (4 : ℤ) = z5 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact rpow_one_div_pow_self (le_of_lt hz5_pos) (by norm_num)
  have hm20 : w5 ^ (20 : ℤ) = z5 ^ (5 : ℕ) := by
    rw [show (20 : ℤ) = 4 * ((5 : ℕ) : ℤ) by rfl, zpow_mul, hw5_4, zpow_natCast]
  have hm64 : w5 ^ (-87 : ℤ) * w5 ^ (23 : ℤ) = z5 ^ (-16 : ℤ) := by
    rw [← zpow_add₀ (ne_of_gt hw5_pos), show (-87 : ℤ) + 23 = 4 * (-16) by norm_num, zpow_mul, hw5_4]
  have hF1_d : F1_ext K c0 0 0 w5 w5 = 0 := by
    have hmul : z5 ^ (16 : ℕ) * F1_ext K c0 0 0 w5 w5 = 2 * z5 ^ (21 : ℕ) + c0 * z5 ^ (16 : ℕ) + 2 * p1 := by
      unfold F1_ext; rw [hm20, hm64, show w5 ^ (23 : ℤ) * w5 ^ (-87 : ℤ) = z5 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]
      have hi : z5 ^ (16 : ℕ) * z5 ^ (-16 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hz5_pos)]; simp
      calc z5 ^ (16 : ℕ) * (c0 + z5 ^ (5 : ℕ) + z5 ^ (5 : ℕ) + p1 * (z5 ^ (-16 : ℤ) + z5 ^ (-16 : ℤ)) + _ + _)
          = 2 * z5 ^ (21 : ℕ) + c0 * z5 ^ (16 : ℕ) + 2 * p1 * (z5 ^ (16 : ℕ) * z5 ^ (-16 : ℤ)) := by ring
        _ = 2 * z5 ^ (21 : ℕ) + c0 * z5 ^ (16 : ℕ) + 2 * p1 := by rw [hi, mul_one]
    rw [hD5] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 16 (ne_of_gt hz5_pos))
  have hdet_d : L11_ext K 0 0 w5 w5 * L22 w5 w5 - L12_ext K 0 0 w5 w5 * L21 w5 w5 ≠ 0 := by
    refine det_ne_zero_of_sym_diag
      (by unfold L11_ext L12_ext; rw [hm64, show w5 ^ (23 : ℤ) * w5 ^ (-87 : ℤ) = z5 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring)
      (by unfold L21 L22; rw [hm64, show w5 ^ (23 : ℤ) * w5 ^ (-87 : ℤ) = z5 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring) ?_ ?_
    · have heq : L11_ext K 0 0 w5 w5 = 20 * z5 ^ (5 : ℕ) + (64 * 5016667 / 5000000 : ℝ) * z5 ^ (-16 : ℤ) := by
        unfold L11_ext p1; rw [hm20, hm64, show w5 ^ (23 : ℤ) * w5 ^ (-87 : ℤ) = z5 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring
      rw [heq]; exact ne_of_gt (by positivity)
    · have hmul : z5 ^ (16 : ℕ) * L21 w5 w5 = 20 * (z5 ^ (21 : ℕ) - 11 / 2) := by
        unfold L21; rw [hm20, hm64, show w5 ^ (23 : ℤ) * w5 ^ (-87 : ℤ) = z5 ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]
        have hi : z5 ^ (16 : ℕ) * z5 ^ (-16 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hz5_pos)]; simp
        calc z5 ^ (16 : ℕ) * (20 * z5 ^ (5 : ℕ) + (-87 * z5 ^ (-16 : ℤ) - 23 * z5 ^ (-16 : ℤ)))
            = 20 * z5 ^ (21 : ℕ) - 110 * (z5 ^ (16 : ℕ) * z5 ^ (-16 : ℤ)) := by ring
          _ = 20 * (z5 ^ (21 : ℕ) - 11 / 2) := by rw [hi]; ring
      have h21 : z5 ^ (21 : ℕ) < (27 / 25 : ℝ) ^ (21 : ℕ) := pow_lt_pow_left₀ hz5.2 (le_of_lt hz5_pos) (by norm_num)
      have hnum : (27 / 25 : ℝ) ^ (21 : ℕ) < 11 / 2 := by norm_num
      intro h0; rw [h0, mul_zero] at hmul; linarith
  let roots : Fin 3 → (Fin 2 → ℝ) :=
    ![![w13 u5 / t13 u5, w13 u5 * t13 u5], ![w5, w5], ![w13 u5 * t13 u5, w13 u5 / t13 u5]]
  have ht2_gt1 : 1 < (t13 u5) ^ (2 : ℕ) :=
    one_lt_pow₀ (by unfold t13; exact Real.one_lt_rpow hu5_1 (by norm_num)) (by norm_num)
  have hrat_hi : (w13 u5 * t13 u5) / (w13 u5 / t13 u5) = (t13 u5) ^ (2 : ℕ) := by
    field_simp [ne_of_gt (w13_pos hu5_0), ne_of_gt (t13_pos hu5_0)]
  have hrat_lo : (w13 u5 / t13 u5) / (w13 u5 * t13 u5) = ((t13 u5) ^ (2 : ℕ))⁻¹ := by
    field_simp [ne_of_gt (w13_pos hu5_0), ne_of_gt (t13_pos hu5_0)]
  refine ⟨roots, ?_, ?_⟩
  · have hmono : StrictMono (fun i : Fin 3 => roots i 0 / roots i 1) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
      · change (w13 u5 / t13 u5) / (w13 u5 * t13 u5) < w5 / w5
        rw [hrat_lo, div_self (ne_of_gt hw5_pos)]; exact inv_lt_one_of_one_lt₀ ht2_gt1
      · change w5 / w5 < (w13 u5 * t13 u5) / (w13 u5 / t13 u5)
        rw [hrat_hi, div_self (ne_of_gt hw5_pos)]; exact ht2_gt1
    intro a b hab; exact hmono.injective (by simp only [hab])
  · intro q; fin_cases q
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨2, by omega⟩) ![w13 u5 / t13 u5, w13 u5 * t13 u5]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨2, by omega⟩ c0 0 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        (w13 u5 / t13 u5) (w13 u5 * t13 u5)
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (div_pos (w13_pos hu5_0) (t13_pos hu5_0))
        (mul_pos (w13_pos hu5_0) (t13_pos hu5_0))
        (by rw [he0, F1_ext_swap, hF1_5]) (by rw [he1, F2_swap, F2_curve_eq_zero hu5_0, neg_zero])
        (by rw [hl11, hl12, hl21, hl22, det_ext_swap]; exact hdet5)
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨2, by omega⟩) ![w5, w5]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨2, by omega⟩ c0 0 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) w5 w5
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hw5_pos hw5_pos
        (by rw [he0, hF1_d]) (by rw [he1]; unfold F2; ring)
        (by rw [hl11, hl12, hl21, hl22]; exact hdet_d)
    · change IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨2, by omega⟩) ![w13 u5 * t13 u5, w13 u5 / t13 u5]
      obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨2, by omega⟩ c0 0 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        (w13 u5 * t13 u5) (w13 u5 / t13 u5)
      exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (mul_pos (w13_pos hu5_0) (t13_pos hu5_0))
        (div_pos (w13_pos hu5_0) (t13_pos hu5_0))
        (by rw [he0, hF1_5]) (by rw [he1, F2_curve_eq_zero hu5_0])
        (by rw [hl11, hl12, hl21, hl22]; exact hdet5)

/-- **Floor 3 (`6` monomials):** directly reuses `hasLaurent_B23_13` (`WitnessB23.lean`) for 13 roots! -/
lemma floor3_roots {K : ℕ} (hK : 41 ≤ K) (p3 : ℝ) :
    ∃ roots : Fin 13 → (Fin 2 → ℝ),
      Function.Injective roots ∧
      ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨3, by omega⟩) (roots q) := by
  -- Directly match towerPrefixSys ... 3 to sysB23!
  obtain ⟨u1, hu1, hG1, hD1⟩ := offdiag_root1
  obtain ⟨u2, hu2, hG2, hD2⟩ := offdiag_root2
  obtain ⟨u3, hu3, hG3, hD3⟩ := offdiag_root3
  obtain ⟨u4, hu4, hG4, hD4⟩ := offdiag_root4
  obtain ⟨u5, hu5, hG5, hD5⟩ := offdiag_root5
  obtain ⟨u6, hu6, hG6, hD6⟩ := offdiag_root6
  obtain ⟨wd, hwd0, hFd1, hFd2, hDd⟩ := diag_root
  have hbridge : ∀ {x y : ℝ}, 0 < x → 0 < y → F1 x y = 0 → F2 x y = 0 →
      L11 x y * L22 x y - L12 x y * L21 x y ≠ 0 →
      IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨3, by omega⟩) ![x, y] := by
    intro x y hx hy h1 h2 hd
    obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK p3 ⟨3, by omega⟩ c0 p2 0
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) x y
    have hF1e : F1_ext K c0 p2 0 x y = F1 x y := by unfold F1_ext F1; ring
    have hL11e : L11_ext K p2 0 x y = L11 x y := by unfold L11_ext L11; ring
    have hL12e : L12_ext K p2 0 x y = L12 x y := by unfold L12_ext L12; ring
    exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hx hy
      (by rw [he0, hF1e, h1]) (by rw [he1, h2]) (by rw [hl11, hl12, hl21, hl22, hL11e, hL12e]; exact hd)
  -- Assemble all 13 roots using the exact ordering of WitnessB23!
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
  let roots : Fin 13 → (Fin 2 → ℝ) :=
    ![![w13 u6 / t13 u6, w13 u6 * t13 u6],
      ![w13 u5 / t13 u5, w13 u5 * t13 u5],
      ![w13 u4 / t13 u4, w13 u4 * t13 u4],
      ![w13 u3 / t13 u3, w13 u3 * t13 u3],
      ![w13 u2 / t13 u2, w13 u2 * t13 u2],
      ![w13 u1 / t13 u1, w13 u1 * t13 u1],
      ![wd, wd],
      ![w13 u1 * t13 u1, w13 u1 / t13 u1],
      ![w13 u2 * t13 u2, w13 u2 / t13 u2],
      ![w13 u3 * t13 u3, w13 u3 / t13 u3],
      ![w13 u4 * t13 u4, w13 u4 / t13 u4],
      ![w13 u5 * t13 u5, w13 u5 / t13 u5],
      ![w13 u6 * t13 u6, w13 u6 / t13 u6]]
  have ht2_mono : ∀ {a b : ℝ}, 0 < a → a < b → (t13 a) ^ (2 : ℕ) < (t13 b) ^ (2 : ℕ) := fun ha hab =>
    pow_lt_pow_left₀ (Real.rpow_lt_rpow (le_of_lt ha) hab (by norm_num)) (le_of_lt (t13_pos ha)) (by norm_num)
  have ht2_gt1 : ∀ {u : ℝ}, 1 < u → 1 < (t13 u) ^ (2 : ℕ) := fun hu =>
    one_lt_pow₀ (by unfold t13; exact Real.one_lt_rpow hu (by norm_num)) (by norm_num)
  have hrat_hi : ∀ {u : ℝ}, 0 < u → (w13 u * t13 u) / (w13 u / t13 u) = (t13 u) ^ (2 : ℕ) := fun hu => by
    field_simp [ne_of_gt (w13_pos hu), ne_of_gt (t13_pos hu)]
  have hrat_lo : ∀ {u : ℝ}, 0 < u → (w13 u / t13 u) / (w13 u * t13 u) = ((t13 u) ^ (2 : ℕ))⁻¹ := fun hu => by
    field_simp [ne_of_gt (w13_pos hu), ne_of_gt (t13_pos hu)]
  refine ⟨roots, ?_, ?_⟩
  · have hmono : StrictMono (fun i : Fin 13 => roots i 0 / roots i 1) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
      · change (w13 u6 / t13 u6) / (w13 u6 * t13 u6) < (w13 u5 / t13 u5) / (w13 u5 * t13 u5)
        rw [hrat_lo (lt_trans zero_lt_one hu6_1), hrat_lo (lt_trans zero_lt_one hu5_1)]
        exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu5_1)) 2) (ht2_mono (lt_trans zero_lt_one hu5_1) h56)
      · change (w13 u5 / t13 u5) / (w13 u5 * t13 u5) < (w13 u4 / t13 u4) / (w13 u4 * t13 u4)
        rw [hrat_lo (lt_trans zero_lt_one hu5_1), hrat_lo (lt_trans zero_lt_one hu4_1)]
        exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu4_1)) 2) (ht2_mono (lt_trans zero_lt_one hu4_1) h45)
      · change (w13 u4 / t13 u4) / (w13 u4 * t13 u4) < (w13 u3 / t13 u3) / (w13 u3 * t13 u3)
        rw [hrat_lo (lt_trans zero_lt_one hu4_1), hrat_lo (lt_trans zero_lt_one hu3_1)]
        exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu3_1)) 2) (ht2_mono (lt_trans zero_lt_one hu3_1) h34)
      · change (w13 u3 / t13 u3) / (w13 u3 * t13 u3) < (w13 u2 / t13 u2) / (w13 u2 * t13 u2)
        rw [hrat_lo (lt_trans zero_lt_one hu3_1), hrat_lo (lt_trans zero_lt_one hu2_1)]
        exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu2_1)) 2) (ht2_mono (lt_trans zero_lt_one hu2_1) h23)
      · change (w13 u2 / t13 u2) / (w13 u2 * t13 u2) < (w13 u1 / t13 u1) / (w13 u1 * t13 u1)
        rw [hrat_lo (lt_trans zero_lt_one hu2_1), hrat_lo (lt_trans zero_lt_one hu1_1)]
        exact inv_strictAnti₀ (pow_pos (t13_pos (lt_trans zero_lt_one hu1_1)) 2) (ht2_mono (lt_trans zero_lt_one hu1_1) h12)
      · change (w13 u1 / t13 u1) / (w13 u1 * t13 u1) < wd / wd
        rw [hrat_lo (lt_trans zero_lt_one hu1_1), div_self (ne_of_gt hwd0)]
        exact inv_lt_one_of_one_lt₀ (ht2_gt1 hu1_1)
      · change wd / wd < (w13 u1 * t13 u1) / (w13 u1 / t13 u1)
        rw [hrat_hi (lt_trans zero_lt_one hu1_1), div_self (ne_of_gt hwd0)]
        exact ht2_gt1 hu1_1
      · change (w13 u1 * t13 u1) / (w13 u1 / t13 u1) < (w13 u2 * t13 u2) / (w13 u2 / t13 u2)
        rw [hrat_hi (lt_trans zero_lt_one hu1_1), hrat_hi (lt_trans zero_lt_one hu2_1)]
        exact ht2_mono (lt_trans zero_lt_one hu1_1) h12
      · change (w13 u2 * t13 u2) / (w13 u2 / t13 u2) < (w13 u3 * t13 u3) / (w13 u3 / t13 u3)
        rw [hrat_hi (lt_trans zero_lt_one hu2_1), hrat_hi (lt_trans zero_lt_one hu3_1)]
        exact ht2_mono (lt_trans zero_lt_one hu2_1) h23
      · change (w13 u3 * t13 u3) / (w13 u3 / t13 u3) < (w13 u4 * t13 u4) / (w13 u4 / t13 u4)
        rw [hrat_hi (lt_trans zero_lt_one hu3_1), hrat_hi (lt_trans zero_lt_one hu4_1)]
        exact ht2_mono (lt_trans zero_lt_one hu3_1) h34
      · change (w13 u4 * t13 u4) / (w13 u4 / t13 u4) < (w13 u5 * t13 u5) / (w13 u5 / t13 u5)
        rw [hrat_hi (lt_trans zero_lt_one hu4_1), hrat_hi (lt_trans zero_lt_one hu5_1)]
        exact ht2_mono (lt_trans zero_lt_one hu4_1) h45
      · change (w13 u5 * t13 u5) / (w13 u5 / t13 u5) < (w13 u6 * t13 u6) / (w13 u6 / t13 u6)
        rw [hrat_hi (lt_trans zero_lt_one hu5_1), hrat_hi (lt_trans zero_lt_one hu6_1)]
        exact ht2_mono (lt_trans zero_lt_one hu5_1) h56
    intro a b hab; exact hmono.injective (by simp only [hab])
  · have mk_pair : ∀ {u : ℝ}, 1 < u → G13 u = 0 →
        (L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
         L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0) →
        IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨3, by omega⟩) ![w13 u * t13 u, w13 u / t13 u] ∧
        IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨3, by omega⟩) ![w13 u / t13 u, w13 u * t13 u] := by
      intro u hu hG hD
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hF1 : F1 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
        have h := F1_curve_eq hu0; rw [hG] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu0)))
      have hF2 := F2_curve_eq_zero hu0
      exact ⟨hbridge (mul_pos (w13_pos hu0) (t13_pos hu0)) (div_pos (w13_pos hu0) (t13_pos hu0)) hF1 hF2 hD,
        hbridge (div_pos (w13_pos hu0) (t13_pos hu0)) (mul_pos (w13_pos hu0) (t13_pos hu0))
          (by rw [F1_swap]; exact hF1) (by rw [F2_swap, hF2, neg_zero]) (by rw [det_swap]; exact hD)⟩
    have hp1 := mk_pair hu1_1 hG1 hD1
    have hp2 := mk_pair hu2_1 hG2 hD2
    have hp3 := mk_pair hu3_1 hG3 hD3
    have hp4 := mk_pair hu4_1 hG4 hD4
    have hp5 := mk_pair hu5_1 hG5 hD5
    have hp6 := mk_pair hu6_1 hG6 hD6
    have hpd := hbridge hwd0 hwd0 hFd1 hFd2 hDd
    intro q; fin_cases q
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

/-! ## Section 3: Origin-Spike `+3`-Root Theorem (`B(2, 4) ≥ 16 > 15` & `B(3, 4) ≥ 36 > 35`) -/

/-- Diagonal polynomial of `WitnessB23` in `z = w⁴`. -/
noncomputable def P_diag (z : ℝ) : ℝ :=
  2 * z ^ (25 : ℕ) + c0 * z ^ (20 : ℕ) + 2 * p1 * z ^ (4 : ℕ) + p2

noncomputable def P_diag' (z : ℝ) : ℝ :=
  50 * z ^ (24 : ℕ) + 20 * c0 * z ^ (19 : ℕ) + 8 * p1 * z ^ (3 : ℕ)

lemma hasDerivAt_P_diag (z : ℝ) : HasDerivAt P_diag (P_diag' z) z := by
  have h1 := (hasDerivAt_pow 25 z).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_pow 20 z).const_mul c0
  have h3 := (hasDerivAt_pow 4 z).const_mul (2 * p1)
  have h4 := hasDerivAt_const z p2
  convert ((h1.add h2).add h3).add h4 using 1
  · funext s; unfold P_diag; simp only [Pi.add_apply]
  · unfold P_diag'; ring

lemma P_diag'_pos_on {z : ℝ} (hz : (105 : ℝ) / 100 ≤ z) : 20 < P_diag' z := by
  unfold P_diag' c0 p1
  have hz3 : (105 / 100 : ℝ) ^ (3 : ℕ) ≤ z ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hz 3
  have hz5 : (105 / 100 : ℝ) ^ (5 : ℕ) ≤ z ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hz 5
  have hz16 : (105 / 100 : ℝ) ^ (16 : ℕ) ≤ z ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) hz 16
  have hfac : 50 * z ^ (24 : ℕ) + 20 * (-(872683 : ℝ) / 400000) * z ^ (19 : ℕ) +
      8 * (-(5016667 : ℝ) / 5000000) * z ^ (3 : ℕ) =
      z ^ (3 : ℕ) * (z ^ (16 : ℕ) * (50 * z ^ (5 : ℕ) - 872683 / 20000) - 8 * 5016667 / 5000000) := by ring
  rw [hfac]
  have h1 : (20 : ℝ) < 50 * (105 / 100 : ℝ) ^ (5 : ℕ) - 872683 / 20000 := by norm_num
  have h2 : (2 : ℝ) < (105 / 100 : ℝ) ^ (16 : ℕ) := by norm_num
  have h3 : (1 : ℝ) < (105 / 100 : ℝ) ^ (3 : ℕ) := by norm_num
  have h4 : (20 : ℝ) < 50 * z ^ (5 : ℕ) - 872683 / 20000 := by linarith
  have h5 : (40 : ℝ) < z ^ (16 : ℕ) * (50 * z ^ (5 : ℕ) - 872683 / 20000) := by nlinarith
  have h6 : (31 : ℝ) < z ^ (16 : ℕ) * (50 * z ^ (5 : ℕ) - 872683 / 20000) - 8 * 5016667 / 5000000 := by linarith
  nlinarith

lemma r13_one_bounds : (105 : ℝ) / 100 < r13 1 ∧ r13 1 < 203281 / 187431 := by
  have hR1 : R13 1 = 11 / 2 := by unfold R13 S10 C_u; norm_num
  constructor
  · exact rpow_gt_of_pow_lt (le_of_lt (R13_pos zero_lt_one)) (by norm_num) (by norm_num) (by rw [hR1]; norm_num)
  · exact rpow_lt_of_pow_gt (le_of_lt (R13_pos zero_lt_one)) (by norm_num) (by norm_num) (by rw [hR1]; norm_num)

/-- Key exact identity `G13 1 = P_diag (r13 1) < 0` (proving `G13 1 < 0` with ZERO big fractions!). -/
lemma G13_one_eq_P_diag : G13 1 = P_diag (r13 1) := by
  have hR1 : R13 1 = 11 / 2 := by unfold R13 S10 C_u; norm_num
  have hr21 : (r13 1) ^ (21 : ℕ) = 11 / 2 := by
    have h := rpow_one_div_pow_self (le_of_lt (R13_pos zero_lt_one)) (show (21 : ℕ) ≠ 0 by norm_num)
    simpa [r13, hR1] using h
  have hH1 : H13 1 = 11 + 2 * p1 := by unfold H13 N_H C_u p1; norm_num
  unfold G13 P_diag
  rw [hH1]
  have h25 : 2 * (r13 1) ^ (25 : ℕ) = 11 * (r13 1) ^ (4 : ℕ) := by
    have : (r13 1) ^ (25 : ℕ) = (r13 1) ^ (21 : ℕ) * (r13 1) ^ (4 : ℕ) := by rw [← pow_add]
    rw [this, hr21]; ring
  linarith

lemma G13_one_neg : G13 1 < 0 := by
  rw [G13_one_eq_P_diag]
  have h1 := r13_one_bounds
  have hP_lo : P_diag ((203281 : ℝ) / 187431) < 0 := by unfold P_diag c0 p1 p2; norm_num
  have hmono : StrictMonoOn P_diag (Set.Icc ((105 : ℝ) / 100) (3 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z _ => (hasDerivAt_P_diag z).continuousAt.continuousWithinAt)
      (fun z hz => by
        rw [(hasDerivAt_P_diag z).deriv]
        have hz' : z ∈ Set.Ioo ((105 : ℝ) / 100) (3 / 2) := by simpa [interior_Icc] using hz
        linarith [P_diag'_pos_on (le_of_lt hz'.1)])
  have hlt : P_diag (r13 1) < P_diag ((203281 : ℝ) / 187431) :=
    hmono ⟨le_of_lt h1.1, by linarith [h1.2]⟩ ⟨by norm_num, by norm_num⟩ h1.2
  linarith

/-- Helper: `r13` quadratic upper bound near `u = 1` and linear lower bound on `r13'(u)` on `(1, 2]`. -/
lemma r13_local_bounds :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ 0 < C_hi ∧
      ∀ u ∈ Set.Icc (1 : ℝ) 2,
        C_lo * (u - 1) ≤ R13' u / (21 * R13 u) ∧
        r13 u / r13 1 - 1 ≤ C_hi * (u - 1) ^ (2 : ℕ) := by
  -- On [1, 2]: uN_Rp(u) = 2(u-1/u) + ... + 9(u^11-u^-11) satisfies
  --   2*(u-1) ≤ uN_Rp(u) ≤ 100000 * (u - 1) (since u^k - u^-k = (u - 1) * (u^(k-1) + ... + u^-k)!)
  --   C_u(u) ∈ [2, 5/2], R13(u) ∈ [11/2, 20000], r13(u) ∈ [1, 3]!
  have huN_lo : ∀ u ∈ Set.Icc (1 : ℝ) 2, 2 * (u - 1) ≤ uN_Rp u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hge1 : ∀ k : ℕ, 0 ≤ u ^ (k : ℤ) - u ^ (-(k : ℤ)) := fun k => by
      simp only [zpow_neg, zpow_natCast]
      have h1 : 1 ≤ u ^ k := one_le_pow₀ hu.1
      have h2 : (u ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have h1 : u - 1 ≤ u ^ (1 : ℤ) - u ^ (-1 : ℤ) := by
      simp only [zpow_one, zpow_neg]
      have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
      linarith
    unfold uN_Rp
    have h3 : 0 ≤ u ^ (3 : ℤ) - u ^ (-3 : ℤ) := by simpa using hge1 3
    have h5 : 0 ≤ u ^ (5 : ℤ) - u ^ (-5 : ℤ) := by simpa using hge1 5
    have h7 : 0 ≤ u ^ (7 : ℤ) - u ^ (-7 : ℤ) := by simpa using hge1 7
    have h9 : 0 ≤ u ^ (9 : ℤ) - u ^ (-9 : ℤ) := by simpa using hge1 9
    have h11 : 0 ≤ u ^ (11 : ℤ) - u ^ (-11 : ℤ) := by simpa using hge1 11
    linarith
  have huN_hi : ∀ u ∈ Set.Icc (1 : ℝ) 2, uN_Rp u ≤ 600000 * (u - 1) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hdiff : ∀ k : ℕ, u ^ (k : ℤ) - u ^ (-(k : ℤ)) ≤ (2 * (k : ℝ)) * (2 : ℝ) ^ k * (u - 1) := by
      intro k
      have hk1 : u ^ k - 1 ≤ (k : ℝ) * (2 : ℝ) ^ k * (u - 1) := by
        induction k with
        | zero => simp
        | succ m ih =>
          have hm : u ^ (m + 1) - 1 = u * (u ^ m - 1) + (u - 1) := by ring
          rw [hm]
          have h1 : u * (u ^ m - 1) ≤ 2 * ((m : ℝ) * (2 : ℝ) ^ m * (u - 1)) := by
            have hnn : 0 ≤ u ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ hu.1)
            nlinarith [hu.2, ih]
          have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
          have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
          have h4 : u - 1 ≤ (2 : ℝ) ^ (m + 1) * (u - 1) := by nlinarith [hu.1, h3]
          have h5 : (((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (m + 1) * (u - 1) =
              2 * ((m : ℝ) * (2 : ℝ) ^ m * (u - 1)) + (2 : ℝ) ^ (m + 1) * (u - 1) := by
            push_cast; rw [h2]; ring
          linarith
      have hk2 : 1 - (u ^ k)⁻¹ ≤ u ^ k - 1 := by
        have h1 : 1 ≤ u ^ k := one_le_pow₀ hu.1
        have h2 : 0 < u ^ k := by linarith
        have hid : (u ^ k - 1) - (1 - (u ^ k)⁻¹) = (u ^ k - 1) ^ (2 : ℕ) / u ^ k := by
          field_simp [ne_of_gt h2]
        have hnn : 0 ≤ (u ^ k - 1) ^ (2 : ℕ) / u ^ k := div_nonneg (sq_nonneg _) (le_of_lt h2)
        linarith
      simp only [zpow_neg, zpow_natCast]; linarith
    have h1 : u ^ (1 : ℤ) - u ^ (-1 : ℤ) ≤ 4 * (u - 1) := by
      have := hdiff 1; push_cast at this; linarith
    have h3 : u ^ (3 : ℤ) - u ^ (-3 : ℤ) ≤ 48 * (u - 1) := by
      have := hdiff 3; push_cast at this; linarith
    have h5 : u ^ (5 : ℤ) - u ^ (-5 : ℤ) ≤ 320 * (u - 1) := by
      have := hdiff 5; push_cast at this; linarith
    have h7 : u ^ (7 : ℤ) - u ^ (-7 : ℤ) ≤ 1792 * (u - 1) := by
      have := hdiff 7; push_cast at this; linarith
    have h9 : u ^ (9 : ℤ) - u ^ (-9 : ℤ) ≤ 9216 * (u - 1) := by
      have := hdiff 9; push_cast at this; linarith
    have h11 : u ^ (11 : ℤ) - u ^ (-11 : ℤ) ≤ 45056 * (u - 1) := by
      have := hdiff 11; push_cast at this; linarith
    unfold uN_Rp
    simp only [zpow_neg, zpow_one] at h1 h3 h5 h7 h9 h11 ⊢
    linarith [hu.1]
  have hR_le : ∀ u ∈ Set.Icc (1 : ℝ) 2, R13 u ≤ 2000 := by
    intro u hu
    have hS : S10 u ≤ 4000 := by
      unfold S10
      have hp : ∀ k : ℕ, u ^ (k : ℤ) + u ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ k + 1 := fun k => by
        simp only [zpow_neg, zpow_natCast]
        have h1 : u ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 k
        have h2 : (u ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu.1)
        linarith
      have h2 : u ^ (2 : ℤ) + u ^ (-2 : ℤ) ≤ 5 := by have := hp 2; push_cast at this; linarith
      have h4 : u ^ (4 : ℤ) + u ^ (-4 : ℤ) ≤ 17 := by have := hp 4; push_cast at this; linarith
      have h6 : u ^ (6 : ℤ) + u ^ (-6 : ℤ) ≤ 65 := by have := hp 6; push_cast at this; linarith
      have h8 : u ^ (8 : ℤ) + u ^ (-8 : ℤ) ≤ 257 := by have := hp 8; push_cast at this; linarith
      have h10 : u ^ (10 : ℤ) + u ^ (-10 : ℤ) ≤ 1025 := by have := hp 10; push_cast at this; linarith
      linarith
    have hC : 2 ≤ C_u u := by
      unfold C_u
      have hu0 : 0 < u := by linarith [hu.1]
      have : (u - 1) ^ (2 : ℕ) / u = u + u⁻¹ - 2 := by field_simp [ne_of_gt hu0]; ring
      have hnn : 0 ≤ (u - 1) ^ (2 : ℕ) / u := div_nonneg (sq_nonneg _) (le_of_lt hu0)
      linarith
    unfold R13; rw [div_le_iff₀ (by linarith)]; linarith
  have hC_le : ∀ u ∈ Set.Icc (1 : ℝ) 2, C_u u ≤ 3 := by
    intro u hu
    unfold C_u
    have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.1
    linarith [hu.2]
  have hR_ge : ∀ u ∈ Set.Icc (1 : ℝ) 2, 1 ≤ R13 u := by
    intro u hu
    have h1 : R13 1 ≤ R13 u := by
      have hmono : MonotoneOn R13 (Set.Icc 1 2) := monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (fun x hx => (hasDerivAt_R13 (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx' : x ∈ Set.Ioo (1 : ℝ) 2 := by simpa [interior_Icc] using hx
          exact (hasDerivAt_R13 (by linarith [hx'.1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' : x ∈ Set.Ioo (1 : ℝ) 2 := by simpa [interior_Icc] using hx
          have hx0 : 0 < x := by linarith [hx'.1]
          rw [(hasDerivAt_R13 hx0).deriv]
          unfold R13'
          have hC0 : 0 < C_u x := C_u_pos hx0
          exact div_nonneg (by linarith [huN_lo x ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩, hx'.1]) (by positivity))
      exact hmono ⟨le_rfl, by norm_num⟩ hu hu.1
    have hR1 : R13 1 = 11 / 2 := by unfold R13 S10 C_u; norm_num
    linarith
  have hr_le : ∀ u ∈ Set.Icc (1 : ℝ) 2, r13 u ≤ 2 := by
    intro u hu
    exact rpow_le_of_pow_ge (le_of_lt (R13_pos (by linarith [hu.1]))) (by norm_num) (by norm_num)
      (le_trans (hR_le u hu) (by norm_num))
  -- Now C_lo = 1 / 400000, C_hi = 200000!
  refine ⟨1 / 400000, 200000, by norm_num, by norm_num, fun u hu => ⟨?_, ?_⟩⟩
  · have hu0 : 0 < u := by linarith [hu.1]
    have hC0 : 0 < C_u u := C_u_pos hu0
    have hR0 : 0 < R13 u := R13_pos hu0
    have hden_le : u * (C_u u) ^ (2 : ℕ) * (21 * R13 u) ≤ 2 * 9 * (21 * 2000) := by
      have h1 : (C_u u) ^ (2 : ℕ) ≤ 9 := by nlinarith [hC_le u hu]
      have h2 : u * (C_u u) ^ (2 : ℕ) ≤ 2 * 9 := by nlinarith [hu.2]
      have h3 : 21 * R13 u ≤ 21 * 2000 := by linarith [hR_le u hu]
      nlinarith
    have hden_pos : 0 < u * (C_u u) ^ (2 : ℕ) * (21 * R13 u) := by positivity
    unfold R13'
    rw [div_div, le_div_iff₀ hden_pos]
    have hlo := huN_lo u hu
    nlinarith [hu.1]
  · -- By MVT on r13 over [1, u]: r13(u) - r13(1) = r13'(ξ) * (u - 1) ≤ (r13(ξ) * R13'(ξ)/(21 R13(ξ))) * (u - 1)
    by_cases heq : u = 1
    · rw [heq, div_self (ne_of_gt (r13_pos zero_lt_one))]; norm_num
    · have hgt : 1 < u := lt_of_le_of_ne hu.1 (Ne.symm heq)
      have hr_d : ∀ x ∈ Set.Ioo (1 : ℝ) u, HasDerivAt r13 (r13 x * (R13' x / (21 * R13 x))) x := fun x hx => by
        have hx0 : 0 < x := by linarith [hx.1]
        have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt (R13_pos hx0)))).comp x (hasDerivAt_R13 hx0)
        have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 21)) ∘ R13) = r13 := rfl
        rw [hfun] at h; convert h using 1; unfold r13; rw [Real.rpow_sub (R13_pos hx0), Real.rpow_one]; ring
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope r13 (fun x => r13 x * (R13' x / (21 * R13 x))) hgt
        (fun x hx => (by
          have hx0 : 0 < x := by linarith [hx.1]
          have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt (R13_pos hx0)))).comp x (hasDerivAt_R13 hx0)
          exact h.continuousAt.continuousWithinAt)) hr_d
      have hξ_mem : ξ ∈ Set.Icc (1 : ℝ) 2 := ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) hu.2⟩
      have hξ0 : 0 < ξ := by linarith [hξ.1]
      have hC_ge : 2 ≤ C_u ξ := by
        unfold C_u
        have : (ξ - 1) ^ (2 : ℕ) / ξ = ξ + ξ⁻¹ - 2 := by field_simp [ne_of_gt hξ0]; ring
        have hnn : 0 ≤ (ξ - 1) ^ (2 : ℕ) / ξ := div_nonneg (sq_nonneg _) (le_of_lt hξ0)
        linarith
      have hRp_le : R13' ξ / (21 * R13 ξ) ≤ 8000 * (u - 1) := by
        unfold R13'
        have hden : 4 * 21 ≤ ξ * (C_u ξ) ^ (2 : ℕ) * (21 * R13 ξ) := by
          have h1 : 4 ≤ (C_u ξ) ^ (2 : ℕ) := by nlinarith
          have h2 : 4 ≤ ξ * (C_u ξ) ^ (2 : ℕ) := by nlinarith [hξ.1]
          have h3 : 21 ≤ 21 * R13 ξ := by linarith [hR_ge ξ hξ_mem]
          nlinarith
        rw [div_div, div_le_iff₀ (by linarith)]
        have hhi := huN_hi ξ hξ_mem
        nlinarith [hξ.2, hξ.1]
      have hr_diff : r13 u - r13 1 = r13 ξ * (R13' ξ / (21 * R13 ξ)) * (u - 1) := by
        have hne : u - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hmul := congrArg (· * (u - 1)) hmv
        rw [div_mul_cancel₀ _ hne] at hmul; exact hmul.symm
      have hr1_ge : 1 ≤ r13 1 := by linarith [r13_one_bounds.1]
      have hr1_pos : 0 < r13 1 := by linarith
      rw [div_sub_one (ne_of_gt hr1_pos), div_le_iff₀ hr1_pos, hr_diff]
      have hprod : r13 ξ * (R13' ξ / (21 * R13 ξ)) ≤ 2 * (8000 * (u - 1)) :=
        mul_le_mul (hr_le ξ hξ_mem) hRp_le (div_nonneg (div_nonneg (by linarith [huN_lo ξ hξ_mem, hξ.1])
          (by have := C_u_pos hξ0; positivity)) (by have := R13_pos hξ0; positivity)) (by norm_num)
      nlinarith [sq_nonneg (u - 1), hgt]

private lemma continuousAt_b23_zpow {u : ℝ} (hu : 0 < u) (k : ℤ) :
    ContinuousAt (fun t : ℝ => t ^ k) u :=
  continuousAt_zpow₀ u k (Or.inl (ne_of_gt hu))

private lemma continuousAt_b23_sym_add {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ContinuousAt (fun t : ℝ => t ^ (k : ℤ) + t ^ (-(k : ℤ))) u :=
  (continuousAt_b23_zpow hu k).add (continuousAt_b23_zpow hu (-k))

private lemma continuousAt_b23_sym_sub {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ContinuousAt (fun t : ℝ => t ^ (k : ℤ) - t ^ (-(k : ℤ))) u :=
  (continuousAt_b23_zpow hu k).sub (continuousAt_b23_zpow hu (-k))

private lemma continuousAt_b23_C_u {u : ℝ} (hu : 0 < u) : ContinuousAt C_u u :=
  continuousAt_id.add (continuousAt_inv₀ (ne_of_gt hu))

private lemma continuousAt_b23_R13 {u : ℝ} (hu : 0 < u) : ContinuousAt R13 u :=
  (hasDerivAt_R13 hu).continuousAt

private lemma continuousAt_b23_r13 {u : ℝ} (hu : 0 < u) : ContinuousAt r13 u :=
  (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (R13_pos hu)))).comp (continuousAt_b23_R13 hu)

private lemma continuousAt_b23_R13' {u : ℝ} (hu : 0 < u) : ContinuousAt R13' u := by
  have huN : ContinuousAt uN_Rp u := by
    unfold uN_Rp
    exact ((((((continuousAt_b23_sym_sub hu 1).const_mul 2).add ((continuousAt_b23_sym_sub hu 3).const_mul 6)).add
      ((continuousAt_b23_sym_sub hu 5).const_mul 10)).add ((continuousAt_b23_sym_sub hu 7).const_mul 14)).add
      ((continuousAt_b23_sym_sub hu 9).const_mul 18)).add ((continuousAt_b23_sym_sub hu 11).const_mul 9)
  exact huN.div (continuousAt_id.mul ((continuousAt_b23_C_u hu).pow 2))
    (ne_of_gt (mul_pos hu (pow_pos (C_u_pos hu) 2)))

private lemma continuousAt_b23_G13' {u : ℝ} (hu : 0 < u) : ContinuousAt G13' u := by
  have hPpos : ContinuousAt uP_pos u := by
    unfold uP_pos
    exact (((((((((continuousAt_b23_sym_sub hu 1).const_mul ((71349987 : ℝ) / 500000)).add
      ((continuousAt_b23_sym_sub hu 3).const_mul ((774183267 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 5).const_mul ((1609049931 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 7).const_mul ((438783319 : ℝ) / 250000))).add
      ((continuousAt_b23_sym_sub hu 9).const_mul ((2528783259 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 11).const_mul ((2613649923 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 13).const_mul ((2448516587 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 15).const_mul ((2033383251 : ℝ) / 1250000))).add
      ((continuousAt_b23_sym_sub hu 17).const_mul ((273649983 : ℝ) / 250000)) |>.add
      ((continuousAt_b23_sym_sub hu 19).const_mul ((453116579 : ℝ) / 1250000))
  have hPneg : ContinuousAt uP_neg u := by
    unfold uP_neg
    exact ((continuousAt_b23_sym_sub hu 21).const_mul ((13350267 : ℝ) / 5000000)).add
      ((continuousAt_b23_sym_sub hu 23).const_mul ((4450089 : ℝ) / 5000000))
  have hQpos : ContinuousAt uQ_pos u := by
    unfold uQ_pos
    exact ((((((continuousAt_b23_sym_sub hu 2).const_mul ((872683 : ℝ) / 2500)).add
      ((continuousAt_b23_sym_sub hu 4).const_mul ((872683 : ℝ) / 1250))).add
      ((continuousAt_b23_sym_sub hu 6).const_mul ((2618049 : ℝ) / 2500))).add
      ((continuousAt_b23_sym_sub hu 8).const_mul ((872683 : ℝ) / 625))).add
      ((continuousAt_b23_sym_sub hu 10).const_mul ((23562441 : ℝ) / 20000))).add
      ((continuousAt_b23_sym_sub hu 12).const_mul ((7854147 : ℝ) / 20000))
  have hden : ContinuousAt (fun t => 21 * t * (C_u t) ^ (3 : ℕ) * R13 t) u :=
    (((continuousAt_id.const_mul 21).mul ((continuousAt_b23_C_u hu).pow 3)).mul (continuousAt_b23_R13 hu))
  have hden_ne : 21 * u * (C_u u) ^ (3 : ℕ) * R13 u ≠ 0 :=
    ne_of_gt (by have := C_u_pos hu; have := R13_pos hu; positivity)
  have hfac : ContinuousAt (fun t => (r13 t) ^ (4 : ℕ) / (21 * t * (C_u t) ^ (3 : ℕ) * R13 t)) u :=
    ((continuousAt_b23_r13 hu).pow 4).div hden hden_ne
  exact hfac.mul ((hPpos.sub hPneg).sub (hQpos.mul ((continuousAt_b23_r13 hu).pow 16)))

private noncomputable def Δ_G (K : ℕ) (u : ℝ) : ℝ :=
  (2 * (-G13 1)) * (r13 1 / r13 u) ^ (K - 20)

private noncomputable def Δ_G' (K : ℕ) (u : ℝ) : ℝ :=
  -(((K - 20 : ℕ) : ℝ) * Δ_G K u * (R13' u / (21 * R13 u)))

private lemma hasDerivAt_Δ_G (K : ℕ) {u : ℝ} (hu0 : 0 < u) :
    HasDerivAt (Δ_G K) (Δ_G' K u) u := by
  have hr_d : HasDerivAt r13 (r13 u * (R13' u / (21 * R13 u))) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt (R13_pos hu0)))).comp u (hasDerivAt_R13 hu0)
    have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 21)) ∘ R13) = r13 := rfl
    rw [hfun] at h; convert h using 1; unfold r13; rw [Real.rpow_sub (R13_pos hu0), Real.rpow_one]; ring
  have hinv_d : HasDerivAt (fun s => r13 1 / r13 s) (-(r13 1 / r13 u) * (R13' u / (21 * R13 u))) u := by
    have h := (hasDerivAt_const u (r13 1)).div hr_d (ne_of_gt (r13_pos hu0))
    convert h using 1
    have hrne : r13 u ≠ 0 := ne_of_gt (r13_pos hu0)
    field_simp [hrne]; ring
  have hpow := (hinv_d.pow (K - 20)).const_mul (2 * (-G13 1))
  convert hpow using 1
  · funext s; unfold Δ_G; rfl
  · unfold Δ_G' Δ_G
    cases hK : K - 20 with
    | zero => simp
    | succ m =>
      have hp : (r13 1 / r13 u) ^ m * (r13 1 / r13 u) = (r13 1 / r13 u) ^ (m + 1) := by rw [pow_succ]
      calc -(((m + 1 : ℕ) : ℝ) * ((2 * (-G13 1)) * (r13 1 / r13 u) ^ (m + 1)) * (R13' u / (21 * R13 u)))
          = -(((m + 1 : ℕ) : ℝ) * ((2 * (-G13 1)) * ((r13 1 / r13 u) ^ m * (r13 1 / r13 u))) * (R13' u / (21 * R13 u))) := by rw [hp]
        _ = (2 * (-G13 1)) * (((m + 1 : ℕ) : ℝ) * (r13 1 / r13 u) ^ m * (-(r13 1 / r13 u) * (R13' u / (21 * R13 u)))) := by ring

private lemma tendsto_K_sub_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun K : ℕ => ((K - 20 : ℕ) : ℝ) * q ^ (K - 20)) Filter.atTop (nhds 0) :=
  (tendsto_self_mul_const_pow_of_lt_one (le_of_lt hq0) hq1).comp (Filter.tendsto_sub_atTop_nat 20)

private lemma tendsto_pow_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun K : ℕ => q ^ (K - 20)) Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq0) hq1).comp (Filter.tendsto_sub_atTop_nat 20)

private lemma G13'_ne_of_det {u : ℝ} (hu : 1 < u) (hG : G13 u = 0)
    (hdet : L11 (w13 u * t13 u) (w13 u / t13 u) * L22 (w13 u * t13 u) (w13 u / t13 u) -
            L12 (w13 u * t13 u) (w13 u / t13 u) * L21 (w13 u * t13 u) (w13 u / t13 u) ≠ 0) :
    G13' u ≠ 0 := by
  intro hGp0
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hRpos : 0 < R13 u := R13_pos hu0
  have hw0 : 0 < w13 u := w13_pos hu0
  have ht0 : 0 < t13 u := t13_pos hu0
  set x := w13 u * t13 u; set y := w13 u / t13 u
  have hx0 : 0 < x := mul_pos hw0 ht0; have hy0 : 0 < y := div_pos hw0 ht0
  have hw_d : HasDerivAt w13 (w13 u * (R13' u / (84 * R13 u))) u := by
    have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 84) (Or.inl (ne_of_gt hRpos))).comp u (hasDerivAt_R13 hu0)
    have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 84)) ∘ R13) = w13 := rfl
    rw [hfun] at h; convert h using 1; unfold w13; rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
  have ht_d : HasDerivAt t13 (t13 u / (10 * u)) u := by
    have h := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 10) (Or.inl (ne_of_gt hu0))
    have hfun : (fun s : ℝ => s ^ ((1 : ℝ) / 10)) = t13 := rfl
    rw [hfun] at h; convert h using 1; unfold t13; rw [Real.rpow_sub hu0, Real.rpow_one]; ring
  set α := R13' u / (84 * R13 u) + 1 / (10 * u)
  set β := R13' u / (84 * R13 u) - 1 / (10 * u)
  have hx_d : HasDerivAt (fun s => w13 s * t13 s) (x * α) u := by
    convert hw_d.mul ht_d using 1; simp only [x, α]; field_simp [ne_of_gt hu0, ne_of_gt hRpos]
  have hy_d : HasDerivAt (fun s => w13 s / t13 s) (y * β) u := by
    convert hw_d.div ht_d (ne_of_gt ht0) using 1; simp only [y, β]; field_simp [ne_of_gt hu0, ne_of_gt hRpos, ne_of_gt ht0]
  have hα : x * α / x = α := mul_div_cancel_left₀ α (ne_of_gt hx0)
  have hβ : y * β / y = β := mul_div_cancel_left₀ β (ne_of_gt hy0)
  have hmono : ∀ a b : ℤ, HasDerivAt (fun s => (w13 s * t13 s) ^ a * (w13 s / t13 s) ^ b)
      (((a : ℝ) * α + (b : ℝ) * β) * (x ^ a * y ^ b)) u := fun a b => by
    have h := hasDerivAt_zpow_mul_zpow a b hx0 hy0 hx_d hy_d; rwa [hα, hβ] at h
  have hF2_d : HasDerivAt (fun s => F2 (w13 s * t13 s) (w13 s / t13 s)) (L21 x y * α + L22 x y * β) u := by
    have hall := ((hmono 20 0).sub (hmono 0 20)).add ((hmono (-87) 23).sub (hmono 23 (-87)))
    convert hall using 1
    · funext s; unfold F2; simp only [Pi.add_apply, Pi.sub_apply, zpow_zero, mul_one, one_mul]
    · unfold L21 L22; simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]; ring
  have h0_eq : L21 x y * α + L22 x y * β = 0 :=
    hF2_d.unique ((hasDerivAt_const u 0).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hu0] with s hs; exact F2_curve_eq_zero hs))
  have hF1_d : HasDerivAt (fun s => F1 (w13 s * t13 s) (w13 s / t13 s)) (L11 x y * α + L12 x y * β) u := by
    have hall := ((((hasDerivAt_const u c0).add (hmono 20 0)).add (hmono 0 20)).add
      (((hmono (-87) 23).add (hmono 23 (-87))).const_mul p1)).add ((hmono (-40) (-40)).const_mul p2)
    convert hall using 1
    · funext s; unfold F1; simp only [Pi.add_apply, zpow_zero, mul_one, one_mul]
    · unfold L11 L12; simp only [zpow_zero, mul_one, one_mul, Int.cast_zero, Int.cast_ofNat, Int.cast_neg]; ring
  have hF1_0 : F1 x y = 0 := by
    have h := F1_curve_eq hu0; rw [hG] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu0)))
  have hr20_d : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ)) (20 * (r13 u) ^ (19 : ℕ) * (r13 u * R13' u / (21 * R13 u))) u := by
    have hr_d : HasDerivAt r13 (r13 u * R13' u / (21 * R13 u)) u := by
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 21) (Or.inl (ne_of_gt hRpos))).comp u (hasDerivAt_R13 hu0)
      have hfun : ((fun s : ℝ => s ^ ((1 : ℝ) / 21)) ∘ R13) = r13 := rfl
      rw [hfun] at h; convert h using 1; unfold r13; rw [Real.rpow_sub hRpos, Real.rpow_one]; ring
    convert hr_d.pow 20 using 1
  have hprod_d : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ) * F1 (w13 s * t13 s) (w13 s / t13 s))
      ((r13 u) ^ (20 : ℕ) * (L11 x y * α + L12 x y * β)) u := by
    have h := hr20_d.mul hF1_d; rwa [hF1_0, mul_zero, zero_add] at h
  have hG_d : HasDerivAt (fun s => (r13 s) ^ (20 : ℕ) * F1 (w13 s * t13 s) (w13 s / t13 s)) (G13' u) u :=
    (hasDerivAt_G13 hu0).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hu0] with s hs; exact F1_curve_eq hs)
  have hrel : (r13 u) ^ (20 : ℕ) * (L11 x y * α + L12 x y * β) = G13' u := hprod_d.unique hG_d
  rw [hGp0] at hrel
  have h1_eq : L11 x y * α + L12 x y * β = 0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu0)))
  have hαβ : α - β ≠ 0 := by
    have hsub : α - β = 1 / (5 * u) := by simp only [α, β]; field_simp [ne_of_gt hu0]; ring
    rw [hsub]; positivity
  have hkill : (L11 x y * L22 x y - L12 x y * L21 x y) * (α - β) = 0 := by
    linear_combination (L22 x y + L21 x y) * h1_eq - (L12 x y + L11 x y) * h0_eq
  exact hdet ((mul_eq_zero.mp hkill).resolve_right hαβ)

/-- Single-root C¹ persistence of a simple root `u0 ∈ (u_mid, 3)` of `G13` under `Δ_G K`. -/
private lemma persist_one_G13_root {u_mid u0 d_sep M_logR : ℝ}
    (hu_mid_gt1 : 1 < u_mid) (hrmid_gt : r13 1 < r13 u_mid)
    (hu0_lo : u_mid < u0) (hu0_hi : u0 < 3)
    (hG0 : G13 u0 = 0) (hGp0 : G13' u0 ≠ 0)
    (hd_sep : 0 < d_sep) (hd_lo : u_mid < u0 - d_sep) (hd_hi : u0 + d_sep < 3)
    (hMlogR_pos : 0 < M_logR) (hR_ub : ∀ x ∈ Set.Icc u_mid 3, |R13' x / (21 * R13 x)| ≤ M_logR) :
    ∃ δ > 0, δ ≤ d_sep ∧
      ∀ᶠ K : ℕ in Filter.atTop, ∃ u ∈ Set.Ioo (u0 - δ) (u0 + δ),
        G13 u + Δ_G K u = 0 ∧ G13' u + Δ_G' K u ≠ 0 := by
  set A : ℝ := 2 * (-G13 1)
  have hA_pos : 0 < A := by linarith [G13_one_neg]
  have hr1_pos : 0 < r13 1 := r13_pos zero_lt_one
  set q_mid : ℝ := r13 1 / r13 u_mid
  have hq_mid_pos : 0 < q_mid := div_pos hr1_pos (r13_pos (lt_trans zero_lt_one hu_mid_gt1))
  have hq_mid_lt1 : q_mid < 1 := (div_lt_one (r13_pos (lt_trans zero_lt_one hu_mid_gt1))).mpr hrmid_gt
  set c := |G13' u0| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hGp0)
  have hcont_i : ContinuousAt G13' u0 := continuousAt_b23_G13' (lt_trans zero_lt_one (lt_trans hu_mid_gt1 hu0_lo))
  obtain ⟨δ₁, hδ₁, hδ₁_ok⟩ := Metric.continuousAt_iff.mp hcont_i c hc
  set δ := min d_sep (δ₁ / 2)
  have hδ : 0 < δ := lt_min hd_sep (half_pos hδ₁)
  have hδ_le_sep : δ ≤ d_sep := min_le_left _ _
  have hsep_lo : u_mid < u0 - δ := by linarith
  have hsep_hi : u0 + δ < 3 := by linarith
  refine ⟨δ, hδ, hδ_le_sep, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 20,
    ((tendsto_pow_sub hq_mid_pos hq_mid_lt1).const_mul A).eventually (Iio_mem_nhds (by rw [mul_zero]; positivity : A * 0 < c * δ / 2)),
    (((tendsto_K_sub_mul_pow hq_mid_pos hq_mid_lt1).const_mul A).mul_const M_logR).eventually
      (Iio_mem_nhds (by rw [mul_zero, zero_mul]; positivity : A * 0 * M_logR < c / 2))] with K _ hK_val hK_der
  have hΔ_le : ∀ x ∈ Set.Icc (u0 - δ) (u0 + δ), 0 ≤ Δ_G K x ∧ Δ_G K x < c * δ / 2 := fun x hx => by
    have hx_mid : u_mid ≤ x := le_trans (le_of_lt hsep_lo) hx.1
    have hrx_pos : 0 < r13 x := r13_pos (by linarith [hu_mid_gt1, hx_mid])
    have hr_le : r13 u_mid ≤ r13 x := r13_mono hu_mid_gt1 hx_mid
    have hq_le : r13 1 / r13 x ≤ q_mid := div_le_div_of_nonneg_left (le_of_lt hr1_pos)
      (r13_pos (lt_trans zero_lt_one hu_mid_gt1)) hr_le
    have hp_le : (r13 1 / r13 x) ^ (K - 20) ≤ q_mid ^ (K - 20) :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hr1_pos) (le_of_lt hrx_pos)) hq_le _
    refine ⟨by unfold Δ_G; exact mul_nonneg (le_of_lt hA_pos) (pow_nonneg (div_nonneg (le_of_lt hr1_pos) (le_of_lt hrx_pos)) _), ?_⟩
    unfold Δ_G
    have hm : A * (r13 1 / r13 x) ^ (K - 20) ≤ A * q_mid ^ (K - 20) := mul_le_mul_of_nonneg_left hp_le (le_of_lt hA_pos)
    linarith
  have hΔ'_le : ∀ x ∈ Set.Icc (u0 - δ) (u0 + δ), |Δ_G' K x| < c / 2 := fun x hx => by
    have hx_mid : u_mid ≤ x := le_trans (le_of_lt hsep_lo) hx.1
    have hx_le3 : x ≤ 3 := le_trans hx.2 (le_of_lt hsep_hi)
    have hrx_pos : 0 < r13 x := r13_pos (by linarith [hu_mid_gt1, hx_mid])
    have hr_le : r13 u_mid ≤ r13 x := r13_mono hu_mid_gt1 hx_mid
    have hq_le : r13 1 / r13 x ≤ q_mid := div_le_div_of_nonneg_left (le_of_lt hr1_pos)
      (r13_pos (lt_trans zero_lt_one hu_mid_gt1)) hr_le
    have hp_le : (r13 1 / r13 x) ^ (K - 20) ≤ q_mid ^ (K - 20) :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hr1_pos) (le_of_lt hrx_pos)) hq_le _
    have hR_bd : |R13' x / (21 * R13 x)| ≤ M_logR := hR_ub x ⟨hx_mid, hx_le3⟩
    have hΔnn : 0 ≤ Δ_G K x := (hΔ_le x hx).1
    unfold Δ_G'
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hΔnn]
    have h1 : ((K - 20 : ℕ) : ℝ) * Δ_G K x ≤ A * (((K - 20 : ℕ) : ℝ) * q_mid ^ (K - 20)) := by
      unfold Δ_G
      have hrew : ((K - 20 : ℕ) : ℝ) * (A * (r13 1 / r13 x) ^ (K - 20)) =
          (A * ((K - 20 : ℕ) : ℝ)) * (r13 1 / r13 x) ^ (K - 20) := by ring
      have hrew2 : A * (((K - 20 : ℕ) : ℝ) * q_mid ^ (K - 20)) =
          (A * ((K - 20 : ℕ) : ℝ)) * q_mid ^ (K - 20) := by ring
      rw [hrew, hrew2]; exact mul_le_mul_of_nonneg_left hp_le (mul_nonneg (le_of_lt hA_pos) (Nat.cast_nonneg _))
    have h2 : ((K - 20 : ℕ) : ℝ) * Δ_G K x * |R13' x / (21 * R13 x)| ≤
        A * (((K - 20 : ℕ) : ℝ) * q_mid ^ (K - 20)) * M_logR :=
      mul_le_mul h1 hR_bd (abs_nonneg _) (by positivity)
    linarith
  have hcont_tot : ContinuousOn (fun x => G13 x + Δ_G K x) (Set.Icc (u0 - δ) (u0 + δ)) :=
    fun x hx => ((hasDerivAt_G13 (by linarith [hu_mid_gt1, hsep_lo, hx.1])).add
      (hasDerivAt_Δ_G K (by linarith [hu_mid_gt1, hsep_lo, hx.1]))).continuousAt.continuousWithinAt
  have hmvt_lo : ∃ ξ ∈ Set.Ioo (u0 - δ) u0, -G13 (u0 - δ) = G13' ξ * δ := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope G13 G13' (by linarith : u0 - δ < u0)
      (fun x hx => (hasDerivAt_G13 (by linarith [hu_mid_gt1, hsep_lo, hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_G13 (by linarith [hu_mid_gt1, hsep_lo, hx.1]))
    rw [hG0] at hmv
    refine ⟨ξ, hξ, ?_⟩; rw [hmv]; field_simp [ne_of_gt hδ]; ring
  have hmvt_hi : ∃ ξ ∈ Set.Ioo u0 (u0 + δ), G13 (u0 + δ) = G13' ξ * δ := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope G13 G13' (by linarith : u0 < u0 + δ)
      (fun x hx => (hasDerivAt_G13 (by linarith [hu_mid_gt1, hsep_lo, hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_G13 (by linarith [hu_mid_gt1, hsep_lo, hx.1]))
    rw [hG0] at hmv
    refine ⟨ξ, hξ, ?_⟩; rw [hmv]; field_simp [ne_of_gt hδ]; ring
  rcases lt_or_gt_of_ne hGp0 with hneg | hpos
  · have hfp_le : ∀ x ∈ Set.Icc (u0 - δ) (u0 + δ), G13' x ≤ -c := fun x hx => by
      have hdist : dist x u0 < δ₁ := by
        rw [Real.dist_eq, abs_lt]; have : δ ≤ δ₁ / 2 := min_le_right _ _; constructor <;> linarith [hx.1, hx.2]
      have hsub := Real.dist_eq (G13' x) (G13' u0) ▸ hδ₁_ok hdist
      have hc_eq : c = -G13' u0 / 2 := by simp only [c, abs_of_neg hneg]
      linarith [(abs_lt.mp hsub).2]
    obtain ⟨ξ1, hξ1, heq1⟩ := hmvt_lo
    obtain ⟨ξ2, hξ2, heq2⟩ := hmvt_hi
    have hfa : c * δ ≤ G13 (u0 - δ) := by nlinarith [hfp_le ξ1 ⟨le_of_lt hξ1.1, by linarith [hξ1.2]⟩]
    have hfb : G13 (u0 + δ) ≤ -(c * δ) := by nlinarith [hfp_le ξ2 ⟨by linarith [hξ2.1], le_of_lt hξ2.2⟩]
    refine exists_root_of_sign_change_and_deriv_neg (by linarith) hcont_tot
      (by linarith [(hΔ_le (u0 - δ) ⟨le_rfl, by linarith⟩).1, mul_pos hc hδ])
      (by linarith [(hΔ_le (u0 + δ) ⟨by linarith, le_rfl⟩).2, mul_pos hc hδ])
      (fun x hx => by
        have h1 := hfp_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have h2 := hΔ'_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        linarith [(abs_lt.mp h2).2])
  · have hfp_ge : ∀ x ∈ Set.Icc (u0 - δ) (u0 + δ), c ≤ G13' x := fun x hx => by
      have hdist : dist x u0 < δ₁ := by
        rw [Real.dist_eq, abs_lt]; have : δ ≤ δ₁ / 2 := min_le_right _ _; constructor <;> linarith [hx.1, hx.2]
      have hsub := Real.dist_eq (G13' x) (G13' u0) ▸ hδ₁_ok hdist
      have hc_eq : c = G13' u0 / 2 := by simp only [c, abs_of_pos hpos]
      linarith [(abs_lt.mp hsub).1]
    obtain ⟨ξ1, hξ1, heq1⟩ := hmvt_lo
    obtain ⟨ξ2, hξ2, heq2⟩ := hmvt_hi
    have hfa : G13 (u0 - δ) ≤ -(c * δ) := by nlinarith [hfp_ge ξ1 ⟨le_of_lt hξ1.1, by linarith [hξ1.2]⟩]
    have hfb : c * δ ≤ G13 (u0 + δ) := by nlinarith [hfp_ge ξ2 ⟨by linarith [hξ2.1], le_of_lt hξ2.2⟩]
    refine exists_root_of_sign_change_and_deriv_pos (by linarith) hcont_tot
      (by linarith [(hΔ_le (u0 - δ) ⟨le_rfl, by linarith⟩).2, mul_pos hc hδ])
      (by linarith [(hΔ_le (u0 + δ) ⟨by linarith, le_rfl⟩).1, mul_pos hc hδ])
      (fun x hx => by
        have h1 := hfp_ge x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have h2 := hΔ'_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        linarith [(abs_lt.mp h2).1])

/-- Step 2 helper: eventually in `K`, all 6 existing off-diagonal roots persist strictly above `u_mid`. -/
private lemma origin_spike_persist_6 {u_mid : ℝ} (hu_mid_gt1 : 1 < u_mid)
    (hu_mid_lt_u1 : u_mid < 47343 / 46423) (hrmid_gt : r13 1 < r13 u_mid) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ∃ u6' : Fin 6 → ℝ, (∀ i, u_mid < u6' i) ∧ StrictMono u6' ∧
        ∀ i, G13 (u6' i) + Δ_G K (u6' i) = 0 ∧ G13' (u6' i) + Δ_G' K (u6' i) ≠ 0 := by
  obtain ⟨u1, hu1, hG1, hD1⟩ := offdiag_root1
  obtain ⟨u2, hu2, hG2, hD2⟩ := offdiag_root2
  obtain ⟨u3, hu3, hG3, hD3⟩ := offdiag_root3
  obtain ⟨u4, hu4, hG4, hD4⟩ := offdiag_root4
  obtain ⟨u5, hu5, hG5, hD5⟩ := offdiag_root5
  obtain ⟨u6, hu6, hG6, hD6⟩ := offdiag_root6
  let u_base : Fin 6 → ℝ := ![u1, u2, u3, u4, u5, u6]
  have hu_base_gt : ∀ i : Fin 6, u_mid < u_base i := by
    intro i; fin_cases i <;> dsimp [u_base] <;>
      linarith [hu_mid_lt_u1, hu1.1, hu2.1, hu3.1, hu4.1, hu5.1, hu6.1]
  have hu_base_lt3 : ∀ i : Fin 6, u_base i < 3 := by
    intro i; fin_cases i <;> dsimp [u_base] <;>
      linarith [hu1.2, hu2.2, hu3.2, hu4.2, hu5.2, hu6.2]
  have hu_base_mono : StrictMono u_base := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp [u_base] <;>
      linarith [hu1.2, hu2.1, hu2.2, hu3.1, hu3.2, hu4.1, hu4.2, hu5.1, hu5.2, hu6.1]
  have hu_base_ok : ∀ i : Fin 6, G13 (u_base i) = 0 ∧ G13' (u_base i) ≠ 0 := by
    intro i; fin_cases i <;> dsimp [u_base]
    · exact ⟨hG1, G13'_ne_of_det (by linarith [hu1.1]) hG1 hD1⟩
    · exact ⟨hG2, G13'_ne_of_det (by linarith [hu2.1]) hG2 hD2⟩
    · exact ⟨hG3, G13'_ne_of_det (by linarith [hu3.1]) hG3 hD3⟩
    · exact ⟨hG4, G13'_ne_of_det (by linarith [hu4.1]) hG4 hD4⟩
    · exact ⟨hG5, G13'_ne_of_det (by linarith [hu5.1]) hG5 hD5⟩
    · exact ⟨hG6, G13'_ne_of_det (by linarith [hu6.1]) hG6 hD6⟩
  have hlogR_cont : ContinuousOn (fun u => |R13' u / (21 * R13 u)|) (Set.Icc u_mid 3) := by
    intro u hu
    have hu0 : 0 < u := lt_trans zero_lt_one (lt_of_lt_of_le hu_mid_gt1 hu.1)
    have h := (continuousAt_b23_R13' hu0).div ((continuousAt_b23_R13 hu0).const_mul 21)
      (ne_of_gt (by linarith [R13_pos hu0]))
    exact h.abs.continuousWithinAt
  obtain ⟨uR, _, huR⟩ := isCompact_Icc.exists_isMaxOn ⟨u_mid, le_rfl, by linarith⟩ hlogR_cont
  set M_logR : ℝ := |R13' uR / (21 * R13 uR)| + 1
  have hMlogR_pos : 0 < M_logR := by positivity
  have hR_ub : ∀ x ∈ Set.Icc u_mid 3, |R13' x / (21 * R13 x)| ≤ M_logR :=
    fun x hx => le_trans (huR hx) (by linarith)
  have hpers_one : ∀ i : Fin 6, ∃ δ > 0, u_mid < u_base i - δ ∧ u_base i + δ < 3 ∧
      (∀ j : Fin 6, i < j → u_base i + δ < u_base j - δ) ∧
      (∀ j : Fin 6, j < i → u_base j + δ < u_base i - δ) ∧
      ∀ᶠ K : ℕ in Filter.atTop, ∃ u ∈ Set.Ioo (u_base i - δ) (u_base i + δ),
        G13 u + Δ_G K u = 0 ∧ G13' u + Δ_G' K u ≠ 0 := by
    intro i
    let gaps : Finset ℝ := insert 1
      (((Finset.univ.filter (fun j : Fin 6 => i < j)).image (fun j => u_base j - u_base i)) ∪
       ((Finset.univ.filter (fun j : Fin 6 => j < i)).image (fun j => u_base i - u_base j)))
    have hg_ne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    have hg_pos : ∀ z ∈ gaps, 0 < z := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact zero_lt_one
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact sub_pos.mpr (hu_base_mono (Finset.mem_filter.mp hj).2)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact sub_pos.mpr (hu_base_mono (Finset.mem_filter.mp hj).2)
    set m_gap := gaps.min' hg_ne / 2
    have hm_gap : 0 < m_gap := half_pos (hg_pos _ (Finset.min'_mem gaps hg_ne))
    set d_sep := min (min ((u_base i - u_mid) / 2) ((3 - u_base i) / 2)) (m_gap / 3)
    have hd_sep : 0 < d_sep := lt_min (lt_min (half_pos (sub_pos.mpr (hu_base_gt i)))
      (half_pos (sub_pos.mpr (hu_base_lt3 i)))) (by linarith)
    have hd_lo : u_mid < u_base i - d_sep := by
      have : d_sep ≤ (u_base i - u_mid) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hu_base_gt i]
    have hd_hi : u_base i + d_sep < 3 := by
      have : d_sep ≤ (3 - u_base i) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [hu_base_lt3 i]
    obtain ⟨δ, hδ, hδ_le_sep, hev⟩ := persist_one_G13_root hu_mid_gt1 hrmid_gt (hu_base_gt i) (hu_base_lt3 i)
      (hu_base_ok i).1 (hu_base_ok i).2 hd_sep hd_lo hd_hi hMlogR_pos hR_ub
    refine ⟨δ, hδ, by linarith, by linarith, ?_, ?_, hev⟩
    · intro j hij
      have h1 : d_sep ≤ m_gap / 3 := min_le_right _ _
      have h2 : gaps.min' hg_ne ≤ u_base j - u_base i :=
        Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))))
      linarith [show m_gap = gaps.min' hg_ne / 2 from rfl]
    · intro j hji
      have h1 : d_sep ≤ m_gap / 3 := min_le_right _ _
      have h2 : gaps.min' hg_ne ≤ u_base i - u_base j :=
        Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩))))
      linarith [show m_gap = gaps.min' hg_ne / 2 from rfl]
  choose δ_u _ hδ_lo _ hδ_r hδ_l hev_u using hpers_one
  filter_upwards [Filter.eventually_all.mpr hev_u] with K hK
  choose u6' hu6'_mem hu6'_ok using hK
  refine ⟨u6', fun i => lt_trans (hδ_lo i) (hu6'_mem i).1, fun a b hab => ?_, hu6'_ok⟩
  have h1 := (hu6'_mem a).2; have h2 := (hu6'_mem b).1
  have h3 := hδ_r a b hab; have h4 := hδ_l b a hab
  by_cases hle : δ_u a ≤ δ_u b <;> linarith

/-- Step 3 helper: eventually in `K`, a NEW nondegenerate off-diagonal root appears in `(1, u_mid)`. -/
private lemma origin_spike_new_offdiag {u_mid : ℝ} (hu_mid_gt1 : 1 < u_mid) (hu_mid_le2 : u_mid ≤ 2)
    (hrmid_gt : r13 1 < r13 u_mid)
    (hG13_mid : ∀ u ∈ Set.Icc (1 : ℝ) u_mid, (3 / 4 : ℝ) * (-G13 1) ≤ -G13 u ∧ -G13 u ≤ (5 / 4 : ℝ) * (-G13 1)) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ∃ u_new ∈ Set.Ioo (1 : ℝ) u_mid,
        G13 u_new + Δ_G K u_new = 0 ∧ G13' u_new + Δ_G' K u_new ≠ 0 := by
  set A : ℝ := 2 * (-G13 1)
  have hr1_pos : 0 < r13 1 := r13_pos zero_lt_one
  set q_mid : ℝ := r13 1 / r13 u_mid
  have hq_mid_pos : 0 < q_mid := div_pos hr1_pos (r13_pos (lt_trans zero_lt_one hu_mid_gt1))
  have hq_mid_lt1 : q_mid < 1 := (div_lt_one (r13_pos (lt_trans zero_lt_one hu_mid_gt1))).mpr hrmid_gt
  have hG13'_cont : ContinuousOn G13' (Set.Icc (1 : ℝ) u_mid) := fun u hu =>
    (continuousAt_b23_G13' (by linarith [hu.1])).continuousWithinAt
  obtain ⟨um, _, hum⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, le_of_lt hu_mid_gt1⟩ hG13'_cont.abs
  set M_Gp : ℝ := |G13' um| + 1
  have hMGp_pos : 0 < M_Gp := by positivity
  obtain ⟨C_lo, C_hi, hClo, hChi, hloc⟩ := r13_local_bounds
  have hlog85 : (0 : ℝ) < Real.log (8 / 5) := Real.log_pos (by norm_num)
  set C_sq : ℝ := ((4 * M_Gp) / (3 * (-G13 1) * C_lo)) ^ (2 : ℕ) * (C_hi / Real.log (8 / 5)) + 21
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil C_sq + 21),
    ((tendsto_pow_sub hq_mid_pos hq_mid_lt1).const_mul A).eventually
      (Iio_mem_nhds (by linarith [G13_one_neg] : A * 0 < (3 / 4 : ℝ) * (-G13 1)))] with K hK_big hK_mid
  have hG_at1 : 0 < G13 1 + Δ_G K 1 := by
    unfold Δ_G; rw [div_self (ne_of_gt hr1_pos), one_pow, mul_one]; linarith [G13_one_neg]
  have hG_atmid : G13 u_mid + Δ_G K u_mid < 0 := by
    have hm := (hG13_mid u_mid ⟨le_of_lt hu_mid_gt1, le_rfl⟩).1
    unfold Δ_G; linarith
  have hcont_m : ContinuousOn (fun u => G13 u + Δ_G K u) (Set.Icc 1 u_mid) :=
    fun u hu => ((hasDerivAt_G13 (by linarith [hu.1])).add (hasDerivAt_Δ_G K (by linarith [hu.1]))).continuousAt.continuousWithinAt
  obtain ⟨u_new, hu_new, hG_z⟩ := intermediate_value_Ioo' (le_of_lt hu_mid_gt1) hcont_m ⟨hG_atmid, hG_at1⟩
  refine ⟨u_new, hu_new, hG_z, ?_⟩
  have hmem : u_new ∈ Set.Icc (1 : ℝ) u_mid := ⟨le_of_lt hu_new.1, le_of_lt hu_new.2⟩
  have hmem2 : u_new ∈ Set.Icc (1 : ℝ) 2 := ⟨le_of_lt hu_new.1, le_trans (le_of_lt hu_new.2) hu_mid_le2⟩
  have hG_bds := hG13_mid u_new hmem
  have hΔ_eq : Δ_G K u_new = -G13 u_new := by linarith
  have hratio_pow : (8 / 5 : ℝ) ≤ (r13 u_new / r13 1) ^ (K - 20) := by
    have hru_pos : 0 < r13 u_new := r13_pos (by linarith [hu_new.1])
    have hinv : (r13 1 / r13 u_new) ^ (K - 20) = ((r13 u_new / r13 1) ^ (K - 20))⁻¹ := by
      rw [← inv_pow, inv_div]
    have hle : A * ((r13 u_new / r13 1) ^ (K - 20))⁻¹ ≤ (5 / 4 : ℝ) * (-G13 1) := by
      rw [← hinv]; change Δ_G K u_new ≤ _; linarith
    have hp_pos : 0 < (r13 u_new / r13 1) ^ (K - 20) := pow_pos (div_pos hru_pos hr1_pos) _
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hp_pos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hp_pos), mul_one] at hmul
    simp only [A] at hmul; nlinarith [G13_one_neg]
  have hlog_step : Real.log (8 / 5) ≤ ((K - 20 : ℕ) : ℝ) * C_hi * (u_new - 1) ^ (2 : ℕ) := by
    have hru_pos : 0 < r13 u_new := r13_pos (by linarith [hu_new.1])
    have h1 : Real.log (8 / 5) ≤ Real.log ((r13 u_new / r13 1) ^ (K - 20)) :=
      Real.log_le_log (by norm_num) hratio_pow
    rw [Real.log_pow] at h1
    have h2 : Real.log (r13 u_new / r13 1) ≤ r13 u_new / r13 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hru_pos hr1_pos)
    have h3 : r13 u_new / r13 1 - 1 ≤ C_hi * (u_new - 1) ^ (2 : ℕ) := (hloc u_new hmem2).2
    have h4 : ((K - 20 : ℕ) : ℝ) * Real.log (r13 u_new / r13 1) ≤
        ((K - 20 : ℕ) : ℝ) * (C_hi * (u_new - 1) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (le_trans h2 h3) (Nat.cast_nonneg _)
    linarith
  have hK_ge : C_sq < ((K - 20 : ℕ) : ℝ) := by
    have h1 : C_sq ≤ (Nat.ceil C_sq : ℝ) := Nat.le_ceil C_sq
    have h2 : Nat.ceil C_sq + 1 ≤ K - 20 := by omega
    have h3 : ((Nat.ceil C_sq : ℝ) + 1) ≤ ((K - 20 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hK_pos : (0 : ℝ) < ((K - 20 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 20 by omega)
  have hsq_gt : M_Gp ^ (2 : ℕ) < (((K - 20 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (-G13 1)) * C_lo * (u_new - 1)) ^ (2 : ℕ) := by
    have hdu2 : Real.log (8 / 5) / (((K - 20 : ℕ) : ℝ) * C_hi) ≤ (u_new - 1) ^ (2 : ℕ) := by
      rw [div_le_iff₀ (mul_pos hK_pos hChi)]; linarith
    have hcoef_pos : 0 < ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ) :=
      pow_pos (mul_pos (by linarith [G13_one_neg]) hClo) 2
    have h1 : (((K - 20 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (-G13 1)) * C_lo * (u_new - 1)) ^ (2 : ℕ) =
        (((K - 20 : ℕ) : ℝ) ^ (2 : ℕ) * ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ)) * (u_new - 1) ^ (2 : ℕ) := by ring
    rw [h1]
    have h2 : (((K - 20 : ℕ) : ℝ) ^ (2 : ℕ) * ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ)) *
          (Real.log (8 / 5) / (((K - 20 : ℕ) : ℝ) * C_hi)) =
        ((K - 20 : ℕ) : ℝ) * (((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ) * (Real.log (8 / 5) / C_hi)) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hChi]
    have h3 : M_Gp ^ (2 : ℕ) < ((K - 20 : ℕ) : ℝ) * (((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ) * (Real.log (8 / 5) / C_hi)) := by
      have hK_csq : ((4 * M_Gp) / (3 * (-G13 1) * C_lo)) ^ (2 : ℕ) * (C_hi / Real.log (8 / 5)) < ((K - 20 : ℕ) : ℝ) := by
        linarith
      have hfac_pos : 0 < ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ) * (Real.log (8 / 5) / C_hi) :=
        mul_pos hcoef_pos (div_pos hlog85 hChi)
      have hmul := mul_lt_mul_of_pos_right hK_csq hfac_pos
      have hlhs : ((4 * M_Gp) / (3 * (-G13 1) * C_lo)) ^ (2 : ℕ) * (C_hi / Real.log (8 / 5)) *
          (((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ) * (Real.log (8 / 5) / C_hi)) = M_Gp ^ (2 : ℕ) := by
        have hGne : -G13 1 ≠ 0 := by linarith [G13_one_neg]
        field_simp [hGne, ne_of_lt G13_one_neg, ne_of_gt hClo, ne_of_gt hChi, ne_of_gt hlog85]
      linarith
    have h4 : (((K - 20 : ℕ) : ℝ) ^ (2 : ℕ) * ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ)) *
          (Real.log (8 / 5) / (((K - 20 : ℕ) : ℝ) * C_hi)) ≤
        (((K - 20 : ℕ) : ℝ) ^ (2 : ℕ) * ((3 / 4 : ℝ) * (-G13 1) * C_lo) ^ (2 : ℕ)) * (u_new - 1) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hdu2 (by positivity)
    linarith
  have hlin : M_Gp < ((K - 20 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (-G13 1)) * C_lo * (u_new - 1) := by
    by_contra hle; push Not at hle
    have hG1pos : 0 < -G13 1 := by linarith [G13_one_neg]
    have hpos_r : 0 ≤ ((K - 20 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (-G13 1)) * C_lo * (u_new - 1) := by
      have := sub_pos.mpr hu_new.1; positivity
    have := pow_le_pow_left₀ hpos_r hle 2; linarith
  have hGp_le : G13' u_new ≤ M_Gp := le_trans (le_abs_self _) (le_trans (hum hmem) (by linarith))
  have hΔ'_neg : Δ_G' K u_new ≤ -(((K - 20 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (-G13 1)) * C_lo * (u_new - 1)) := by
    unfold Δ_G'; rw [hΔ_eq]
    have h1 : C_lo * (u_new - 1) ≤ R13' u_new / (21 * R13 u_new) := (hloc u_new hmem2).1
    have h2 : (3 / 4 : ℝ) * (-G13 1) ≤ -G13 u_new := hG_bds.1
    have h3 : ((3 / 4 : ℝ) * (-G13 1)) * (C_lo * (u_new - 1)) ≤ (-G13 u_new) * (R13' u_new / (21 * R13 u_new)) :=
      mul_le_mul h2 h1 (mul_nonneg (le_of_lt hClo) (sub_nonneg.mpr (le_of_lt hu_new.1))) (by linarith [G13_one_neg])
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hK_pos)
    linarith
  exact ne_of_lt (by linarith)

/-- Step 4 helper: eventually in `K`, TWO distinct nondegenerate diagonal roots appear in `(r13 1, 3/2)`. -/
private lemma origin_spike_two_diag :
    ∀ᶠ K : ℕ in Filter.atTop,
      ∃ z_new z_old : ℝ,
        r13 1 < z_new ∧ z_new < 203281 / 187431 ∧ 203281 / 187431 < z_old ∧ z_old < 3 / 2 ∧
        P_diag z_new + (2 * (-G13 1)) * (r13 1 / z_new) ^ (K - 20) = 0 ∧
        P_diag' z_new - ((K - 20 : ℕ) : ℝ) * (2 * (-G13 1)) * (r13 1 / z_new) ^ (K - 20) / z_new ≠ 0 ∧
        P_diag z_old + (2 * (-G13 1)) * (r13 1 / z_old) ^ (K - 20) = 0 ∧
        P_diag' z_old - ((K - 20 : ℕ) : ℝ) * (2 * (-G13 1)) * (r13 1 / z_old) ^ (K - 20) / z_old ≠ 0 := by
  set A : ℝ := 2 * (-G13 1)
  have hA_pos : 0 < A := by linarith [G13_one_neg]
  have hr1_pos : 0 < r13 1 := r13_pos zero_lt_one
  set z_mid : ℝ := 203281 / 187431
  have hz_mid_gt : r13 1 < z_mid := r13_one_bounds.2
  have hz_mid_lt : z_mid < 3 / 2 := by norm_num
  set q_diag : ℝ := r13 1 / z_mid
  have hqd_pos : 0 < q_diag := div_pos hr1_pos (by norm_num)
  have hqd_lt1 : q_diag < 1 := (div_lt_one (by norm_num)).mpr hz_mid_gt
  have hP_lo : P_diag z_mid < 0 := by unfold P_diag c0 p1 p2 z_mid; norm_num
  have hP_hi : 0 < P_diag (3 / 2) := by unfold P_diag c0 p1 p2; norm_num
  have hP'_ub : ∀ z ∈ Set.Icc (r13 1) z_mid, P_diag' z ≤ 1000 := fun z hz => by
    unfold P_diag' c0 p1
    have hz1 : 0 ≤ z := by linarith [hr1_pos, hz.1]
    have hz2 : z ≤ 11 / 10 := by
      have hzm : z_mid ≤ 11 / 10 := by norm_num [z_mid]
      exact le_trans hz.2 hzm
    have h24 : z ^ (24 : ℕ) ≤ (11 / 10 : ℝ) ^ (24 : ℕ) := pow_le_pow_left₀ hz1 hz2 24
    have h19 : 0 ≤ z ^ (19 : ℕ) := pow_nonneg hz1 19
    have h3 : 0 ≤ z ^ (3 : ℕ) := pow_nonneg hz1 3
    have hnum : 50 * (11 / 10 : ℝ) ^ (24 : ℕ) < 1000 := by norm_num
    nlinarith
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2000 * z_mid / (-P_diag z_mid)) + 22),
    ((tendsto_pow_sub hqd_pos hqd_lt1).const_mul A).eventually (Iio_mem_nhds (by linarith : A * 0 < -P_diag z_mid / 2)),
    ((tendsto_K_sub_mul_pow hqd_pos hqd_lt1).const_mul (A / z_mid)).eventually (Iio_mem_nhds (by norm_num : A / z_mid * 0 < 10))] with K hK_big hK_mid hK_der
  have hP_at1 : 0 < P_diag (r13 1) + A * (r13 1 / r13 1) ^ (K - 20) := by
    rw [div_self (ne_of_gt hr1_pos), one_pow, mul_one, ← G13_one_eq_P_diag]
    simp only [A]; linarith [G13_one_neg]
  have hP_atmid : P_diag z_mid + A * (r13 1 / z_mid) ^ (K - 20) < 0 := by
    change P_diag z_mid + A * q_diag ^ (K - 20) < 0; linarith
  have hP_at32 : 0 < P_diag (3 / 2) + A * (r13 1 / (3 / 2)) ^ (K - 20) := by
    have : 0 < A * (r13 1 / (3 / 2)) ^ (K - 20) := by positivity
    linarith
  have hcont_P : ∀ a b : ℝ, 0 < a → ContinuousOn (fun z => P_diag z + A * (r13 1 / z) ^ (K - 20)) (Set.Icc a b) :=
    fun a b ha z hz => by
      have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hz.1)
      exact ((hasDerivAt_P_diag z).continuousAt.add
        (((continuousAt_const.div continuousAt_id hz0).pow (K - 20)).const_mul A)).continuousWithinAt
  obtain ⟨z_new, hz_new, hPn_0⟩ := intermediate_value_Ioo' (le_of_lt hz_mid_gt) (hcont_P _ _ hr1_pos) ⟨hP_atmid, hP_at1⟩
  obtain ⟨z_old, hz_old, hPo_0⟩ := intermediate_value_Ioo (le_of_lt hz_mid_lt) (hcont_P _ _ (by norm_num)) ⟨hP_atmid, hP_at32⟩
  refine ⟨z_new, z_old, hz_new.1, hz_new.2, hz_old.1, hz_old.2, hPn_0, ?_, hPo_0, ?_⟩
  · have hmono : StrictMonoOn P_diag (Set.Icc ((105 : ℝ) / 100) (3 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z _ => (hasDerivAt_P_diag z).continuousAt.continuousWithinAt)
        (fun z hz => by
          rw [(hasDerivAt_P_diag z).deriv]
          have hz' : z ∈ Set.Ioo ((105 : ℝ) / 100) (3 / 2) := by simpa [interior_Icc] using hz
          linarith [P_diag'_pos_on (le_of_lt hz'.1)])
    have hPz_le : P_diag z_new < P_diag z_mid :=
      hmono ⟨by linarith [r13_one_bounds.1, hz_new.1], le_of_lt (lt_trans hz_new.2 hz_mid_lt)⟩ ⟨by norm_num [z_mid], by norm_num [z_mid]⟩ hz_new.2
    have hbal : A * (r13 1 / z_new) ^ (K - 20) = -P_diag z_new := by linarith
    have hK_gt : 2000 * z_mid / (-P_diag z_mid) < ((K - 20 : ℕ) : ℝ) := by
      have h1 : 2000 * z_mid / (-P_diag z_mid) ≤ (Nat.ceil (2000 * z_mid / (-P_diag z_mid)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2000 * z_mid / (-P_diag z_mid)) + 2 ≤ K - 20 := by omega
      have h3 : (Nat.ceil (2000 * z_mid / (-P_diag z_mid)) : ℝ) + 2 ≤ ((K - 20 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have h2000 : 2000 < ((K - 20 : ℕ) : ℝ) * (-P_diag z_new) / z_new := by
      have h1 := (div_lt_iff₀ (by linarith : 0 < -P_diag z_mid)).mp hK_gt
      have h2 : ((K - 20 : ℕ) : ℝ) * (-P_diag z_mid) ≤ ((K - 20 : ℕ) : ℝ) * (-P_diag z_new) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      rw [lt_div_iff₀ (lt_trans hr1_pos hz_new.1)]
      nlinarith [hz_new.2]
    have hP'n := hP'_ub z_new ⟨le_of_lt hz_new.1, le_of_lt hz_new.2⟩
    have hrew : ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z_new) ^ (K - 20) / z_new =
        ((K - 20 : ℕ) : ℝ) * (-P_diag z_new) / z_new := by
      calc _ = ((K - 20 : ℕ) : ℝ) * (A * (r13 1 / z_new) ^ (K - 20)) / z_new := by ring
        _ = _ := by rw [hbal]
    rw [hrew]; exact ne_of_lt (by linarith)
  · have hP'o : 20 < P_diag' z_old := P_diag'_pos_on (by
      have hzm : (105 : ℝ) / 100 ≤ z_mid := by norm_num [z_mid]
      exact le_trans hzm (le_of_lt hz_old.1))
    have hq_le : r13 1 / z_old ≤ q_diag := div_le_div_of_nonneg_left (le_of_lt hr1_pos) (by norm_num) (le_of_lt hz_old.1)
    have hp_le : (r13 1 / z_old) ^ (K - 20) ≤ q_diag ^ (K - 20) :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hr1_pos) (by linarith [hz_old.1])) hq_le _
    have hterm_le : ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z_old) ^ (K - 20) / z_old ≤
        (A / z_mid) * (((K - 20 : ℕ) : ℝ) * q_diag ^ (K - 20)) := by
      have h1 : ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z_old) ^ (K - 20) / z_old ≤
          ((K - 20 : ℕ) : ℝ) * A * q_diag ^ (K - 20) / z_mid := by
        have ha : ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z_old) ^ (K - 20) ≤ ((K - 20 : ℕ) : ℝ) * A * q_diag ^ (K - 20) :=
          mul_le_mul_of_nonneg_left hp_le (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos))
        exact div_le_div₀ (by positivity) ha (by norm_num) (le_of_lt hz_old.1)
      linarith [show ((K - 20 : ℕ) : ℝ) * A * q_diag ^ (K - 20) / z_mid =
        (A / z_mid) * (((K - 20 : ℕ) : ℝ) * q_diag ^ (K - 20)) by ring]
    exact ne_of_gt (by linarith)

set_option maxHeartbeats 800000 in
/-- **Main Origin-Spike Theorem (`B(2, 4) ≥ 16`):** There exist `K ≥ 41` and `p3 > 0` such that
    Floor 4 of `WitnessB23Tower` has **16** distinct nondegenerate positive roots! -/
theorem exists_origin_spike_16 :
    ∃ (K : ℕ) (p3 : ℝ), 41 ≤ K ∧ 0 < p3 ∧
      ∃ roots : Fin 16 → (Fin 2 → ℝ),
        Function.Injective roots ∧
        ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨4, by omega⟩) (roots q) := by
  set A : ℝ := 2 * (-G13 1)
  have hA_pos : 0 < A := by linarith [G13_one_neg]
  have hr1_pos : 0 < r13 1 := r13_pos zero_lt_one
  have hcont1 := Metric.continuousAt_iff.mp (hasDerivAt_G13 zero_lt_one).continuousAt ((-G13 1) / 4) (by linarith [G13_one_neg])
  obtain ⟨δ_mid, hδ_mid, hδ_ok⟩ := hcont1
  set u_mid : ℝ := min (1 + δ_mid / 2) (101 / 100)
  have hu_mid_gt1 : 1 < u_mid := lt_min (by linarith) (by norm_num)
  have hu_mid_lt_u1 : u_mid < 47343 / 46423 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hu_mid_le2 : u_mid ≤ 2 := le_trans (min_le_right _ _) (by norm_num)
  have hG13_mid : ∀ u ∈ Set.Icc (1 : ℝ) u_mid,
      (3 / 4 : ℝ) * (-G13 1) ≤ -G13 u ∧ -G13 u ≤ (5 / 4 : ℝ) * (-G13 1) := by
    intro u hu
    have hdist : dist u 1 < δ_mid := by
      rw [Real.dist_eq, abs_lt]
      have h1 : u_mid ≤ 1 + δ_mid / 2 := min_le_left _ _
      constructor <;> linarith [hu.1, hu.2]
    have hsub := Real.dist_eq (G13 u) (G13 1) ▸ hδ_ok hdist
    constructor <;> linarith [(abs_lt.mp hsub).1, (abs_lt.mp hsub).2]
  obtain ⟨C_lo, _, hClo, _, hloc⟩ := r13_local_bounds
  have hrmid_gt : r13 1 < r13 u_mid := by
    have hR1 : R13 1 < R13 u_mid := by
      have hmono : StrictMonoOn R13 (Set.Icc 1 2) := strictMonoOn_of_deriv_pos (convex_Icc 1 2)
        (fun x hx => (hasDerivAt_R13 (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx' : x ∈ Set.Ioo (1 : ℝ) 2 := by simpa [interior_Icc] using hx
          rw [(hasDerivAt_R13 (by linarith [hx'.1])).deriv]
          have hx0 : 0 < x := by linarith [hx'.1]
          have hlo := (hloc x ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩).1
          have hRpos := R13_pos hx0
          have : 0 < R13' x / (21 * R13 x) := lt_of_lt_of_le (mul_pos hClo (sub_pos.mpr hx'.1)) hlo
          exact (div_pos_iff_of_pos_right (by linarith)).mp this)
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hu_mid_gt1, hu_mid_le2⟩ hu_mid_gt1
    exact Real.rpow_lt_rpow (le_of_lt (R13_pos zero_lt_one)) hR1 (by norm_num)
  have hev_all6 := origin_spike_persist_6 hu_mid_gt1 hu_mid_lt_u1 hrmid_gt
  have hev_unew := origin_spike_new_offdiag hu_mid_gt1 hu_mid_le2 hrmid_gt hG13_mid
  have hev_diag := origin_spike_two_diag
  obtain ⟨K, hK41, ⟨u6', hu6'_gt, hu6'_mono, hu6'_ok⟩, ⟨u_new, hu_new, hun_0, hun_d⟩,
      ⟨z_new, z_old, hzn_gt, hzn_lt, hzo_gt, hzo_lt, hPn_0, hPn_d, hPo_0, hPo_d⟩⟩ :=
    ((Filter.eventually_ge_atTop 41).and (hev_all6.and (hev_unew.and hev_diag))).exists
  set p3 : ℝ := A * (r13 1) ^ (K - 20)
  have hp3_pos : 0 < p3 := mul_pos hA_pos (pow_pos hr1_pos _)
  have hp3_eq : ∀ {u : ℝ}, 0 < u → p3 * (r13 u) ^ ((20 : ℤ) - K) = Δ_G K u := fun {u} hu0 => by
    unfold Δ_G; simp only [p3, A]
    have hpow : (r13 u) ^ ((20 : ℤ) - K) = ((r13 u) ^ (K - 20))⁻¹ := by
      have hexp : (20 : ℤ) - K = -(((K - 20 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hpow, div_pow, div_eq_mul_inv]; ring
  have mk_pair4 : ∀ {u : ℝ}, 1 < u → G13 u + Δ_G K u = 0 → G13' u + Δ_G' K u ≠ 0 →
      IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨4, by omega⟩) ![w13 u * t13 u, w13 u / t13 u] ∧
      IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨4, by omega⟩) ![w13 u / t13 u, w13 u * t13 u] := by
    intro u hu hG hGp
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hG0 : p2 + (r13 u) ^ (4 : ℕ) * H13 u + c0 * (r13 u) ^ (20 : ℕ) + p3 * (r13 u) ^ ((20 : ℤ) - K) = 0 := by
      rw [hp3_eq hu0]; unfold G13 at hG; exact hG
    have hGd : HasDerivAt (fun s => p2 + (r13 s) ^ (4 : ℕ) * H13 s + c0 * (r13 s) ^ (20 : ℕ) + p3 * (r13 s) ^ ((20 : ℤ) - K))
        (G13' u + Δ_G' K u) u := by
      refine ((hasDerivAt_G13 hu0).add (hasDerivAt_Δ_G K hu0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu0] with s hs; simp only [Pi.add_apply]; unfold G13; rw [hp3_eq hs]
    have hdet := det_ext_curve_ne_zero (K := K) c0 p2 p3 hu hG0 hGd hGp
    have hF1 : F1_ext K c0 p2 p3 (w13 u * t13 u) (w13 u / t13 u) = 0 := by
      have h := F1_ext_curve_eq (K := K) c0 p2 p3 hu0; rw [hG0] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 (ne_of_gt (r13_pos hu0)))
    have hF2 := F2_curve_eq_zero hu0
    obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK41 p3 ⟨4, by omega⟩ c0 p2 p3
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (w13 u * t13 u) (w13 u / t13 u)
    obtain ⟨he0', he1', hl11', hl12', hl21', hl22'⟩ := prefixSys_b23_eval hK41 p3 ⟨4, by omega⟩ c0 p2 p3
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (w13 u / t13 u) (w13 u * t13 u)
    exact ⟨isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (mul_pos (w13_pos hu0) (t13_pos hu0))
      (div_pos (w13_pos hu0) (t13_pos hu0)) (by rw [he0, hF1]) (by rw [he1, hF2])
      (by rw [hl11, hl12, hl21, hl22]; exact hdet),
      isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ (div_pos (w13_pos hu0) (t13_pos hu0))
      (mul_pos (w13_pos hu0) (t13_pos hu0)) (by rw [he0', F1_ext_swap, hF1])
      (by rw [he1', F2_swap, hF2, neg_zero]) (by rw [hl11', hl12', hl21', hl22', det_ext_swap]; exact hdet)⟩
  -- Helper: convert any diagonal root z > r13 1 into a Floor-4 root!
  have mk_diag4 : ∀ {z : ℝ}, r13 1 < z →
      P_diag z + A * (r13 1 / z) ^ (K - 20) = 0 →
      P_diag' z - ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z) ^ (K - 20) / z ≠ 0 →
      IsNondegenPosLaurentRoot (towerPrefixSys (b23Exps K) (b23Coeffs p3) ⟨4, by omega⟩) ![z ^ ((1 : ℝ) / 4), z ^ ((1 : ℝ) / 4)] := by
    intro z hz hP0 hPp
    have hz0 : 0 < z := lt_trans hr1_pos hz
    have hzne : z ≠ 0 := ne_of_gt hz0
    set w := z ^ ((1 : ℝ) / 4)
    have hw0 : 0 < w := Real.rpow_pos_of_pos hz0 _
    have hw4 : w ^ (4 : ℤ) = z := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
      exact rpow_one_div_pow_self (le_of_lt hz0) (by norm_num)
    have hm20 : w ^ (20 : ℤ) = z ^ (5 : ℕ) := by
      rw [show (20 : ℤ) = 4 * ((5 : ℕ) : ℤ) by rfl, zpow_mul, hw4, zpow_natCast]
    have hm64 : w ^ (-87 : ℤ) * w ^ (23 : ℤ) = z ^ (-16 : ℤ) := by
      rw [← zpow_add₀ (ne_of_gt hw0), show (-87 : ℤ) + 23 = 4 * (-16) by norm_num, zpow_mul, hw4]
    have hm80 : w ^ (-40 : ℤ) * w ^ (-40 : ℤ) = z ^ (-20 : ℤ) := by
      rw [← zpow_add₀ (ne_of_gt hw0), show (-40 : ℤ) + (-40) = 4 * (-20) by norm_num, zpow_mul, hw4]
    have hmK : w ^ (-(2 * (K : ℤ))) * w ^ (-(2 * (K : ℤ))) = z ^ (-(K : ℤ)) := by
      rw [← zpow_add₀ (ne_of_gt hw0), show -(2 * (K : ℤ)) + -(2 * (K : ℤ)) = 4 * -(K : ℤ) by ring, zpow_mul, hw4]
    have hK_pow : z ^ (20 : ℕ) * (p3 * z ^ (-(K : ℤ))) = A * (r13 1 / z) ^ (K - 20) := by
      have h1 : z ^ (20 : ℕ) * z ^ (-(K : ℤ)) = (z ^ (K - 20))⁻¹ := by
        have hexp : ((20 : ℕ) : ℤ) + -(K : ℤ) = -(((K - 20 : ℕ) : ℤ)) := by omega
        rw [← zpow_natCast, ← zpow_add₀ hzne, hexp, zpow_neg, zpow_natCast]
      rw [div_pow, div_eq_mul_inv]
      simp only [p3]
      calc z ^ (20 : ℕ) * (A * (r13 1) ^ (K - 20) * z ^ (-(K : ℤ)))
          = A * (r13 1) ^ (K - 20) * (z ^ (20 : ℕ) * z ^ (-(K : ℤ))) := by ring
        _ = A * ((r13 1) ^ (K - 20) * (z ^ (K - 20))⁻¹) := by rw [h1]; ring
    have hF1 : F1_ext K c0 p2 p3 w w = 0 := by
      have hmul : z ^ (20 : ℕ) * F1_ext K c0 p2 p3 w w = P_diag z + A * (r13 1 / z) ^ (K - 20) := by
        unfold F1_ext P_diag
        rw [hm20, hm64, show w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) by rw [mul_comm]; exact hm64, hm80, hmK]
        have h4 : z ^ (20 : ℕ) * z ^ (-16 : ℤ) = z ^ (4 : ℕ) := by
          rw [← zpow_natCast, ← zpow_add₀ hzne]; norm_num
        have hi : z ^ (20 : ℕ) * z ^ (-20 : ℤ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hzne]; simp
        calc z ^ (20 : ℕ) * (c0 + z ^ (5 : ℕ) + z ^ (5 : ℕ) + p1 * (z ^ (-16 : ℤ) + z ^ (-16 : ℤ)) +
              p2 * z ^ (-20 : ℤ) + p3 * z ^ (-(K : ℤ)))
            = 2 * z ^ (25 : ℕ) + c0 * z ^ (20 : ℕ) + 2 * p1 * (z ^ (20 : ℕ) * z ^ (-16 : ℤ)) +
              p2 * (z ^ (20 : ℕ) * z ^ (-20 : ℤ)) + z ^ (20 : ℕ) * (p3 * z ^ (-(K : ℤ))) := by ring
          _ = _ := by rw [h4, hi, mul_one, hK_pow]
      rw [hP0] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 20 hzne)
    have hdet : L11_ext K p2 p3 w w * L22 w w - L12_ext K p2 p3 w w * L21 w w ≠ 0 := by
      refine det_ne_zero_of_sym_diag
        (by unfold L11_ext L12_ext; rw [hm64, show w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring)
        (by unfold L21 L22; rw [hm64, show w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]; ring) ?_ ?_
      · have hmul : z ^ (20 : ℕ) * L11_ext K p2 p3 w w =
            2 * z * (P_diag' z - ((K - 20 : ℕ) : ℝ) * A * (r13 1 / z) ^ (K - 20) / z) -
            40 * (P_diag z + A * (r13 1 / z) ^ (K - 20)) := by
          unfold L11_ext P_diag' P_diag
          rw [hm20, hm64, show w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) by rw [mul_comm]; exact hm64, hm80, hmK]
          have h4 : z ^ (20 : ℕ) * z ^ (-16 : ℤ) = z ^ (4 : ℕ) := by
            rw [← zpow_natCast, ← zpow_add₀ hzne]; norm_num
          have hi : z ^ (20 : ℕ) * z ^ (-20 : ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hzne]; simp
          have hK_c : ((K - 20 : ℕ) : ℝ) = (K : ℝ) - 20 := by
            have : (K - 20) + 20 = K := by omega
            have hR : ((K - 20 : ℕ) : ℝ) + 20 = (K : ℝ) := by exact_mod_cast this
            linarith
          have htermK : z ^ (20 : ℕ) * (p3 * ((-(2 * (K : ℤ) : ℤ) : ℝ) * z ^ (-(K : ℤ)))) =
              -(2 * (K : ℝ)) * (A * (r13 1 / z) ^ (K - 20)) := by
            rw [← hK_pow]; push_cast; ring
          calc z ^ (20 : ℕ) * (20 * z ^ (5 : ℕ) + p1 * (-87 * z ^ (-16 : ℤ) + 23 * z ^ (-16 : ℤ)) +
                p2 * (-40 * z ^ (-20 : ℤ)) + p3 * ((-(2 * (K : ℤ) : ℤ) : ℝ) * z ^ (-(K : ℤ))))
              = 20 * z ^ (25 : ℕ) - 64 * p1 * (z ^ (20 : ℕ) * z ^ (-16 : ℤ)) -
                40 * p2 * (z ^ (20 : ℕ) * z ^ (-20 : ℤ)) +
                z ^ (20 : ℕ) * (p3 * ((-(2 * (K : ℤ) : ℤ) : ℝ) * z ^ (-(K : ℤ)))) := by ring
            _ = 20 * z ^ (25 : ℕ) - 64 * p1 * z ^ (4 : ℕ) - 40 * p2 - 2 * (K : ℝ) * (A * (r13 1 / z) ^ (K - 20)) := by
                rw [h4, hi, mul_one, htermK]; ring
            _ = _ := by rw [hK_c]; field_simp [hzne]; ring
        rw [hP0, mul_zero, sub_zero] at hmul
        intro h0; rw [h0, mul_zero] at hmul
        exact mul_ne_zero (mul_ne_zero (by norm_num) hzne) hPp hmul.symm
      · have hmul : z ^ (16 : ℕ) * L21 w w = 20 * (z ^ (21 : ℕ) - 11 / 2) := by
          unfold L21; rw [hm20, hm64, show w ^ (23 : ℤ) * w ^ (-87 : ℤ) = z ^ (-16 : ℤ) by rw [mul_comm]; exact hm64]
          have hi : z ^ (16 : ℕ) * z ^ (-16 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ hzne]; simp
          calc z ^ (16 : ℕ) * (20 * z ^ (5 : ℕ) + (-87 * z ^ (-16 : ℤ) - 23 * z ^ (-16 : ℤ)))
              = 20 * z ^ (21 : ℕ) - 110 * (z ^ (16 : ℕ) * z ^ (-16 : ℤ)) := by ring
            _ = 20 * (z ^ (21 : ℕ) - 11 / 2) := by rw [hi]; ring
        have h21 : (11 : ℝ) / 2 < z ^ (21 : ℕ) := by
          have hR1 : R13 1 = 11 / 2 := by unfold R13 S10 C_u; norm_num
          have h1 : (r13 1) ^ (21 : ℕ) < z ^ (21 : ℕ) := pow_lt_pow_left₀ hz (le_of_lt hr1_pos) (by norm_num)
          have h2 : (r13 1) ^ (21 : ℕ) = 11 / 2 := by
            have := rpow_one_div_pow_self (le_of_lt (R13_pos zero_lt_one)) (show (21 : ℕ) ≠ 0 by norm_num)
            simpa [r13, hR1] using this
          linarith
        intro h0; rw [h0, mul_zero] at hmul; linarith
    obtain ⟨he0, he1, hl11, hl12, hl21, hl22⟩ := prefixSys_b23_eval hK41 p3 ⟨4, by omega⟩ c0 p2 p3
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) w w
    exact isNondegenPosLaurentRoot_two_of_det_ne_zero _ _ hw0 hw0
      (by rw [he0, hF1]) (by rw [he1]; unfold F2; ring) (by rw [hl11, hl12, hl21, hl22]; exact hdet)
  -- Assemble ALL 16 distinct nondegenerate positive roots!
  let u7 : Fin 7 → ℝ := Fin.cons u_new u6'
  have hu7_gt1 : ∀ i : Fin 7, 1 < u7 i := fun i =>
    Fin.cases hu_new.1 (fun j => lt_trans hu_mid_gt1 (hu6'_gt j)) i
  have hu7_mono : StrictMono u7 := by
    rw [Fin.strictMono_iff_lt_succ]; intro i
    fin_cases i
    · exact lt_trans hu_new.2 (hu6'_gt 0)
    · exact hu6'_mono (by decide)
    · exact hu6'_mono (by decide)
    · exact hu6'_mono (by decide)
    · exact hu6'_mono (by decide)
    · exact hu6'_mono (by decide)
  have hu7_ok : ∀ i : Fin 7, G13 (u7 i) + Δ_G K (u7 i) = 0 ∧ G13' (u7 i) + Δ_G' K (u7 i) ≠ 0 :=
    fun i => Fin.cases ⟨hun_0, hun_d⟩ hu6'_ok i
  let roots : Fin 16 → (Fin 2 → ℝ) := fun q =>
    if h1 : q.val < 7 then
      let u := u7 ⟨q.val, h1⟩; ![w13 u * t13 u, w13 u / t13 u]
    else if h2 : q.val < 14 then
      let u := u7 ⟨q.val - 7, by omega⟩; ![w13 u / t13 u, w13 u * t13 u]
    else if q.val = 14 then
      ![z_new ^ ((1 : ℝ) / 4), z_new ^ ((1 : ℝ) / 4)]
    else
      ![z_old ^ ((1 : ℝ) / 4), z_old ^ ((1 : ℝ) / 4)]
  have hrat_hi : ∀ {u : ℝ}, 1 < u → (w13 u * t13 u) / (w13 u / t13 u) = (t13 u) ^ (2 : ℕ) := fun hu => by
    have hu0 := lt_trans zero_lt_one hu
    field_simp [ne_of_gt (w13_pos hu0), ne_of_gt (t13_pos hu0)]
  have hrat_lo : ∀ {u : ℝ}, 1 < u → (w13 u / t13 u) / (w13 u * t13 u) = ((t13 u) ^ (2 : ℕ))⁻¹ := fun hu => by
    have hu0 := lt_trans zero_lt_one hu
    field_simp [ne_of_gt (w13_pos hu0), ne_of_gt (t13_pos hu0)]
  have ht2_gt1 : ∀ {u : ℝ}, 1 < u → 1 < (t13 u) ^ (2 : ℕ) := fun hu =>
    one_lt_pow₀ (by unfold t13; exact Real.one_lt_rpow hu (by norm_num)) (by norm_num)
  have ht2_inj : ∀ {a b : ℝ}, 0 < a → 0 < b → (t13 a) ^ (2 : ℕ) = (t13 b) ^ (2 : ℕ) → a = b := fun ha hb heq => by
    have h5 := congrArg (fun s : ℝ => s ^ (5 : ℕ)) heq
    have hpow : ∀ {x : ℝ}, 0 < x → ((t13 x) ^ (2 : ℕ)) ^ (5 : ℕ) = x := fun hx => by
      rw [← pow_mul]; exact rpow_one_div_pow_self (le_of_lt hx) (by norm_num)
    rwa [hpow ha, hpow hb] at h5
  refine ⟨K, p3, hK41, hp3_pos, roots, ?_, ?_⟩
  · intro q1 q2 heq
    have hrat : roots q1 0 / roots q1 1 = roots q2 0 / roots q2 1 := by rw [heq]
    have hzn0 : 0 < z_new := lt_trans hr1_pos hzn_gt
    have hzo0 : 0 < z_old := lt_trans (lt_trans hr1_pos hzn_gt) (lt_trans hzn_lt hzo_gt)
    by_cases h11 : q1.val < 7 <;> by_cases h21 : q2.val < 7
    · simp only [roots, dif_pos h11, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one,
        hrat_hi (hu7_gt1 _)] at hrat
      have hu := ht2_inj (lt_trans zero_lt_one (hu7_gt1 _)) (lt_trans zero_lt_one (hu7_gt1 _)) hrat
      exact Fin.ext (by simpa using congrArg Fin.val (hu7_mono.injective hu))
    · by_cases h22 : q2.val < 14
      · simp only [roots, dif_pos h11, dif_neg h21, dif_pos h22, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrat_hi (hu7_gt1 _), hrat_lo (hu7_gt1 _)] at hrat
        linarith [ht2_gt1 (hu7_gt1 ⟨q1.val, h11⟩), inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q2.val - 7, by omega⟩))]
      · by_cases h23 : q2.val = 14
        · simp only [roots, dif_pos h11, dif_neg h21, dif_neg h22, if_pos h23, Matrix.cons_val_zero, Matrix.cons_val_one,
            hrat_hi (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzn0 _))] at hrat
          linarith [ht2_gt1 (hu7_gt1 ⟨q1.val, h11⟩)]
        · simp only [roots, dif_pos h11, dif_neg h21, dif_neg h22, if_neg h23, Matrix.cons_val_zero, Matrix.cons_val_one,
            hrat_hi (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzo0 _))] at hrat
          linarith [ht2_gt1 (hu7_gt1 ⟨q1.val, h11⟩)]
    · by_cases h12 : q1.val < 14
      · simp only [roots, dif_neg h11, dif_pos h12, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrat_hi (hu7_gt1 _), hrat_lo (hu7_gt1 _)] at hrat
        linarith [ht2_gt1 (hu7_gt1 ⟨q2.val, h21⟩), inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q1.val - 7, by omega⟩))]
      · by_cases h13 : q1.val = 14
        · simp only [roots, dif_neg h11, dif_neg h12, if_pos h13, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one,
            hrat_hi (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzn0 _))] at hrat
          linarith [ht2_gt1 (hu7_gt1 ⟨q2.val, h21⟩)]
        · simp only [roots, dif_neg h11, dif_neg h12, if_neg h13, dif_pos h21, Matrix.cons_val_zero, Matrix.cons_val_one,
            hrat_hi (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzo0 _))] at hrat
          linarith [ht2_gt1 (hu7_gt1 ⟨q2.val, h21⟩)]
    · by_cases h12 : q1.val < 14 <;> by_cases h22 : q2.val < 14
      · simp only [roots, dif_neg h11, dif_pos h12, dif_neg h21, dif_pos h22, Matrix.cons_val_zero, Matrix.cons_val_one,
          hrat_lo (hu7_gt1 _)] at hrat
        have hu := ht2_inj (lt_trans zero_lt_one (hu7_gt1 _)) (lt_trans zero_lt_one (hu7_gt1 _)) (inv_injective hrat)
        have hv := congrArg Fin.val (hu7_mono.injective hu); exact Fin.ext (by simp at hv; omega)
      · by_cases h23 : q2.val = 14
        · simp only [roots, dif_neg h11, dif_pos h12, dif_neg h21, dif_neg h22, if_pos h23, Matrix.cons_val_zero,
            Matrix.cons_val_one, hrat_lo (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzn0 _))] at hrat
          linarith [inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q1.val - 7, by omega⟩))]
        · simp only [roots, dif_neg h11, dif_pos h12, dif_neg h21, dif_neg h22, if_neg h23, Matrix.cons_val_zero,
            Matrix.cons_val_one, hrat_lo (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzo0 _))] at hrat
          linarith [inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q1.val - 7, by omega⟩))]
      · by_cases h13 : q1.val = 14
        · simp only [roots, dif_neg h11, dif_neg h12, if_pos h13, dif_neg h21, dif_pos h22, Matrix.cons_val_zero,
            Matrix.cons_val_one, hrat_lo (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzn0 _))] at hrat
          linarith [inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q2.val - 7, by omega⟩))]
        · simp only [roots, dif_neg h11, dif_neg h12, if_neg h13, dif_neg h21, dif_pos h22, Matrix.cons_val_zero,
            Matrix.cons_val_one, hrat_lo (hu7_gt1 _), div_self (ne_of_gt (Real.rpow_pos_of_pos hzo0 _))] at hrat
          linarith [inv_lt_one_of_one_lt₀ (ht2_gt1 (hu7_gt1 ⟨q2.val - 7, by omega⟩))]
      · have h0 := congrFun heq 0
        by_cases h13 : q1.val = 14 <;> by_cases h23 : q2.val = 14
        · exact Fin.ext (by omega)
        · simp only [roots, dif_neg h11, dif_neg h12, if_pos h13, dif_neg h21, dif_neg h22, if_neg h23,
            Matrix.cons_val_zero] at h0
          have h4 := congrArg (fun s : ℝ => s ^ (4 : ℕ)) h0
          have h4n : (z_new ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = z_new := by
            simpa only [Nat.cast_ofNat] using rpow_one_div_pow_self (le_of_lt hzn0) (show (4 : ℕ) ≠ 0 by norm_num)
          have h4o : (z_old ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = z_old := by
            simpa only [Nat.cast_ofNat] using rpow_one_div_pow_self (le_of_lt hzo0) (show (4 : ℕ) ≠ 0 by norm_num)
          rw [h4n, h4o] at h4
          linarith
        · simp only [roots, dif_neg h11, dif_neg h12, if_neg h13, dif_neg h21, dif_neg h22, if_pos h23,
            Matrix.cons_val_zero] at h0
          have h4 := congrArg (fun s : ℝ => s ^ (4 : ℕ)) h0
          have h4n : (z_new ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = z_new := by
            simpa only [Nat.cast_ofNat] using rpow_one_div_pow_self (le_of_lt hzn0) (show (4 : ℕ) ≠ 0 by norm_num)
          have h4o : (z_old ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = z_old := by
            simpa only [Nat.cast_ofNat] using rpow_one_div_pow_self (le_of_lt hzo0) (show (4 : ℕ) ≠ 0 by norm_num)
          rw [h4o, h4n] at h4
          linarith
        · exact Fin.ext (by omega)
  · intro q
    by_cases h1 : q.val < 7
    · simp only [roots, dif_pos h1]; exact (mk_pair4 (hu7_gt1 _) (hu7_ok _).1 (hu7_ok _).2).1
    · by_cases h2 : q.val < 14
      · simp only [roots, dif_neg h1, dif_pos h2]; exact (mk_pair4 (hu7_gt1 _) (hu7_ok _).1 (hu7_ok _).2).2
      · by_cases h3 : q.val = 14
        · simp only [roots, dif_neg h1, dif_neg h2, if_pos h3]; exact mk_diag4 hzn_gt hPn_0 hPn_d
        · simp only [roots, dif_neg h1, dif_neg h2, if_neg h3]; exact mk_diag4 (lt_trans (lt_trans hzn_gt hzn_lt) hzo_gt) hPo_0 hPo_d

/-- **Nested Tower `1 → 3 → 3 → 13 → 16`** (`NestedTower 2 4 ![1, 3, 3, 13, 16]`). -/
theorem towerB23_k4 : Nonempty (NestedTower 2 4 ![1, 3, 3, 13, 16]) := by
  obtain ⟨K, p3, hK, _, r16, hr16_inj, hr16_ok⟩ := exists_origin_spike_16
  refine ⟨NestedTower.ofUnshifted (b23Exps K) (b23Exps_inj hK) (b23Coeffs p3) (fun l => ?_)⟩
  fin_cases l
  · exact floor0_roots hK p3
  · exact floor1_roots hK p3
  · exact floor2_roots hK p3
  · exact floor3_roots hK p3
  · exact ⟨r16, hr16_inj, hr16_ok⟩

/-- **New World Record `B(2, 4) ≥ 16 > 15`**, 100% machine-checked in Lean 4! -/
theorem bound_B24_ge_16 : AttainsFewnomialBound 2 4 16 := by
  obtain ⟨T⟩ := towerB23_k4
  exact T.toAttainsFewnomialBound

/-- **New World Record `B(3, 4) ≥ 36 > 35`**, proved by 1-step Elevator Lift of `1 → 3 → 3 → 13 → 16`! -/
theorem bound_B34_ge_36 : AttainsFewnomialBound 3 4 36 := by
  obtain ⟨T⟩ := towerB23_k4
  obtain ⟨T3⟩ := T.elevatorLift
  have hval : liftCounts ![1, 3, 3, 13, 16] ⟨4, by omega⟩ = 36 := by decide
  rw [← hval]
  exact T3.toAttainsFewnomialBound

end WitnessB23Tower
end FewnomialElevator
