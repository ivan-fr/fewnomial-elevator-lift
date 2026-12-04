import FewnomialElevator.NestedTower
import FewnomialElevator.SymmetricReduction

open scoped BigOperators

namespace FewnomialElevator

/-! # 2D Exponential-Step Slice Induction (`ExponentialSlice`)

This module proves a general, purely elementary 2D inductive extension theorem for
`NestedTower 2 k R`:

Given a 2D `NestedTower 2 k R` whose top floor `k` (`k + 3` monomials) has:
1. A unique strictly maximal `x`-exponent `A_max` attained at index `j_lead` with nonzero
   first-equation coefficient `c_lead = coeffs 0 j_lead ≠ 0`,
2. A horizontal log-slice `v_*` strictly above the `y`-log-coordinates of all `R k`
   top-floor nondegenerate positive roots,
3. `S` distinct simple roots `u_1, ..., u_S` of the 1D slice `u ↦ F₁(exp u, exp v_*) = 0`,
   with an active subset `active ⊆ Fin S` on which `F₂(exp u_q, exp v_*)` shares a common
   strict sign `σ₂ ∈ {+1, -1}`,

we can append ONE new monomial `![A_max + 1, (D : ℤ)]` (for large `D : ℕ`) with coefficients
`(c_new, d_new)` (choosing `d_new` of sign `-σ₂` at Stage A `D → ∞`, then tiny `c_new` of sign
opposite to `c_lead` at Stage B `δ → 0⁺`) to obtain a `SliceTower (k + 1) R' (S + 1)` with:
- Top-floor root count `R' (k + 1) = R k + active.card` (all previous floors unchanged!),
- `S + 1` distinct simple slice roots on a new horizontal log-slice `v_**` strictly above all
  `R k + active.card` top-floor roots,
- **ALL** `S + 1` new slice roots active (`active' = Finset.univ`) with common sign `-σ₂`!

Iterating `SliceTower.step` `t` times adds `+active.card, +(S+1), +(S+2), ..., +(S+t-1)` roots
at floors `k+1, k+2, ..., k+t`, matching Bihan's quadratic growth `C(k + 2, 2)` forever while
preserving any positive surplus!

We also provide elementary invariance lemmas:
- `NestedTower.mapGL2Z`: unimodular `GL₂(ℤ)` toric coordinate change preserves `NestedTower 2 k R`.
- `NestedTower.rowComb`: invertible `2 × 2` row combination `(F₁ + λ F₂, F₂)` preserves `NestedTower 2 k R`.
-/

namespace ExponentialSlice

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin1_eq (i : Fin 1) : i = 0 := by
  fin_cases i; rfl

/-! ## Section 1: Elementary `GL₂(ℤ)` Coordinate Change & Row Operations for 2D Towers -/

/-- Apply a `2 × 2` integer matrix `M = [[a, b], [c, d]]` with `a * d - b * c = 1`
    to exponent vectors: `(p, q) ↦ (p * d - q * c, -p * b + q * a)`.
    Corresponds to `X = x^a y^b, Y = x^c y^d`, i.e., in log-coordinates
    `U = a u + b v, V = c u + d v`, `u = d U - b V, v = -c U + a V`. -/
def gl2zExp (a b c d : ℤ) (α : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![α 0 * d - α 1 * c, -α 0 * b + α 1 * a]

lemma gl2zExp_zero (a b c d : ℤ) : gl2zExp a b c d 0 = 0 := by
  funext i; fin_cases i <;> simp [gl2zExp]

lemma gl2zExp_inj {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    Function.Injective (gl2zExp a b c d) := by
  intro α β h
  have h0 : α 0 * d - α 1 * c = β 0 * d - β 1 * c := by
    have := congrFun h 0; simpa [gl2zExp] using this
  have h1 : -α 0 * b + α 1 * a = -β 0 * b + β 1 * a := by
    have := congrFun h 1; simpa [gl2zExp] using this
  funext i
  rcases fin2_eq i with rfl | rfl
  · have : (α 0 - β 0) * (a * d - b * c) = 0 := by
      linear_combination a * h0 + c * h1
    rw [hdet, mul_one] at this; linarith
  · have : (α 1 - β 1) * (a * d - b * c) = 0 := by
      linear_combination b * h0 + d * h1
    rw [hdet, mul_one] at this; linarith

/-- Forward log-coordinate map `(u, v) ↦ (a u + b v, c u + d v)`. -/
def gl2zLog (a b c d : ℤ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(a : ℝ) * w 0 + (b : ℝ) * w 1, (c : ℝ) * w 0 + (d : ℝ) * w 1]

lemma gl2zLog_inj {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    Function.Injective (gl2zLog a b c d) := by
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  intro u v h
  have h0 : (a : ℝ) * u 0 + (b : ℝ) * u 1 = (a : ℝ) * v 0 + (b : ℝ) * v 1 := by
    have := congrFun h 0; simpa [gl2zLog] using this
  have h1 : (c : ℝ) * u 0 + (d : ℝ) * u 1 = (c : ℝ) * v 0 + (d : ℝ) * v 1 := by
    have := congrFun h 1; simpa [gl2zLog] using this
  funext i
  rcases fin2_eq i with rfl | rfl
  · have : (u 0 - v 0) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) = 0 := by
      linear_combination (d : ℝ) * h0 - (b : ℝ) * h1
    rw [hdetR, mul_one] at this; linarith
  · have : (u 1 - v 1) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) = 0 := by
      linear_combination -(c : ℝ) * h0 + (a : ℝ) * h1
    rw [hdetR, mul_one] at this; linarith

lemma expDot_gl2z {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (α : Fin 2 → ℤ) (w : Fin 2 → ℝ) :
    expDot (gl2zExp a b c d α) (gl2zLog a b c d w) = expDot α w := by
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  unfold expDot gl2zExp gl2zLog
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul,
    Int.cast_add, Int.cast_neg]
  linear_combination ((α 0 : ℝ) * w 0 + (α 1 : ℝ) * w 1) * hdetR

/-- Transform a 2D `NestedTower` by a unimodular `GL₂(ℤ)` coordinate change (`a*d - b*c = 1`). -/
noncomputable def mapGL2Z {k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower 2 k R) (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    NestedTower 2 k R where
  exps := gl2zExp a b c d ∘ T.exps
  exps_inj := (gl2zExp_inj hdet).comp T.exps_inj
  exps_zero := by simp only [Function.comp_apply, T.exps_zero, gl2zExp_zero]
  coeffs := T.coeffs
  prefix_roots := by
    intro l
    obtain ⟨roots, hinj, hvalid⟩ := T.prefix_roots l
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    refine ⟨fun q => expVec (gl2zLog a b c d (fun i => Real.log (roots q i))), ?_, ?_⟩
    · intro q1 q2 heq
      have hlog : gl2zLog a b c d (fun i => Real.log (roots q1 i)) =
          gl2zLog a b c d (fun i => Real.log (roots q2 i)) := by
        funext i
        have := congrFun heq i
        exact Real.exp_injective (by simpa [expVec] using this)
      have hlog2 := gl2zLog_inj hdet hlog
      apply hinj
      funext i
      have h1 : 0 < roots q1 i := (hvalid q1).1 i
      have h2 : 0 < roots q2 i := (hvalid q2).1 i
      have := congrFun hlog2 i
      exact Real.log_injOn_pos h1 h2 this
    · intro q
      let w : Fin 2 → ℝ := fun i => Real.log (roots q i)
      have hroot_eq : expVec w = roots q := by
        funext i; exact Real.exp_log ((hvalid q).1 i)
      have hmono_eq : ∀ j : Fin (2 + k + 1),
          evalLaurentMono ((gl2zExp a b c d ∘ T.exps) j) (expVec (gl2zLog a b c d w)) =
            evalLaurentMono (T.exps j) (roots q) := by
        intro j
        simp only [Function.comp_apply]
        rw [evalLaurentMono_expVec_eq, expDot_gl2z hdet, ← evalLaurentMono_expVec_eq, hroot_eq]
      refine ⟨fun i => Real.exp_pos _, ?_, ?_⟩
      · intro i
        unfold towerPrefixSys
        rw [evalLaurent_indexedLaurentPoly _ ((gl2zExp_inj hdet).comp T.exps_inj)]
        have h0 := (hvalid q).2.1 i
        unfold towerPrefixSys at h0
        rw [evalLaurent_indexedLaurentPoly _ T.exps_inj] at h0
        rw [← h0]
        exact Finset.sum_congr rfl (fun j _ => by rw [hmono_eq j])
      · intro v hv
        -- Pull back kernel vector `v` via `v' = ![d * v 0 - b * v 1, -c * v 0 + a * v 1]`
        let v' : Fin 2 → ℝ := ![(d : ℝ) * v 0 - (b : ℝ) * v 1, -(c : ℝ) * v 0 + (a : ℝ) * v 1]
        have hv' : ∀ i : Fin 2,
            ∑ r : Fin 2, logDerivLaurent (towerPrefixSys T.exps T.coeffs l i) r (roots q) * v' r = 0 := by
          intro i
          have hvi := hv i
          unfold towerPrefixSys at hvi ⊢
          simp_rw [logDerivLaurent_indexedLaurentPoly _ ((gl2zExp_inj hdet).comp T.exps_inj)] at hvi
          simp_rw [logDerivLaurent_indexedLaurentPoly _ T.exps_inj]
          rw [← hvi, Fin.sum_univ_two, Fin.sum_univ_two]
          simp_rw [Finset.sum_mul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hmono_eq j]
          simp only [Function.comp_apply, gl2zExp, v', Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg]
          ring
        have hv'_zero : v' = 0 := (hvalid q).2.2 v' hv'
        have h0 : (d : ℝ) * v 0 - (b : ℝ) * v 1 = 0 := by
          have := congrFun hv'_zero 0; simpa [v'] using this
        have h1 : -(c : ℝ) * v 0 + (a : ℝ) * v 1 = 0 := by
          have := congrFun hv'_zero 1; simpa [v'] using this
        funext i
        rcases fin2_eq i with rfl | rfl
        · have : v 0 * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) = 0 := by
            linear_combination (a : ℝ) * h0 + (b : ℝ) * h1
          rw [hdetR, mul_one] at this; exact this
        · have : v 1 * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) = 0 := by
            linear_combination (c : ℝ) * h0 + (d : ℝ) * h1
          rw [hdetR, mul_one] at this; exact this

/-- Replace the first equation `F₁` by `F₁ + lam * F₂` across all floors of a 2D `NestedTower`. -/
noncomputable def rowComb {k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower 2 k R) (lam : ℝ) : NestedTower 2 k R where
  exps := T.exps
  exps_inj := T.exps_inj
  exps_zero := T.exps_zero
  coeffs := fun i j => if i = 0 then T.coeffs 0 j + lam * T.coeffs 1 j else T.coeffs 1 j
  prefix_roots := by
    intro l
    obtain ⟨roots, hinj, hvalid⟩ := T.prefix_roots l
    refine ⟨roots, hinj, fun q => ?_⟩
    refine ⟨(hvalid q).1, ?_, ?_⟩
    · intro i
      unfold towerPrefixSys
      rw [evalLaurent_indexedLaurentPoly _ T.exps_inj]
      have h0 := (hvalid q).2.1 0
      have h1 := (hvalid q).2.1 1
      unfold towerPrefixSys at h0 h1
      rw [evalLaurent_indexedLaurentPoly _ T.exps_inj] at h0 h1
      rcases fin2_eq i with rfl | rfl
      · simp only [↓reduceIte]
        have hsum : ∑ j ∈ prefixIdx 2 k l.val, (T.coeffs 0 j + lam * T.coeffs 1 j) * evalLaurentMono (T.exps j) (roots q) =
            (∑ j ∈ prefixIdx 2 k l.val, T.coeffs 0 j * evalLaurentMono (T.exps j) (roots q)) +
            lam * (∑ j ∈ prefixIdx 2 k l.val, T.coeffs 1 j * evalLaurentMono (T.exps j) (roots q)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsum, h0, h1]; ring
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact h1
    · intro v hv
      apply (hvalid q).2.2 v
      intro i
      have hv0 := hv 0
      have hv1 := hv 1
      unfold towerPrefixSys at hv0 hv1 ⊢
      simp_rw [logDerivLaurent_indexedLaurentPoly _ T.exps_inj] at hv0 hv1 ⊢
      rcases fin2_eq i with rfl | rfl
      · simp only [↓reduceIte] at hv0
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hv1
        have hcomb :
            ∑ r : Fin 2, (∑ j ∈ prefixIdx 2 k l.val, (T.coeffs 0 j + lam * T.coeffs 1 j) * (T.exps j r : ℝ) * evalLaurentMono (T.exps j) (roots q)) * v r =
            (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 k l.val, T.coeffs 0 j * (T.exps j r : ℝ) * evalLaurentMono (T.exps j) (roots q)) * v r) +
            lam * (∑ r : Fin 2, (∑ j ∈ prefixIdx 2 k l.val, T.coeffs 1 j * (T.exps j r : ℝ) * evalLaurentMono (T.exps j) (roots q)) * v r) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hcomb, hv1] at hv0
        linarith
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hv1
        exact hv1

/-! ## Section 2: `SliceTower` Data Structure & Log-Coordinate Evaluation Helpers -/

/-- A 2D nested tower at codimension `k` equipped with a strictly maximal `x`-exponent `A_max`,
    a horizontal log-slice `v_star` strictly above all top-floor roots, and `S` distinct simple
    slice roots of `F₁(·, v_star) = 0` whose `active` subset has uniform strict sign `σ₂` in `F₂`. -/
structure SliceTower (k : ℕ) (R : Fin (k + 1) → ℕ) (S : ℕ) where
  tower : NestedTower 2 k R
  A_max : ℤ
  j_lead : Fin (2 + k + 1)
  hA_lead : tower.exps j_lead 0 = A_max
  hA_strict : ∀ j : Fin (2 + k + 1), j ≠ j_lead → tower.exps j 0 < A_max
  hlead_ne : tower.coeffs 0 j_lead ≠ 0
  top_roots : Fin (R ⟨k, Nat.lt_succ_self k⟩) → (Fin 2 → ℝ)
  top_roots_inj : Function.Injective top_roots
  top_roots_valid : ∀ q,
    IsNondegenPosLaurentRoot (towerPrefixSys tower.exps tower.coeffs ⟨k, Nat.lt_succ_self k⟩)
      (expVec (top_roots q))
  v_star : ℝ
  hv_above : ∀ q, top_roots q 1 < v_star
  u_slice : Fin S → ℝ
  hu_inj : Function.Injective u_slice
  hu_root : ∀ q,
    evalLaurent (towerPrefixSys tower.exps tower.coeffs ⟨k, Nat.lt_succ_self k⟩ 0)
      (expVec ![u_slice q, v_star]) = 0
  hu_deriv : ∀ q,
    logDerivLaurent (towerPrefixSys tower.exps tower.coeffs ⟨k, Nat.lt_succ_self k⟩ 0) 0
      (expVec ![u_slice q, v_star]) ≠ 0
  σ₂ : ℝ
  hσ₂ : σ₂ = 1 ∨ σ₂ = -1
  active : Finset (Fin S)
  hu_f2_sgn : ∀ q ∈ active,
    0 < σ₂ * evalLaurent (towerPrefixSys tower.exps tower.coeffs ⟨k, Nat.lt_succ_self k⟩ 1)
      (expVec ![u_slice q, v_star])

lemma prefixIdx_top_eq_univ (n k : ℕ) :
    prefixIdx n k k = Finset.univ := by
  ext j
  simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

/-- Direct sum form of the top-floor equations in log-coordinates `(u, v)`. -/
noncomputable def evalTop {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (i : Fin 2) (w : Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin (2 + k + 1), coeffs i j * Real.exp (expDot (exps j) w)

noncomputable def jacTop {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i r =>
    ∑ j : Fin (2 + k + 1), coeffs i j * (exps j r : ℝ) * Real.exp (expDot (exps j) w))

lemma evalLaurent_top_eq {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (hexp : Function.Injective exps) (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ)
    (i : Fin 2) (w : Fin 2 → ℝ) :
    evalLaurent (towerPrefixSys exps coeffs ⟨k, Nat.lt_succ_self k⟩ i) (expVec w) =
      evalTop exps coeffs i w := by
  unfold towerPrefixSys evalTop
  rw [evalLaurent_indexedLaurentPoly _ hexp, prefixIdx_top_eq_univ]
  simp_rw [evalLaurentMono_expVec_eq]

lemma logDerivLaurent_top_eq {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (hexp : Function.Injective exps) (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ)
    (i r : Fin 2) (w : Fin 2 → ℝ) :
    logDerivLaurent (towerPrefixSys exps coeffs ⟨k, Nat.lt_succ_self k⟩ i) r (expVec w) =
      jacTop exps coeffs w i r := by
  unfold towerPrefixSys jacTop
  rw [logDerivLaurent_indexedLaurentPoly _ hexp, prefixIdx_top_eq_univ]
  simp only [Matrix.of_apply]
  simp_rw [evalLaurentMono_expVec_eq]

lemma hasFDerivAt_evalTop {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (w : Fin 2 → ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ => fun i : Fin 2 => evalTop exps coeffs i x)
      (mulVecCLM (jacTop exps coeffs w)) w := by
  unfold mulVecCLM
  rw [hasFDerivAt_pi]
  intro i
  have hterm : ∀ j : Fin (2 + k + 1),
      HasFDerivAt (fun x : Fin 2 → ℝ => coeffs i j * Real.exp (expDot (exps j) x))
        (coeffs i j • (∑ r : Fin 2, ((exps j r : ℝ) * Real.exp (expDot (exps j) w)) • projCoord r)) w :=
    fun j => (hasFDerivAt_expDot_exp (exps j) w).const_mul (coeffs i j)
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hterm j)
  convert hsum using 1
  · funext x; unfold evalTop; simp [Finset.sum_apply]
  · ext v
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      projCoord_apply, smul_eq_mul, jacTop, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => by ring))

lemma continuous_evalTop {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (i : Fin 2) :
    Continuous (evalTop exps coeffs i) := by
  unfold evalTop
  exact continuous_finset_sum _ (fun j _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_expDot (exps j))))

lemma continuous_jacTop {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (i r : Fin 2) :
    Continuous (fun w => jacTop exps coeffs w i r) := by
  unfold jacTop
  simp only [Matrix.of_apply]
  exact continuous_finset_sum _ (fun j _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_expDot (exps j))))

/-- 1D derivative of `u ↦ evalTop exps coeffs i ![u, v]` is `jacTop exps coeffs ![u, v] i 0`. -/
lemma hasDerivAt_evalTop_slice {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (i : Fin 2) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => evalTop exps coeffs i ![t, v])
      (jacTop exps coeffs ![u, v] i 0) u := by
  have hterm : ∀ j : Fin (2 + k + 1),
      HasDerivAt (fun t : ℝ => coeffs i j * Real.exp (expDot (exps j) ![t, v]))
        (coeffs i j * (exps j 0 : ℝ) * Real.exp (expDot (exps j) ![u, v])) u := by
    intro j
    have hlin : HasDerivAt (fun t : ℝ => (exps j 0 : ℝ) * t + (exps j 1 : ℝ) * v)
        (exps j 0 : ℝ) u := by
      simpa using ((hasDerivAt_id u).const_mul (exps j 0 : ℝ)).add_const ((exps j 1 : ℝ) * v)
    have hexp := (Real.hasDerivAt_exp _).comp u hlin
    have hmul := hexp.const_mul (coeffs i j)
    convert hmul using 1
    · funext t; unfold expDot; rw [Fin.sum_univ_two]; simp
    · unfold expDot; rw [Fin.sum_univ_two]; simp; ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => hterm j)
  convert hsum using 1
  · funext t; unfold evalTop; simp [Finset.sum_apply]
  · unfold jacTop; simp

lemma isNondegenPosLaurentRoot_top_iff {k : ℕ}
    (exps : Fin (2 + k + 1) → (Fin 2 → ℤ)) (hexp : Function.Injective exps)
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (w : Fin 2 → ℝ) :
    IsNondegenPosLaurentRoot (towerPrefixSys exps coeffs ⟨k, Nat.lt_succ_self k⟩) (expVec w) ↔
      (∀ i, evalTop exps coeffs i w = 0) ∧
      (∀ v : Fin 2 → ℝ, (jacTop exps coeffs w).mulVec v = 0 → v = 0) := by
  constructor
  · intro ⟨_, heval, hker⟩
    refine ⟨fun i => by rw [← evalLaurent_top_eq exps hexp]; exact heval i, fun v hv => hker v ?_⟩
    intro i
    have hvi := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, logDerivLaurent_top_eq exps hexp] using hvi
  · intro ⟨heval, hker⟩
    refine ⟨fun i => Real.exp_pos _, fun i => by rw [evalLaurent_top_eq exps hexp]; exact heval i,
      fun v hv => hker v ?_⟩
    funext i
    simpa [Matrix.mulVec, dotProduct, logDerivLaurent_top_eq exps hexp] using hv i

/-- Helper: extending exponent table by one fresh monomial `e_new`. -/
def snocExp {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ)) (e_new : Fin 2 → ℤ) :
    Fin (2 + (k + 1) + 1) → (Fin 2 → ℤ) :=
  Fin.snoc exps e_new

/-- Helper: extending coefficient table by `(c_new, d_new)` at the last monomial. -/
def snocCoeffs {k : ℕ} (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (c_new d_new : ℝ) :
    Fin 2 → Fin (2 + (k + 1) + 1) → ℝ :=
  fun i => Fin.snoc (coeffs i) (if i = 0 then c_new else d_new)

lemma snocExp_inj {k : ℕ} {exps : Fin (2 + k + 1) → (Fin 2 → ℤ)}
    (hexp : Function.Injective exps) {e_new : Fin 2 → ℤ}
    (hfresh : ∀ j, exps j ≠ e_new) :
    Function.Injective (snocExp exps e_new) := by
  intro a b
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · refine Fin.lastCases (fun _ => rfl) (fun b' hb => ?_) b
    exfalso; simp only [snocExp, Fin.snoc_last, Fin.snoc_castSucc] at hb
    exact hfresh b' hb.symm
  · refine Fin.lastCases (fun hb => ?_) (fun b' hb => ?_) b
    · exfalso; simp only [snocExp, Fin.snoc_last, Fin.snoc_castSucc] at hb
      exact hfresh a' hb
    · simp only [snocExp, Fin.snoc_castSucc] at hb
      exact congrArg Fin.castSucc (hexp hb)

lemma snocExp_last {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ)) (e_new : Fin 2 → ℤ) :
    snocExp exps e_new (Fin.last (2 + k + 1)) = e_new := by
  simp [snocExp, Fin.snoc]; intro h; omega

lemma snocCoeffs_last {k : ℕ} (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (c_new d_new : ℝ) (i : Fin 2) :
    snocCoeffs coeffs c_new d_new i (Fin.last (2 + k + 1)) = if i = 0 then c_new else d_new := by
  simp [snocCoeffs, Fin.snoc]; intro h; omega

lemma snocExp_zero {k : ℕ} {exps : Fin (2 + k + 1) → (Fin 2 → ℤ)}
    (hz : exps ⟨0, by omega⟩ = 0) (e_new : Fin 2 → ℤ) :
    snocExp exps e_new ⟨0, by omega⟩ = 0 := by
  have h0 : (⟨0, by omega⟩ : Fin (2 + (k + 1) + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
  rw [h0, snocExp, Fin.snoc_castSucc]
  exact hz

lemma evalTop_snoc {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (e_new : Fin 2 → ℤ) (c_new d_new : ℝ)
    (i : Fin 2) (w : Fin 2 → ℝ) :
    evalTop (snocExp exps e_new) (snocCoeffs coeffs c_new d_new) i w =
      evalTop exps coeffs i w +
        (if i = 0 then c_new else d_new) * Real.exp (expDot e_new w) := by
  unfold evalTop snocExp snocCoeffs
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

lemma jacTop_snoc {k : ℕ} (exps : Fin (2 + k + 1) → (Fin 2 → ℤ))
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (e_new : Fin 2 → ℤ) (c_new d_new : ℝ)
    (w : Fin 2 → ℝ) (i r : Fin 2) :
    jacTop (snocExp exps e_new) (snocCoeffs coeffs c_new d_new) w i r =
      jacTop exps coeffs w i r +
        (if i = 0 then c_new else d_new) * (e_new r : ℝ) * Real.exp (expDot e_new w) := by
  unfold jacTop snocExp snocCoeffs
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- Old prefix floors `l ≤ k` are literally identical after `snocExp` / `snocCoeffs`! -/
lemma towerPrefixSys_snoc_castSucc {k : ℕ}
    (exps : Fin (2 + k + 1) → (Fin 2 → ℤ)) (hexp : Function.Injective exps)
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (e_new : Fin 2 → ℤ) (hfresh : ∀ j, exps j ≠ e_new)
    (c_new d_new : ℝ) (l : Fin (k + 1)) (i : Fin 2) (x : Fin 2 → ℝ) :
    evalLaurent (towerPrefixSys (snocExp exps e_new) (snocCoeffs coeffs c_new d_new) l.castSucc i) x =
      evalLaurent (towerPrefixSys exps coeffs l i) x := by
  unfold towerPrefixSys
  rw [evalLaurent_indexedLaurentPoly _ (snocExp_inj hexp hfresh),
      evalLaurent_indexedLaurentPoly _ hexp]
  have himg : prefixIdx 2 (k + 1) l.castSucc.val =
      (prefixIdx 2 k l.val).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
    ext j
    simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.val_castSucc]
    constructor
    · intro hj
      have hlt : j.val < 2 + k + 1 := by omega
      exact ⟨⟨j.val, hlt⟩, hj, by ext; rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact hj'
  rw [himg, Finset.sum_map]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [snocExp, snocCoeffs]

lemma logDeriv_towerPrefixSys_snoc_castSucc {k : ℕ}
    (exps : Fin (2 + k + 1) → (Fin 2 → ℤ)) (hexp : Function.Injective exps)
    (coeffs : Fin 2 → Fin (2 + k + 1) → ℝ) (e_new : Fin 2 → ℤ) (hfresh : ∀ j, exps j ≠ e_new)
    (c_new d_new : ℝ) (l : Fin (k + 1)) (i r : Fin 2) (x : Fin 2 → ℝ) :
    logDerivLaurent (towerPrefixSys (snocExp exps e_new) (snocCoeffs coeffs c_new d_new) l.castSucc i) r x =
      logDerivLaurent (towerPrefixSys exps coeffs l i) r x := by
  unfold towerPrefixSys
  rw [logDerivLaurent_indexedLaurentPoly _ (snocExp_inj hexp hfresh),
      logDerivLaurent_indexedLaurentPoly _ hexp]
  have himg : prefixIdx 2 (k + 1) l.castSucc.val =
      (prefixIdx 2 k l.val).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
    ext j
    simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.val_castSucc]
    constructor
    · intro hj
      have hlt : j.val < 2 + k + 1 := by omega
      exact ⟨⟨j.val, hlt⟩, hj, by ext; rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact hj'
  rw [himg, Finset.sum_map]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [snocExp, snocCoeffs]

/-! ## Section 3: Main Inductive Step (`SliceTower.step`) -/

/-- Helper: 1D persistence of `S` simple roots of `u ↦ F₁(u, v)` for `v` near `v_star`,
    plus sign preservation of `σ₂ * F₂(u_q, v)` for `q ∈ active`. -/
private lemma exists_slice_nbhd {k : ℕ} {R : Fin (k + 1) → ℕ} {S : ℕ}
    (ST : SliceTower k R S) :
    ∃ (η ρ : ℝ), 0 < η ∧ 0 < ρ ∧
      (∀ q₁ q₂ : Fin S, q₁ ≠ q₂ → 2 * ρ < |ST.u_slice q₁ - ST.u_slice q₂|) ∧
      (∀ q : Fin S, ∀ v ∈ Set.Icc ST.v_star (ST.v_star + η),
        ∃ u ∈ Set.Ioo (ST.u_slice q - ρ) (ST.u_slice q + ρ),
          evalTop ST.tower.exps ST.tower.coeffs 0 ![u, v] = 0 ∧
          jacTop ST.tower.exps ST.tower.coeffs ![u, v] 0 0 ≠ 0) ∧
      (∀ q ∈ ST.active, ∀ u ∈ Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ),
        ∀ v ∈ Set.Icc ST.v_star (ST.v_star + η),
          0 < ST.σ₂ * evalTop ST.tower.exps ST.tower.coeffs 1 ![u, v]) := by
  set F1 := evalTop ST.tower.exps ST.tower.coeffs 0
  set F2 := evalTop ST.tower.exps ST.tower.coeffs 1
  set dF1 := fun w => jacTop ST.tower.exps ST.tower.coeffs w 0 0
  have hF1_cont : Continuous F1 := continuous_evalTop _ _ 0
  have hF2_cont : Continuous F2 := continuous_evalTop _ _ 1
  have hdF1_cont : Continuous dF1 := continuous_jacTop _ _ 0 0
  -- Step 1: pairwise separation of `u_slice`
  have hsep : ∃ ρ₀ > 0, ∀ q₁ q₂ : Fin S, q₁ ≠ q₂ → 2 * ρ₀ < |ST.u_slice q₁ - ST.u_slice q₂| := by
    by_cases hS : ∃ p : Fin S × Fin S, p.1 ≠ p.2
    · set P := (Finset.univ : Finset (Fin S × Fin S)).filter (fun p => p.1 ≠ p.2)
      have hPne : P.Nonempty := by
        obtain ⟨p, hp⟩ := hS
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      obtain ⟨p_min, hp_mem, hp_min⟩ :=
        P.exists_min_image (fun p => |ST.u_slice p.1 - ST.u_slice p.2|) hPne
      have hne : p_min.1 ≠ p_min.2 := (Finset.mem_filter.mp hp_mem).2
      have hpos : 0 < |ST.u_slice p_min.1 - ST.u_slice p_min.2| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (ST.hu_inj h)))
      refine ⟨|ST.u_slice p_min.1 - ST.u_slice p_min.2| / 4, by linarith, fun q₁ q₂ hq => ?_⟩
      have hle := hp_min (q₁, q₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      linarith
    · push_neg at hS
      exact ⟨1, zero_lt_one, fun q₁ q₂ hq => False.elim (hq (hS (q₁, q₂)))⟩
  obtain ⟨ρ₀, hρ₀, hsep_ρ₀⟩ := hsep
  -- Step 2: for each `q : Fin S`, pick a neighborhood where `dF1` keeps strict sign (and `σ₂ * F2 > 0` if `q ∈ active`)
  have hlocal : ∀ q : Fin S,
      ∃ r > 0, r ≤ ρ₀ ∧
        (∀ u ∈ Set.Icc (ST.u_slice q - r) (ST.u_slice q + r),
          ∀ v ∈ Set.Icc ST.v_star (ST.v_star + r),
            0 < dF1 ![ST.u_slice q, ST.v_star] * dF1 ![u, v]) ∧
        (q ∈ ST.active →
          ∀ u ∈ Set.Icc (ST.u_slice q - r) (ST.u_slice q + r),
          ∀ v ∈ Set.Icc ST.v_star (ST.v_star + r),
            0 < ST.σ₂ * F2 ![u, v]) := by
    intro q
    set p₀ : Fin 2 → ℝ := ![ST.u_slice q, ST.v_star]
    have hd_nz : dF1 p₀ ≠ 0 := by
      have h := ST.hu_deriv q
      rwa [logDerivLaurent_top_eq _ ST.tower.exps_inj] at h
    have hd_sq : 0 < dF1 p₀ * dF1 p₀ := mul_self_pos.mpr hd_nz
    have hcont1 : ContinuousAt (fun w => dF1 p₀ * dF1 w) p₀ :=
      (continuous_const.mul hdF1_cont).continuousAt
    have hev1 : ∀ᶠ w in nhds p₀, 0 < dF1 p₀ * dF1 w :=
      hcont1.eventually (lt_mem_nhds hd_sq)
    rw [Metric.eventually_nhds_iff] at hev1
    obtain ⟨δ₁, hδ₁, h1⟩ := hev1
    have h2_ex : ∃ δ₂ > 0, q ∈ ST.active → ∀ w, dist w p₀ < δ₂ → 0 < ST.σ₂ * F2 w := by
      by_cases hqa : q ∈ ST.active
      · have hf2_pos : 0 < ST.σ₂ * F2 p₀ := by
          have h := ST.hu_f2_sgn q hqa
          rwa [evalLaurent_top_eq _ ST.tower.exps_inj] at h
        have hev2 : ∀ᶠ w in nhds p₀, 0 < ST.σ₂ * F2 w :=
          (continuous_const.mul hF2_cont).continuousAt.eventually (lt_mem_nhds hf2_pos)
        rw [Metric.eventually_nhds_iff] at hev2
        obtain ⟨δ₂, hδ₂, h2⟩ := hev2
        exact ⟨δ₂, hδ₂, fun _ => h2⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hqa h)⟩
    obtain ⟨δ₂, hδ₂, h2⟩ := h2_ex
    set r := min ρ₀ (min (δ₁ / 2) (δ₂ / 2))
    have hr : 0 < r := by positivity
    refine ⟨r, hr, min_le_left _ _, ?_, ?_⟩
    · intro u hu v hv
      apply h1
      rw [dist_pi_lt_iff hδ₁]
      intro i; rcases fin2_eq i with rfl | rfl
      · simp only [p₀, Matrix.cons_val_zero, Real.dist_eq]
        have hr1 : r ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hr1, hδ₁]
      · simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
        have hr1 : r ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, hr1, hδ₁]
    · intro hqa u hu v hv
      apply h2 hqa
      rw [dist_pi_lt_iff hδ₂]
      intro i; rcases fin2_eq i with rfl | rfl
      · simp only [p₀, Matrix.cons_val_zero, Real.dist_eq]
        have hr2 : r ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hr2, hδ₂]
      · simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
        have hr2 : r ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, hr2, hδ₂]
  choose r_fn hr_pos hr_le hr_d hr_f2 using hlocal
  -- Take uniform `ρ = min over q of r_fn q` (or `ρ₀` if `S = 0`)
  have hρ_ex : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ q : Fin S, ρ ≤ r_fn q := by
    by_cases hS : (Finset.univ : Finset (Fin S)).Nonempty
    · obtain ⟨q_min, _, hq_min⟩ := Finset.univ.exists_min_image r_fn hS
      exact ⟨r_fn q_min, hr_pos q_min, hr_le q_min, fun q => hq_min q (Finset.mem_univ q)⟩
    · refine ⟨ρ₀, hρ₀, le_rfl, fun q => False.elim (hS ⟨q, Finset.mem_univ q⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ_le_ρ₀, hρ_le⟩ := hρ_ex
  -- Step 3: at `v = v_star`, `F1(u_q - ρ, v_star)` and `F1(u_q + ρ, v_star)` have strict opposite signs!
  -- By continuity in `v`, pick `η ∈ (0, ρ]` so they retain those strict opposite signs on `[v_star, v_star + η]`.
  have hsign_v : ∀ q : Fin S,
      ∃ η_q > 0, η_q ≤ ρ ∧
        ∀ v ∈ Set.Icc ST.v_star (ST.v_star + η_q),
          (dF1 ![ST.u_slice q, ST.v_star] * F1 ![ST.u_slice q - ρ, v] < 0) ∧
          (0 < dF1 ![ST.u_slice q, ST.v_star] * F1 ![ST.u_slice q + ρ, v]) := by
    intro q
    set d0 := dF1 ![ST.u_slice q, ST.v_star]
    set g : ℝ → ℝ := fun u => d0 * F1 ![u, ST.v_star]
    have hg0 : g (ST.u_slice q) = 0 := by
      have h := ST.hu_root q
      rw [evalLaurent_top_eq _ ST.tower.exps_inj] at h
      simp [g, F1, h]
    have hgd : ∀ u ∈ Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ),
        HasDerivAt g (d0 * dF1 ![u, ST.v_star]) u := fun u _ =>
      (hasDerivAt_evalTop_slice ST.tower.exps ST.tower.coeffs 0 u ST.v_star).const_mul d0
    have hgd_pos : ∀ u ∈ Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ),
        0 < d0 * dF1 ![u, ST.v_star] := by
      intro u hu
      exact hr_d q u ⟨by linarith [hu.1, hρ_le q], by linarith [hu.2, hρ_le q]⟩
        ST.v_star ⟨le_rfl, by linarith [hr_pos q]⟩
    -- Strict monotonicity of `g` on `[u_q - ρ, u_q + ρ]` via MVT
    have hstrict : StrictMonoOn g (Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u hu => (hgd u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          have hmem : u ∈ Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ) := Set.Ioo_subset_Icc_self hu
          rw [(hgd u hmem).deriv]
          exact hgd_pos u hmem)
    have hgl : g (ST.u_slice q - ρ) < 0 := by
      rw [← hg0]
      exact hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hgr : 0 < g (ST.u_slice q + ρ) := by
      rw [← hg0]
      exact hstrict ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hcont_l : Continuous (fun v => d0 * F1 ![ST.u_slice q - ρ, v]) :=
      continuous_const.mul (hF1_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    have hcont_r : Continuous (fun v => d0 * F1 ![ST.u_slice q + ρ, v]) :=
      continuous_const.mul (hF1_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    have hev := (hcont_l.continuousAt.eventually (gt_mem_nhds hgl)).and
      (hcont_r.continuousAt.eventually (lt_mem_nhds hgr))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_ok⟩ := hev
    refine ⟨min ρ (δ / 2), by positivity, min_le_left _ _, fun v hv => ?_⟩
    apply hδ_ok
    rw [Real.dist_eq, abs_lt]
    have h1 : min ρ (δ / 2) ≤ δ / 2 := min_le_right _ _
    constructor <;> linarith [hv.1, hv.2]
  choose η_fn hη_pos hη_le hη_ok using hsign_v
  have hη_ex : ∃ η > 0, η ≤ ρ ∧ ∀ q : Fin S, η ≤ η_fn q := by
    by_cases hS : (Finset.univ : Finset (Fin S)).Nonempty
    · obtain ⟨q_min, _, hq_min⟩ := Finset.univ.exists_min_image η_fn hS
      exact ⟨η_fn q_min, hη_pos q_min, hη_le q_min, fun q => hq_min q (Finset.mem_univ q)⟩
    · refine ⟨ρ, hρ_pos, le_rfl, fun q => False.elim (hS ⟨q, Finset.mem_univ q⟩)⟩
  obtain ⟨η, hη_pos, hη_le_ρ, hη_le⟩ := hη_ex
  refine ⟨η, ρ, hη_pos, hρ_pos, ?_, ?_, ?_⟩
  · intro q₁ q₂ hq; linarith [hsep_ρ₀ q₁ q₂ hq, hρ_le_ρ₀]
  · intro q v hv
    set d0 := dF1 ![ST.u_slice q, ST.v_star]
    have ⟨hl, hr⟩ := hη_ok q v ⟨hv.1, by linarith [hv.2, hη_le q]⟩
    have hcont_u : ContinuousOn (fun u => d0 * F1 ![u, v])
        (Set.Icc (ST.u_slice q - ρ) (ST.u_slice q + ρ)) :=
      (continuous_const.mul (hF1_cont.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]))).continuousOn
    obtain ⟨u, hu_mem, hgu⟩ := intermediate_value_Ioo (by linarith : ST.u_slice q - ρ ≤ ST.u_slice q + ρ)
      hcont_u ⟨hl, hr⟩
    have hd0_ne : d0 ≠ 0 := by
      have h := ST.hu_deriv q; rwa [logDerivLaurent_top_eq _ ST.tower.exps_inj] at h
    have hF1u : F1 ![u, v] = 0 := (mul_eq_zero.mp hgu).resolve_left hd0_ne
    have hdu_pos : 0 < d0 * dF1 ![u, v] :=
      hr_d q u ⟨by linarith [hu_mem.1, hρ_le q], by linarith [hu_mem.2, hρ_le q]⟩
        v ⟨hv.1, by linarith [hv.2, hη_le_ρ, hρ_le q]⟩
    have hdu_ne : dF1 ![u, v] ≠ 0 := right_ne_zero_of_mul (ne_of_gt hdu_pos)
    exact ⟨u, hu_mem, hF1u, hdu_ne⟩
  · intro q hqa u hu v hv
    exact hr_f2 q hqa u ⟨by linarith [hu.1, hρ_le q], by linarith [hu.2, hρ_le q]⟩
      v ⟨hv.1, by linarith [hv.2, hη_le_ρ, hρ_le q]⟩

set_option maxHeartbeats 800000 in
/-- Helper: Stage A (`D → ∞` at `c_new = 0`). Appends `e_new = ![A_max + 1, D]` with
    `c_new = 0` and `d_new = -σ₂ * exp(-D * v_mid)` (`v_mid = v_star + η / 2`), preserving all
    `R k` old roots below `v_star`, creating `active.card` new nondegenerate roots inside
    `(v_star, v_star + η)`, and making `(-σ₂) * F₂_new > 0` on ALL `S` slice roots at `v_next = v_star + η`! -/
private lemma stage_A {k : ℕ} {R : Fin (k + 1) → ℕ} {S : ℕ}
    (ST : SliceTower k R S) :
    ∃ (D : ℕ) (d_new v_next : ℝ)
      (rootsA : Fin (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card) → (Fin 2 → ℝ))
      (u_next : Fin S → ℝ),
      0 < -ST.σ₂ * d_new ∧
      ST.v_star < v_next ∧
      Function.Injective rootsA ∧
      (∀ q, rootsA q 1 < v_next) ∧
      (∀ q,
        evalTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) 0 (rootsA q) = 0 ∧
        evalTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) 1 (rootsA q) = 0 ∧
        (∀ v, (jacTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) (rootsA q)).mulVec v = 0 → v = 0)) ∧
      Function.Injective u_next ∧
      (∀ q, evalTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) 0 ![u_next q, v_next] = 0) ∧
      (∀ q, jacTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) ![u_next q, v_next] 0 0 ≠ 0) ∧
      (∀ q, 0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps ![ST.A_max + 1, (D : ℤ)]) (snocCoeffs ST.tower.coeffs 0 d_new) 1 ![u_next q, v_next]) := by
  obtain ⟨η, ρ, hη, hρ, hsep_u, hslice_root, hslice_f2⟩ := exists_slice_nbhd ST
  let v_mid : ℝ := ST.v_star + η / 2
  let v_next : ℝ := ST.v_star + η
  have hv_mid_mem : v_mid ∈ Set.Icc ST.v_star v_next := by dsimp only [v_mid, v_next]; exact ⟨by linarith, by linarith⟩
  have hv_next_mem : v_next ∈ Set.Icc ST.v_star v_next := by dsimp only [v_next]; exact ⟨by linarith, le_rfl⟩
  -- Pick the `S` roots at `v_mid` and at `v_next`
  choose u_mid hu_mid_mem hu_mid_root hu_mid_d using fun q => hslice_root q v_mid hv_mid_mem
  choose u_next hu_next_mem hu_next_root hu_next_d using fun q => hslice_root q v_next hv_next_mem
  have hu_mid_inj : Function.Injective u_mid := by
    intro q1 q2 heq
    by_contra hne
    have hsep := hsep_u q1 q2 hne
    have h1 := hu_mid_mem q1
    have h2 := hu_mid_mem q2
    rw [heq] at h1
    have : |ST.u_slice q1 - ST.u_slice q2| < 2 * ρ := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  have hu_next_inj : Function.Injective u_next := by
    intro q1 q2 heq
    by_contra hne
    have hsep := hsep_u q1 q2 hne
    have h1 := hu_next_mem q1
    have h2 := hu_next_mem q2
    rw [heq] at h1
    have : |ST.u_slice q1 - ST.u_slice q2| < 2 * ρ := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  -- Parameterized by `D : ℕ` (take `D ≥ 1`): `d_fn D = -σ₂ * exp(-D * v_mid)`
  let A_new : ℤ := ST.A_max + 1
  let e_fn : ℕ → (Fin 2 → ℤ) := fun D => ![A_new, (D : ℤ)]
  let d_fn : ℕ → ℝ := fun D => -ST.σ₂ * Real.exp (-((D : ℝ) * v_mid))
  -- 1) Persistence of ALL `R k` old roots below `v_star` as `D → ∞`!
  -- Choose radius `r_old > 0` so every ball `closedBall (top_roots q) r_old` stays strictly below `v_star`!
  have hr_old_ex : ∃ r_old > 0, ∀ q, ST.top_roots q 1 + r_old < ST.v_star := by
    by_cases hR : (Finset.univ : Finset (Fin (R ⟨k, Nat.lt_succ_self k⟩))).Nonempty
    · obtain ⟨q_max, _, hq_max⟩ := Finset.univ.exists_max_image (fun q => ST.top_roots q 1) hR
      have hgap : 0 < ST.v_star - ST.top_roots q_max 1 := by linarith [ST.hv_above q_max]
      refine ⟨(ST.v_star - ST.top_roots q_max 1) / 2, by linarith, fun q => ?_⟩
      have hle := hq_max q (Finset.mem_univ q)
      linarith
    · refine ⟨1, zero_lt_one, fun q => False.elim (hR ⟨q, Finset.mem_univ q⟩)⟩
  obtain ⟨r_old, hr_old_pos, hr_old_lt⟩ := hr_old_ex
  have hold_ev : ∀ᶠ D : ℕ in Filter.atTop,
      ∃ rts : Fin (R ⟨k, Nat.lt_succ_self k⟩) → (Fin 2 → ℝ),
        Function.Injective rts ∧
        (∀ q, rts q ∈ Metric.closedBall (ST.top_roots q) r_old) ∧
        (∀ q,
          (∀ i, evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) i (rts q) = 0) ∧
          (∀ v, (jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (rts q)).mulVec v = 0 → v = 0)) := by
    -- Apply `exists_roots_near_of_c1_limit` directly!
    have hpers := exists_roots_near_of_c1_limit (m := 2) (R := R ⟨k, Nat.lt_succ_self k⟩) (l := Filter.atTop)
      (G := fun D x i => evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) i x)
      (JG := fun D x => jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) x)
      (G₀ := fun x i => evalTop ST.tower.exps ST.tower.coeffs i x)
      (JG₀ := fun x => jacTop ST.tower.exps ST.tower.coeffs x)
      (roots₀ := ST.top_roots)
      ST.top_roots_inj
      (fun q => funext fun i => ((isNondegenPosLaurentRoot_top_iff _ ST.tower.exps_inj _ _).mp (ST.top_roots_valid q)).1 i)
      (fun q => ((isNondegenPosLaurentRoot_top_iff _ ST.tower.exps_inj _ _).mp (ST.top_roots_valid q)).2)
      (fun q i r => (continuous_jacTop _ _ i r).continuousAt)
      r_old hr_old_pos
      (fun q => Filter.Eventually.of_forall fun D x _ => hasFDerivAt_evalTop _ _ x)
      (fun q => by
        rw [tendsto_pi_nhds]; intro i
        simp_rw [evalTop_snoc]
        rcases fin2_eq i with rfl | rfl
        · simp only [↓reduceIte, zero_mul, add_zero]; exact tendsto_const_nhds
        · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          have hrew : ∀ D : ℕ, d_fn D * Real.exp (expDot (e_fn D) (ST.top_roots q)) =
              (-ST.σ₂ * Real.exp ((A_new : ℝ) * ST.top_roots q 0)) *
                Real.exp ((D : ℝ) * (ST.top_roots q 1 - v_mid)) := by
            intro D; unfold d_fn e_fn expDot
            rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
            rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
          simp_rw [hrew]
          have hneg : ST.top_roots q 1 - v_mid < 0 := by dsimp only [v_mid]; linarith [ST.hv_above q]
          have ht0 : Filter.Tendsto (fun D : ℕ => (-ST.σ₂ * Real.exp ((A_new : ℝ) * ST.top_roots q 0)) *
              Real.exp ((D : ℝ) * (ST.top_roots q 1 - v_mid))) Filter.atTop (nhds 0) := by
            have h0 := (tendsto_exp_neg_nat 0 hneg).const_mul (-ST.σ₂ * Real.exp ((A_new : ℝ) * ST.top_roots q 0))
            simpa only [zero_add, mul_zero] using h0
          have hsum := (tendsto_const_nhds (x := evalTop ST.tower.exps ST.tower.coeffs 1 (ST.top_roots q))).add ht0
          rwa [add_zero] at hsum)
      (fun q ε hε => by
        -- Uniform bound on `|d_fn D * (e_fn D r) * exp(expDot (e_fn D) x)|` on `closedBall (top_roots q) r_old`!
        have hgap : ST.top_roots q 1 + r_old - v_mid < 0 := by dsimp only [v_mid]; linarith [hr_old_lt q]
        set B_u : ℝ := Real.exp (|((A_new : ℝ))| * (|ST.top_roots q 0| + r_old))
        have hB_u_pos : 0 < B_u := Real.exp_pos _
        have hσ_abs : |-ST.σ₂| = 1 := by rcases ST.hσ₂ with h | h <;> simp [h]
        have ht1 : Filter.Tendsto (fun D : ℕ => (|((A_new : ℝ))| * B_u) * Real.exp (((0 + D : ℕ) : ℝ) * (ST.top_roots q 1 + r_old - v_mid)))
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_exp_neg_nat 0 hgap).const_mul (|((A_new : ℝ))| * B_u)
        have ht2 : Filter.Tendsto (fun D : ℕ => B_u * (((0 + D : ℕ) : ℝ) * Real.exp (((0 + D : ℕ) : ℝ) * (ST.top_roots q 1 + r_old - v_mid))))
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_nat_mul_exp_neg 0 hgap).const_mul B_u
        have hev1 := (Metric.tendsto_nhds.mp ht1) ε hε
        have hev2 := (Metric.tendsto_nhds.mp ht2) ε hε
        filter_upwards [hev1, hev2] with D hD1 hD2 x hx i r
        rw [jacTop_snoc, add_sub_cancel_left]
        rcases fin2_eq i with rfl | rfl
        · simp only [↓reduceIte, zero_mul, abs_zero]; linarith
        · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          have hdist := Metric.mem_closedBall.mp hx
          have hx0 : |x 0| ≤ |ST.top_roots q 0| + r_old := by
            have h0 : |x 0 - ST.top_roots q 0| ≤ r_old := by
              simpa [Real.dist_eq] using (dist_le_pi_dist x (ST.top_roots q) 0).trans hdist
            linarith [abs_sub_abs_le_abs_sub (x 0) (ST.top_roots q 0)]
          have hx1 : x 1 ≤ ST.top_roots q 1 + r_old := by
            have h1 : |x 1 - ST.top_roots q 1| ≤ r_old := by
              simpa [Real.dist_eq] using (dist_le_pi_dist x (ST.top_roots q) 1).trans hdist
            linarith [(abs_le.mp h1).2]
          have hexp_le : Real.exp ((A_new : ℝ) * x 0) ≤ B_u := by
            apply Real.exp_le_exp.mpr
            calc (A_new : ℝ) * x 0 ≤ |(A_new : ℝ) * x 0| := le_abs_self _
              _ = |(A_new : ℝ)| * |x 0| := abs_mul _ _
              _ ≤ |(A_new : ℝ)| * (|ST.top_roots q 0| + r_old) :=
                  mul_le_mul_of_nonneg_left hx0 (abs_nonneg _)
          have hexp_v : Real.exp ((D : ℝ) * (x 1 - v_mid)) ≤
              Real.exp (((0 + D : ℕ) : ℝ) * (ST.top_roots q 1 + r_old - v_mid)) := by
            apply Real.exp_le_exp.mpr
            simp only [zero_add]
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg D)
          have hrew : |d_fn D * (e_fn D r : ℝ) * Real.exp (expDot (e_fn D) x)| =
              |(e_fn D r : ℝ)| * Real.exp ((A_new : ℝ) * x 0) * Real.exp ((D : ℝ) * (x 1 - v_mid)) := by
            unfold d_fn expDot
            have he0 : e_fn D 0 = A_new := rfl
            have he1 : e_fn D 1 = (D : ℤ) := rfl
            rw [Fin.sum_univ_two, he0, he1, Int.cast_natCast]
            rw [abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _),
                abs_of_pos (Real.exp_pos _)]
            have : Real.exp (-((D : ℝ) * v_mid)) * Real.exp ((A_new : ℝ) * x 0 + (D : ℝ) * x 1) =
                Real.exp ((A_new : ℝ) * x 0) * Real.exp ((D : ℝ) * (x 1 - v_mid)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc Real.exp (-((D : ℝ) * v_mid)) * |(e_fn D r : ℝ)| * Real.exp ((A_new : ℝ) * x 0 + (D : ℝ) * x 1)
                = |(e_fn D r : ℝ)| * (Real.exp (-((D : ℝ) * v_mid)) * Real.exp ((A_new : ℝ) * x 0 + (D : ℝ) * x 1)) := by ring
              _ = _ := by rw [this]; ring
          rw [hrew]
          rcases fin2_eq r with rfl | rfl
          · simp only [e_fn, Matrix.cons_val_zero]
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hD1
            calc |(A_new : ℝ)| * Real.exp ((A_new : ℝ) * x 0) * Real.exp ((D : ℝ) * (x 1 - v_mid))
                ≤ (|(A_new : ℝ)| * B_u) * Real.exp (((0 + D : ℕ) : ℝ) * (ST.top_roots q 1 + r_old - v_mid)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) hexp_v
                    (le_of_lt (Real.exp_pos _)) (by positivity)
              _ ≤ ε := le_of_lt hD1
          · simp only [e_fn, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hD2
            have hexp_v' : Real.exp ((D : ℝ) * (x 1 - v_mid)) ≤
                Real.exp ((D : ℝ) * (ST.top_roots q 1 + r_old - v_mid)) := by
              simpa only [zero_add] using hexp_v
            calc (D : ℝ) * Real.exp ((A_new : ℝ) * x 0) * Real.exp ((D : ℝ) * (x 1 - v_mid))
                ≤ B_u * (((0 + D : ℕ) : ℝ) * Real.exp (((0 + D : ℕ) : ℝ) * (ST.top_roots q 1 + r_old - v_mid))) := by
                  simp only [zero_add]
                  have h1 : (D : ℝ) * Real.exp ((A_new : ℝ) * x 0) ≤ B_u * (D : ℝ) := by
                    rw [mul_comm B_u]; exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg D)
                  calc (D : ℝ) * Real.exp ((A_new : ℝ) * x 0) * Real.exp ((D : ℝ) * (x 1 - v_mid))
                      ≤ (B_u * (D : ℝ)) * Real.exp ((D : ℝ) * (ST.top_roots q 1 + r_old - v_mid)) :=
                        mul_le_mul h1 hexp_v' (le_of_lt (Real.exp_pos _)) (by positivity)
                    _ = _ := by ring
              _ ≤ ε := le_of_lt hD2)
      r_old hr_old_pos
    exact hpers.mono (fun D ⟨rts, hinj, hball, hok⟩ =>
      ⟨rts, hinj, hball, fun q => ⟨fun i => congrFun (hok q).1 i, (hok q).2⟩⟩)

  -- 2) Creation of `active.card` brand-new nondegenerate roots near `(u_mid q, v_mid)` as `D → ∞`!
  -- Use rescaled coordinate `w_vec = ![u, w]` with `v = v_mid + w / D`!
  let actList := ST.active.equivFin.symm
  let w_star_fn : Fin ST.active.card → ℝ := fun idx =>
    let q := (actList idx).1
    Real.log (ST.σ₂ * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_mid q, v_mid]) - (A_new : ℝ) * u_mid q
  let z0_fn : Fin ST.active.card → (Fin 2 → ℝ) := fun idx =>
    ![u_mid (actList idx).1, w_star_fn idx]
  have hz0_inj : Function.Injective z0_fn := by
    intro i1 i2 h
    have hu : u_mid (actList i1).1 = u_mid (actList i2).1 := by
      have := congrFun h 0; simpa [z0_fn] using this
    exact actList.injective (Subtype.ext (hu_mid_inj hu))
  -- Rescaled system `G_res D ![u, w]` = `evalTop_new ![u, v_mid + w / D]`
  let G_res : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun D z i =>
    evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) i
      ![z 0, v_mid + z 1 / (D : ℝ)]
  -- Jacobian of `G_res D` wrt `(u, w)` has col 0 = `jacTop _ 0` and col 1 = `(1/D) * jacTop _ 1`!
  let JG_res : ℕ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun D z =>
    Matrix.of (fun i r =>
      if r = 0 then
        jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D))
          ![z 0, v_mid + z 1 / (D : ℝ)] i 0
      else
        (1 / (D : ℝ)) * jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D))
          ![z 0, v_mid + z 1 / (D : ℝ)] i 1)
  -- Limit system `G0_res ![u, w]` = `![F1(u, v_mid), F2(u, v_mid) - σ₂ * exp(A_new * u + w)]`
  let G0_res : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z i =>
    if i = 0 then evalTop ST.tower.exps ST.tower.coeffs 0 ![z 0, v_mid]
    else evalTop ST.tower.exps ST.tower.coeffs 1 ![z 0, v_mid] - ST.σ₂ * Real.exp ((A_new : ℝ) * z 0 + z 1)
  let JG0_res : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    Matrix.of (fun i r =>
      if i = 0 then
        if r = 0 then jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid] 0 0 else 0
      else
        if r = 0 then jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid] 1 0 - ST.σ₂ * (A_new : ℝ) * Real.exp ((A_new : ℝ) * z 0 + z 1)
        else -ST.σ₂ * Real.exp ((A_new : ℝ) * z 0 + z 1))
  have hnew_ev : ∀ᶠ D : ℕ in Filter.atTop,
      ∃ zs : Fin ST.active.card → (Fin 2 → ℝ),
        Function.Injective zs ∧
        (∀ idx, zs idx ∈ Metric.closedBall (z0_fn idx) 1) ∧
        (∀ idx, G_res D (zs idx) = 0 ∧ (∀ v, (JG_res D (zs idx)).mulVec v = 0 → v = 0)) := by
    refine exists_roots_near_of_c1_limit (m := 2) (R := ST.active.card) (l := Filter.atTop)
      G_res JG_res G0_res JG0_res z0_fn hz0_inj ?_ ?_ ?_ 1 zero_lt_one ?_ ?_ ?_ 1 zero_lt_one
    · intro idx
      funext i; rcases fin2_eq i with rfl | rfl
      · simp only [G0_res, ↓reduceIte, z0_fn, Matrix.cons_val_zero, Pi.zero_apply]
        exact hu_mid_root (actList idx).1
      · simp only [G0_res, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, z0_fn, Matrix.cons_val_zero,
          Matrix.cons_val_one, w_star_fn, Pi.zero_apply]
        have hf2_pos : 0 < ST.σ₂ * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_mid (actList idx).1, v_mid] :=
          hslice_f2 (actList idx).1 (actList idx).2 (u_mid _) (Set.Ioo_subset_Icc_self (hu_mid_mem _)) v_mid hv_mid_mem
        have hring : (A_new : ℝ) * u_mid (actList idx).1 +
            (Real.log (ST.σ₂ * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_mid (actList idx).1, v_mid]) -
              (A_new : ℝ) * u_mid (actList idx).1) =
            Real.log (ST.σ₂ * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_mid (actList idx).1, v_mid]) := by ring
        rw [hring, Real.exp_log hf2_pos]
        have hsq : ST.σ₂ * ST.σ₂ = 1 := by rcases ST.hσ₂ with h | h <;> simp [h]
        linear_combination -(evalTop ST.tower.exps ST.tower.coeffs 1 ![u_mid (actList idx).1, v_mid]) * hsq
    · intro idx v hv
      have h0 : jacTop ST.tower.exps ST.tower.coeffs ![u_mid (actList idx).1, v_mid] 0 0 * v 0 = 0 := by
        have := congrFun hv 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JG0_res, z0_fn] using this
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left (hu_mid_d (actList idx).1)
      have h1 : (-ST.σ₂ * Real.exp ((A_new : ℝ) * u_mid (actList idx).1 + w_star_fn idx)) * v 1 = 0 := by
        have := congrFun hv 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JG0_res, z0_fn, hv0] using this
      have hne : -ST.σ₂ * Real.exp ((A_new : ℝ) * u_mid (actList idx).1 + w_star_fn idx) ≠ 0 := by
        have hσne : -ST.σ₂ ≠ 0 := by rcases ST.hσ₂ with h | h <;> norm_num [h]
        exact mul_ne_zero hσne (ne_of_gt (Real.exp_pos _))
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left hne
      funext i; rcases fin2_eq i with rfl | rfl <;> assumption
    · intro idx i r
      unfold JG0_res; simp only [Matrix.of_apply]
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq r with rfl | rfl <;>
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      · exact ((continuous_jacTop _ _ 0 0).comp (continuous_pi fun j => by rcases fin2_eq j with rfl | rfl; exact continuous_apply 0; exact continuous_const)).continuousAt
      · exact continuous_const.continuousAt
      · exact (((continuous_jacTop _ _ 1 0).comp (continuous_pi fun j => by rcases fin2_eq j with rfl | rfl; exact continuous_apply 0; exact continuous_const)).sub
          (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1))))).continuousAt
      · exact (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)))).continuousAt
    · intro idx
      filter_upwards [Filter.eventually_ge_atTop 1] with D hD z _
      have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      -- Chain rule: `z ↦ ![z 0, v_mid + z 1 / D]` composed with `evalTop`
      let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        ContinuousLinearMap.pi ![projCoord 0, (1 / (D : ℝ)) • projCoord 1]
      have haff : HasFDerivAt (fun x : Fin 2 → ℝ => ![x 0, v_mid + x 1 / (D : ℝ)]) L z := by
        rw [hasFDerivAt_pi]; intro i; rcases fin2_eq i with rfl | rfl
        · exact (projCoord (m := 2) 0).hasFDerivAt
        · have h1 := ((projCoord (m := 2) 1).hasFDerivAt (x := z)).const_mul (1 / (D : ℝ))
          have h2 := h1.const_add v_mid
          convert h2 using 1
          · funext x; simp [div_eq_mul_inv, mul_comm]
          · ext v; simp [L]
      have hcomp := (hasFDerivAt_evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D))
        ![z 0, v_mid + z 1 / (D : ℝ)]).comp z haff
      refine hcomp.congr_fderiv ?_
      ext v i
      simp [L, JG_res, mulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · intro idx
      rw [tendsto_pi_nhds]; intro i
      have hv_lim : Filter.Tendsto (fun D : ℕ => ![z0_fn idx 0, v_mid + z0_fn idx 1 / (D : ℝ)])
          Filter.atTop (nhds ![z0_fn idx 0, v_mid]) := by
        rw [tendsto_pi_nhds]; intro j; rcases fin2_eq j with rfl | rfl
        · exact tendsto_const_nhds
        · have hdiv : Filter.Tendsto (fun D : ℕ => z0_fn idx 1 / (D : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hadd := (tendsto_const_nhds (x := v_mid)).add hdiv
          rw [add_zero] at hadd
          exact hadd
      rcases fin2_eq i with rfl | rfl
      · simp only [G_res, G0_res, evalTop_snoc, ↓reduceIte, zero_mul, add_zero]
        exact (continuous_evalTop _ _ 0).continuousAt.tendsto.comp hv_lim
      · simp only [G_res, G0_res, evalTop_snoc, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        have hterm : ∀ᶠ D : ℕ in Filter.atTop,
            d_fn D * Real.exp (expDot (e_fn D) ![z0_fn idx 0, v_mid + z0_fn idx 1 / (D : ℝ)]) =
              -ST.σ₂ * Real.exp ((A_new : ℝ) * z0_fn idx 0 + z0_fn idx 1) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with D hD
          have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          unfold d_fn e_fn expDot
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
          rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hDne]; ring
        have h1 := (continuous_evalTop ST.tower.exps ST.tower.coeffs 1).continuousAt.tendsto.comp hv_lim
        have h2 : Filter.Tendsto (fun D : ℕ => d_fn D * Real.exp (expDot (e_fn D) ![z0_fn idx 0, v_mid + z0_fn idx 1 / (D : ℝ)]))
            Filter.atTop (nhds (-ST.σ₂ * Real.exp ((A_new : ℝ) * z0_fn idx 0 + z0_fn idx 1))) :=
          tendsto_const_nhds.congr' (hterm.mono fun D h => h.symm)
        have hsum := h1.add h2
        have hsub : evalTop ST.tower.exps ST.tower.coeffs 1 ![z0_fn idx 0, v_mid] +
            (-ST.σ₂ * Real.exp ((A_new : ℝ) * z0_fn idx 0 + z0_fn idx 1)) =
            evalTop ST.tower.exps ST.tower.coeffs 1 ![z0_fn idx 0, v_mid] -
              ST.σ₂ * Real.exp ((A_new : ℝ) * z0_fn idx 0 + z0_fn idx 1) := by ring
        rwa [hsub] at hsum
    · -- Uniform convergence of `JG_res D` to `JG0_res` on `closedBall (z0_fn idx) 1`!
      intro idx ε hε
      -- Note: for `D ≥ 1`, `d_fn D * exp(expDot (e_fn D) ![z 0, v_mid + z 1 / D]) = -σ₂ * exp(A_new * z 0 + z 1)` EXACTLY!
      -- So the new-monomial contribution in `JG_res` is IDENTICAL to `JG0_res`!
      -- Only the OLD monomials move by `v_mid + z 1 / D → v_mid` (and get multiplied by `1/D` in col 1)!
      have hcomp_B : IsCompact (Metric.closedBall (z0_fn idx) 1 ×ˢ Set.Icc (v_mid - (|z0_fn idx 1| + 1)) (v_mid + (|z0_fn idx 1| + 1))) :=
        (isCompact_closedBall _ _).prod isCompact_Icc
      -- Uniform continuity of `jacTop` on the compact box `[u0-1, u0+1] × [v_mid - M, v_mid + M]`
      set M_w : ℝ := |z0_fn idx 1| + 1
      have hM_w_pos : 0 < M_w := by positivity
      set K_box : Set (Fin 2 → ℝ) :=
        Set.pi Set.univ ![Set.Icc (z0_fn idx 0 - 1) (z0_fn idx 0 + 1), Set.Icc (v_mid - M_w) (v_mid + M_w)]
      have hK_comp : IsCompact K_box := isCompact_univ_pi (fun j => by fin_cases j <;> exact isCompact_Icc)
      have huc : ∀ i r : Fin 2, UniformContinuousOn (fun w => jacTop ST.tower.exps ST.tower.coeffs w i r) K_box :=
        fun i r => hK_comp.uniformContinuousOn_of_continuous (continuous_jacTop _ _ i r).continuousOn
      have hbound_col1 : ∀ i : Fin 2, ∃ B > 0, ∀ w ∈ K_box, |jacTop ST.tower.exps ST.tower.coeffs w i 1| ≤ B := by
        intro i
        by_cases hne : K_box.Nonempty
        · obtain ⟨w_m, _, hw_m⟩ := hK_comp.exists_isMaxOn hne ((continuous_jacTop _ _ i 1).abs.continuousOn)
          exact ⟨|jacTop ST.tower.exps ST.tower.coeffs w_m i 1| + 1, by positivity,
            fun w hw => by have hle : |jacTop ST.tower.exps ST.tower.coeffs w i 1| ≤ |jacTop ST.tower.exps ST.tower.coeffs w_m i 1| := hw_m hw; linarith⟩
        · exact ⟨1, zero_lt_one, fun w hw => False.elim (hne ⟨w, hw⟩)⟩
      choose B1 hB1_pos hB1 using hbound_col1
      -- Get `δ_uc > 0` for `ε` on `jacTop _ 0`
      have hδ0 : ∃ δ > 0, ∀ i : Fin 2, ∀ w₁ ∈ K_box, ∀ w₂ ∈ K_box, dist w₁ w₂ < δ →
          |jacTop ST.tower.exps ST.tower.coeffs w₁ i 0 - jacTop ST.tower.exps ST.tower.coeffs w₂ i 0| < ε := by
        have h0 := Metric.uniformContinuousOn_iff.mp (huc 0 0) ε hε
        have h1 := Metric.uniformContinuousOn_iff.mp (huc 1 0) ε hε
        obtain ⟨d0, hd0, h0'⟩ := h0
        obtain ⟨d1, hd1, h1'⟩ := h1
        refine ⟨min d0 d1, by positivity, fun i w₁ hw₁ w₂ hw₂ hd => ?_⟩
        fin_cases i
        · simpa [Real.dist_eq] using h0' w₁ hw₁ w₂ hw₂ (lt_of_lt_of_le hd (min_le_left _ _))
        · simpa [Real.dist_eq] using h1' w₁ hw₁ w₂ hw₂ (lt_of_lt_of_le hd (min_le_right _ _))
      obtain ⟨δ_uc, hδ_uc, huc_ok⟩ := hδ0
      obtain ⟨N_uc, hN_uc⟩ := exists_nat_gt (M_w / δ_uc)
      obtain ⟨N_b0, hN_b0⟩ := exists_nat_gt (B1 0 / ε)
      obtain ⟨N_b1, hN_b1⟩ := exists_nat_gt (B1 1 / ε)
      filter_upwards [Filter.eventually_ge_atTop (max 1 (max N_uc (max N_b0 N_b1)))] with D hD z hz i r
      have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
      have hz_dist := Metric.mem_closedBall.mp hz
      have hz0_bd : z 0 ∈ Set.Icc (z0_fn idx 0 - 1) (z0_fn idx 0 + 1) := by
        have h := (dist_le_pi_dist z (z0_fn idx) 0).trans hz_dist
        rw [Real.dist_eq, abs_le] at h; exact ⟨by linarith, by linarith⟩
      have hz1_abs : |z 1| ≤ M_w := by
        have h := (dist_le_pi_dist z (z0_fn idx) 1).trans hz_dist
        rw [Real.dist_eq] at h
        linarith [abs_sub_abs_le_abs_sub (z 1) (z0_fn idx 1)]
      have hzw_mem : ![z 0, v_mid + z 1 / (D : ℝ)] ∈ K_box := by
        intro j _; rcases fin2_eq j with rfl | rfl
        · simpa [K_box] using hz0_bd
        · simp only [K_box, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
          have hdiv : |z 1 / (D : ℝ)| ≤ M_w := by
            rw [abs_div, abs_of_pos hDpos]
            calc |z 1| / (D : ℝ) ≤ M_w / 1 := div_le_div₀ (le_of_lt hM_w_pos) hz1_abs zero_lt_one (by exact_mod_cast hD1)
              _ = M_w := div_one _
          rw [abs_le] at hdiv; constructor <;> linarith
      have hzm_mem : ![z 0, v_mid] ∈ K_box := by
        intro j _; rcases fin2_eq j with rfl | rfl
        · simpa [K_box] using hz0_bd
        · simp only [K_box, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]; constructor <;> linarith
      have hexact : d_fn D * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)]) =
          -ST.σ₂ * Real.exp ((A_new : ℝ) * z 0 + z 1) := by
        unfold d_fn e_fn expDot
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hDne]; ring
      have hdist_w : dist ![z 0, v_mid + z 1 / (D : ℝ)] ![z 0, v_mid] < δ_uc := by
        rw [dist_pi_lt_iff hδ_uc]; intro j; rcases fin2_eq j with rfl | rfl
        · simpa using hδ_uc
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq, add_sub_cancel_left,
            abs_div, abs_of_pos hDpos]
          have hN : (N_uc : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hD)
          have hgt : M_w / δ_uc < (D : ℝ) := lt_of_lt_of_le hN_uc hN
          rw [div_lt_iff₀ hDpos]
          calc |z 1| ≤ M_w := hz1_abs
            _ < δ_uc * (D : ℝ) := by
                have := (div_lt_iff₀ hδ_uc).mp hgt; linarith
      unfold JG_res JG0_res
      simp only [Matrix.of_apply]
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq r with rfl | rfl
      · simp only [↓reduceIte, jacTop_snoc, zero_mul, add_zero]
        exact le_of_lt (huc_ok 0 _ hzw_mem _ hzm_mem hdist_w)
      · simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, jacTop_snoc, zero_mul, add_zero, sub_zero]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (D : ℝ))]
        have hN : (N_b0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hD)
        have hgt : B1 0 / ε < (D : ℝ) := lt_of_lt_of_le hN_b0 hN
        calc (1 / (D : ℝ)) * |jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid + z 1 / (D : ℝ)] 0 1|
            ≤ (1 / (D : ℝ)) * B1 0 := mul_le_mul_of_nonneg_left (hB1 0 _ hzw_mem) (by positivity)
          _ = B1 0 / (D : ℝ) := by ring
          _ ≤ ε := le_of_lt ((div_lt_iff₀ hDpos).mpr (by have := (div_lt_iff₀ hε).mp hgt; linarith))
      · simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, jacTop_snoc]
        have hterm : d_fn D * (e_fn D 0 : ℝ) * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)]) =
            -ST.σ₂ * (A_new : ℝ) * Real.exp ((A_new : ℝ) * z 0 + z 1) := by
          have : d_fn D * (e_fn D 0 : ℝ) * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)]) =
              (A_new : ℝ) * (d_fn D * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)])) := by
            simp [e_fn]; ring
          rw [this, hexact]; ring
        rw [hterm]
        have hsub : jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid + z 1 / (D : ℝ)] 1 0 +
            -ST.σ₂ * (A_new : ℝ) * Real.exp ((A_new : ℝ) * z 0 + z 1) -
            (jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid] 1 0 -
              ST.σ₂ * (A_new : ℝ) * Real.exp ((A_new : ℝ) * z 0 + z 1)) =
            jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid + z 1 / (D : ℝ)] 1 0 -
              jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid] 1 0 := by ring
        rw [hsub]
        exact le_of_lt (huc_ok 1 _ hzw_mem _ hzm_mem hdist_w)
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, jacTop_snoc]
        have hterm : (1 / (D : ℝ)) * (d_fn D * (e_fn D 1 : ℝ) * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)])) =
            -ST.σ₂ * Real.exp ((A_new : ℝ) * z 0 + z 1) := by
          have : (1 / (D : ℝ)) * (d_fn D * (e_fn D 1 : ℝ) * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)])) =
              d_fn D * Real.exp (expDot (e_fn D) ![z 0, v_mid + z 1 / (D : ℝ)]) := by
            simp only [e_fn, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast]; field_simp [hDne]
          rw [this, hexact]
        rw [mul_add, hterm, add_sub_cancel_right]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (D : ℝ))]
        have hN : (N_b1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hD)
        have hgt : B1 1 / ε < (D : ℝ) := lt_of_lt_of_le hN_b1 hN
        calc (1 / (D : ℝ)) * |jacTop ST.tower.exps ST.tower.coeffs ![z 0, v_mid + z 1 / (D : ℝ)] 1 1|
            ≤ (1 / (D : ℝ)) * B1 1 := mul_le_mul_of_nonneg_left (hB1 1 _ hzw_mem) (by positivity)
          _ = B1 1 / (D : ℝ) := by ring
          _ ≤ ε := le_of_lt ((div_lt_iff₀ hDpos).mpr (by have := (div_lt_iff₀ hε).mp hgt; linarith))

  -- 3) On `v_next = v_star + η`, for large `D`, `(-σ₂) * F2_new(u_next q, v_next) > 0` for ALL `q : Fin S`!
  have hdom_ev : ∀ᶠ D : ℕ in Filter.atTop,
      ∀ q : Fin S,
        0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) 1 ![u_next q, v_next] := by
    rw [Filter.eventually_all]
    intro q
    set C_old := |evalTop ST.tower.exps ST.tower.coeffs 1 ![u_next q, v_next]| + 1
    set B_q := Real.exp ((A_new : ℝ) * u_next q)
    have hB_q : 0 < B_q := Real.exp_pos _
    have hη_pos2 : 0 < η / 2 := by linarith
    have ht_inf : Filter.Tendsto (fun D : ℕ => B_q * Real.exp ((D : ℝ) * (η / 2))) Filter.atTop Filter.atTop := by
      have hm : Filter.Tendsto (fun D : ℕ => (D : ℝ) * (η / 2)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hη_pos2 tendsto_natCast_atTop_atTop
      exact Filter.Tendsto.const_mul_atTop hB_q (Real.tendsto_exp_atTop.comp hm)
    filter_upwards [Filter.tendsto_atTop.mp ht_inf C_old] with D hD
    rw [evalTop_snoc]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hsq : (-ST.σ₂) * (-ST.σ₂) = 1 := by rcases ST.hσ₂ with h | h <;> norm_num [h]
    have hnew : (-ST.σ₂) * (d_fn D * Real.exp (expDot (e_fn D) ![u_next q, v_next])) =
        B_q * Real.exp ((D : ℝ) * (η / 2)) := by
      unfold d_fn e_fn expDot B_q
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
      calc (-ST.σ₂) * (-ST.σ₂ * Real.exp (-((D : ℝ) * v_mid)) * Real.exp ((A_new : ℝ) * u_next q + (D : ℝ) * v_next))
          = ((-ST.σ₂) * (-ST.σ₂)) * (Real.exp (-((D : ℝ) * v_mid)) * Real.exp ((A_new : ℝ) * u_next q + (D : ℝ) * v_next)) := by ring
        _ = Real.exp ((A_new : ℝ) * u_next q) * Real.exp ((D : ℝ) * (η / 2)) := by
            rw [hsq, one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [v_mid, v_next]; ring
    have hold_bd : |(-ST.σ₂) * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_next q, v_next]| < C_old := by
      have h1 : |-ST.σ₂| = 1 := by rcases ST.hσ₂ with h | h <;> simp [h]
      rw [abs_mul, h1, one_mul]; linarith
    rw [mul_add, hnew]
    linarith [(abs_lt.mp hold_bd).1]

  -- 4) Also ensure for large `D`, every new root `v = v_mid + z 1 / D` lies strictly inside `(v_star, v_next)`!
  have hM_z : ∃ M > 0, ∀ idx : Fin ST.active.card, |w_star_fn idx| + 1 ≤ M := by
    by_cases hA : (Finset.univ : Finset (Fin ST.active.card)).Nonempty
    · obtain ⟨im, _, him⟩ := Finset.univ.exists_max_image (fun idx => |w_star_fn idx| + 1) hA
      exact ⟨|w_star_fn im| + 1, by positivity, fun idx => him idx (Finset.mem_univ idx)⟩
    · exact ⟨1, zero_lt_one, fun idx => False.elim (hA ⟨idx, Finset.mem_univ idx⟩)⟩
  obtain ⟨M_z, hM_z_pos, hM_z_le⟩ := hM_z
  obtain ⟨N_v, hN_v⟩ := exists_nat_gt (2 * M_z / η)
  -- Combine all eventual properties and extract ONE concrete `D`!
  have hall : ∀ᶠ D : ℕ in Filter.atTop,
      1 ≤ D ∧ N_v ≤ D ∧
      (∃ rts, Function.Injective rts ∧
        (∀ q, rts q ∈ Metric.closedBall (ST.top_roots q) r_old) ∧
        (∀ q, (∀ i, evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) i (rts q) = 0) ∧
          (∀ v, (jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (rts q)).mulVec v = 0 → v = 0))) ∧
      (∃ zs, Function.Injective zs ∧
        (∀ idx, zs idx ∈ Metric.closedBall (z0_fn idx) 1) ∧
        (∀ idx, G_res D (zs idx) = 0 ∧ (∀ v, (JG_res D (zs idx)).mulVec v = 0 → v = 0))) ∧
      (∀ q : Fin S, 0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) 1 ![u_next q, v_next]) := by
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N_v, hold_ev, hnew_ev, hdom_ev] with D h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨D, hD1, hDNv, ⟨rts, hrts_inj, hrts_ball, hrts_ok⟩, ⟨zs, hzs_inj, hzs_ball, hzs_ok⟩, hdom_ok⟩ :=
    hall.exists
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  -- Assemble all `R k + active.card` roots in unscaled `(u, v)` coordinates!
  let new_rts : Fin ST.active.card → (Fin 2 → ℝ) := fun idx => ![zs idx 0, v_mid + zs idx 1 / (D : ℝ)]
  have hnew_band : ∀ idx, ST.v_star < new_rts idx 1 ∧ new_rts idx 1 < v_next := by
    intro idx
    have hz := (dist_le_pi_dist (zs idx) (z0_fn idx) 1).trans (Metric.mem_closedBall.mp (hzs_ball idx))
    rw [Real.dist_eq] at hz
    have habs : |zs idx 1| ≤ M_z := by
      have hz01 : z0_fn idx 1 = w_star_fn idx := rfl
      have h1 : |zs idx 1| ≤ |w_star_fn idx| + 1 := by
        have hsub := (abs_sub_abs_le_abs_sub (zs idx 1) (z0_fn idx 1)).trans hz
        rw [hz01] at hsub
        linarith
      exact h1.trans (hM_z_le idx)
    have hdiv : |zs idx 1 / (D : ℝ)| < η / 2 := by
      rw [abs_div, abs_of_pos hDpos, div_lt_iff₀ hDpos]
      have hN : (N_v : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDNv
      have hgt : 2 * M_z / η < (D : ℝ) := lt_of_lt_of_le hN_v hN
      have := (div_lt_iff₀ hη).mp hgt
      linarith
    rw [abs_lt] at hdiv
    simp only [new_rts, Matrix.cons_val_one, Matrix.cons_val_zero, v_mid, v_next]
    constructor <;> linarith
  have hold_below : ∀ q, rts q 1 < ST.v_star := by
    intro q
    have h := (dist_le_pi_dist (rts q) (ST.top_roots q) 1).trans (Metric.mem_closedBall.mp (hrts_ball q))
    rw [Real.dist_eq, abs_le] at h
    linarith [hr_old_lt q]
  let rootsA : Fin (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card) → (Fin 2 → ℝ) :=
    Fin.addCases rts new_rts
  have hrootsA_inj : Function.Injective rootsA := by
    intro a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
    · refine Fin.addCases (fun b1 hab => ?_) (fun b2 hab => ?_) b
      · simp only [rootsA, Fin.addCases_left] at hab
        exact congrArg (Fin.castAdd _) (hrts_inj hab)
      · exfalso
        simp only [rootsA, Fin.addCases_left, Fin.addCases_right] at hab
        have h1 := hold_below a1
        have h2 := (hnew_band b2).1
        rw [hab] at h1; linarith
    · refine Fin.addCases (fun b1 hab => ?_) (fun b2 hab => ?_) b
      · exfalso
        simp only [rootsA, Fin.addCases_left, Fin.addCases_right] at hab
        have h1 := hold_below b1
        have h2 := (hnew_band a2).1
        rw [← hab] at h1; linarith
      · simp only [rootsA, Fin.addCases_right] at hab
        have hz0 : zs a2 0 = zs b2 0 := by have := congrFun hab 0; simpa [new_rts] using this
        have hz1 : zs a2 1 = zs b2 1 := by
          have := congrFun hab 1
          simp only [new_rts, Matrix.cons_val_one, Matrix.cons_val_zero, add_right_inj] at this
          exact (div_left_inj' hDne).mp this
        have hzeq : zs a2 = zs b2 := by funext i; rcases fin2_eq i with rfl | rfl <;> assumption
        exact congrArg (Fin.natAdd _) (hzs_inj hzeq)
  refine ⟨D, d_fn D, v_next, rootsA, u_next, ?_, by linarith, hrootsA_inj, ?_, ?_, hu_next_inj, ?_, ?_, hdom_ok⟩
  · have hsq : (-ST.σ₂) * (-ST.σ₂) = 1 := by rcases ST.hσ₂ with h | h <;> norm_num [h]
    unfold d_fn; rw [← mul_assoc, hsq, one_mul]; exact Real.exp_pos _
  · intro q
    refine Fin.addCases (fun q1 => ?_) (fun q2 => ?_) q
    · simp only [rootsA, Fin.addCases_left]; linarith [hold_below q1]
    · simp only [rootsA, Fin.addCases_right]; exact (hnew_band q2).2
  · intro q
    refine Fin.addCases (fun q1 => ?_) (fun q2 => ?_) q
    · simp only [rootsA, Fin.addCases_left]
      exact ⟨(hrts_ok q1).1 0, (hrts_ok q1).1 1, (hrts_ok q1).2⟩
    · simp only [rootsA, Fin.addCases_right]
      have hG := (hzs_ok q2).1
      have hJ := (hzs_ok q2).2
      refine ⟨congrFun hG 0, congrFun hG 1, fun v hv => ?_⟩
      -- Pull back via `v' = ![v 0, D * v 1]`
      set v' : Fin 2 → ℝ := ![v 0, (D : ℝ) * v 1]
      have hv' : (JG_res D (zs q2)).mulVec v' = 0 := by
        funext i
        have hvi := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JG_res, Matrix.of_apply,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, v', Matrix.cons_val_zero, Matrix.cons_val_one] at hvi ⊢
        have hcancel : (1 / (D : ℝ)) * jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (new_rts q2) i 1 * ((D : ℝ) * v 1) =
            jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (new_rts q2) i 1 * v 1 := by
          field_simp [hDne]
        change jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (new_rts q2) i 0 * v 0 +
            (1 / (D : ℝ)) * jacTop (snocExp ST.tower.exps (e_fn D)) (snocCoeffs ST.tower.coeffs 0 (d_fn D)) (new_rts q2) i 1 * ((D : ℝ) * v 1) = 0
        rw [hcancel]
        exact hvi
      have hv'0 := hJ v' hv'
      funext i; fin_cases i
      · have := congrFun hv'0 0; simpa [v'] using this
      · have := congrFun hv'0 1; simp only [v', Matrix.cons_val_one, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hDne
  · intro q
    rw [evalTop_snoc]; simp only [↓reduceIte, zero_mul, add_zero]; exact hu_next_root q
  · intro q
    rw [jacTop_snoc]; simp only [↓reduceIte, zero_mul, add_zero]; exact hu_next_d q

set_option maxHeartbeats 800000 in
/-- **Main Inductive Step Theorem:** Advances any `SliceTower k R S` to a
    `SliceTower (k + 1) R' (S + 1)` whose top floor has `R k + active.card` nondegenerate
    positive roots, whose new slice has `S + 1` distinct simple roots, and whose new active
    subset is **ALL** `S + 1` roots (`active' = Finset.univ`) with flipped sign `-σ₂`! -/
theorem SliceTower.step {k : ℕ} {R : Fin (k + 1) → ℕ} {S : ℕ}
    (ST : SliceTower k R S) :
    ∃ ST' : SliceTower (k + 1) (Fin.snoc R (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card)) (S + 1),
      ST'.active = Finset.univ := by
  obtain ⟨D, d_new, v_next, rootsA, u_next, hd_sgn, hv_next_gt, hrootsA_inj, hrootsA_lt,
    hrootsA_ok, hu_next_inj, hu_next_root, hu_next_d, hu_next_f2⟩ := stage_A ST
  set A_new : ℤ := ST.A_max + 1
  set e_new : Fin 2 → ℤ := ![A_new, (D : ℤ)]
  have hfresh : ∀ j : Fin (2 + k + 1), ST.tower.exps j ≠ e_new := by
    intro j heq
    have h0 : ST.tower.exps j 0 = A_new := by
      have := congrFun heq 0; simpa [e_new] using this
    by_cases hj : j = ST.j_lead
    · rw [hj, ST.hA_lead] at h0; omega
    · have := ST.hA_strict j hj; omega
  have hexp_inj : Function.Injective (snocExp ST.tower.exps e_new) :=
    snocExp_inj ST.tower.exps_inj hfresh
  -- Sign of leading term `c_lead = coeffs 0 j_lead`
  set c_lead : ℝ := ST.tower.coeffs 0 ST.j_lead
  set σ₁ : ℝ := if 0 < c_lead then 1 else -1
  have hσ₁_lead : 0 < σ₁ * c_lead := by
    by_cases h : 0 < c_lead
    · simp [σ₁, h]
    · have hlt : c_lead < 0 := lt_of_le_of_ne (not_lt.mp h) ST.hlead_ne
      simp [σ₁, h]; linarith
  have hσ₁_sq : σ₁ * σ₁ = 1 := by by_cases h : 0 < c_lead <;> simp [σ₁, h]
  -- Parameterize `c_new(δ) = -σ₁ * δ` as `δ → 0+` (`Filter.nhdsWithin 0 (Set.Ioi 0)`)!
  let c_fn : ℝ → ℝ := fun δ => -σ₁ * δ
  let l0 : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  have hl0_ne : l0.NeBot := nhdsWithin_Ioi_neBot le_rfl

  -- 1) Persistence of ALL `R k + active.card` 2D roots strictly below `v_next` as `δ → 0+`!
  have hr_2d_ex : ∃ r2 > 0, ∀ q, rootsA q 1 + r2 < v_next := by
    by_cases hne : (Finset.univ : Finset (Fin (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card))).Nonempty
    · obtain ⟨qm, _, hqm⟩ := Finset.univ.exists_max_image (fun q => rootsA q 1) hne
      have hqm_lt : rootsA qm 1 < v_next := hrootsA_lt qm
      refine ⟨(v_next - rootsA qm 1) / 2, by linarith, fun q => ?_⟩
      have hq_le := hqm q (Finset.mem_univ q)
      linarith
    · exact ⟨1, zero_lt_one, fun q => False.elim (hne ⟨q, Finset.mem_univ q⟩)⟩
  obtain ⟨r2, hr2_pos, hr2_lt⟩ := hr_2d_ex
  have h2d_ev : ∀ᶠ δ in l0,
      ∃ rts : Fin (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card) → (Fin 2 → ℝ),
        Function.Injective rts ∧
        (∀ q, rts q ∈ Metric.closedBall (rootsA q) r2) ∧
        (∀ q, (∀ i, evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) i (rts q) = 0) ∧
          (∀ v, (jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) (rts q)).mulVec v = 0 → v = 0)) := by
    have hpers := exists_roots_near_of_c1_limit (m := 2) (R := R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card) (l := l0)
      (G := fun δ x i => evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) i x)
      (JG := fun δ x => jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) x)
      (G₀ := fun x i => evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) i x)
      (JG₀ := fun x => jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) x)
      rootsA hrootsA_inj
      (fun q => funext fun i => by rcases fin2_eq i with rfl | rfl; exact (hrootsA_ok q).1; exact (hrootsA_ok q).2.1)
      (fun q => (hrootsA_ok q).2.2)
      (fun q i r => (continuous_jacTop _ _ i r).continuousAt)
      r2 hr2_pos
      (fun q => Filter.Eventually.of_forall fun δ x _ => hasFDerivAt_evalTop _ _ x)
      (fun q => by
        rw [tendsto_pi_nhds]; intro i
        simp_rw [evalTop_snoc]
        rcases fin2_eq i with rfl | rfl
        · simp only [↓reduceIte, zero_mul, add_zero]
          have hδ : Filter.Tendsto (fun δ : ℝ => δ) l0 (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
          have ht0 : Filter.Tendsto (fun δ : ℝ => c_fn δ * Real.exp (expDot e_new (rootsA q))) l0 (nhds 0) := by
            have hm := (hδ.const_mul (-σ₁)).mul_const (Real.exp (expDot e_new (rootsA q)))
            simpa only [c_fn, mul_zero, zero_mul] using hm
          have hsum := (tendsto_const_nhds (x := evalTop ST.tower.exps ST.tower.coeffs 0 (rootsA q))).add ht0
          rwa [add_zero] at hsum
        · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; exact tendsto_const_nhds)
      (fun q ε hε => by
        obtain ⟨B, hB_pos, hB⟩ := exp_expDot_bound_on_ball e_new (rootsA q) r2
        set C := (|(e_new 0 : ℝ)| + |(e_new 1 : ℝ)| + 1) * B
        have hC_pos : 0 < C := by positivity
        have hδ : Filter.Tendsto (fun δ : ℝ => δ) l0 (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
        filter_upwards [(Metric.tendsto_nhds.mp hδ) (ε / C) (by positivity)] with δ hδ_lt x hx i r
        rw [jacTop_snoc, jacTop_snoc]
        rcases fin2_eq i with rfl | rfl
        · simp only [↓reduceIte, zero_mul, add_zero, add_sub_cancel_left]
          have hσa : |-σ₁| = 1 := by by_cases h : 0 < c_lead <;> simp [σ₁, h]
          have hδa : |δ| < ε / C := by simpa [Real.dist_eq] using hδ_lt
          have her : |(e_new r : ℝ)| ≤ |(e_new 0 : ℝ)| + |(e_new 1 : ℝ)| + 1 := by
            rcases fin2_eq r with rfl | rfl <;> linarith [abs_nonneg (e_new 0 : ℝ), abs_nonneg (e_new 1 : ℝ)]
          calc |c_fn δ * (e_new r : ℝ) * Real.exp (expDot e_new x)|
              = |δ| * (|(e_new r : ℝ)| * Real.exp (expDot e_new x)) := by
                unfold c_fn; rw [abs_mul, abs_mul, abs_mul, hσa, one_mul, abs_of_pos (Real.exp_pos _)]; ring
            _ ≤ |δ| * C := mul_le_mul_of_nonneg_left
                (mul_le_mul her (hB x hx) (le_of_lt (Real.exp_pos _)) (by positivity)) (abs_nonneg _)
            _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_right (le_of_lt hδa) (le_of_lt hC_pos)
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)
        · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_self, abs_zero]; linarith)
      r2 hr2_pos
    exact hpers.mono (fun δ ⟨rts, hinj, hball, hok⟩ =>
      ⟨rts, hinj, hball, fun q => ⟨fun i => congrFun (hok q).1 i, (hok q).2⟩⟩)

  -- 2) Persistence of the `S` slice roots `u_next q` on `v = v_next` as `δ → 0+` (keeping `(-σ₂) * F2 > 0`)!
  -- Choose a strict upper bound `u_big` strictly greater than ALL `u_next q + 1`, where:
  --   (a) `σ₁ * (exp(-A_max * u) * F1(u, v_next))` stays in `[L/2, 2L]` (with `L = σ₁ * c_lead * exp(D_lead * v_next) > 0`),
  --   (b) `|∂_u (exp(-A_max * u) * F1(u, v_next))| ≤ L / 4`,
  --   (c) `|exp(-A_max * u) * F2_old(u, v_next)| ≤ M_f2` for all `u ≥ u_big`!
  set D_lead : ℤ := ST.tower.exps ST.j_lead 1
  set L : ℝ := σ₁ * c_lead * Real.exp ((D_lead : ℝ) * v_next)
  have hL_pos : 0 < L := mul_pos hσ₁_lead (Real.exp_pos _)
  -- Asymptotic behavior of `exp(-A_max * u) * F1(u, v_next)` and its derivative as `u → +∞`:
  -- Every term `j ≠ j_lead` has `exps j 0 - A_max ≤ -1`, so `exp((exps j 0 - A_max) * u) → 0` as `u → +∞`!
  have hrem_tendsto : Filter.Tendsto
      (fun u : ℝ => ∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase ST.j_lead, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ (fun j hj => ?_)
    have hj_ne : j ≠ ST.j_lead := Finset.ne_of_mem_erase hj
    have hneg : ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) < 0 := by
      exact_mod_cast (sub_neg.mpr (ST.hA_strict j hj_ne))
    have hmul : Filter.Tendsto (fun u : ℝ => ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    have hrew : ∀ u : ℝ, ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next) =
        (ST.tower.coeffs 0 j * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next)) * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u) := by
      intro u; rw [Real.exp_add]; ring
    simp_rw [hrew]
    simpa using hexp.const_mul (ST.tower.coeffs 0 j * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next))
  have hdrem_tendsto : Filter.Tendsto
      (fun u : ℝ => ∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
          Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase ST.j_lead, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ (fun j hj => ?_)
    have hj_ne : j ≠ ST.j_lead := Finset.ne_of_mem_erase hj
    have hneg : ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) < 0 := by
      exact_mod_cast (sub_neg.mpr (ST.hA_strict j hj_ne))
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id)
    have hrew : ∀ u : ℝ, ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
        Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next) =
        (ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next)) *
          Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u) := by
      intro u; rw [Real.exp_add]; ring
    simp_rw [hrew]
    simpa using hexp.const_mul _
  -- Bound `|exp(-A_max * u) * F2_old(u, v_next)| ≤ M_f2` for all `u ≥ 0`!
  set M_f2 : ℝ := ∑ j : Fin (2 + k + 1), |ST.tower.coeffs 1 j| * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next)
  have hM_f2_bound : ∀ u : ℝ, 0 ≤ u →
      |Real.exp (-(ST.A_max : ℝ) * u) * evalTop ST.tower.exps ST.tower.coeffs 1 ![u, v_next]| ≤ M_f2 := by
    intro u hu
    unfold evalTop
    rw [Finset.mul_sum]
    calc |∑ j : Fin (2 + k + 1), Real.exp (-(ST.A_max : ℝ) * u) * (ST.tower.coeffs 1 j * Real.exp (expDot (ST.tower.exps j) ![u, v_next]))|
        ≤ ∑ j : Fin (2 + k + 1), |Real.exp (-(ST.A_max : ℝ) * u) * (ST.tower.coeffs 1 j * Real.exp (expDot (ST.tower.exps j) ![u, v_next]))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ M_f2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hle : ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) ≤ 0 := by
            by_cases hj : j = ST.j_lead
            · rw [hj, ST.hA_lead, sub_self]; simp
            · exact_mod_cast le_of_lt (sub_neg.mpr (ST.hA_strict j hj))
          have hexp_le : Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hle hu)
          have hrew : Real.exp (-(ST.A_max : ℝ) * u) * (ST.tower.coeffs 1 j * Real.exp (expDot (ST.tower.exps j) ![u, v_next])) =
              ST.tower.coeffs 1 j * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next) * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u) := by
            unfold expDot; rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub]
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          calc |ST.tower.coeffs 1 j| * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next) * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u)
              ≤ |ST.tower.coeffs 1 j| * Real.exp ((ST.tower.exps j 1 : ℝ) * v_next) * 1 :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = _ := mul_one _
  -- Pick `u_max_old` strictly greater than `0` and all `u_next q + 1`
  have hu_max_ex : ∃ U₀ > 0, ∀ q : Fin S, u_next q + 1 < U₀ := by
    by_cases hS : (Finset.univ : Finset (Fin S)).Nonempty
    · obtain ⟨qm, _, hqm⟩ := Finset.univ.exists_max_image u_next hS
      exact ⟨max 1 (u_next qm + 2), by positivity, fun q => lt_of_lt_of_le (by linarith [hqm q (Finset.mem_univ q)]) (le_max_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun q => False.elim (hS ⟨q, Finset.mem_univ q⟩)⟩
  obtain ⟨U₀, hU₀_pos, hU₀_gt⟩ := hu_max_ex
  -- Pick `u_big ≥ U₀` so `|rem(u)| ≤ L / 4` and `|drem(u)| ≤ L / 4` for all `u ≥ u_big`!
  have hbig_ev : ∀ᶠ u : ℝ in Filter.atTop,
      U₀ ≤ u ∧
      |∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next)| ≤ L / 4 ∧
      |∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
          Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next)| ≤ L / 4 := by
    have h1 := (Metric.tendsto_nhds.mp hrem_tendsto) (L / 4) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp hdrem_tendsto) (L / 4) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop U₀, h1, h2] with u hu h1' h2'
    exact ⟨hu, le_of_lt (by simpa [Real.dist_eq] using h1'), le_of_lt (by simpa [Real.dist_eq] using h2')⟩
  rw [Filter.eventually_atTop] at hbig_ev
  obtain ⟨u_big, hu_big⟩ := hbig_ev
  have hu_big_pos : 0 < u_big := lt_of_lt_of_le hU₀_pos (hu_big u_big le_rfl).1

  -- 3) Persistence of the `S` old slice roots `u_next q` inside `(u_next q - r_s, u_next q + r_s)` (with `r_s ≤ 1/2`)
  --    as `δ → 0+`, preserving strict sign of `(-σ₂) * F2_new(u, v_next)`!
  have h1d_ev : ∀ᶠ δ in l0,
      ∃ us : Fin S → ℝ,
        Function.Injective us ∧
        (∀ q, us q < u_big) ∧
        (∀ q, evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 ![us q, v_next] = 0) ∧
        (∀ q, jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![us q, v_next] 0 0 ≠ 0) ∧
        (∀ q, 0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 1 ![us q, v_next]) := by
    -- Pick radius `r_s ∈ (0, 1/2]` so `(-σ₂) * F2_new(u, v_next) > 0` on `[u_next q - r_s, u_next q + r_s]` for every `q`!
    have hrs_ex : ∃ r_s > 0, r_s ≤ 1 / 2 ∧
        ∀ q : Fin S, ∀ u ∈ Metric.closedBall (u_next q) r_s,
          0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) 1 ![u, v_next] := by
      have hloc : ∀ q : Fin S, ∃ rq > 0, rq ≤ 1 / 2 ∧
          ∀ u ∈ Metric.closedBall (u_next q) rq,
            0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) 1 ![u, v_next] := by
        intro q
        have hcont : Continuous (fun u => (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) 1 ![u, v_next]) :=
          continuous_const.mul ((continuous_evalTop _ _ 1).comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]))
        have hev := hcont.continuousAt.eventually (lt_mem_nhds (hu_next_f2 q))
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δq, hδq, hq⟩ := hev
        refine ⟨min (1 / 2) (δq / 2), by positivity, min_le_left _ _, fun u hu => ?_⟩
        exact hq (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      choose rqf hrq_pos hrq_le hrq_ok using hloc
      by_cases hS : (Finset.univ : Finset (Fin S)).Nonempty
      · obtain ⟨qm, _, hqm⟩ := Finset.univ.exists_min_image rqf hS
        exact ⟨rqf qm, hrq_pos qm, hrq_le qm, fun q u hu =>
          hrq_ok q u (Metric.closedBall_subset_closedBall (hqm q (Finset.mem_univ q)) hu)⟩
      · exact ⟨1 / 2, by norm_num, le_rfl, fun q => False.elim (hS ⟨q, Finset.mem_univ q⟩)⟩
    obtain ⟨r_s, hr_s_pos, hr_s_le, hr_s_f2⟩ := hrs_ex
    -- Apply 1D `exists_roots_near_of_c1_limit` (`m = 1`)!
    have hpers1 := exists_roots_near_of_c1_limit (m := 1) (R := S) (l := l0)
      (G := fun δ x _ => evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 ![x 0, v_next])
      (JG := fun δ x => Matrix.of fun _ _ => jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![x 0, v_next] 0 0)
      (G₀ := fun x _ => evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) 0 ![x 0, v_next])
      (JG₀ := fun x => Matrix.of fun _ _ => jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs 0 d_new) ![x 0, v_next] 0 0)
      (roots₀ := fun q _ => u_next q)
      (fun q1 q2 h => hu_next_inj (congrFun h 0))
      (fun q => funext fun _ => hu_next_root q)
      (fun q v hv => by
        funext i; fin_cases i
        have h0 := congrFun hv 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left (hu_next_d q))
      (fun q _ _ => ((continuous_jacTop _ _ 0 0).comp
        (continuous_pi fun j => by fin_cases j <;> [exact continuous_apply 0; exact continuous_const])).continuousAt)
      r_s hr_s_pos
      (fun q => Filter.Eventually.of_forall fun δ x _ => by
        unfold mulVecCLM
        rw [hasFDerivAt_pi]; intro i
        have hi : i = 0 := fin1_eq i; subst hi
        have hd := (hasDerivAt_evalTop_slice (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 (x 0) v_next).hasFDerivAt
        have hcomp := hd.comp x (projCoord (m := 1) 0).hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v
        simp [mul_comm])
      (fun q => by
        rw [tendsto_pi_nhds]; intro _; simp_rw [evalTop_snoc]; simp only [↓reduceIte, zero_mul, add_zero]
        have hδ : Filter.Tendsto (fun δ : ℝ => δ) l0 (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
        have ht0 : Filter.Tendsto (fun δ : ℝ => c_fn δ * Real.exp (expDot e_new ![u_next q, v_next])) l0 (nhds 0) := by
          have hm := (hδ.const_mul (-σ₁)).mul_const (Real.exp (expDot e_new ![u_next q, v_next]))
          simpa only [c_fn, mul_zero, zero_mul] using hm
        have hsum := (tendsto_const_nhds (x := evalTop ST.tower.exps ST.tower.coeffs 0 ![u_next q, v_next])).add ht0
        rwa [add_zero] at hsum)
      (fun q ε hε => by
        set B_q := (|(A_new : ℝ)| + 1) * Real.exp (|(A_new : ℝ)| * (|u_next q| + r_s) + (D : ℝ) * v_next)
        have hB_q_pos : 0 < B_q := by positivity
        have hδ : Filter.Tendsto (fun δ : ℝ => δ) l0 (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
        filter_upwards [(Metric.tendsto_nhds.mp hδ) (ε / B_q) (by positivity)] with δ hδ_lt x hx _ _
        simp only [Matrix.of_apply, jacTop_snoc, ↓reduceIte, zero_mul, add_zero, add_sub_cancel_left]
        have hσa : |-σ₁| = 1 := by by_cases h : 0 < c_lead <;> simp [σ₁, h]
        have hδa : |δ| < ε / B_q := by simpa [Real.dist_eq] using hδ_lt
        have hx0 : |x 0| ≤ |u_next q| + r_s := by
          have h := (dist_le_pi_dist x (fun _ => u_next q) 0).trans (Metric.mem_closedBall.mp hx)
          rw [Real.dist_eq] at h; linarith [abs_sub_abs_le_abs_sub (x 0) (u_next q)]
        have hexp : Real.exp (expDot e_new ![x 0, v_next]) ≤
            Real.exp (|(A_new : ℝ)| * (|u_next q| + r_s) + (D : ℝ) * v_next) := by
          apply Real.exp_le_exp.mpr
          unfold expDot e_new; rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
          have : (A_new : ℝ) * x 0 ≤ |(A_new : ℝ)| * (|u_next q| + r_s) := by
            calc (A_new : ℝ) * x 0 ≤ |(A_new : ℝ) * x 0| := le_abs_self _
              _ = |(A_new : ℝ)| * |x 0| := abs_mul _ _
              _ ≤ |(A_new : ℝ)| * (|u_next q| + r_s) := mul_le_mul_of_nonneg_left hx0 (abs_nonneg _)
          linarith
        calc |c_fn δ * (e_new 0 : ℝ) * Real.exp (expDot e_new ![x 0, v_next])|
            = |δ| * (|(A_new : ℝ)| * Real.exp (expDot e_new ![x 0, v_next])) := by
              unfold c_fn e_new; simp only [Matrix.cons_val_zero]
              rw [abs_mul, abs_mul, abs_mul, hσa, one_mul, abs_of_pos (Real.exp_pos _)]; ring
          _ ≤ |δ| * B_q := mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by positivity)) (abs_nonneg _)
          _ ≤ (ε / B_q) * B_q := mul_le_mul_of_nonneg_right (le_of_lt hδa) (le_of_lt hB_q_pos)
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hB_q_pos))
      r_s hr_s_pos
    refine hpers1.mono (fun δ ⟨xs, hxs_inj, hxs_ball, hxs_ok⟩ => ?_)
    refine ⟨fun q => xs q 0, fun q1 q2 h => hxs_inj (by funext i; fin_cases i; exact h), ?_, ?_, ?_, ?_⟩
    · intro q
      have h := (dist_le_pi_dist (xs q) (fun _ => u_next q) 0).trans (Metric.mem_closedBall.mp (hxs_ball q))
      rw [Real.dist_eq, abs_le] at h
      have hU := hU₀_gt q
      have hUb := (hu_big u_big le_rfl).1
      linarith
    · intro q; exact congrFun (hxs_ok q).1 0
    · intro q
      intro hd0
      have hker := (hxs_ok q).2 (fun _ => 1) (by
        funext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hd0])
      exact one_ne_zero (congrFun hker 0)
    · intro q
      have hmem : xs q 0 ∈ Metric.closedBall (u_next q) r_s := by
        rw [Metric.mem_closedBall]
        exact (dist_le_pi_dist (xs q) (fun _ => u_next q) 0).trans (Metric.mem_closedBall.mp (hxs_ball q))
      have hpos := hr_s_f2 q (xs q 0) hmem
      rw [evalTop_snoc]; rw [evalTop_snoc] at hpos
      simpa only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hpos

  -- 4) Extract a single tiny `δ > 0` satisfying `h2d_ev`, `h1d_ev`, AND creating the brand-new
  --    `(S + 1)`-th simple slice root `u_new > u_big` with `(-σ₂) * F2_new(u_new, v_next) > 0`!
  set δ_cap1 : ℝ := (L / 4) * Real.exp (-(u_big + (D : ℝ) * v_next))
  set δ_cap2 : ℝ := (-ST.σ₂ * d_new) * (L / 4) / (M_f2 + 1)
  have hδ_cap1 : 0 < δ_cap1 := by positivity
  have hδ_cap2 : 0 < δ_cap2 := by positivity
  have hall_δ : ∀ᶠ δ in l0,
      0 < δ ∧ δ < δ_cap1 ∧ δ < δ_cap2 ∧
      (∃ rts, Function.Injective rts ∧
        (∀ q, rts q ∈ Metric.closedBall (rootsA q) r2) ∧
        (∀ q, (∀ i, evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) i (rts q) = 0) ∧
          (∀ v, (jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) (rts q)).mulVec v = 0 → v = 0))) ∧
      (∃ us : Fin S → ℝ, Function.Injective us ∧ (∀ q, us q < u_big) ∧
        (∀ q, evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 ![us q, v_next] = 0) ∧
        (∀ q, jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![us q, v_next] 0 0 ≠ 0) ∧
        (∀ q, 0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 1 ![us q, v_next])) := by
    have hpos : ∀ᶠ δ in l0, 0 < δ := self_mem_nhdsWithin
    have hlt1 : ∀ᶠ δ in l0, δ < δ_cap1 :=
      nhdsWithin_le_nhds (gt_mem_nhds hδ_cap1)
    have hlt2 : ∀ᶠ δ in l0, δ < δ_cap2 :=
      nhdsWithin_le_nhds (gt_mem_nhds hδ_cap2)
    filter_upwards [hpos, hlt1, hlt2, h2d_ev, h1d_ev] with δ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨δ, hδ_pos, hδ_lt1, hδ_lt2, ⟨rts_fin, hrts_fin_inj, hrts_fin_ball, hrts_fin_ok⟩,
    ⟨us_fin, hus_fin_inj, hus_fin_lt, hus_fin_root, hus_fin_d, hus_fin_f2⟩⟩ :=
    hall_δ.exists

  -- Construct the brand-new `(S + 1)`-th simple slice root `u_new > u_big` via 1D IVT + strict derivative!
  -- Consider `ψ(u) = σ₁ * exp(-A_max * u) * F1_new(u, v_next)` on `[u_big, u_hi]`:
  --   `ψ(u) = L + σ₁ * rem(u) - δ * exp(u + D * v_next)`!
  let ψ : ℝ → ℝ := fun u =>
    σ₁ * Real.exp (-(ST.A_max : ℝ) * u) *
      evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 ![u, v_next]
  have hψ_eq : ∀ u : ℝ,
      ψ u = L + σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next)) -
        δ * Real.exp (u + (D : ℝ) * v_next) := by
    intro u
    unfold ψ
    rw [evalTop_snoc]; simp only [↓reduceIte, c_fn]
    unfold evalTop
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ST.j_lead)]
    have hlead_term : σ₁ * Real.exp (-(ST.A_max : ℝ) * u) *
        (ST.tower.coeffs 0 ST.j_lead * Real.exp (expDot (ST.tower.exps ST.j_lead) ![u, v_next])) = L := by
      unfold L c_lead D_lead expDot
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ST.hA_lead]
      rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]
      have : -(ST.A_max : ℝ) * u + ((ST.A_max : ℝ) * u + (ST.tower.exps ST.j_lead 1 : ℝ) * v_next) =
          (ST.tower.exps ST.j_lead 1 : ℝ) * v_next := by ring
      rw [this]; ring
    have hnew_term : σ₁ * Real.exp (-(ST.A_max : ℝ) * u) *
        (-σ₁ * δ * Real.exp (expDot e_new ![u, v_next])) = -(δ * Real.exp (u + (D : ℝ) * v_next)) := by
      unfold e_new A_new expDot
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one, Int.cast_natCast]
      calc σ₁ * Real.exp (-(ST.A_max : ℝ) * u) * (-σ₁ * δ * Real.exp (((ST.A_max : ℝ) + 1) * u + (D : ℝ) * v_next))
          = -(σ₁ * σ₁) * δ * (Real.exp (-(ST.A_max : ℝ) * u) * Real.exp (((ST.A_max : ℝ) + 1) * u + (D : ℝ) * v_next)) := by ring
        _ = -(δ * Real.exp (u + (D : ℝ) * v_next)) := by
            rw [hσ₁_sq, ← Real.exp_add]
            have hexp : -(ST.A_max : ℝ) * u + (((ST.A_max : ℝ) + 1) * u + (D : ℝ) * v_next) = u + (D : ℝ) * v_next := by ring
            rw [hexp]; ring
    have hrem_term : σ₁ * Real.exp (-(ST.A_max : ℝ) * u) *
        (∑ j ∈ Finset.univ.erase ST.j_lead, ST.tower.coeffs 0 j * Real.exp (expDot (ST.tower.exps j) ![u, v_next])) =
        σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
          ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next)) := by
      rw [mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold expDot; rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub]
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [mul_add, mul_add, hlead_term, hrem_term, hnew_term]; ring
  -- Evaluate `ψ` at `u_big` (`> 0`!) and at `u_hi` (`< 0`!)
  have hσ₁_abs : |σ₁| = 1 := by by_cases h : 0 < c_lead <;> simp [σ₁, h]
  have hψ_big : 0 < ψ u_big := by
    rw [hψ_eq]
    have hrem := (hu_big u_big le_rfl).2.1
    have h1 : |σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_big + (ST.tower.exps j 1 : ℝ) * v_next))| ≤ L / 4 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hrem
    have h2 : δ * Real.exp (u_big + (D : ℝ) * v_next) < L / 4 := by
      calc δ * Real.exp (u_big + (D : ℝ) * v_next)
          < δ_cap1 * Real.exp (u_big + (D : ℝ) * v_next) := mul_lt_mul_of_pos_right hδ_lt1 (Real.exp_pos _)
        _ = L / 4 := by unfold δ_cap1; rw [mul_assoc, ← Real.exp_add]; simp
    linarith [(abs_le.mp h1).1]
  set u_hi : ℝ := max (u_big + 1) (Real.log (2 * L / δ) - (D : ℝ) * v_next + 1)
  have hu_hi_gt : u_big < u_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hψ_hi : ψ u_hi < 0 := by
    rw [hψ_eq]
    have hrem := (hu_big u_hi (le_of_lt hu_hi_gt)).2.1
    have h1 : |σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_hi + (ST.tower.exps j 1 : ℝ) * v_next))| ≤ L / 4 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hrem
    have h2 : 2 * L < δ * Real.exp (u_hi + (D : ℝ) * v_next) := by
      have hexp : 2 * L / δ < Real.exp (u_hi + (D : ℝ) * v_next) := by
        rw [← Real.exp_log (by positivity : 0 < 2 * L / δ)]
        apply Real.exp_lt_exp.mpr
        have hle := le_max_right (u_big + 1) (Real.log (2 * L / δ) - (D : ℝ) * v_next + 1)
        linarith
      calc 2 * L = δ * (2 * L / δ) := by field_simp [ne_of_gt hδ_pos]
        _ < δ * Real.exp (u_hi + (D : ℝ) * v_next) := mul_lt_mul_of_pos_left hexp hδ_pos
    linarith [(abs_le.mp h1).2]
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      ((continuous_evalTop _ _ 0).comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const]))
  obtain ⟨u_new, hu_new_mem, hψ_zero⟩ :=
    intermediate_value_Ioo' (le_of_lt hu_hi_gt) hψ_cont.continuousOn ⟨hψ_hi, hψ_big⟩
  have hF1_new_zero : evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 ![u_new, v_next] = 0 := by
    have hne : σ₁ * Real.exp (-(ST.A_max : ℝ) * u_new) ≠ 0 := by
      have h1 : σ₁ ≠ 0 := by by_cases h : 0 < c_lead <;> norm_num [σ₁, h]
      exact mul_ne_zero h1 (ne_of_gt (Real.exp_pos _))
    exact (mul_eq_zero.mp hψ_zero).resolve_left hne
  -- At `u_new`: `δ * exp(u_new + D * v_next) ≥ 3 * L / 4`!
  have hδ_exp_ge : 3 * L / 4 ≤ δ * Real.exp (u_new + (D : ℝ) * v_next) := by
    have h := hψ_zero
    rw [hψ_eq] at h
    have hrem := (hu_big u_new (le_of_lt hu_new_mem.1)).2.1
    have h1 : |σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_new + (ST.tower.exps j 1 : ℝ) * v_next))| ≤ L / 4 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hrem
    linarith [(abs_le.mp h1).1]
  -- Nonvanishing derivative at `u_new`: `ψ'(u_new) = σ₁ * drem(u_new) - δ * exp(u_new + D * v_next) < 0`!
  have hdF1_new_ne : jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![u_new, v_next] 0 0 ≠ 0 := by
    -- Compute `HasDerivAt ψ` in two ways:
    -- Way 1 (from product rule on `ψ`): at `u_new`, `F1_new = 0`, so `ψ'(u_new) = σ₁ * exp(-A_max * u_new) * jacTop _ 0 0`!
    have h1 : HasDerivAt ψ (σ₁ * Real.exp (-(ST.A_max : ℝ) * u_new) *
        jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![u_new, v_next] 0 0) u_new := by
      have ha : HasDerivAt (fun u => σ₁ * Real.exp (-(ST.A_max : ℝ) * u))
          (σ₁ * (-(ST.A_max : ℝ) * Real.exp (-(ST.A_max : ℝ) * u_new))) u_new := by
        have hlin : HasDerivAt (fun u => -(ST.A_max : ℝ) * u) (-(ST.A_max : ℝ)) u_new := by
          simpa using (hasDerivAt_id u_new).const_mul (-(ST.A_max : ℝ))
        have hexp := (Real.hasDerivAt_exp _).comp u_new hlin
        exact (hexp.const_mul σ₁).congr_deriv (by ring)
      have hb := hasDerivAt_evalTop_slice (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 0 u_new v_next
      have hm := ha.mul hb
      rw [hF1_new_zero, mul_zero, zero_add] at hm
      exact hm
    -- Way 2 (from `hψ_eq`): `ψ'(u_new) = σ₁ * drem(u_new) - δ * exp(u_new + D * v_next)`!
    have h2 : HasDerivAt ψ
        (σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
          ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
            Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_new + (ST.tower.exps j 1 : ℝ) * v_next)) -
          δ * Real.exp (u_new + (D : ℝ) * v_next)) u_new := by
      have hsum : HasDerivAt (fun u => ∑ j ∈ Finset.univ.erase ST.j_lead,
          ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next))
          (∑ j ∈ Finset.univ.erase ST.j_lead,
            ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
              Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_new + (ST.tower.exps j 1 : ℝ) * v_next)) u_new := by
        have ht : ∀ j ∈ Finset.univ.erase ST.j_lead,
            HasDerivAt (fun u => ST.tower.coeffs 0 j * Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next))
              (ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
                Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_new + (ST.tower.exps j 1 : ℝ) * v_next)) u_new := by
          intro j _
          have hlin : HasDerivAt (fun u => ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u + (ST.tower.exps j 1 : ℝ) * v_next)
              ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) u_new := by
            simpa using ((hasDerivAt_id u_new).const_mul ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ)).add_const
              ((ST.tower.exps j 1 : ℝ) * v_next)
          exact (((Real.hasDerivAt_exp _).comp u_new hlin).const_mul (ST.tower.coeffs 0 j)).congr_deriv (by ring)
        have hs := HasDerivAt.sum ht
        convert hs using 1; funext u; simp [Finset.sum_apply]
      have hnew_d : HasDerivAt (fun u => δ * Real.exp (u + (D : ℝ) * v_next))
          (δ * Real.exp (u_new + (D : ℝ) * v_next)) u_new := by
        have hlin : HasDerivAt (fun u => u + (D : ℝ) * v_next) 1 u_new := by
          simpa using (hasDerivAt_id u_new).add_const ((D : ℝ) * v_next)
        exact (((Real.hasDerivAt_exp _).comp u_new hlin).const_mul δ).congr_deriv (by ring)
      have hall_d := ((hsum.const_mul σ₁).const_add L).sub hnew_d
      exact hall_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => hψ_eq u)
    have heq_d := h1.unique h2
    have hdrem := (hu_big u_new (le_of_lt hu_new_mem.1)).2.2
    have hbd : |σ₁ * (∑ j ∈ Finset.univ.erase ST.j_lead,
        ST.tower.coeffs 0 j * ((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) *
          Real.exp (((ST.tower.exps j 0 - ST.A_max : ℤ) : ℝ) * u_new + (ST.tower.exps j 1 : ℝ) * v_next))| ≤ L / 4 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hdrem
    have hneg : σ₁ * Real.exp (-(ST.A_max : ℝ) * u_new) *
        jacTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) ![u_new, v_next] 0 0 < 0 := by
      rw [heq_d]; linarith [(abs_le.mp hbd).2]
    exact right_ne_zero_of_mul (ne_of_lt hneg)
  -- Sign of `(-σ₂) * F2_new(u_new, v_next) > 0`!
  have hF2_new_pos : 0 < (-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 1 ![u_new, v_next] := by
    have hscale : 0 < Real.exp (-(ST.A_max : ℝ) * u_new) := Real.exp_pos _
    suffices h : 0 < Real.exp (-(ST.A_max : ℝ) * u_new) *
        ((-ST.σ₂) * evalTop (snocExp ST.tower.exps e_new) (snocCoeffs ST.tower.coeffs (c_fn δ) d_new) 1 ![u_new, v_next]) by
      exact pos_of_mul_pos_right h (le_of_lt hscale)
    rw [evalTop_snoc]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hnew_t : Real.exp (-(ST.A_max : ℝ) * u_new) * ((-ST.σ₂) * (d_new * Real.exp (expDot e_new ![u_new, v_next]))) =
        (-ST.σ₂ * d_new) * Real.exp (u_new + (D : ℝ) * v_next) := by
      unfold e_new A_new expDot; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one, Int.cast_natCast]
      calc Real.exp (-(ST.A_max : ℝ) * u_new) * ((-ST.σ₂) * (d_new * Real.exp (((ST.A_max : ℝ) + 1) * u_new + (D : ℝ) * v_next)))
          = (-ST.σ₂ * d_new) * (Real.exp (-(ST.A_max : ℝ) * u_new) * Real.exp (((ST.A_max : ℝ) + 1) * u_new + (D : ℝ) * v_next)) := by ring
        _ = (-ST.σ₂ * d_new) * Real.exp (u_new + (D : ℝ) * v_next) := by
            rw [← Real.exp_add]; congr 2; ring
    have hold_t : |Real.exp (-(ST.A_max : ℝ) * u_new) * ((-ST.σ₂) * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_new, v_next])| ≤ M_f2 := by
      have hσ2a : |-ST.σ₂| = 1 := by rcases ST.hσ₂ with h | h <;> simp [h]
      have hrew : Real.exp (-(ST.A_max : ℝ) * u_new) * ((-ST.σ₂) * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_new, v_next]) =
          (-ST.σ₂) * (Real.exp (-(ST.A_max : ℝ) * u_new) * evalTop ST.tower.exps ST.tower.coeffs 1 ![u_new, v_next]) := by ring
      rw [hrew, abs_mul, hσ2a, one_mul]
      exact hM_f2_bound u_new (le_of_lt (lt_trans hu_big_pos hu_new_mem.1))
    have hdom : M_f2 < (-ST.σ₂ * d_new) * Real.exp (u_new + (D : ℝ) * v_next) := by
      have h1 : (M_f2 + 1) * δ < (-ST.σ₂ * d_new) * (L / 4) := by
        have := (lt_div_iff₀ (by positivity : 0 < M_f2 + 1)).mp hδ_lt2
        linarith
      have h2 : (-ST.σ₂ * d_new) * (L / 4) < (-ST.σ₂ * d_new) * (δ * Real.exp (u_new + (D : ℝ) * v_next)) :=
        mul_lt_mul_of_pos_left (by linarith) hd_sgn
      have h3 : (M_f2 + 1) * δ < ((-ST.σ₂ * d_new) * Real.exp (u_new + (D : ℝ) * v_next)) * δ := by
        linarith
      have h4 := lt_of_mul_lt_mul_right h3 (le_of_lt hδ_pos)
      linarith
    rw [mul_add, mul_add, hnew_t]
    linarith [(abs_le.mp hold_t).1]

  -- Assemble the brand-new `NestedTower 2 (k + 1) R'` and `SliceTower (k + 1) R' (S + 1)`!
  let R' : Fin (k + 2) → ℕ := Fin.snoc R (R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card)
  let T' : NestedTower 2 (k + 1) R' :=
    { exps := snocExp ST.tower.exps e_new
      exps_inj := hexp_inj
      exps_zero := snocExp_zero ST.tower.exps_zero e_new
      coeffs := snocCoeffs ST.tower.coeffs (c_fn δ) d_new
      prefix_roots := fun l => by
        refine Fin.lastCases ?_ (fun l' => ?_) l
        · -- Top floor `k + 1`
          have hR' : R' (Fin.last (k + 1)) = R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card := by
            simp [R']
          rw [hR']
          refine ⟨fun q => expVec (rts_fin q), ?_, fun q => ?_⟩
          · intro q1 q2 h
            apply hrts_fin_inj; funext i
            exact Real.exp_injective (by simpa [expVec] using congrFun h i)
          · exact (isNondegenPosLaurentRoot_top_iff _ hexp_inj _ _).mpr (hrts_fin_ok q)
        · -- Previous floors `l' ≤ k`: literally unchanged!
          have hR' : R' l'.castSucc = R l' := Fin.snoc_castSucc _ _ _
          rw [hR']
          obtain ⟨old_r, hold_inj, hold_v⟩ := ST.tower.prefix_roots l'
          refine ⟨old_r, hold_inj, fun q => ?_⟩
          refine ⟨(hold_v q).1, fun i => ?_, fun v hv => (hold_v q).2.2 v fun i => ?_⟩
          · rw [towerPrefixSys_snoc_castSucc _ ST.tower.exps_inj _ _ hfresh]
            exact (hold_v q).2.1 i
          · have hvi := hv i
            simp_rw [logDeriv_towerPrefixSys_snoc_castSucc _ ST.tower.exps_inj _ _ hfresh] at hvi
            exact hvi }
  let u_all : Fin (S + 1) → ℝ := Fin.snoc us_fin u_new
  have hu_all_inj : Function.Injective u_all := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun b' hb => ?_) b
      exfalso; simp only [u_all, Fin.snoc_last, Fin.snoc_castSucc] at hb
      linarith [hus_fin_lt b', hu_new_mem.1]
    · refine Fin.lastCases (fun hb => ?_) (fun b' hb => ?_) b
      · exfalso; simp only [u_all, Fin.snoc_last, Fin.snoc_castSucc] at hb
        linarith [hus_fin_lt a', hu_new_mem.1]
      · simp only [u_all, Fin.snoc_castSucc] at hb
        exact congrArg Fin.castSucc (hus_fin_inj hb)
  have hcastR' : R' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = R ⟨k, Nat.lt_succ_self k⟩ + ST.active.card :=
    Fin.snoc_last _ _
  refine ⟨{
    tower := T'
    A_max := A_new
    j_lead := Fin.last (2 + k + 1)
    hA_lead := by
      show snocExp ST.tower.exps e_new (Fin.last (2 + k + 1)) 0 = A_new
      rw [snocExp_last]; rfl
    hA_strict := fun j hj => by
      refine Fin.lastCases (fun h => False.elim (h rfl)) (fun j' _ => ?_) j hj
      simp only [T', snocExp, Fin.snoc_castSucc]
      by_cases hjl : j' = ST.j_lead
      · rw [hjl, ST.hA_lead]; omega
      · have := ST.hA_strict j' hjl; omega
    hlead_ne := by
      show snocCoeffs ST.tower.coeffs (c_fn δ) d_new 0 (Fin.last (2 + k + 1)) ≠ 0
      rw [snocCoeffs_last]
      simp only [↓reduceIte, c_fn]
      have h1 : -σ₁ ≠ 0 := by by_cases h : 0 < c_lead <;> norm_num [σ₁, h]
      exact mul_ne_zero h1 (ne_of_gt hδ_pos)
    top_roots := fun q => rts_fin (Fin.cast hcastR' q)
    top_roots_inj := fun q1 q2 h => Fin.cast_injective hcastR' (hrts_fin_inj h)
    top_roots_valid := fun q => (isNondegenPosLaurentRoot_top_iff _ hexp_inj _ _).mpr (hrts_fin_ok _)
    v_star := v_next
    hv_above := fun q => by
      set q' := Fin.cast hcastR' q
      have h := (dist_le_pi_dist (rts_fin q') (rootsA q') 1).trans (Metric.mem_closedBall.mp (hrts_fin_ball q'))
      rw [Real.dist_eq, abs_le] at h
      linarith [hr2_lt q']
    u_slice := u_all
    hu_inj := hu_all_inj
    hu_root := fun q => by
      rw [evalLaurent_top_eq _ hexp_inj]
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · simpa [u_all, T'] using hF1_new_zero
      · simpa [u_all, T'] using hus_fin_root q'
    hu_deriv := fun q => by
      rw [logDerivLaurent_top_eq _ hexp_inj]
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · simpa [u_all, T'] using hdF1_new_ne
      · simpa [u_all, T'] using hus_fin_d q'
    σ₂ := -ST.σ₂
    hσ₂ := by rcases ST.hσ₂ with h | h <;> simp [h]
    active := Finset.univ
    hu_f2_sgn := fun q _ => by
      rw [evalLaurent_top_eq _ hexp_inj]
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · simpa [u_all, T'] using hF2_new_pos
      · simpa [u_all, T'] using hus_fin_f2 q'
  }, rfl⟩

/-! ## Section 4: Iterated Exponential-Step Slice Tower (`sliceCount` & `iterStep`) -/

/-- Exact floor count sequence obtained by iterating `SliceTower.step` `t` times from
    a `SliceTower k R S` whose initial active slice has size `a₀ = active.card`
    (then subsequent steps add `S + 1, S + 2, ..., S + t - 1`). -/
def iterSliceCounts {k : ℕ} (R : Fin (k + 1) → ℕ) (S a₀ : ℕ) : (t : ℕ) → Fin (k + t + 1) → ℕ
  | 0 => R
  | 1 => Fin.snoc R (R ⟨k, Nat.lt_succ_self k⟩ + a₀)
  | t + 2 =>
      let prev := iterSliceCounts R S a₀ (t + 1)
      Fin.snoc prev (prev ⟨k + t + 1, by omega⟩ + (S + t + 1))

lemma iterSliceCounts_zero {k : ℕ} (R : Fin (k + 1) → ℕ) (S a₀ : ℕ) :
    iterSliceCounts R S a₀ 0 = R := rfl

lemma iterSliceCounts_one {k : ℕ} (R : Fin (k + 1) → ℕ) (S a₀ : ℕ) :
    iterSliceCounts R S a₀ 1 = Fin.snoc R (R ⟨k, Nat.lt_succ_self k⟩ + a₀) := rfl

lemma iterSliceCounts_succ_succ {k : ℕ} (R : Fin (k + 1) → ℕ) (S a₀ t : ℕ) :
    iterSliceCounts R S a₀ (t + 2) =
      Fin.snoc (iterSliceCounts R S a₀ (t + 1))
        (iterSliceCounts R S a₀ (t + 1) ⟨k + t + 1, by omega⟩ + (S + t + 1)) := rfl

private noncomputable def SliceTower.castR {k S : ℕ} {R₁ R₂ : Fin (k + 1) → ℕ}
    (h : R₁ = R₂) (ST : SliceTower k R₁ S) : SliceTower k R₂ S :=
  h ▸ ST

private lemma SliceTower.castR_active {k S : ℕ} {R₁ R₂ : Fin (k + 1) → ℕ}
    (h : R₁ = R₂) (ST : SliceTower k R₁ S) : (ST.castR h).active = ST.active := by
  subst h; rfl

/-- Iterated `SliceTower` extension: starting from ANY `SliceTower k R S`, builds
    a `SliceTower (k + t) (iterSliceCounts R S ST.active.card t) (S + t)` for ALL `t : ℕ`! -/
theorem SliceTower.iterStep {k : ℕ} {R : Fin (k + 1) → ℕ} {S : ℕ}
    (ST : SliceTower k R S) :
    ∀ t : ℕ, ∃ ST' : SliceTower (k + t) (iterSliceCounts R S ST.active.card t) (S + t),
      (t ≥ 1 → ST'.active = Finset.univ)
  | 0 => ⟨ST, fun h => by omega⟩
  | 1 => by
      obtain ⟨ST1, h1⟩ := ST.step
      exact ⟨ST1, fun _ => h1⟩
  | t + 2 => by
      obtain ⟨STprev, hprev⟩ := ST.iterStep (t + 1)
      have hact : STprev.active = Finset.univ := hprev (by omega)
      have hcard : STprev.active.card = S + t + 1 := by
        rw [hact, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨STnext, hnext⟩ := STprev.step
      have hR_eq : Fin.snoc (iterSliceCounts R S ST.active.card (t + 1))
            (iterSliceCounts R S ST.active.card (t + 1) ⟨k + (t + 1), Nat.lt_succ_self _⟩ + STprev.active.card) =
          iterSliceCounts R S ST.active.card (t + 2) := by
        rw [iterSliceCounts_succ_succ, hcard]
        rfl
      refine ⟨STnext.castR hR_eq, fun _ => ?_⟩
      rw [SliceTower.castR_active, hnext]

/-- Closed-form triangular formula for `iterSliceCounts` at step `t ≥ 1` when `S = k + 2`:
    `R_{k + t} = (R_k + a₀) + ∑_{j = 1}^{t - 1} (k + 2 + j)`. -/
lemma iterSliceCounts_last_eq {k : ℕ} (R : Fin (k + 1) → ℕ) (a₀ : ℕ) :
    ∀ t : ℕ,
      iterSliceCounts R (k + 2) a₀ (t + 1) ⟨k + (t + 1), by omega⟩ + Nat.choose (k + 3) 2 =
        R ⟨k, Nat.lt_succ_self k⟩ + a₀ + Nat.choose (k + (t + 1) + 2) 2
  | 0 => by
      have h1 : iterSliceCounts R (k + 2) a₀ 1 ⟨k + 1, by omega⟩ =
          R ⟨k, Nat.lt_succ_self k⟩ + a₀ := by
        rw [iterSliceCounts_one]
        simp [Fin.snoc]
      rw [h1]
  | t + 1 => by
      have ih := iterSliceCounts_last_eq R a₀ t
      have hlast : iterSliceCounts R (k + 2) a₀ (t + 2) ⟨k + (t + 2), by omega⟩ =
          iterSliceCounts R (k + 2) a₀ (t + 1) ⟨k + t + 1, by omega⟩ + (k + 2 + t + 1) := by
        rw [iterSliceCounts_succ_succ]
        simp [Fin.snoc]
      rw [hlast]
      have hch_step : ∀ m : ℕ, Nat.choose (m + 1) 2 = Nat.choose m 2 + m := fun m => by
        have h := Nat.choose_succ_succ m 1
        change Nat.choose (m + 1) 2 = Nat.choose m 1 + Nat.choose m 2 at h
        rw [Nat.choose_one_right] at h
        omega
      have hch : Nat.choose (k + (t + 2) + 2) 2 = Nat.choose (k + (t + 1) + 2) 2 + (k + 2 + t + 1) := by
        have h1 : k + (t + 2) + 2 = (k + (t + 1) + 2) + 1 := by omega
        rw [h1, hch_step]
        omega
      have hidx : (⟨k + t + 1, by omega⟩ : Fin (k + (t + 1) + 1)) = ⟨k + (t + 1), by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]
      have hch2 : k + (t + 1 + 1) + 2 = k + (t + 2) + 2 := by omega
      rw [hch2, hch]
      omega

/-! ## Section 5: Rolle-Descartes Simplicity Theorem for Exponential Sums -/

/-- An `m`-term exponential sum `u ↦ ∑ j, c j * exp (a j * u)`. -/
noncomputable def expSum {m : ℕ} (a c : Fin m → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin m, c j * Real.exp (a j * u)

lemma hasDerivAt_expSum {m : ℕ} (a c : Fin m → ℝ) (u : ℝ) :
    HasDerivAt (expSum a c) (∑ j : Fin m, c j * a j * Real.exp (a j * u)) u := by
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun t => c j * Real.exp (a j * t)) (c j * a j * Real.exp (a j * u)) u := by
    intro j
    have hlin : HasDerivAt (fun t => a j * t) (a j) u := by simpa using (hasDerivAt_id u).const_mul (a j)
    exact (((Real.hasDerivAt_exp _).comp u hlin).const_mul (c j)).congr_deriv (by ring)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun j _ => hterm j)
  convert hs using 1
  funext t; unfold expSum; simp [Finset.sum_apply]

/-- **Descartes–Rolle Zero Bound:** An `(m + 1)`-term real exponential sum with distinct
    exponents and all nonzero coefficients cannot have `m + 1` strictly increasing real zeros. -/
lemma expSum_no_succ_roots :
    ∀ {m : ℕ} (a c : Fin (m + 1) → ℝ),
      Function.Injective a → (∀ j, c j ≠ 0) →
      ∀ (u : Fin (m + 1) → ℝ), StrictMono u → (∀ q, expSum a c (u q) = 0) → False
  | 0, a, c, _, hc, u, _, hroot => by
      have h0 := hroot 0
      unfold expSum at h0
      rw [Fin.sum_univ_one] at h0
      exact mul_ne_zero (hc 0) (ne_of_gt (Real.exp_pos _)) h0
  | m + 1, a, c, ha, hc, u, hu_mono, hroot => by
      let a' : Fin (m + 1) → ℝ := fun j => a j.succ - a 0
      let c' : Fin (m + 1) → ℝ := fun j => c j.succ * (a j.succ - a 0)
      have ha' : Function.Injective a' := fun i j h => by
        have : a i.succ = a j.succ := by dsimp only [a'] at h; linarith
        exact Fin.succ_injective _ (ha this)
      have hc' : ∀ j, c' j ≠ 0 := fun j =>
        mul_ne_zero (hc j.succ) (sub_ne_zero.mpr (fun h => Fin.succ_ne_zero j (ha h)))
      let g : ℝ → ℝ := fun t => Real.exp (-(a 0) * t) * expSum a c t
      have hg_deriv : ∀ t, HasDerivAt g (expSum a' c' t) t := by
        intro t
        have h1 : HasDerivAt (fun x => Real.exp (-(a 0) * x)) (-(a 0) * Real.exp (-(a 0) * t)) t := by
          have hlin : HasDerivAt (fun x => -(a 0) * x) (-(a 0)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(a 0))
          exact ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by ring)
        have hm := h1.mul (hasDerivAt_expSum a c t)
        refine hm.congr_deriv ?_
        unfold expSum a' c'
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Fin.sum_univ_succ]
        have hzero : -(a 0) * Real.exp (-(a 0) * t) * (c 0 * Real.exp (a 0 * t)) +
            Real.exp (-(a 0) * t) * (c 0 * a 0 * Real.exp (a 0 * t)) = 0 := by ring
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hexp : Real.exp (-(a 0) * t) * Real.exp (a j.succ * t) =
            Real.exp ((a j.succ - a 0) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc -(a 0) * Real.exp (-(a 0) * t) * (c j.succ * Real.exp (a j.succ * t)) +
              Real.exp (-(a 0) * t) * (c j.succ * a j.succ * Real.exp (a j.succ * t))
            = c j.succ * (a j.succ - a 0) * (Real.exp (-(a 0) * t) * Real.exp (a j.succ * t)) := by ring
          _ = _ := by rw [hexp]
      -- Apply Rolle between consecutive roots `u q.castSucc < u q.succ`
      have hrolle : ∀ q : Fin (m + 1),
          ∃ w ∈ Set.Ioo (u q.castSucc) (u q.succ), expSum a' c' w = 0 := by
        intro q
        have hlt : u q.castSucc < u q.succ := hu_mono (Fin.castSucc_lt_succ (i := q))
        have hga : g (u q.castSucc) = 0 := by simp [g, hroot q.castSucc]
        have hgb : g (u q.succ) = 0 := by simp [g, hroot q.succ]
        obtain ⟨w, hw_mem, hw_d⟩ := exists_hasDerivAt_eq_zero hlt
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (by rw [hga, hgb])
          (fun t _ => hg_deriv t)
        exact ⟨w, hw_mem, hw_d⟩
      choose w hw_mem hw_zero using hrolle
      have hw_mono : StrictMono w := by
        intro i j hij
        have hi : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact hij
        exact lt_trans (hw_mem i).2 (lt_of_le_of_lt (hu_mono.monotone hi) (hw_mem j).1)
      exact expSum_no_succ_roots a' c' ha' hc' w hw_mono hw_zero

/-- **Automatic Simplicity:** If an `(m + 1)`-term exponential sum with distinct exponents
    and all nonzero coefficients has `m` strictly increasing real zeros, then EVERY zero
    is strictly simple (`deriv ≠ 0`)! -/
theorem expSum_simple_of_strictMono_roots {m : ℕ} (a c : Fin (m + 1) → ℝ)
    (ha : Function.Injective a) (hc : ∀ j, c j ≠ 0)
    (u : Fin m → ℝ) (hu_mono : StrictMono u) (hroot : ∀ q, expSum a c (u q) = 0) :
    ∀ q, (∑ j : Fin (m + 1), c j * a j * Real.exp (a j * u q)) ≠ 0 := by
  cases m with
  | zero => intro q; exact Fin.elim0 q
  | succ m' =>
    intro q₀ hderiv0
    let a' : Fin (m' + 1) → ℝ := fun j => a j.succ - a 0
    let c' : Fin (m' + 1) → ℝ := fun j => c j.succ * (a j.succ - a 0)
    have ha' : Function.Injective a' := fun i j h => by
      have : a i.succ = a j.succ := by dsimp only [a'] at h; linarith
      exact Fin.succ_injective _ (ha this)
    have hc' : ∀ j, c' j ≠ 0 := fun j =>
      mul_ne_zero (hc j.succ) (sub_ne_zero.mpr (fun h => Fin.succ_ne_zero j (ha h)))
    let g : ℝ → ℝ := fun t => Real.exp (-(a 0) * t) * expSum a c t
    have hg_deriv : ∀ t, HasDerivAt g (expSum a' c' t) t := by
      intro t
      have h1 : HasDerivAt (fun x => Real.exp (-(a 0) * x)) (-(a 0) * Real.exp (-(a 0) * t)) t := by
        have hlin : HasDerivAt (fun x => -(a 0) * x) (-(a 0)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(a 0))
        exact ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by ring)
      have hm := h1.mul (hasDerivAt_expSum a c t)
      refine hm.congr_deriv ?_
      unfold expSum a' c'
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Fin.sum_univ_succ]
      have hzero : -(a 0) * Real.exp (-(a 0) * t) * (c 0 * Real.exp (a 0 * t)) +
          Real.exp (-(a 0) * t) * (c 0 * a 0 * Real.exp (a 0 * t)) = 0 := by ring
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hexp : Real.exp (-(a 0) * t) * Real.exp (a j.succ * t) =
          Real.exp ((a j.succ - a 0) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc -(a 0) * Real.exp (-(a 0) * t) * (c j.succ * Real.exp (a j.succ * t)) +
            Real.exp (-(a 0) * t) * (c j.succ * a j.succ * Real.exp (a j.succ * t))
          = c j.succ * (a j.succ - a 0) * (Real.exp (-(a 0) * t) * Real.exp (a j.succ * t)) := by ring
        _ = _ := by rw [hexp]
    -- `u q₀` is ALSO a zero of `expSum a' c'` because `g'(u q₀) = 0`!
    have hq₀_zero : expSum a' c' (u q₀) = 0 := by
      have hprod : HasDerivAt g (-(a 0) * Real.exp (-(a 0) * u q₀) * expSum a c (u q₀) +
          Real.exp (-(a 0) * u q₀) * (∑ j : Fin (m' + 2), c j * a j * Real.exp (a j * u q₀))) (u q₀) := by
        have h1 : HasDerivAt (fun x => Real.exp (-(a 0) * x)) (-(a 0) * Real.exp (-(a 0) * u q₀)) (u q₀) := by
          have hlin : HasDerivAt (fun x => -(a 0) * x) (-(a 0)) (u q₀) := by
            simpa using (hasDerivAt_id (u q₀)).const_mul (-(a 0))
          exact ((Real.hasDerivAt_exp _).comp (u q₀) hlin).congr_deriv (by ring)
        exact h1.mul (hasDerivAt_expSum a c (u q₀))
      have heq := (hg_deriv (u q₀)).unique hprod
      rw [hroot q₀, hderiv0, mul_zero, mul_zero, add_zero] at heq
      exact heq
    -- Rolle gives `m'` strict interior zeros `w_0 < ... < w_{m'-1}` between consecutive `u`'s!
    have hrolle : ∀ q : Fin m',
        ∃ w ∈ Set.Ioo (u q.castSucc) (u q.succ), expSum a' c' w = 0 := by
      intro q
      have hlt : u q.castSucc < u q.succ := hu_mono (Fin.castSucc_lt_succ (i := q))
      have hga : g (u q.castSucc) = 0 := by simp [g, hroot q.castSucc]
      have hgb : g (u q.succ) = 0 := by simp [g, hroot q.succ]
      obtain ⟨w, hw_mem, hw_d⟩ := exists_hasDerivAt_eq_zero hlt
        (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (by rw [hga, hgb])
        (fun t _ => hg_deriv t)
      exact ⟨w, hw_mem, hw_d⟩
    choose w hw_mem hw_zero using hrolle
    -- Splice `u q₀` into `w` at position `q₀.val` to get `m' + 1` strictly increasing zeros of `expSum a' c'`!
    let z : Fin (m' + 1) → ℝ := fun idx =>
      if hlt : idx.val < q₀.val then w ⟨idx.val, by have := q₀.isLt; omega⟩
      else if heq : idx.val = q₀.val then u q₀
      else w ⟨idx.val - 1, by have := idx.isLt; omega⟩
    have hz_zero : ∀ idx, expSum a' c' (z idx) = 0 := by
      intro idx; dsimp only [z]
      split_ifs
      · exact hw_zero _
      · exact hq₀_zero
      · exact hw_zero _
    have hz_mono : StrictMono z := by
      intro i j hij
      have hijv : i.val < j.val := hij
      dsimp only [z]
      split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
      · -- `i < j < q₀`: `w i < w j`
        have hle : (⟨i.val, by omega⟩ : Fin m').succ ≤ (⟨j.val, by omega⟩ : Fin m').castSucc := by
          change i.val + 1 ≤ j.val; omega
        exact lt_trans (hw_mem ⟨i.val, by omega⟩).2 (lt_of_le_of_lt (hu_mono.monotone hle) (hw_mem ⟨j.val, by omega⟩).1)
      · -- `i < q₀ = j`: `w i < u (i+1) ≤ u q₀`
        have hle : (⟨i.val, by omega⟩ : Fin m').succ ≤ q₀ := by change i.val + 1 ≤ q₀.val; omega
        exact lt_of_lt_of_le (hw_mem ⟨i.val, by omega⟩).2 (hu_mono.monotone hle)
      · -- `i < q₀ < j`: `w i < u q₀ < w (j-1)`
        have hle1 : (⟨i.val, by omega⟩ : Fin m').succ ≤ q₀ := by change i.val + 1 ≤ q₀.val; omega
        have hle2 : q₀ ≤ (⟨j.val - 1, by omega⟩ : Fin m').castSucc := by change q₀.val ≤ j.val - 1; omega
        exact lt_trans (lt_of_lt_of_le (hw_mem ⟨i.val, by omega⟩).2 (hu_mono.monotone hle1))
          (lt_of_le_of_lt (hu_mono.monotone hle2) (hw_mem ⟨j.val - 1, by omega⟩).1)
      · omega
      · omega
      · -- `i = q₀ < j`: `u q₀ ≤ u (j-1) < w (j-1)`
        have hle : q₀ ≤ (⟨j.val - 1, by omega⟩ : Fin m').castSucc := by change q₀.val ≤ j.val - 1; omega
        exact lt_of_le_of_lt (hu_mono.monotone hle) (hw_mem ⟨j.val - 1, by omega⟩).1
      · omega
      · omega
      · -- `q₀ < i < j`: `w (i-1) < w (j-1)`
        have hle : (⟨i.val - 1, by omega⟩ : Fin m').succ ≤ (⟨j.val - 1, by omega⟩ : Fin m').castSucc := by
          change (i.val - 1) + 1 ≤ j.val - 1; omega
        exact lt_trans (hw_mem ⟨i.val - 1, by omega⟩).2 (lt_of_le_of_lt (hu_mono.monotone hle) (hw_mem ⟨j.val - 1, by omega⟩).1)
    exact expSum_no_succ_roots a' c' ha' hc' z hz_mono hz_zero

end ExponentialSlice
end FewnomialElevator
