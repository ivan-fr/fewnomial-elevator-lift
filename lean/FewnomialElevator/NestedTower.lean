import FewnomialElevator.RootPersistence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators

namespace FewnomialElevator

/-! # Universal Nested Elevator Lift Theorem (Iterated Multi-Floor On/Off Monomial Switching)

This module proves the core dimensional lifting theorem of the paper:

1. `NestedTower n k R`: an `n`-dimensional Laurent system on `n + k + 1` distinct monomials
   `exps 0, ..., exps (n + k)` (with `exps 0 = 0`) whose `(n + l + 1)`-monomial prefix has at
   least `R l` distinct nondegenerate positive roots for every floor `l : Fin (k + 1)`.
2. `NestedTower.elevatorLift`: lifts ANY `NestedTower n k R` to a `NestedTower (n + 1) k R'`
   whose prefix root counts satisfy the exact Pascal partial-sum identity:
   `R' L = ∑ l ≤ L, R l` for every `L : Fin (k + 1)`.
   The proof is 100% elementary (pure `C¹` Banach-contraction persistence via
   `exists_roots_near_of_c1_limit`, zero tropical geometry, zero polyhedral subdivisions).
3. `NestedTower.iteratedLift`: iterates `elevatorLift` `m` times into dimension `n + m`.
4. `NestedTower.appendPersistence`: appends a fresh monomial with tiny coefficient preserving
   all existing nondegenerate positive roots (extending any tower to arbitrary `k' ≥ k`).
5. `eventually_beats_bihan_of_tower22`: from any 2D tower with `(1, 3, 7)` prefix counts,
   for EVERY fixed `k ≥ 2`, there exists `N₀` such that `B(n, k) > Nat.choose (n + k) n`
   for all `n ≥ N₀`.
-/

/-! ## Section 1: Indexed Laurent Polynomials & Nested Towers -/

/-- A Laurent polynomial defined directly from an injective exponent table `exps : Fin M → (Fin n → ℤ)`,
    an active index set `S_idx : Finset (Fin M)`, and coefficients `c : Fin M → ℝ`. -/
noncomputable def indexedLaurentPoly {n M : ℕ}
    (exps : Fin M → (Fin n → ℤ))
    (S_idx : Finset (Fin M)) (c : Fin M → ℝ) : LaurentPoly n where
  support := S_idx.image exps
  coeff := fun α => if h : ∃ j : Fin M, exps j = α then c h.choose else 0

lemma evalLaurent_indexedLaurentPoly {n M : ℕ}
    (exps : Fin M → (Fin n → ℤ)) (hexp : Function.Injective exps)
    (S_idx : Finset (Fin M)) (c : Fin M → ℝ) (x : Fin n → ℝ) :
    evalLaurent (indexedLaurentPoly exps S_idx c) x =
      ∑ j ∈ S_idx, c j * evalLaurentMono (exps j) x := by
  unfold evalLaurent indexedLaurentPoly
  dsimp only
  rw [Finset.sum_image (fun a _ b _ h => hexp h)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hex : ∃ j' : Fin M, exps j' = exps j := ⟨j, rfl⟩
  rw [dif_pos hex, hexp hex.choose_spec]

lemma logDerivLaurent_indexedLaurentPoly {n M : ℕ}
    (exps : Fin M → (Fin n → ℤ)) (hexp : Function.Injective exps)
    (S_idx : Finset (Fin M)) (c : Fin M → ℝ) (r : Fin n) (x : Fin n → ℝ) :
    logDerivLaurent (indexedLaurentPoly exps S_idx c) r x =
      ∑ j ∈ S_idx, c j * (exps j r : ℝ) * evalLaurentMono (exps j) x := by
  unfold logDerivLaurent indexedLaurentPoly
  dsimp only
  rw [Finset.sum_image (fun a _ b _ h => hexp h)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hex : ∃ j' : Fin M, exps j' = exps j := ⟨j, rfl⟩
  rw [dif_pos hex, hexp hex.choose_spec]

/-- Index set of the `l`-th prefix `{j : Fin (n + k + 1) | j.val ≤ n + l}`. -/
def prefixIdx (n k : ℕ) (l : ℕ) : Finset (Fin (n + k + 1)) :=
  Finset.univ.filter (fun j : Fin (n + k + 1) => j.val ≤ n + l)

/-- Truncated prefix Laurent system at floor `l`. -/
noncomputable def towerPrefixSys {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (l : Fin (k + 1)) : LaurentSystem n :=
  fun i => indexedLaurentPoly exps (prefixIdx n k l.val) (coeffs i)

/-- An `n`-dimensional nested tower of codimension `k` with floor root counts `R : Fin (k + 1) → ℕ`. -/
structure NestedTower (n k : ℕ) (R : Fin (k + 1) → ℕ) where
  exps : Fin (n + k + 1) → (Fin n → ℤ)
  exps_inj : Function.Injective exps
  exps_zero : exps ⟨0, by omega⟩ = 0
  coeffs : Fin n → Fin (n + k + 1) → ℝ
  prefix_roots : ∀ l : Fin (k + 1),
    ∃ roots : Fin (R l) → (Fin n → ℝ),
      Function.Injective roots ∧
      ∀ q : Fin (R l), IsNondegenPosLaurentRoot (towerPrefixSys exps coeffs l) (roots q)

/-- Every `NestedTower n k R` yields `HasLaurentSystem n k (R ⟨k, _⟩)`. -/
theorem NestedTower.toHasLaurentSystem {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower n k R) :
    HasLaurentSystem n k (R ⟨k, Nat.lt_succ_self k⟩) := by
  refine ⟨towerPrefixSys T.exps T.coeffs ⟨k, Nat.lt_succ_self k⟩,
    Finset.univ.image T.exps, ?_, ?_, ?_, T.prefix_roots ⟨k, Nat.lt_succ_self k⟩⟩
  · intro i
    exact Finset.image_subset_image (Finset.subset_univ _)
  · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, T.exps_zero⟩
  · calc (Finset.univ.image T.exps).card
        ≤ (Finset.univ : Finset (Fin (n + k + 1))).card := Finset.card_image_le
      _ = n + k + 1 := by simp

/-- Every `NestedTower n k R` yields `AttainsFewnomialBound n k (R ⟨k, _⟩)`. -/
theorem NestedTower.toAttainsFewnomialBound {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower n k R) :
    AttainsFewnomialBound n k (R ⟨k, Nat.lt_succ_self k⟩) :=
  T.toHasLaurentSystem.toSparseSystem

/-- Prefix root counts of an elevator-lifted tower: `R' L = ∑ l ≤ L, R l`. -/
def liftCounts {k : ℕ} (R : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ :=
  fun L => ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ L.val), R l

lemma liftCounts_zero {k : ℕ} (R : Fin (k + 1) → ℕ) :
    liftCounts R ⟨0, Nat.zero_lt_succ k⟩ = R ⟨0, Nat.zero_lt_succ k⟩ := by
  unfold liftCounts
  have hset : Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ 0) = {⟨0, Nat.zero_lt_succ k⟩} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_singleton]

lemma liftCounts_succ {k : ℕ} (R : Fin (k + 1) → ℕ) (m : ℕ) (hm : m + 1 ≤ k) :
    liftCounts R ⟨m + 1, by omega⟩ =
      liftCounts R ⟨m, by omega⟩ + R ⟨m + 1, by omega⟩ := by
  unfold liftCounts
  have hset :
      Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ m + 1) =
        insert ⟨m + 1, by omega⟩ (Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ m)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : ⟨m + 1, by omega⟩ ∉ Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ m) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-! ## Section 2: Elementary Calculus & Uniform Convergence Helpers -/

/-- Dot product `∑ j : Fin n, (α j : ℝ) * u j`. -/
def expDot {n : ℕ} (α : Fin n → ℤ) (u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (α j : ℝ) * u j

lemma evalLaurentMono_expVec_eq {n : ℕ} (α : Fin n → ℤ) (u : Fin n → ℝ) :
    evalLaurentMono α (expVec u) = Real.exp (expDot α u) :=
  evalLaurentMono_expVec α u

lemma expDot_snoc {n : ℕ} (α : Fin n → ℤ) (d : ℤ) (u : Fin n → ℝ) (w : ℝ) :
    expDot (Fin.snoc α d) (Fin.snoc u w) = expDot α u + (d : ℝ) * w := by
  unfold expDot
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma continuous_init (n : ℕ) : Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
  continuous_pi (fun i => continuous_apply i.castSucc)

lemma continuous_expDot {n : ℕ} (α : Fin n → ℤ) :
    Continuous (fun u : Fin n → ℝ => expDot α u) := by
  unfold expDot
  fun_prop

lemma continuous_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma tendsto_finset_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma hasFDerivAt_expDot_exp {n : ℕ} (α : Fin n → ℤ) (u : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ => Real.exp (expDot α v))
      (∑ j : Fin n, ((α j : ℝ) * Real.exp (expDot α u)) • projCoord j) u := by
  have h := hasFDerivAt_evalLaurentMono_expVec α u
  simpa only [evalLaurentMono_expVec_eq] using h

/-- Uniform bound for `Real.exp (expDot α u)` on a closed ball. -/
lemma exp_expDot_bound_on_ball {n : ℕ} (α : Fin n → ℤ) (u₀ : Fin n → ℝ) (δ : ℝ) :
    ∃ B > 0, ∀ u ∈ Metric.closedBall u₀ δ, Real.exp (expDot α u) ≤ B := by
  have hcomp : IsCompact (Metric.closedBall u₀ δ) := isCompact_closedBall u₀ δ
  by_cases hne : (Metric.closedBall u₀ δ).Nonempty
  · obtain ⟨u_max, _, hu_max⟩ :=
      hcomp.exists_isMaxOn hne ((Real.continuous_exp.comp (continuous_expDot α)).continuousOn)
    refine ⟨Real.exp (expDot α u_max) + 1, by positivity, fun u hu => by
      have hle : Real.exp (expDot α u) ≤ Real.exp (expDot α u_max) := hu_max hu
      linarith⟩
  · refine ⟨1, zero_lt_one, fun u hu => False.elim (hne ⟨u, hu⟩)⟩

/-- For `c < 0`, `((d₀ + Δ : ℕ) : ℝ) * exp ((d₀ + Δ) * c) → 0` as `Δ → ∞`. -/
lemma tendsto_nat_mul_exp_neg (d₀ : ℕ) {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun Δ : ℕ => ((d₀ + Δ : ℕ) : ℝ) * Real.exp (((d₀ + Δ : ℕ) : ℝ) * c))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x * Real.exp (c * x)) Filter.atTop (nhds 0) := by
    have hpos : 0 < -c := by linarith
    have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (-c) hpos
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_one]
    congr 1; ring
  have h2 : Filter.Tendsto (fun Δ : ℕ => ((d₀ + Δ : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr (fun b => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [Filter.eventually_ge_atTop N] with Δ hΔ
    have h1 : (N : ℝ) ≤ ((d₀ + Δ : ℕ) : ℝ) := by exact_mod_cast (show N ≤ d₀ + Δ by omega)
    linarith
  have hcomp := h1.comp h2
  refine hcomp.congr (fun Δ => ?_)
  simp [Function.comp_def, mul_comm]

/-- For `c < 0`, `exp ((d₀ + Δ) * c) → 0` as `Δ → ∞`. -/
lemma tendsto_exp_neg_nat (d₀ : ℕ) {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun Δ : ℕ => Real.exp (((d₀ + Δ : ℕ) : ℝ) * c))
      Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun Δ : ℕ => ((d₀ + Δ : ℕ) : ℝ) * c) Filter.atTop Filter.atBot := by
    have hpos : 0 < -c := by linarith
    have h2 : Filter.Tendsto (fun Δ : ℕ => ((d₀ + Δ : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr (fun b => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt b
      filter_upwards [Filter.eventually_ge_atTop N] with Δ hΔ
      have h1 : (N : ℝ) ≤ ((d₀ + Δ : ℕ) : ℝ) := by exact_mod_cast (show N ≤ d₀ + Δ by omega)
      linarith
    have h3 := Filter.Tendsto.atTop_mul_const_of_neg hc h2
    exact h3
  exact Real.tendsto_exp_atBot.comp hmul

/-- Uniform bound on `|exp (c / Δ) - 1|`: for `|x| ≤ 1`, `|exp x - 1| ≤ 2 * |x|`. -/
lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have htri : |Real.exp x - 1| ≤ |Real.exp x - 1 - x| + |x| := by
    calc |Real.exp x - 1| = |(Real.exp x - 1 - x) + x| := by ring_nf
      _ ≤ |Real.exp x - 1 - x| + |x| := abs_add_le _ _
  have hsq : x ^ 2 ≤ |x| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  linarith

/-! ## Section 3: Lifted System Definitions & Coordinate Rescaling -/

/-- Extended base exponents in `Fin n → ℤ`: agrees with `T.exps` on `0 .. n + k` and is `0` at `n + k + 1`. -/
def liftBaseExps {n k : ℕ} (exps : Fin (n + k + 1) → (Fin n → ℤ)) :
    Fin (n + 1 + k + 1) → (Fin n → ℤ) :=
  fun j => if h : j.val < n + k + 1 then exps ⟨j.val, h⟩ else 0

/-- Extended base coefficients: agrees with `T.coeffs` on `0 .. n + k` and is `0` at `n + k + 1`. -/
def liftBaseCoeffs {n k : ℕ} (coeffs : Fin n → Fin (n + k + 1) → ℝ) :
    Fin n → Fin (n + 1 + k + 1) → ℝ :=
  fun i j => if h : j.val < n + k + 1 then coeffs i ⟨j.val, h⟩ else 0

/-- Switch-equation sign pattern: `+1` at `j = 0`, `0` on `1 .. n`, `(-1)^(j - n)` on `j ≥ n + 1`. -/
def switchSign (n : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j ≤ n then 0
  else (-1 : ℝ) ^ (j - n)

lemma switchSign_zero (n : ℕ) : switchSign n 0 = 1 := by simp [switchSign]

lemma switchSign_mid {n j : ℕ} (h1 : 0 < j) (h2 : j ≤ n) : switchSign n j = 0 := by
  unfold switchSign
  rw [if_neg (by omega), if_pos h2]

lemma switchSign_hi {n j : ℕ} (h : n < j) : switchSign n j = (-1 : ℝ) ^ (j - n) := by
  unfold switchSign
  rw [if_neg (by omega), if_neg (by omega)]

/-- Lifted `(n + 1)`-dimensional exponents from `z`-exponents `d : Fin (n + 1 + k + 1) → ℕ`. -/
def liftedExps {n k : ℕ} (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (d : Fin (n + 1 + k + 1) → ℕ) : Fin (n + 1 + k + 1) → (Fin (n + 1) → ℤ) :=
  fun j => Fin.snoc (liftBaseExps exps j) (d j : ℤ)

/-- Lifted `(n + 1)`-dimensional coefficients from scale vector `δ : Fin (n + 1 + k + 1) → ℝ`. -/
def liftedCoeffs {n k : ℕ} (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (δ : Fin (n + 1 + k + 1) → ℝ) : Fin (n + 1) → Fin (n + 1 + k + 1) → ℝ :=
  Fin.snoc (liftBaseCoeffs coeffs) (fun j => switchSign n j.val * δ j)

lemma liftedExps_injective {n k : ℕ} (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (hexp : Function.Injective exps) (d : Fin (n + 1 + k + 1) → ℕ)
    (hd_zero : ∀ j : Fin (n + 1 + k + 1), j.val ≤ n → d j = 0)
    (hd_strict : ∀ j₁ j₂ : Fin (n + 1 + k + 1), n ≤ j₁.val → j₁.val < j₂.val → d j₁ < d j₂) :
    Function.Injective (liftedExps exps d) := by
  intro j₁ j₂ heq
  have hlast : (d j₁ : ℤ) = (d j₂ : ℤ) := by
    have h := congrFun heq (Fin.last n)
    simpa [liftedExps, Fin.snoc_last] using h
  have hdeq : d j₁ = d j₂ := Int.ofNat.inj hlast
  by_cases h1 : j₁.val ≤ n
  · by_cases h2 : j₂.val ≤ n
    · have hfirst : liftBaseExps exps j₁ = liftBaseExps exps j₂ := by
        funext i
        have h := congrFun heq (Fin.castSucc i)
        simpa [liftedExps, Fin.snoc_castSucc] using h
      have hlt1 : j₁.val < n + k + 1 := by omega
      have hlt2 : j₂.val < n + k + 1 := by omega
      simp only [liftBaseExps, dif_pos hlt1, dif_pos hlt2] at hfirst
      have hfin : (⟨j₁.val, hlt1⟩ : Fin (n + k + 1)) = ⟨j₂.val, hlt2⟩ := hexp hfirst
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · exfalso
      have hn1 : d ⟨n, by omega⟩ = 0 := hd_zero ⟨n, by omega⟩ le_rfl
      have h2gt : n < j₂.val := by omega
      have hlt : d ⟨n, by omega⟩ < d j₂ := hd_strict ⟨n, by omega⟩ j₂ le_rfl h2gt
      have hj1 : d j₁ = 0 := hd_zero j₁ h1
      omega
  · by_cases h2 : j₂.val ≤ n
    · exfalso
      have hn1 : d ⟨n, by omega⟩ = 0 := hd_zero ⟨n, by omega⟩ le_rfl
      have h1gt : n < j₁.val := by omega
      have hlt : d ⟨n, by omega⟩ < d j₁ := hd_strict ⟨n, by omega⟩ j₁ le_rfl h1gt
      have hj2 : d j₂ = 0 := hd_zero j₂ h2
      omega
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (hd_strict j₁ j₂ (by omega) hlt) hdeq
      · exact ne_of_gt (hd_strict j₂ j₁ (by omega) hgt) hdeq

lemma liftedExps_zero {n k : ℕ} (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (hz : exps ⟨0, by omega⟩ = 0) (d : Fin (n + 1 + k + 1) → ℕ)
    (hd0 : d ⟨0, by omega⟩ = 0) :
    liftedExps exps d ⟨0, by omega⟩ = 0 := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [liftedExps, Fin.snoc_last, Pi.zero_apply]
    exact_mod_cast hd0
  · intro i₀
    simp only [liftedExps, Fin.snoc_castSucc, liftBaseExps, Pi.zero_apply]
    rw [dif_pos (show (0 : ℕ) < n + k + 1 by omega)]
    exact congrFun hz i₀

/-- Block-triangular invertibility helper for `Fin (n + 1)` matrices. -/
lemma blockLowerTri_ker_eq_zero {n : ℕ}
    (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (htop_left : ∀ v : Fin n → ℝ,
      (∀ i : Fin n, ∑ j : Fin n, J (Fin.castSucc i) (Fin.castSucc j) * v j = 0) → v = 0)
    (htop_right : ∀ i : Fin n, J (Fin.castSucc i) (Fin.last n) = 0)
    (hbot_right : J (Fin.last n) (Fin.last n) ≠ 0) :
    ∀ w : Fin (n + 1) → ℝ, J.mulVec w = 0 → w = 0 := by
  intro w hw
  have htop : ∀ i : Fin n, ∑ j : Fin n, J (Fin.castSucc i) (Fin.castSucc j) * w (Fin.castSucc j) = 0 := by
    intro i
    have hi := congrFun hw (Fin.castSucc i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, htop_right i, zero_mul, add_zero,
      Pi.zero_apply] at hi
    exact hi
  have hw_init : (fun j : Fin n => w (Fin.castSucc j)) = 0 := htop_left _ htop
  have hbot : J (Fin.last n) (Fin.last n) * w (Fin.last n) = 0 := by
    have hlast := congrFun hw (Fin.last n)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at hlast
    have hsum0 : ∑ j : Fin n, J (Fin.last n) (Fin.castSucc j) * w (Fin.castSucc j) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hj : w (Fin.castSucc j) = 0 := congrFun hw_init j
      rw [hj, mul_zero]
    linarith
  have hw_last : w (Fin.last n) = 0 := (mul_eq_zero.mp hbot).resolve_left hbot_right
  funext j
  refine Fin.lastCases hw_last ?_ j
  intro j₀
  exact congrFun hw_init j₀

/-! ## Section 4: Key Perturbation Lemmas for the Inductive Elevator Construction -/

/-- Exact `Fin (n + 1)` log-coordinate evaluation of the `m`-th lifted prefix system. -/
noncomputable def evalLiftedPrefix {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d : Fin (n + 1 + k + 1) → ℕ)
    (δ : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
    liftedCoeffs coeffs δ i j * Real.exp (expDot (liftedExps exps d j) x)

/-- Exact Jacobian matrix of `evalLiftedPrefix`. -/
noncomputable def jacLiftedPrefix {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d : Fin (n + 1 + k + 1) → ℕ)
    (δ : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i r =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
      liftedCoeffs coeffs δ i j * (liftedExps exps d j r : ℝ) *
        Real.exp (expDot (liftedExps exps d j) x))

lemma hasFDerivAt_evalLiftedPrefix {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d : Fin (n + 1 + k + 1) → ℕ)
    (δ : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (evalLiftedPrefix exps coeffs d δ m)
      (mulVecCLM (jacLiftedPrefix exps coeffs d δ m x)) x := by
  unfold evalLiftedPrefix mulVecCLM
  rw [hasFDerivAt_pi]
  intro i
  have hsum : HasFDerivAt
      (fun v => ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
        liftedCoeffs coeffs δ i j * Real.exp (expDot (liftedExps exps d j) v))
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
        liftedCoeffs coeffs δ i j •
          (∑ r : Fin (n + 1),
            ((liftedExps exps d j r : ℝ) * Real.exp (expDot (liftedExps exps d j) x)) • projCoord r)) x :=
    HasFDerivAt.fun_sum (fun j _ => (hasFDerivAt_expDot_exp (liftedExps exps d j) x).const_mul _)
  convert hsum using 1
  ext v
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    projCoord_apply, smul_eq_mul, jacLiftedPrefix, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma evalLiftedPrefix_eq_towerPrefixSys {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d : Fin (n + 1 + k + 1) → ℕ) (δ : Fin (n + 1 + k + 1) → ℝ)
    (hexp : Function.Injective (liftedExps exps d))
    (l : Fin (k + 1)) (x : Fin (n + 1) → ℝ) :
    (fun i => evalLaurent (towerPrefixSys (liftedExps exps d) (liftedCoeffs coeffs δ) l i) (expVec x)) =
      evalLiftedPrefix exps coeffs d δ l.val x := by
  funext i
  unfold towerPrefixSys evalLiftedPrefix prefixIdx
  rw [evalLaurent_indexedLaurentPoly _ hexp]
  refine Finset.sum_congr ?_ (fun j _ => by rw [evalLaurentMono_expVec_eq])
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

lemma jacLiftedPrefix_eq_logJac {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d : Fin (n + 1 + k + 1) → ℕ) (δ : Fin (n + 1 + k + 1) → ℝ)
    (hexp : Function.Injective (liftedExps exps d))
    (l : Fin (k + 1)) (x : Fin (n + 1) → ℝ) :
    logJac (towerPrefixSys (liftedExps exps d) (liftedCoeffs coeffs δ) l) x =
      jacLiftedPrefix exps coeffs d δ l.val x := by
  ext i r
  unfold logJac towerPrefixSys jacLiftedPrefix prefixIdx
  simp only [Matrix.of_apply]
  rw [logDerivLaurent_indexedLaurentPoly _ hexp]
  refine Finset.sum_congr ?_ (fun j _ => by rw [evalLaurentMono_expVec_eq])
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Normalized switch sum `Φ_m(u)` at the top of floor `m` (`0 ≤ m ≤ k`), with `δ_{n+m+1} > 0`
    factored out: `Φ_m(u) = (-1)^(m+1) / δ_{n+m+1} * ∑_{j ≤ n+m+1} switchSign n j * δ_j * e^{⟨a_j, u⟩}`
    for `m ≥ 1`, and `Φ_0(u) = 1` for the base `m = 0` guard. More uniformly, for `j ≤ n + m`,
    define the normalized pre-guard switch sum at stage `m`:
    `switchSum n k exps δ m u := (-1)^m / δ_lead * ∑_{j ≤ n + m} switchSign n j * δ_j * e^{⟨a_j, u⟩}`
    where `δ_lead = δ 0` for `m = 0` and `δ_lead = δ (n + m)` for `m ≥ 1`. -/
noncomputable def switchLead (n k : ℕ) (δ : Fin (n + 1 + k + 1) → ℝ) (m : ℕ) (hm : m ≤ k) : ℝ :=
  if m = 0 then δ ⟨0, by omega⟩ else δ ⟨n + m, by omega⟩

noncomputable def switchPhi {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (δ : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (u : Fin n → ℝ) : ℝ :=
  ((-1 : ℝ) ^ m / switchLead n k δ m hm) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
      switchSign n j.val * δ j * Real.exp (expDot (liftBaseExps exps j) u)

lemma switchPhi_zero {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (hz : exps ⟨0, by omega⟩ = 0)
    (δ : Fin (n + 1 + k + 1) → ℝ) (hδ0 : δ ⟨0, by omega⟩ ≠ 0) (u : Fin n → ℝ) :
    switchPhi exps δ 0 (Nat.zero_le k) u = 1 := by
  unfold switchPhi switchLead
  simp only [pow_zero, ↓reduceIte]
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + 0),
        switchSign n j.val * δ j * Real.exp (expDot (liftBaseExps exps j) u) =
      δ ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have hexp0 : liftBaseExps exps ⟨0, by omega⟩ = 0 := by
        unfold liftBaseExps
        dsimp only
        rw [dif_pos (show (0 : ℕ) < n + k + 1 by omega)]
        exact hz
      rw [hexp0]
      simp [switchSign_zero, expDot]
    · intro j hj hne
      have hjle : j.val ≤ n := by
        have := (Finset.mem_filter.mp hj).2; omega
      have hjpos : 0 < j.val := by
        have : j.val ≠ 0 := fun h => hne (Fin.ext h); omega
      simp [switchSign_mid hjpos hjle]
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
  rw [hsum]
  field_simp [hδ0]

/-- Rescaled map `rescaledG` at floor `m` with scale ratio `M > 0` and exponent gap `Δ ≥ 1`,
    in coordinates `y = Fin.snoc u t ∈ Fin (n + 1) → ℝ`, corresponding to
    `w = (t - log M) / Δ` and `d_{n+m+1} = d_prev + Δ`, `δ_{n+m+1} = M * δ_lead`. -/
noncomputable def rescaledG {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d_prev : Fin (n + 1 + k + 1) → ℕ) (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (M : ℝ) (Δ : ℝ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  let u : Fin n → ℝ := Fin.init y
  let t : ℝ := y (Fin.last n)
  let w : ℝ := (t - Real.log M) / Δ
  let d_last : ℕ := if m = 0 then 0 else d_prev ⟨n + m, by omega⟩
  let δ_lead : ℝ := switchLead n k δ_prev m hm
  Fin.snoc
    (fun i : Fin n =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        liftBaseCoeffs coeffs i j * Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) +
      liftBaseCoeffs coeffs i ⟨n + m + 1, by omega⟩ *
        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M)
    (((-1 : ℝ) ^ m / δ_lead) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) -
      Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t))

/-- Exact Jacobian of `rescaledG` with respect to `(u, t)`. -/
noncomputable def rescaledJG {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d_prev : Fin (n + 1 + k + 1) → ℕ) (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (M : ℝ) (Δ : ℝ) (y : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let u : Fin n → ℝ := Fin.init y
  let t : ℝ := y (Fin.last n)
  let w : ℝ := (t - Real.log M) / Δ
  let d_last : ℕ := if m = 0 then 0 else d_prev ⟨n + m, by omega⟩
  let δ_lead : ℝ := switchLead n k δ_prev m hm
  let e_guard : ℝ := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)
  Matrix.of (fun i r =>
    Fin.lastCases
      (Fin.lastCases
        (((-1 : ℝ) ^ m / δ_lead) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n j.val * δ_prev j * ((d_prev j : ℝ) / Δ) *
              Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) -
          ((d_last : ℝ) / Δ + 1) * e_guard)
        (fun r₀ =>
          ((-1 : ℝ) ^ m / δ_lead) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) -
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_guard)
        r)
      (fun i₀ =>
        Fin.lastCases
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j * ((d_prev j : ℝ) / Δ) *
              Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) +
            liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ * ((d_last : ℝ) / Δ + 1) * e_guard / M)
          (fun r₀ =>
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) +
              liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ *
                (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_guard / M)
          r)
      i)

/-- Limit map `rescaledG_inf` as `Δ → ∞` (at fixed `M > 0`), and `M = ∞` when `invM = 0`. -/
noncomputable def rescaledGLim {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (invM : ℝ) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  let u : Fin n → ℝ := Fin.init y
  let t : ℝ := y (Fin.last n)
  let e_guard : ℝ := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + t)
  Fin.snoc
    (fun i : Fin n =>
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        liftBaseCoeffs coeffs i j * Real.exp (expDot (liftBaseExps exps j) u)) +
      invM * liftBaseCoeffs coeffs i ⟨n + m + 1, by omega⟩ * e_guard)
    (switchPhi exps δ_prev m hm u - e_guard)

/-- Exact Jacobian of `rescaledGLim`. -/
noncomputable def rescaledJGLim {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (invM : ℝ) (y : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let u : Fin n → ℝ := Fin.init y
  let t : ℝ := y (Fin.last n)
  let δ_lead : ℝ := switchLead n k δ_prev m hm
  let e_guard : ℝ := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + t)
  Matrix.of (fun i r =>
    Fin.lastCases
      (Fin.lastCases
        (-e_guard)
        (fun r₀ =>
          ((-1 : ℝ) ^ m / δ_lead) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) u)) -
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_guard)
        r)
      (fun i₀ =>
        Fin.lastCases
          (invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ * e_guard)
          (fun r₀ =>
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) u)) +
              invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ *
                (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_guard)
          r)
      i)

/-- Helper: Fréchet derivative of `y ↦ Real.exp (expDot α (Fin.init y) + c * y (Fin.last n) + b)`. -/
lemma hasFDerivAt_exp_affine_snoc {n : ℕ} (α : Fin n → ℤ) (c b : ℝ) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (fun v : Fin (n + 1) → ℝ => Real.exp (expDot α (Fin.init v) + c * v (Fin.last n) + b))
      (∑ r : Fin (n + 1),
        ((Fin.snoc (α := fun _ => ℝ) (fun j : Fin n => (α j : ℝ)) c r) *
          Real.exp (expDot α (Fin.init y) + c * y (Fin.last n) + b)) • projCoord r) y := by
  have hlin1 : HasFDerivAt (fun v : Fin (n + 1) → ℝ => expDot α (Fin.init v))
      (∑ j : Fin n, (α j : ℝ) • projCoord (Fin.castSucc j)) y := by
    unfold expDot Fin.init
    exact HasFDerivAt.fun_sum (fun j _ => (projCoord (Fin.castSucc j)).hasFDerivAt.const_mul _)
  have hlin2 : HasFDerivAt (fun v : Fin (n + 1) → ℝ => c * v (Fin.last n) + b)
      (c • projCoord (Fin.last n)) y :=
    ((projCoord (Fin.last n)).hasFDerivAt.const_mul c).add_const b
  have hlin : HasFDerivAt (fun v : Fin (n + 1) → ℝ => expDot α (Fin.init v) + c * v (Fin.last n) + b)
      ((∑ j : Fin n, (α j : ℝ) • projCoord (Fin.castSucc j)) + c • projCoord (Fin.last n)) y := by
    have hadd := hlin1.add hlin2
    have hfun : (fun v : Fin (n + 1) → ℝ => expDot α (Fin.init v) + c * v (Fin.last n) + b) =
        fun v => expDot α (Fin.init v) + (c * v (Fin.last n) + b) := by
      funext v; ring
    rw [hfun]
    exact hadd
  have hexp := hlin.exp
  convert hexp using 1
  ext v
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Finset.sum_apply, projCoord_apply, smul_eq_mul,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => by ring)
  · ring

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
lemma hasFDerivAt_rescaledGLim {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (invM : ℝ) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (rescaledGLim exps coeffs δ_prev m hm invM)
      (mulVecCLM (rescaledJGLim exps coeffs δ_prev m hm invM y)) y := by
  unfold mulVecCLM
  rw [hasFDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · -- Last row: switchPhi - e_guard
    have hfun : (fun v => rescaledGLim exps coeffs δ_prev m hm invM v (Fin.last n)) =
        fun v => ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (Fin.init v) + 0 * v (Fin.last n) + 0)) -
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init v) + 1 * v (Fin.last n) + 0) := by
      funext v; simp [rescaledGLim, Fin.snoc_last, switchPhi]
    rw [hfun]
    have h1 := (HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m))
      (fun j _ =>
        (hasFDerivAt_exp_affine_snoc (liftBaseExps exps j) 0 0 y).const_mul (switchSign n j.val * δ_prev j))).const_mul
      ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm)
    have h2 := hasFDerivAt_exp_affine_snoc (liftBaseExps exps ⟨n + m + 1, by omega⟩) 1 0 y
    convert h1.sub h2 using 1
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      projCoord_apply, smul_eq_mul,
      rescaledJGLim, Matrix.of_apply, Fin.lastCases_last, Fin.sum_univ_castSucc,
      Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, one_mul]
    have hlhs :
        ∑ j : Fin n,
          (((-1 : ℝ) ^ m / switchLead n k δ_prev m hm *
            ∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n x.val * δ_prev x * (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y)) -
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))) *
          v (Fin.castSucc j)) =
        ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm) *
          (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n x.val * δ_prev x *
              (∑ j : Fin n,
                (liftBaseExps exps x j : ℝ) * Real.exp (expDot (liftBaseExps exps x) (Fin.init y)) *
                  v (Fin.castSucc j))) -
        ∑ j : Fin n,
          (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
            Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) *
            v (Fin.castSucc j) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hlhs]
    ring
  · -- First n rows
    intro i₀
    have hfun : (fun v => rescaledGLim exps coeffs δ_prev m hm invM v (Fin.castSucc i₀)) =
        fun v =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j *
              Real.exp (expDot (liftBaseExps exps j) (Fin.init v) + 0 * v (Fin.last n) + 0)) +
          (invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩) *
            Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init v) + 1 * v (Fin.last n) + 0) := by
      funext v; simp [rescaledGLim, Fin.snoc_castSucc, mul_assoc]
    rw [hfun]
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m))
      (fun j _ =>
        (hasFDerivAt_exp_affine_snoc (liftBaseExps exps j) 0 0 y).const_mul (liftBaseCoeffs coeffs i₀ j))
    have h2 := (hasFDerivAt_exp_affine_snoc (liftBaseExps exps ⟨n + m + 1, by omega⟩) 1 0 y).const_mul
      (invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩)
    convert h1.add h2 using 1
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, projCoord_apply, smul_eq_mul,
      rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, one_mul]
    have hadd :
        (∑ j : Fin n,
          ((∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ x * (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y)) +
            invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ *
              (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))) *
          v (Fin.castSucc j))) =
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          liftBaseCoeffs coeffs i₀ x *
            (∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) * Real.exp (expDot (liftBaseExps exps x) (Fin.init y)) *
                v (Fin.castSucc j))) +
        (invM * liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩) *
          (∑ j : Fin n,
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) *
              v (Fin.castSucc j)) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => by ring))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hadd]
    ring

set_option maxHeartbeats 1600000 in
lemma hasFDerivAt_rescaledG {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d_prev : Fin (n + 1 + k + 1) → ℕ) (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (M : ℝ) (Δ : ℝ) (hΔ : Δ ≠ 0) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (rescaledG exps coeffs d_prev δ_prev m hm M Δ)
      (mulVecCLM (rescaledJG exps coeffs d_prev δ_prev m hm M Δ y)) y := by
  set d_last : ℕ := if m = 0 then 0 else d_prev ⟨n + m, by omega⟩
  unfold mulVecCLM
  rw [hasFDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · have hfun : (fun v => rescaledG exps coeffs d_prev δ_prev m hm M Δ v (Fin.last n)) =
        fun v => ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n j.val * δ_prev j *
              Real.exp (expDot (liftBaseExps exps j) (Fin.init v) +
                ((d_prev j : ℝ) / Δ) * v (Fin.last n) + (-((d_prev j : ℝ) * Real.log M / Δ)))) -
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init v) +
            ((d_last : ℝ) / Δ + 1) * v (Fin.last n) + (-((d_last : ℝ) * Real.log M / Δ))) := by
      funext v
      simp only [rescaledG, Fin.snoc_last]
      congr 1
      · congr 1; refine Finset.sum_congr rfl (fun j _ => ?_); congr 2; field_simp [hΔ]; ring
      · congr 1; field_simp [hΔ]; ring
    rw [hfun]
    have h1 := (HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m))
      (fun j _ =>
        (hasFDerivAt_exp_affine_snoc (liftBaseExps exps j) ((d_prev j : ℝ) / Δ)
          (-((d_prev j : ℝ) * Real.log M / Δ)) y).const_mul (switchSign n j.val * δ_prev j))).const_mul
      ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm)
    have h2 := hasFDerivAt_exp_affine_snoc (liftBaseExps exps ⟨n + m + 1, by omega⟩)
      ((d_last : ℝ) / Δ + 1) (-((d_last : ℝ) * Real.log M / Δ)) y
    convert h1.sub h2 using 1
    ext v
    have harg_j : ∀ j : Fin (n + 1 + k + 1),
        expDot (liftBaseExps exps j) (Fin.init y) + (d_prev j : ℝ) / Δ * y (Fin.last n) +
          -((d_prev j : ℝ) * Real.log M / Δ) =
        expDot (liftBaseExps exps j) (Fin.init y) + (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) := by
      intro j; field_simp [hΔ]; ring
    have harg_g :
        expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          ((d_last : ℝ) / Δ + 1) * y (Fin.last n) + -((d_last : ℝ) * Real.log M / Δ) =
        expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n) := by
      field_simp [hΔ]; ring
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      projCoord_apply, smul_eq_mul,
      rescaledJG, Matrix.of_apply, Fin.lastCases_last, Fin.sum_univ_castSucc,
      Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, harg_j, harg_g]
    have hsum1 :
        ∑ j : Fin n,
          (((-1 : ℝ) ^ m / switchLead n k δ_prev m hm *
            ∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n x.val * δ_prev x * (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) -
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
                (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n))) *
          v (Fin.castSucc j)) =
        ((-1 : ℝ) ^ m / switchLead n k δ_prev m hm) *
          (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n x.val * δ_prev x *
              (∑ j : Fin n,
                (liftBaseExps exps x j : ℝ) *
                  Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                    (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                  v (Fin.castSucc j))) -
        ∑ j : Fin n,
          (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
            Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
              (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n)) *
            v (Fin.castSucc j) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hrhs_split :
        ∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          switchSign n x.val * δ_prev x *
            ((∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                v (Fin.castSucc j)) +
            (d_prev x : ℝ) / Δ *
              Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
              v (Fin.last n)) =
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          switchSign n x.val * δ_prev x *
            (∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                v (Fin.castSucc j))) +
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          switchSign n x.val * δ_prev x * ((d_prev x : ℝ) / Δ) *
            Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
              (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ))) * v (Fin.last n) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    dsimp only [d_last] at hsum1 ⊢
    rw [hsum1, hrhs_split]
    ring
  · intro i₀
    have hfun : (fun v => rescaledG exps coeffs d_prev δ_prev m hm M Δ v (Fin.castSucc i₀)) =
        fun v =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j *
              Real.exp (expDot (liftBaseExps exps j) (Fin.init v) +
                ((d_prev j : ℝ) / Δ) * v (Fin.last n) + (-((d_prev j : ℝ) * Real.log M / Δ)))) +
          (liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ / M) *
            Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init v) +
              ((d_last : ℝ) / Δ + 1) * v (Fin.last n) + (-((d_last : ℝ) * Real.log M / Δ))) := by
      funext v
      simp only [rescaledG, Fin.snoc_castSucc]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl (fun j _ => congrArg _ (congrArg Real.exp (by field_simp [hΔ]; ring)))
      · rw [div_mul_eq_mul_div]
        exact congrArg (· / M) (congrArg _ (congrArg Real.exp (by field_simp [hΔ]; ring)))
    rw [hfun]
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m))
      (fun j _ =>
        (hasFDerivAt_exp_affine_snoc (liftBaseExps exps j) ((d_prev j : ℝ) / Δ)
          (-((d_prev j : ℝ) * Real.log M / Δ)) y).const_mul (liftBaseCoeffs coeffs i₀ j))
    have h2 := (hasFDerivAt_exp_affine_snoc (liftBaseExps exps ⟨n + m + 1, by omega⟩)
      ((d_last : ℝ) / Δ + 1) (-((d_last : ℝ) * Real.log M / Δ)) y).const_mul
      (liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ / M)
    convert h1.add h2 using 1
    ext v
    have harg_j : ∀ j : Fin (n + 1 + k + 1),
        expDot (liftBaseExps exps j) (Fin.init y) + (d_prev j : ℝ) / Δ * y (Fin.last n) +
          -((d_prev j : ℝ) * Real.log M / Δ) =
        expDot (liftBaseExps exps j) (Fin.init y) + (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) := by
      intro j; field_simp [hΔ]; ring
    have harg_g :
        expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          ((d_last : ℝ) / Δ + 1) * y (Fin.last n) + -((d_last : ℝ) * Real.log M / Δ) =
        expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n) := by
      field_simp [hΔ]; ring
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, projCoord_apply, smul_eq_mul,
      rescaledJG, Matrix.of_apply, Fin.lastCases_castSucc, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, harg_j, harg_g]
    have hsum1 :
        ∑ j : Fin n,
          ((∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ x * (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) +
            liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ *
              (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
                (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n)) / M) *
          v (Fin.castSucc j)) =
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          liftBaseCoeffs coeffs i₀ x *
            (∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                v (Fin.castSucc j))) +
        (liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩ / M) *
          (∑ j : Fin n,
            (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ) *
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
                (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / Δ) + y (Fin.last n)) *
              v (Fin.castSucc j)) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => by ring))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    have hrhs_split :
        ∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          liftBaseCoeffs coeffs i₀ x *
            ((∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                v (Fin.castSucc j)) +
            (d_prev x : ℝ) / Δ *
              Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
              v (Fin.last n)) =
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          liftBaseCoeffs coeffs i₀ x *
            (∑ j : Fin n,
              (liftBaseExps exps x j : ℝ) *
                Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
                  (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ)) *
                v (Fin.castSucc j))) +
        (∑ x ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          liftBaseCoeffs coeffs i₀ x * ((d_prev x : ℝ) / Δ) *
            Real.exp (expDot (liftBaseExps exps x) (Fin.init y) +
              (d_prev x : ℝ) * ((y (Fin.last n) - Real.log M) / Δ))) * v (Fin.last n) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    dsimp only [d_last] at hsum1 ⊢
    rw [hsum1, hrhs_split]
    ring

/-- Converting a nondegenerate root `y = (u, t)` of `rescaledG` into a nondegenerate root
    `x = (u, (t - log M) / Δ)` of `evalLiftedPrefix` when `d_{n+m+1} = d_last + Δ` and
    `δ_{n+m+1} = M * δ_lead`. -/
lemma rescaledG_root_to_lifted {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d_prev d : Fin (n + 1 + k + 1) → ℕ)
    (δ_prev δ : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (M : ℝ) (hM : 0 < M) (Δ : ℕ) (hΔ : 0 < Δ)
    (hd_agree : ∀ j : Fin (n + 1 + k + 1), j.val ≤ n + m → d j = d_prev j)
    (hd_new : d ⟨n + m + 1, by omega⟩ = (if m = 0 then 0 else d_prev ⟨n + m, by omega⟩) + Δ)
    (hδ_agree : ∀ j : Fin (n + 1 + k + 1), j.val ≤ n + m → δ j = δ_prev j)
    (hδ_new : δ ⟨n + m + 1, by omega⟩ = M * switchLead n k δ_prev m hm)
    (hδ_lead : switchLead n k δ_prev m hm ≠ 0)
    (y : Fin (n + 1) → ℝ)
    (hzero : rescaledG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y = 0)
    (hinv : ∀ v, (rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y).mulVec v = 0 → v = 0) :
    let x : Fin (n + 1) → ℝ := Fin.snoc (Fin.init y) ((y (Fin.last n) - Real.log M) / (Δ : ℝ))
    evalLiftedPrefix exps coeffs d δ m x = 0 ∧
    (∀ v, (jacLiftedPrefix exps coeffs d δ m x).mulVec v = 0 → v = 0) := by
  set u := Fin.init y
  set t := y (Fin.last n)
  set w := (t - Real.log M) / (Δ : ℝ)
  set x : Fin (n + 1) → ℝ := Fin.snoc u w
  set d_last : ℕ := if m = 0 then 0 else d_prev ⟨n + m, by omega⟩
  set δ_lead : ℝ := switchLead n k δ_prev m hm
  have hΔR : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hΔ)
  have hMne : M ≠ 0 := ne_of_gt hM
  -- Split index set {j ≤ n + m + 1} = insert (n + m + 1) {j ≤ n + m}
  have hsplit :
      Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1) =
        insert ⟨n + m + 1, by omega⟩
          (Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hnotmem : ⟨n + m + 1, by omega⟩ ∉
      Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m) := by simp
  -- Exponent identity at the new guard monomial:
  have hexp_guard :
      Real.exp (expDot (liftedExps exps d ⟨n + m + 1, by omega⟩) x) =
        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M := by
    rw [show expDot (liftedExps exps d ⟨n + m + 1, by omega⟩) x =
        expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + ((d_last : ℝ) + (Δ : ℝ)) * w by
      unfold liftedExps
      dsimp only [x]
      rw [expDot_snoc, hd_new]
      simp only [d_last, Int.cast_add, Int.cast_natCast, Nat.cast_add]]
    have hmul : ((d_last : ℝ) + (Δ : ℝ)) * w = (d_last : ℝ) * w + t - Real.log M := by
      simp only [w]; field_simp [hΔR]; ring
    rw [hmul, show expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + ((d_last : ℝ) * w + t - Real.log M) =
        (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) - Real.log M by ring,
      Real.exp_sub, Real.exp_log hM]
  -- Sign identity at the new guard monomial:
  have hsign_new : switchSign n (n + m + 1) = -((-1 : ℝ) ^ m) := by
    rw [switchSign_hi (by omega)]
    have hsub : n + m + 1 - n = m + 1 := by omega
    rw [hsub, pow_succ]; ring
  constructor
  · funext i
    refine Fin.lastCases ?_ ?_ i
    · -- Last equation
      have hzn := congrFun hzero (Fin.last n)
      simp only [rescaledG, Fin.snoc_last, Pi.zero_apply] at hzn
      unfold evalLiftedPrefix
      rw [hsplit, Finset.sum_insert hnotmem]
      have hterms :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftedCoeffs coeffs δ (Fin.last n) j * Real.exp (expDot (liftedExps exps d j) x) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n j.val * δ_prev j *
              Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjle : j.val ≤ n + m := (Finset.mem_filter.mp hj).2
        simp only [liftedCoeffs, Fin.snoc_last, liftedExps, x, expDot_snoc,
          hd_agree j hjle, hδ_agree j hjle, Int.cast_natCast]
      rw [hterms]
      simp only [liftedCoeffs, Fin.snoc_last, hsign_new, hδ_new, hexp_guard]
      have hscale : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (-1 : ℝ) ^ m * δ_lead *
          (((-1 : ℝ) ^ m / δ_lead) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j *
                Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) -
            Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)) = 0 := by
        rw [hzn, mul_zero]
      have h2 :
          -(-1 : ℝ) ^ m * (M * δ_lead) *
              (Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j *
                Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w) =
          (-1 : ℝ) ^ m * δ_lead *
            (((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j *
                  Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)) -
              Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)) := by
        set S := ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          switchSign n j.val * δ_prev j *
            Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w)
        set E := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)
        have hscale_div : (-1 : ℝ) ^ m * δ_lead * ((-1 : ℝ) ^ m / δ_lead) = 1 := by
          calc (-1 : ℝ) ^ m * δ_lead * ((-1 : ℝ) ^ m / δ_lead)
              = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (δ_lead / δ_lead) := by ring
            _ = 1 * 1 := by rw [hscale, div_self hδ_lead]
            _ = 1 := one_mul 1
        have hM_cancel : -(-1 : ℝ) ^ m * (M * δ_lead) * (E / M) = -((-1 : ℝ) ^ m * δ_lead * E) := by
          field_simp [hMne]
        rw [hM_cancel, mul_sub, ← mul_assoc, hscale_div, one_mul]
        ring
      rw [h2, h1]; rfl
    · -- First n equations
      intro i₀
      have hzi := congrFun hzero (Fin.castSucc i₀)
      simp only [rescaledG, Fin.snoc_castSucc, Pi.zero_apply] at hzi
      unfold evalLiftedPrefix
      rw [hsplit, Finset.sum_insert hnotmem]
      have hterms :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftedCoeffs coeffs δ (Fin.castSucc i₀) j * Real.exp (expDot (liftedExps exps d j) x) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j *
              Real.exp (expDot (liftBaseExps exps j) u + (d_prev j : ℝ) * w) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjle : j.val ≤ n + m := (Finset.mem_filter.mp hj).2
        simp only [liftedCoeffs, Fin.snoc_castSucc, liftedExps, x, expDot_snoc,
          hd_agree j hjle, Int.cast_natCast]
      rw [hterms]
      simp only [liftedCoeffs, Fin.snoc_castSucc, hexp_guard]
      rw [← mul_div_assoc, add_comm]
      exact hzi
  · -- Kernel triviality via coordinate rescaling v' = Fin.snoc (Fin.init v) ((Δ : ℝ) * v (Fin.last n))
    intro v hv
    set v' : Fin (n + 1) → ℝ := Fin.snoc (Fin.init v) ((Δ : ℝ) * v (Fin.last n))
    have hv' : (rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y).mulVec v' = 0 := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · -- Last row: rescaledJG = ((-1)^m / δ_lead) * jacLiftedPrefix (scaled by 1/Δ on last col)
        have hvi := congrFun hv (Fin.last n)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at hvi ⊢
        have hrow_eq :
            (∑ j : Fin n,
              rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.castSucc j) *
                v' (Fin.castSucc j)) +
            rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.last n) *
              v' (Fin.last n) =
            ((-1 : ℝ) ^ m / δ_lead) *
              ((∑ j : Fin n,
                jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.castSucc j) * v (Fin.castSucc j)) +
              jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.last n) * v (Fin.last n)) := by
          have hscale : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
          have hcol_init : ∀ j : Fin n,
              rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.castSucc j) =
              ((-1 : ℝ) ^ m / δ_lead) * jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.castSucc j) := by
            intro j
            simp only [rescaledJG, jacLiftedPrefix, Matrix.of_apply, Fin.lastCases_last,
              Fin.lastCases_castSucc]
            rw [hsplit, Finset.sum_insert hnotmem]
            have hsum_eq :
                ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  liftedCoeffs coeffs δ (Fin.last n) a * (liftedExps exps d a (Fin.castSucc j) : ℝ) *
                    Real.exp (expDot (liftedExps exps d a) x) =
                ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  switchSign n a.val * δ_prev a * (liftBaseExps exps a j : ℝ) *
                    Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              have hale : a.val ≤ n + m := (Finset.mem_filter.mp ha).2
              simp only [liftedCoeffs, Fin.snoc_last, liftedExps, Fin.snoc_castSucc, x,
                expDot_snoc, hd_agree a hale, hδ_agree a hale, Int.cast_natCast]
            rw [hsum_eq, hexp_guard]
            simp only [liftedCoeffs, Fin.snoc_last, liftedExps, Fin.snoc_castSucc,
              hsign_new, hδ_new]
            change ((-1 : ℝ) ^ m / δ_lead) * _ - _ = ((-1 : ℝ) ^ m / δ_lead) * _
            set S := ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
              switchSign n a.val * δ_prev a * (liftBaseExps exps a j : ℝ) *
                Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)
            set A := (liftBaseExps exps ⟨n + m + 1, by omega⟩ j : ℝ)
            set E := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)
            have hscale_div : ((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead)) = -M := by
              calc ((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead))
                  = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * M * (δ_lead / δ_lead) := by ring
                _ = -(1 : ℝ) * M * 1 := by rw [hscale, div_self hδ_lead]
                _ = -M := by ring
            have hterm_g : (-1 : ℝ) ^ m / δ_lead * (-(-1 : ℝ) ^ m * (M * δ_lead) * A * (E / M)) = -(A * E) := by
              calc _ = (((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead))) * (A * (E / M)) := by ring
                _ = (-M) * (A * (E / M)) := by rw [hscale_div]
                _ = -(A * E) := by field_simp [hMne]
            rw [mul_add, hterm_g]; ring
          have hcol_last :
              rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.last n) * (Δ : ℝ) =
              ((-1 : ℝ) ^ m / δ_lead) * jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.last n) := by
            simp only [rescaledJG, jacLiftedPrefix, Matrix.of_apply, Fin.lastCases_last]
            rw [hsplit, Finset.sum_insert hnotmem]
            have hsum_eq :
                ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  liftedCoeffs coeffs δ (Fin.last n) a * (liftedExps exps d a (Fin.last n) : ℝ) *
                    Real.exp (expDot (liftedExps exps d a) x) =
                ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  switchSign n a.val * δ_prev a * (d_prev a : ℝ) *
                    Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              have hale : a.val ≤ n + m := (Finset.mem_filter.mp ha).2
              simp only [liftedCoeffs, Fin.snoc_last, liftedExps, Fin.snoc_last, x,
                expDot_snoc, hd_agree a hale, hδ_agree a hale, Int.cast_natCast]
            rw [hsum_eq, hexp_guard]
            simp only [liftedCoeffs, Fin.snoc_last, liftedExps, Fin.snoc_last,
              hsign_new, hδ_new, hd_new, Int.cast_add, Nat.cast_add, Int.cast_natCast]
            have hΔ_pull :
                (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  switchSign n a.val * δ_prev a * ((d_prev a : ℝ) / (Δ : ℝ)) *
                    Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)) * (Δ : ℝ) =
                ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                  switchSign n a.val * δ_prev a * (d_prev a : ℝ) *
                    Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => by field_simp [hΔR])
            calc (((-1 : ℝ) ^ m / δ_lead) *
                    (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                      switchSign n a.val * δ_prev a * ((d_prev a : ℝ) / (Δ : ℝ)) *
                        Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)) -
                    ((d_last : ℝ) / (Δ : ℝ) + 1) *
                      Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)) * (Δ : ℝ)
                = ((-1 : ℝ) ^ m / δ_lead) *
                    ((∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                      switchSign n a.val * δ_prev a * ((d_prev a : ℝ) / (Δ : ℝ)) *
                        Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)) * (Δ : ℝ)) -
                  (((d_last : ℝ) / (Δ : ℝ) + 1) * (Δ : ℝ)) *
                    Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) := by ring
              _ = ((-1 : ℝ) ^ m / δ_lead) *
                    (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                      switchSign n a.val * δ_prev a * (d_prev a : ℝ) *
                        Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)) -
                  ((d_last : ℝ) + (Δ : ℝ)) *
                    Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) := by
                  rw [hΔ_pull]; congr 2; field_simp [hΔR]
              _ = ((-1 : ℝ) ^ m / δ_lead) *
                    (-(-1 : ℝ) ^ m * (M * δ_lead) * ((d_last : ℝ) + (Δ : ℝ)) *
                        (Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M) +
                      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                        switchSign n a.val * δ_prev a * (d_prev a : ℝ) *
                          Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)) := by
                  have hscale_div : ((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead)) = -M := by
                    calc ((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead))
                        = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * M * (δ_lead / δ_lead) := by ring
                      _ = -(1 : ℝ) * M * 1 := by rw [hscale, div_self hδ_lead]
                      _ = -M := by ring
                  have hterm_g : (-1 : ℝ) ^ m / δ_lead *
                      (-(-1 : ℝ) ^ m * (M * δ_lead) * ((d_last : ℝ) + (Δ : ℝ)) *
                        (Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M)) =
                      -(((d_last : ℝ) + (Δ : ℝ)) *
                        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)) := by
                    calc _ = (((-1 : ℝ) ^ m / δ_lead) * (-(-1 : ℝ) ^ m * (M * δ_lead))) *
                          (((d_last : ℝ) + (Δ : ℝ)) *
                            (Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M)) := by ring
                      _ = (-M) * (((d_last : ℝ) + (Δ : ℝ)) *
                            (Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t) / M)) := by
                          rw [hscale_div]
                      _ = _ := by field_simp [hMne]
                  rw [mul_add, hterm_g]; ring
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
          calc (∑ j : Fin n,
                  rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.castSucc j) *
                    v (Fin.castSucc j)) +
                rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.last n) *
                  ((Δ : ℝ) * v (Fin.last n))
              = (∑ j : Fin n,
                  ((-1 : ℝ) ^ m / δ_lead) *
                    (jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.castSucc j) * v (Fin.castSucc j))) +
                ((rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.last n) (Fin.last n) * (Δ : ℝ)) *
                  v (Fin.last n)) := by
                congr 1
                · refine Finset.sum_congr rfl (fun j _ => by rw [hcol_init j]; ring)
                · ring
            _ = ((-1 : ℝ) ^ m / δ_lead) *
                  ((∑ j : Fin n,
                    jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.castSucc j) * v (Fin.castSucc j)) +
                  jacLiftedPrefix exps coeffs d δ m x (Fin.last n) (Fin.last n) * v (Fin.last n)) := by
                rw [hcol_last, ← Finset.mul_sum]; ring
        rw [hrow_eq, hvi, mul_zero]
      · -- First n rows
        intro i₀
        have hvi := congrFun hv (Fin.castSucc i₀)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at hvi ⊢
        have hcol_init : ∀ j : Fin n,
            rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.castSucc i₀) (Fin.castSucc j) =
            jacLiftedPrefix exps coeffs d δ m x (Fin.castSucc i₀) (Fin.castSucc j) := by
          intro j
          simp only [rescaledJG, jacLiftedPrefix, Matrix.of_apply, Fin.lastCases_castSucc]
          rw [hsplit, Finset.sum_insert hnotmem]
          have hsum_eq :
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftedCoeffs coeffs δ (Fin.castSucc i₀) a * (liftedExps exps d a (Fin.castSucc j) : ℝ) *
                  Real.exp (expDot (liftedExps exps d a) x) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftBaseCoeffs coeffs i₀ a * (liftBaseExps exps a j : ℝ) *
                  Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            have hale : a.val ≤ n + m := (Finset.mem_filter.mp ha).2
            simp only [liftedCoeffs, Fin.snoc_castSucc, liftedExps, x, expDot_snoc,
              hd_agree a hale, Int.cast_natCast]
          rw [hsum_eq, hexp_guard]
          simp only [liftedCoeffs, Fin.snoc_castSucc, liftedExps]
          ring
        have hcol_last :
            rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.castSucc i₀) (Fin.last n) * (Δ : ℝ) =
            jacLiftedPrefix exps coeffs d δ m x (Fin.castSucc i₀) (Fin.last n) := by
          simp only [rescaledJG, jacLiftedPrefix, Matrix.of_apply, Fin.lastCases_castSucc,
            Fin.lastCases_last]
          rw [hsplit, Finset.sum_insert hnotmem]
          have hsum_eq :
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftedCoeffs coeffs δ (Fin.castSucc i₀) a * (liftedExps exps d a (Fin.last n) : ℝ) *
                  Real.exp (expDot (liftedExps exps d a) x) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftBaseCoeffs coeffs i₀ a * (d_prev a : ℝ) *
                  Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            have hale : a.val ≤ n + m := (Finset.mem_filter.mp ha).2
            simp only [liftedCoeffs, Fin.snoc_castSucc, liftedExps, Fin.snoc_last, x,
              expDot_snoc, hd_agree a hale, Int.cast_natCast]
          rw [hsum_eq, hexp_guard]
          simp only [liftedCoeffs, Fin.snoc_castSucc, liftedExps, Fin.snoc_last,
            hd_new, Int.cast_add, Nat.cast_add, Int.cast_natCast]
          rw [add_mul, Finset.sum_mul]
          have h1 :
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftBaseCoeffs coeffs i₀ a * ((d_prev a : ℝ) / (Δ : ℝ)) *
                  Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) * (Δ : ℝ) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
                liftBaseCoeffs coeffs i₀ a * (d_prev a : ℝ) *
                  Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w) := by
            refine Finset.sum_congr rfl (fun a _ => by field_simp [hΔR])
          rw [h1]
          set S_sum := ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1 + k + 1) => a.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ a * (d_prev a : ℝ) *
              Real.exp (expDot (liftBaseExps exps a) u + (d_prev a : ℝ) * w)
          set cg := liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩
          set E := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) u + (d_last : ℝ) * w + t)
          field_simp [hΔR, hMne]
          ring
        simp only [v', Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
        calc (∑ j : Fin n,
                rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.castSucc i₀) (Fin.castSucc j) *
                  v (Fin.castSucc j)) +
              rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y (Fin.castSucc i₀) (Fin.last n) *
                ((Δ : ℝ) * v (Fin.last n))
            = (∑ j : Fin n,
                jacLiftedPrefix exps coeffs d δ m x (Fin.castSucc i₀) (Fin.castSucc j) * v (Fin.castSucc j)) +
              jacLiftedPrefix exps coeffs d δ m x (Fin.castSucc i₀) (Fin.last n) * v (Fin.last n) := by
              congr 1
              · refine Finset.sum_congr rfl (fun j _ => by rw [hcol_init j])
              · rw [← mul_assoc, hcol_last]
          _ = 0 := hvi
    have hv'0 : v' = 0 := hinv v' hv'
    funext j
    refine Fin.lastCases ?_ ?_ j
    · have hlast : (Δ : ℝ) * v (Fin.last n) = 0 := by
        simpa [v', Fin.snoc_last] using congrFun hv'0 (Fin.last n)
      exact (mul_eq_zero.mp hlast).resolve_left hΔR
    · intro j₀
      simpa [v', Fin.snoc_castSucc, Fin.init] using congrFun hv'0 (Fin.castSucc j₀)

/-! ## Section 5: The Two-Limit Step Lemma (`M → ∞` then `Δ → ∞`) & Main Elevator Lift Theorem -/

set_option maxHeartbeats 1600000 in
/-- Uniform convergence of `rescaledG(..., M, Δ) → rescaledGLim(..., 1/M)` as `Δ → ∞` on a ball. -/
lemma rescaledG_tendsto_lim {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (d_prev : Fin (n + 1 + k + 1) → ℕ) (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k) (M : ℝ) (hM : 0 < M) (y₀ : Fin (n + 1) → ℝ) (δ₀ : ℝ) :
    Filter.Tendsto
      (fun Δ : ℕ => rescaledG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y₀)
      Filter.atTop
      (nhds (rescaledGLim exps coeffs δ_prev m hm (1 / M) y₀)) ∧
    (∀ ε > 0, ∀ᶠ Δ : ℕ in Filter.atTop, ∀ y ∈ Metric.closedBall y₀ δ₀, ∀ i r,
      |rescaledJG exps coeffs d_prev δ_prev m hm M (Δ : ℝ) y i r -
       rescaledJGLim exps coeffs δ_prev m hm (1 / M) y i r| ≤ ε) := by
  set d_last : ℕ := if m = 0 then 0 else d_prev ⟨n + m, by omega⟩
  set δ_lead : ℝ := switchLead n k δ_prev m hm
  have hMne : M ≠ 0 := ne_of_gt hM
  -- Helper: (c : ℝ) * ((t - log M) / Δ) → 0 uniformly on closedBall y₀ δ₀ as Δ → ∞
  have hbound_t : ∃ C_t > 0, ∀ y ∈ Metric.closedBall y₀ δ₀, |y (Fin.last n) - Real.log M| ≤ C_t := by
    refine ⟨|y₀ (Fin.last n)| + |Real.log M| + |δ₀| + 1, by positivity, fun y hy => ?_⟩
    have hdist : |y (Fin.last n) - y₀ (Fin.last n)| ≤ δ₀ := by
      have h1 : ‖y - y₀‖ ≤ δ₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
      exact (norm_le_pi_norm (y - y₀) (Fin.last n)).trans h1
    have hle : |y (Fin.last n) - Real.log M| ≤ |y (Fin.last n) - y₀ (Fin.last n)| + |y₀ (Fin.last n)| + |Real.log M| := by
      have : y (Fin.last n) - Real.log M = (y (Fin.last n) - y₀ (Fin.last n)) + y₀ (Fin.last n) + (-Real.log M) := by ring
      rw [this]
      calc |(y (Fin.last n) - y₀ (Fin.last n)) + y₀ (Fin.last n) + -Real.log M|
          ≤ |(y (Fin.last n) - y₀ (Fin.last n)) + y₀ (Fin.last n)| + |-Real.log M| := abs_add_le _ _
        _ ≤ |y (Fin.last n) - y₀ (Fin.last n)| + |y₀ (Fin.last n)| + |Real.log M| := by
            rw [abs_neg]; linarith [abs_add_le (y (Fin.last n) - y₀ (Fin.last n)) (y₀ (Fin.last n))]
    linarith [le_abs_self δ₀]
  obtain ⟨C_t, hCt_pos, hCt⟩ := hbound_t
  -- Uniform bound on |exp(d * w) - 1| ≤ 2 * d * C_t / Δ for large Δ
  have hexp_unif : ∀ d_val : ℕ, ∀ η > 0, ∀ᶠ Δ : ℕ in Filter.atTop,
      ∀ y ∈ Metric.closedBall y₀ δ₀,
        |Real.exp ((d_val : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) - 1| ≤ η := by
    intro d_val η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((d_val : ℝ) * C_t) (2 * (d_val : ℝ) * C_t / η) + 1)
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with Δ hΔ y hy
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (le_trans (le_max_right N 1) hΔ)
    have hΔpos : 0 < (Δ : ℝ) := by linarith
    have hΔN : (N : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (le_trans (le_max_left N 1) hΔ)
    have harg : |(d_val : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))| ≤ (d_val : ℝ) * C_t / (Δ : ℝ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d_val), abs_of_pos hΔpos, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hCt y hy) (le_of_lt hΔpos)) (Nat.cast_nonneg _)
    have hle1 : (d_val : ℝ) * C_t / (Δ : ℝ) ≤ 1 := by
      rw [div_le_one hΔpos]
      have h1 : (d_val : ℝ) * C_t ≤ (N : ℝ) := by
        have := le_max_left ((d_val : ℝ) * C_t) (2 * (d_val : ℝ) * C_t / η); linarith
      linarith
    calc |Real.exp ((d_val : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) - 1|
        ≤ 2 * |(d_val : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))| :=
          abs_exp_sub_one_le (harg.trans hle1)
      _ ≤ 2 * ((d_val : ℝ) * C_t / (Δ : ℝ)) := by linarith
      _ = 2 * (d_val : ℝ) * C_t / (Δ : ℝ) := by ring
      _ ≤ η := by
          rw [div_le_iff₀ hΔpos]
          have h2 : 2 * (d_val : ℝ) * C_t / η < (Δ : ℝ) := by
            have := le_max_right ((d_val : ℝ) * C_t) (2 * (d_val : ℝ) * C_t / η); linarith
          have h3 := (div_lt_iff₀ hη).mp h2
          linarith
  -- Uniform bound on exp(expDot α (Fin.init y)) and exp(expDot α (Fin.init y) + t) on closedBall y₀ δ₀
  have hB_all : ∃ B > 0, ∀ y ∈ Metric.closedBall y₀ δ₀,
      (∀ j : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps j) (Fin.init y)) ≤ B) ∧
      Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) ≤ B := by
    have hcomp : IsCompact (Metric.closedBall y₀ δ₀) := isCompact_closedBall y₀ δ₀
    have hcont : Continuous (fun y : Fin (n + 1) → ℝ =>
        (∑ j : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) +
        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))) := by
      unfold expDot Fin.init
      fun_prop
    by_cases hne : (Metric.closedBall y₀ δ₀).Nonempty
    · obtain ⟨ym, _, hym⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
      set Bm := (∑ j : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps j) (Fin.init ym))) +
        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init ym) + ym (Fin.last n))
      refine ⟨Bm + 1, by positivity, fun y hy => ?_⟩
      have hle : (∑ j : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) +
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) ≤ Bm := hym hy
      constructor
      · intro j
        have h1 : Real.exp (expDot (liftBaseExps exps j) (Fin.init y)) ≤
            ∑ a : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps a) (Fin.init y)) :=
          Finset.single_le_sum (f := fun a => Real.exp (expDot (liftBaseExps exps a) (Fin.init y)))
            (fun a _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ j)
        have h2 : 0 ≤ Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) :=
          le_of_lt (Real.exp_pos _)
        linarith
      · have h1 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), Real.exp (expDot (liftBaseExps exps a) (Fin.init y)) :=
          Finset.sum_nonneg (fun a _ => le_of_lt (Real.exp_pos _))
        linarith
    · refine ⟨1, zero_lt_one, fun y hy => False.elim (hne ⟨y, hy⟩)⟩
  obtain ⟨B, hB_pos, hB⟩ := hB_all
  constructor
  · -- Pointwise Tendsto at y₀
    rw [tendsto_pi_nhds]
    intro i
    have hw_zero : Filter.Tendsto (fun Δ : ℕ => (y₀ (Fin.last n) - Real.log M) / (Δ : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine Fin.lastCases ?_ ?_ i
    · simp only [rescaledG, rescaledGLim, Fin.snoc_last, switchPhi]
      refine Filter.Tendsto.sub ?_ ?_
      · refine Filter.Tendsto.const_mul _ ?_
        refine tendsto_finset_sum _ (fun j _ => Filter.Tendsto.const_mul _ ?_)
        have harg : Filter.Tendsto
            (fun Δ : ℕ => expDot (liftBaseExps exps j) (Fin.init y₀) +
              (d_prev j : ℝ) * ((y₀ (Fin.last n) - Real.log M) / (Δ : ℝ)))
            Filter.atTop (nhds (expDot (liftBaseExps exps j) (Fin.init y₀))) := by
          simpa using tendsto_const_nhds.add (hw_zero.const_mul (d_prev j : ℝ))
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      · have harg : Filter.Tendsto
            (fun Δ : ℕ => expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y₀) +
              (d_last : ℝ) * ((y₀ (Fin.last n) - Real.log M) / (Δ : ℝ)) + y₀ (Fin.last n))
            Filter.atTop (nhds (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y₀) + y₀ (Fin.last n))) := by
          simpa using (tendsto_const_nhds.add (hw_zero.const_mul (d_last : ℝ))).add tendsto_const_nhds
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
    · intro i₀
      simp only [rescaledG, rescaledGLim, Fin.snoc_castSucc]
      refine Filter.Tendsto.add ?_ ?_
      · refine tendsto_finset_sum _ (fun j _ => Filter.Tendsto.const_mul _ ?_)
        have harg : Filter.Tendsto
            (fun Δ : ℕ => expDot (liftBaseExps exps j) (Fin.init y₀) +
              (d_prev j : ℝ) * ((y₀ (Fin.last n) - Real.log M) / (Δ : ℝ)))
            Filter.atTop (nhds (expDot (liftBaseExps exps j) (Fin.init y₀))) := by
          simpa using tendsto_const_nhds.add (hw_zero.const_mul (d_prev j : ℝ))
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      · have harg : Filter.Tendsto
            (fun Δ : ℕ => expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y₀) +
              (d_last : ℝ) * ((y₀ (Fin.last n) - Real.log M) / (Δ : ℝ)) + y₀ (Fin.last n))
            Filter.atTop (nhds (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y₀) + y₀ (Fin.last n))) := by
          simpa using (tendsto_const_nhds.add (hw_zero.const_mul (d_last : ℝ))).add tendsto_const_nhds
        have h := ((Real.continuous_exp.continuousAt.tendsto.comp harg).const_mul
          (liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩)).div_const M
        convert h using 1
        congr 1; ring
  · -- Uniform Jacobian convergence on closedBall y₀ δ₀
    intro ε hε
    -- Compute a single big constant K covering all coefficients, exponents, and B
    set K_c : ℝ := 1 + |(-1 : ℝ) ^ m / δ_lead| + 1 / M +
      (∑ i₀ : Fin n, ∑ j : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ j|) +
      (∑ j : Fin (n + 1 + k + 1), |switchSign n j.val * δ_prev j|)
    set K_e : ℝ := 1 +
      (∑ j : Fin (n + 1 + k + 1), ∑ r₀ : Fin n, |(liftBaseExps exps j r₀ : ℝ)|) +
      (∑ j : Fin (n + 1 + k + 1), (d_prev j : ℝ)) + (d_last : ℝ)
    set K_tot : ℝ := 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B + 1
    have hKc_pos : 0 < K_c := by
      have h1 : 0 ≤ ∑ i₀ : Fin n, ∑ j : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ j| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ j : Fin (n + 1 + k + 1), |switchSign n j.val * δ_prev j| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      positivity
    have hKe_pos : 0 < K_e := by
      have h1 : 0 ≤ ∑ j : Fin (n + 1 + k + 1), ∑ r₀ : Fin n, |(liftBaseExps exps j r₀ : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ j : Fin (n + 1 + k + 1), (d_prev j : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      positivity
    have hKtot_pos : 0 < K_tot := by positivity
    set η : ℝ := min 1 (ε / (4 * K_tot))
    have hη_pos : 0 < η := by positivity
    -- Eventually for all j ≤ n + m and d_last: |exp(d*w) - 1| ≤ η AND K_e / Δ ≤ η
    have hall_j : ∀ᶠ Δ : ℕ in Filter.atTop,
        ∀ j : Fin (n + 1 + k + 1), ∀ y ∈ Metric.closedBall y₀ δ₀,
          |Real.exp ((d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) - 1| ≤ η := by
      rw [Filter.eventually_all]
      intro j
      exact hexp_unif (d_prev j) η hη_pos
    have hlast_ev := hexp_unif d_last η hη_pos
    obtain ⟨N_Δ, hN_Δ⟩ := exists_nat_gt (K_e / η + 1)
    have hdiv_ev : ∀ᶠ Δ : ℕ in Filter.atTop, K_e / (Δ : ℝ) ≤ η := by
      filter_upwards [Filter.eventually_ge_atTop (max N_Δ 1)] with Δ hΔ
      have hΔpos : 0 < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N_Δ 1) hΔ))
      have hΔN : (N_Δ : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (le_trans (le_max_left N_Δ 1) hΔ)
      rw [div_le_iff₀ hΔpos]
      have h1 : K_e / η < (Δ : ℝ) := by linarith
      linarith [(div_lt_iff₀ hη_pos).mp h1]
    -- Elementary single-term helpers
    have hlead_le : |(-1 : ℝ) ^ m / δ_lead| ≤ K_c := by
      have h1 : 0 ≤ ∑ i₀ : Fin n, ∑ j : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ j| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ j : Fin (n + 1 + k + 1), |switchSign n j.val * δ_prev j| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 : 0 ≤ 1 / M := by positivity
      linarith
    have hinvM_le : 1 / M ≤ K_c := by
      have h1 : 0 ≤ ∑ i₀ : Fin n, ∑ j : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ j| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ j : Fin (n + 1 + k + 1), |switchSign n j.val * δ_prev j| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [abs_nonneg ((-1 : ℝ) ^ m / δ_lead)]
    have hcoeff_le : ∀ i₀ j, |liftBaseCoeffs coeffs i₀ j| ≤ K_c := by
      intro i₀ j
      have h1 : |liftBaseCoeffs coeffs i₀ j| ≤ ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ a| :=
        Finset.single_le_sum (f := fun a => |liftBaseCoeffs coeffs i₀ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs i₀ a| ≤
          ∑ b : Fin n, ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs b a| :=
        Finset.single_le_sum (f := fun b => ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs b a|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i₀)
      have h3 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), |switchSign n a.val * δ_prev a| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h4 : 0 ≤ 1 / M := by positivity
      linarith [abs_nonneg ((-1 : ℝ) ^ m / δ_lead)]
    have hsw_le : ∀ j, |switchSign n j.val * δ_prev j| ≤ K_c := by
      intro j
      have h1 : |switchSign n j.val * δ_prev j| ≤ ∑ a : Fin (n + 1 + k + 1), |switchSign n a.val * δ_prev a| :=
        Finset.single_le_sum (f := fun a => |switchSign n a.val * δ_prev a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ b : Fin n, ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs b a| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h3 : 0 ≤ 1 / M := by positivity
      linarith [abs_nonneg ((-1 : ℝ) ^ m / δ_lead)]
    have hexp_le : ∀ j r₀, |(liftBaseExps exps j r₀ : ℝ)| ≤ K_e := by
      intro j r₀
      have h1 : |(liftBaseExps exps j r₀ : ℝ)| ≤ ∑ r : Fin n, |(liftBaseExps exps j r : ℝ)| :=
        Finset.single_le_sum (f := fun r => |(liftBaseExps exps j r : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r₀)
      have h2 : ∑ r : Fin n, |(liftBaseExps exps j r : ℝ)| ≤
          ∑ a : Fin (n + 1 + k + 1), ∑ r : Fin n, |(liftBaseExps exps a r : ℝ)| :=
        Finset.single_le_sum (f := fun a => ∑ r : Fin n, |(liftBaseExps exps a r : ℝ)|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)
      have h3 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), (d_prev a : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have h4 : (0 : ℝ) ≤ (d_last : ℝ) := Nat.cast_nonneg _
      linarith
    have hdprev_le : ∀ j, (d_prev j : ℝ) ≤ K_e := by
      intro j
      have h1 : (d_prev j : ℝ) ≤ ∑ a : Fin (n + 1 + k + 1), (d_prev a : ℝ) :=
        Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), ∑ r : Fin n, |(liftBaseExps exps a r : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h3 : (0 : ℝ) ≤ (d_last : ℝ) := Nat.cast_nonneg _
      linarith
    have hdlast_le : (d_last : ℝ) ≤ K_e := by
      have h1 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), ∑ r : Fin n, |(liftBaseExps exps a r : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), (d_prev a : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      linarith
    have hKc_ge1 : 1 ≤ K_c := by
      have h1 : 0 ≤ ∑ b : Fin n, ∑ a : Fin (n + 1 + k + 1), |liftBaseCoeffs coeffs b a| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), |switchSign n a.val * δ_prev a| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 : 0 ≤ 1 / M := by positivity
      linarith [abs_nonneg ((-1 : ℝ) ^ m / δ_lead)]
    have hKe_ge1 : 1 ≤ K_e := by
      have h1 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), ∑ r : Fin n, |(liftBaseExps exps a r : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have h2 : 0 ≤ ∑ a : Fin (n + 1 + k + 1), (d_prev a : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have h3 : (0 : ℝ) ≤ (d_last : ℝ) := Nat.cast_nonneg _
      linarith
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_eps : 4 * K_tot * η ≤ ε := by
      have h1 : η ≤ ε / (4 * K_tot) := min_le_right _ _
      have := (le_div_iff₀ (show 0 < 4 * K_tot by positivity)).mp h1
      linarith
    have hcard_le : ((Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m)).card : ℝ) ≤ (n + k + 2 : ℝ) := by
      have hc : (Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m)).card ≤ n + k + 2 := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1 + k + 1))) (fun j => j.val ≤ n + m)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      exact_mod_cast hc
    filter_upwards [hall_j, hlast_ev, hdiv_ev, Filter.eventually_ge_atTop 1] with Δ hΔj hΔl hΔdiv hΔ1 y hy i r
    have hΔpos : 0 < (Δ : ℝ) := by exact_mod_cast hΔ1
    have hBj := (hB y hy).1
    have hBg := (hB y hy).2
    have hgl_bound :
        |Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
            (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n)) -
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))| ≤ B * η := by
      have hfac :
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
            (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n)) -
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) =
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) *
            (Real.exp ((d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hBg (hΔl y hy) (abs_nonneg _) (le_of_lt hB_pos)
    have hgl_abs :
        Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n)) ≤ 2 * B := by
      have h1 : Real.exp ((d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) ≤ 2 := by
        have h := hΔl y hy; linarith [(abs_le.mp h).2]
      have hfac :
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
            (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n)) =
          Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) *
            Real.exp ((d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac]
      nlinarith [Real.exp_pos (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))]
    have hj_bound : ∀ j : Fin (n + 1 + k + 1),
        |Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
            (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
          Real.exp (expDot (liftBaseExps exps j) (Fin.init y))| ≤ B * η := by
      intro j
      have hfac :
          Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
            (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
          Real.exp (expDot (liftBaseExps exps j) (Fin.init y)) =
          Real.exp (expDot (liftBaseExps exps j) (Fin.init y)) *
            (Real.exp ((d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hBj j) (hΔj j y hy) (abs_nonneg _) (le_of_lt hB_pos)
    have hj_abs : ∀ j : Fin (n + 1 + k + 1),
        Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
          (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) ≤ 2 * B := by
      intro j
      have h1 : Real.exp ((d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) ≤ 2 := by
        have h := hΔj j y hy; linarith [(abs_le.mp h).2]
      rw [Real.exp_add]
      nlinarith [Real.exp_pos (expDot (liftBaseExps exps j) (Fin.init y)), hBj j]
    -- Now check all 4 matrix blocks (i, r)
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ r
      · -- (last, last)
        simp only [rescaledJG, rescaledJGLim, Matrix.of_apply, Fin.lastCases_last]
        set e_g := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n))
        set e_g0 := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))
        have hrew :
            ((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) -
              ((d_last : ℝ) / (Δ : ℝ) + 1) * e_g - (-e_g0) =
            ((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) -
              ((d_last : ℝ) / (Δ : ℝ)) * e_g - (e_g - e_g0) := by ring
        rw [hrew]
        have ht1 : |((-1 : ℝ) ^ m / δ_lead) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))))| ≤
            K_c * ((n + k + 2 : ℝ) * (K_c * η * (2 * B))) := by
          rw [abs_mul]
          refine mul_le_mul hlead_le ?_ (abs_nonneg _) (le_of_lt hKc_pos)
          calc |∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m), _|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                  |switchSign n j.val * δ_prev j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                    Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                      (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m), (K_c * η * (2 * B)) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)),
                  abs_of_pos (Real.exp_pos _)]
                have hd : (d_prev j : ℝ) / (Δ : ℝ) ≤ η := (div_le_div_of_nonneg_right (hdprev_le j) (le_of_lt hΔpos)).trans hΔdiv
                have hm1 : |switchSign n j.val * δ_prev j| * ((d_prev j : ℝ) / (Δ : ℝ)) ≤ K_c * η :=
                  mul_le_mul (hsw_le j) hd (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)) (le_of_lt hKc_pos)
                exact mul_le_mul hm1 (hj_abs j) (le_of_lt (Real.exp_pos _)) (by positivity)
            _ ≤ (n + k + 2 : ℝ) * (K_c * η * (2 * B)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have ht2 : |((d_last : ℝ) / (Δ : ℝ)) * e_g| ≤ η * (2 * B) := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)), abs_of_pos (Real.exp_pos _)]
          have hd : (d_last : ℝ) / (Δ : ℝ) ≤ η := (div_le_div_of_nonneg_right hdlast_le (le_of_lt hΔpos)).trans hΔdiv
          exact mul_le_mul hd hgl_abs (le_of_lt (Real.exp_pos _)) (le_of_lt hη_pos)
        have htot : K_c * ((n + k + 2 : ℝ) * (K_c * η * (2 * B))) + η * (2 * B) + B * η ≤ 4 * K_tot * η := by
          have h1 : 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * B ≤ 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B := by
            have hp : 0 ≤ 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * B := by positivity
            nlinarith only [hp, hKe_ge1]
          have h2 : K_c * ((n + k + 2 : ℝ) * (K_c * (2 * B))) + 3 * B ≤ 4 * K_tot := by
            have hKc2 : 1 ≤ K_c * K_c := by nlinarith only [hKc_ge1]
            have hnk : (0 : ℝ) ≤ (n + k + 2 : ℝ) := by positivity
            have hKtot_def : K_tot = 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B + 1 := rfl
            have h3 : 3 * B ≤ 4 * (2 * K_c * K_c * B) := by nlinarith only [hKc2, hB_pos]
            have h4 : 2 * (n + k + 2 : ℝ) * K_c * K_c * B + 2 * K_c * K_c * B = 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * B := by ring
            have h5 : 0 ≤ 2 * (n + k + 2 : ℝ) * K_c * K_c * B := by positivity
            linarith only [h1, h3, h4, h5, hKtot_def]
          nlinarith only [h2, hη_pos]
        calc |_ - _ - _| ≤ |_ - _| + |e_g - e_g0| := abs_sub _ _
          _ ≤ |_| + |((d_last : ℝ) / (Δ : ℝ)) * e_g| + |e_g - e_g0| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ K_c * ((n + k + 2 : ℝ) * (K_c * η * (2 * B))) + η * (2 * B) + B * η := by linarith only [ht1, ht2, hgl_bound]
          _ ≤ 4 * K_tot * η := htot
          _ ≤ ε := hη_eps
      · -- (last, castSucc r₀)
        intro r₀
        simp only [rescaledJG, rescaledJGLim, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        set e_g := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n))
        set e_g0 := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))
        have hrew :
            (((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) -
              (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_g) -
            (((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) -
              (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * e_g0) =
            ((-1 : ℝ) ^ m / δ_lead) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  (Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
                   Real.exp (expDot (liftBaseExps exps j) (Fin.init y)))) -
              (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * (e_g - e_g0) := by
          have hsub_s :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) -
              (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
                switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                  (Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                    (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
                   Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [← hsub_s]; ring
        rw [hrew]
        have ht1 : |((-1 : ℝ) ^ m / δ_lead) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) *
                (Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
                 Real.exp (expDot (liftBaseExps exps j) (Fin.init y))))| ≤
            K_c * ((n + k + 2 : ℝ) * (K_c * K_e * (B * η))) := by
          rw [abs_mul]
          refine mul_le_mul hlead_le ?_ (abs_nonneg _) (le_of_lt hKc_pos)
          calc |∑ j ∈ Finset.univ.filter _, _|
              ≤ ∑ j ∈ Finset.univ.filter _, |switchSign n j.val * δ_prev j * (liftBaseExps exps j r₀ : ℝ) * _| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.filter _, (K_c * K_e * (B * η)) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rw [abs_mul, abs_mul]
                have hm1 : |switchSign n j.val * δ_prev j| * |(liftBaseExps exps j r₀ : ℝ)| ≤ K_c * K_e :=
                  mul_le_mul (hsw_le j) (hexp_le j r₀) (abs_nonneg _) (le_of_lt hKc_pos)
                exact mul_le_mul hm1 (hj_bound j) (abs_nonneg _) (by positivity)
            _ ≤ (n + k + 2 : ℝ) * (K_c * K_e * (B * η)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have ht2 : |(liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ) * (e_g - e_g0)| ≤ K_e * (B * η) := by
          rw [abs_mul]
          exact mul_le_mul (hexp_le _ r₀) hgl_bound (abs_nonneg _) (le_of_lt hKe_pos)
        have htot : K_c * ((n + k + 2 : ℝ) * (K_c * K_e * (B * η))) + K_e * (B * η) ≤ 4 * K_tot * η := by
          have hKc2 : 1 ≤ K_c * K_c := by nlinarith only [hKc_ge1]
          have hnk : (0 : ℝ) ≤ (n + k + 2 : ℝ) := by positivity
          have hKtot_def : K_tot = 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B + 1 := rfl
          have hKeB : 0 ≤ K_e * B := by positivity
          have h1 : K_c * ((n + k + 2 : ℝ) * (K_c * K_e * B)) + K_e * B ≤ 4 * K_tot := by
            have ha : K_e * B ≤ K_c * K_c * K_e * B := by nlinarith only [hKc2, hKeB]
            have hb : 0 ≤ (n + k + 2 : ℝ) * K_c * K_c * K_e * B := by positivity
            have hc : 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B =
                2 * ((n + k + 2 : ℝ) * K_c * K_c * K_e * B) + 2 * (K_c * K_c * K_e * B) := by ring
            have hd : K_c * ((n + k + 2 : ℝ) * (K_c * K_e * B)) = (n + k + 2 : ℝ) * K_c * K_c * K_e * B := by ring
            linarith only [ha, hb, hc, hd, hKeB, hKtot_def]
          nlinarith only [h1, hη_pos]
        calc |_ - _| ≤ |_| + |_| := abs_sub _ _
          _ ≤ K_c * ((n + k + 2 : ℝ) * (K_c * K_e * (B * η))) + K_e * (B * η) := add_le_add ht1 ht2
          _ ≤ 4 * K_tot * η := htot
          _ ≤ ε := hη_eps
    · intro i₀
      refine Fin.lastCases ?_ ?_ r
      · -- (castSucc i₀, last)
        simp only [rescaledJG, rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        set e_g := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n))
        set e_g0 := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))
        set cg := liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩
        have hrew :
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) +
              cg * ((d_last : ℝ) / (Δ : ℝ) + 1) * e_g / M - (1 / M * cg * e_g0) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * ((d_prev j : ℝ) / (Δ : ℝ)) *
                Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) +
              (1 / M) * cg * ((d_last : ℝ) / (Δ : ℝ)) * e_g + (1 / M) * cg * (e_g - e_g0) := by ring
        rw [hrew]
        have ht1 : |∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j * ((d_prev j : ℝ) / (Δ : ℝ)) *
              Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))| ≤
            (n + k + 2 : ℝ) * (K_c * η * (2 * B)) := by
          calc |∑ j ∈ Finset.univ.filter _, _|
              ≤ ∑ j ∈ Finset.univ.filter _, |liftBaseCoeffs coeffs i₀ j * ((d_prev j : ℝ) / (Δ : ℝ)) * _| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.filter _, (K_c * η * (2 * B)) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)),
                  abs_of_pos (Real.exp_pos _)]
                have hd : (d_prev j : ℝ) / (Δ : ℝ) ≤ η := (div_le_div_of_nonneg_right (hdprev_le j) (le_of_lt hΔpos)).trans hΔdiv
                have hm1 : |liftBaseCoeffs coeffs i₀ j| * ((d_prev j : ℝ) / (Δ : ℝ)) ≤ K_c * η :=
                  mul_le_mul (hcoeff_le i₀ j) hd (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)) (le_of_lt hKc_pos)
                exact mul_le_mul hm1 (hj_abs j) (le_of_lt (Real.exp_pos _)) (by positivity)
            _ ≤ (n + k + 2 : ℝ) * (K_c * η * (2 * B)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have ht2 : |(1 / M) * cg * ((d_last : ℝ) / (Δ : ℝ)) * e_g| ≤ K_c * K_c * η * (2 * B) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 1 / M by positivity),
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)), abs_of_pos (Real.exp_pos _)]
          have hd : (d_last : ℝ) / (Δ : ℝ) ≤ η := (div_le_div_of_nonneg_right hdlast_le (le_of_lt hΔpos)).trans hΔdiv
          have h1 : (1 / M) * |cg| ≤ K_c * K_c := mul_le_mul hinvM_le (hcoeff_le i₀ _) (abs_nonneg _) (le_of_lt hKc_pos)
          have h2 : (1 / M) * |cg| * ((d_last : ℝ) / (Δ : ℝ)) ≤ K_c * K_c * η :=
            mul_le_mul h1 hd (div_nonneg (Nat.cast_nonneg _) (le_of_lt hΔpos)) (by positivity)
          exact mul_le_mul h2 hgl_abs (le_of_lt (Real.exp_pos _)) (by positivity)
        have ht3 : |(1 / M) * cg * (e_g - e_g0)| ≤ K_c * K_c * (B * η) := by
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / M by positivity)]
          have h1 : (1 / M) * |cg| ≤ K_c * K_c := mul_le_mul hinvM_le (hcoeff_le i₀ _) (abs_nonneg _) (le_of_lt hKc_pos)
          exact mul_le_mul h1 hgl_bound (abs_nonneg _) (by positivity)
        have htot : (n + k + 2 : ℝ) * (K_c * η * (2 * B)) + K_c * K_c * η * (2 * B) + K_c * K_c * (B * η) ≤ 4 * K_tot * η := by
          have hnk : (0 : ℝ) ≤ (n + k + 2 : ℝ) := by positivity
          have hKtot_def : K_tot = 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B + 1 := rfl
          have h1 : (n + k + 2 : ℝ) * (K_c * (2 * B)) + 3 * K_c * K_c * B ≤ 4 * K_tot := by
            have hK2 : K_c ≤ K_c * K_c := by nlinarith only [hKc_ge1]
            have hBKe : B ≤ K_e * B := by nlinarith only [hKe_ge1, hB_pos]
            have h4 : K_c * (2 * B) ≤ K_c * K_c * K_e * (2 * B) := by
              have ha : K_c * (2 * B) ≤ K_c * K_c * (2 * B) := by nlinarith only [hK2, hB_pos]
              have hb : K_c * K_c * (2 * B) ≤ K_c * K_c * (2 * (K_e * B)) := by
                have hp : 0 ≤ K_c * K_c := by positivity
                nlinarith only [hp, hBKe]
              linarith only [ha, hb]
            have h3 : (n + k + 2 : ℝ) * (K_c * (2 * B)) ≤ (n + k + 2 : ℝ) * (K_c * K_c * K_e * (2 * B)) :=
              mul_le_mul_of_nonneg_left h4 hnk
            have h5 : 3 * K_c * K_c * B ≤ 3 * K_c * K_c * K_e * B := by
              have hp : 0 ≤ 3 * K_c * K_c := by positivity
              nlinarith only [hp, hBKe]
            have h6 : 0 ≤ K_c * K_c * K_e * B := by positivity
            have h7 : 0 ≤ (n + k + 2 : ℝ) * (K_c * K_c * K_e * (2 * B)) := by positivity
            have h8 : 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B =
                (n + k + 2 : ℝ) * (K_c * K_c * K_e * (2 * B)) + 2 * (K_c * K_c * K_e * B) := by ring
            linarith only [h3, h5, h6, h7, h8, hKtot_def]
          nlinarith only [h1, hη_pos]
        refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
        linarith only [ht1, ht2, ht3, htot, hη_eps]
      · -- (castSucc i₀, castSucc r₀)
        intro r₀
        simp only [rescaledJG, rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc]
        set e_g := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) +
          (d_last : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)) + y (Fin.last n))
        set e_g0 := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))
        set cg := liftBaseCoeffs coeffs i₀ ⟨n + m + 1, by omega⟩
        set ag := (liftBaseExps exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)
        have hrew :
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ)))) +
              cg * ag * e_g / M) -
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
                Real.exp (expDot (liftBaseExps exps j) (Fin.init y))) +
              1 / M * cg * ag * e_g0) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
              liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
                (Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                  (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
                 Real.exp (expDot (liftBaseExps exps j) (Fin.init y)))) +
              (1 / M) * cg * ag * (e_g - e_g0) := by
          rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) by intros; ring,
            ← Finset.sum_sub_distrib]
          simp_rw [← mul_sub]; ring
        rw [hrew]
        have ht1 : |∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) *
              (Real.exp (expDot (liftBaseExps exps j) (Fin.init y) +
                (d_prev j : ℝ) * ((y (Fin.last n) - Real.log M) / (Δ : ℝ))) -
               Real.exp (expDot (liftBaseExps exps j) (Fin.init y)))| ≤
            (n + k + 2 : ℝ) * (K_c * K_e * (B * η)) := by
          calc |∑ j ∈ Finset.univ.filter _, _|
              ≤ ∑ j ∈ Finset.univ.filter _, |liftBaseCoeffs coeffs i₀ j * (liftBaseExps exps j r₀ : ℝ) * _| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.filter _, (K_c * K_e * (B * η)) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                rw [abs_mul, abs_mul]
                have hm1 : |liftBaseCoeffs coeffs i₀ j| * |(liftBaseExps exps j r₀ : ℝ)| ≤ K_c * K_e :=
                  mul_le_mul (hcoeff_le i₀ j) (hexp_le j r₀) (abs_nonneg _) (le_of_lt hKc_pos)
                exact mul_le_mul hm1 (hj_bound j) (abs_nonneg _) (by positivity)
            _ ≤ (n + k + 2 : ℝ) * (K_c * K_e * (B * η)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have ht2 : |(1 / M) * cg * ag * (e_g - e_g0)| ≤ K_c * K_c * K_e * (B * η) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 1 / M by positivity)]
          have h1 : (1 / M) * |cg| ≤ K_c * K_c := mul_le_mul hinvM_le (hcoeff_le i₀ _) (abs_nonneg _) (le_of_lt hKc_pos)
          have h2 : (1 / M) * |cg| * |ag| ≤ K_c * K_c * K_e :=
            mul_le_mul h1 (hexp_le _ r₀) (abs_nonneg _) (by positivity)
          exact mul_le_mul h2 hgl_bound (abs_nonneg _) (by positivity)
        have htot : (n + k + 2 : ℝ) * (K_c * K_e * (B * η)) + K_c * K_c * K_e * (B * η) ≤ 4 * K_tot * η := by
          have hnk : (0 : ℝ) ≤ (n + k + 2 : ℝ) := by positivity
          have hKtot_def : K_tot = 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B + 1 := rfl
          have h1 : (n + k + 2 : ℝ) * (K_c * K_e * B) + K_c * K_c * K_e * B ≤ 4 * K_tot := by
            have hK2 : K_c * K_e * B ≤ K_c * K_c * K_e * B := by
              have hp : 0 ≤ K_c * K_e * B := by positivity
              nlinarith only [hp, hKc_ge1]
            have h3 : (n + k + 2 : ℝ) * (K_c * K_e * B) ≤ (n + k + 2 : ℝ) * (K_c * K_c * K_e * B) :=
              mul_le_mul_of_nonneg_left hK2 hnk
            have h4 : 0 ≤ K_c * K_c * K_e * B := by positivity
            have h5 : 0 ≤ (n + k + 2 : ℝ) * (K_c * K_c * K_e * B) := by positivity
            have h6 : 2 * ((n + k + 2 : ℝ) + 1) * K_c * K_c * K_e * B =
                2 * ((n + k + 2 : ℝ) * (K_c * K_c * K_e * B)) + 2 * (K_c * K_c * K_e * B) := by ring
            linarith only [h3, h4, h5, h6, hKtot_def]
          nlinarith only [h1, hη_pos]
        calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ (n + k + 2 : ℝ) * (K_c * K_e * (B * η)) + K_c * K_c * K_e * (B * η) := add_le_add ht1 ht2
          _ ≤ 4 * K_tot * η := htot
          _ ≤ ε := hη_eps

/-- **Stage-`m` Floor Construction**: given a `NestedTower n k R` and `d_prev, δ_prev` satisfying
    the inductive invariant up to `m - 1`, constructs `M > 0` and `R m` distinct nondegenerate
    roots of `rescaledGLim(..., 1/M)` that ALSO satisfy any finite positivity requirement on `Φ_m`. -/
lemma exists_rescaledGLim_roots {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower n k R)
    (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm : m ≤ k)
    (hδ_lead : switchLead n k δ_prev m hm ≠ 0)
    (u_roots : Fin (R ⟨m, by omega⟩) → (Fin n → ℝ))
    (hu_inj : Function.Injective u_roots)
    (hu_root : ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys T.exps T.coeffs ⟨m, by omega⟩) (expVec (u_roots q)))
    (hPhi_pos : ∀ q, 0 < switchPhi T.exps δ_prev m hm (u_roots q)) :
    ∀ᶠ M : ℝ in Filter.atTop,
      0 < M ∧
      ∃ y_roots : Fin (R ⟨m, by omega⟩) → (Fin (n + 1) → ℝ),
        Function.Injective y_roots ∧
        (∀ q, y_roots q (Fin.last n) < Real.log M - 1) ∧
        (∀ q, rescaledGLim T.exps T.coeffs δ_prev m hm (1 / M) (y_roots q) = 0 ∧
          (∀ v, (rescaledJGLim T.exps T.coeffs δ_prev m hm (1 / M) (y_roots q)).mulVec v = 0 → v = 0)) := by
  -- Build the M = ∞ limit roots y₀ q = Fin.snoc (u_roots q) t₀ q
  let t₀ : Fin (R ⟨m, by omega⟩) → ℝ := fun q =>
    Real.log (switchPhi T.exps δ_prev m hm (u_roots q)) -
      expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (u_roots q)
  let y₀ : Fin (R ⟨m, by omega⟩) → (Fin (n + 1) → ℝ) := fun q => Fin.snoc (u_roots q) (t₀ q)
  have hy₀_inj : Function.Injective y₀ := by
    intro q₁ q₂ heq
    apply hu_inj
    funext i
    simpa [y₀, Fin.snoc_castSucc] using congrFun heq (Fin.castSucc i)
  -- Verify y₀ q are simple roots of rescaledGLim(..., 0)
  have hy₀_root : ∀ q, rescaledGLim T.exps T.coeffs δ_prev m hm 0 (y₀ q) = 0 := by
    intro q
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [rescaledGLim, Fin.snoc_last, y₀, Fin.init_snoc, Pi.zero_apply]
      have harg : expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (u_roots q) + t₀ q =
          Real.log (switchPhi T.exps δ_prev m hm (u_roots q)) := by simp [t₀]
      rw [harg, Real.exp_log (hPhi_pos q), sub_self]
    · intro i₀
      simp only [rescaledGLim, Fin.snoc_castSucc, y₀, Fin.init_snoc, zero_mul, add_zero, Pi.zero_apply]
      have hz := ((isNondegenPosLaurentRoot_expVec_iff _ _).mp (hu_root q)).1 i₀
      unfold towerPrefixSys prefixIdx at hz
      rw [evalLaurent_indexedLaurentPoly _ T.exps_inj] at hz
      rw [← hz]
      refine (Finset.sum_nbij (fun j : Fin (n + k + 1) => (⟨j.val, by omega⟩ : Fin (n + 1 + k + 1))) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb
        have hble : b.val ≤ n + m := (Finset.mem_filter.mp hb).2
        have hblt : b.val < n + k + 1 := by omega
        exact ⟨⟨b.val, hblt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hble⟩, Fin.ext rfl⟩
      · intro j _
        simp only [liftBaseCoeffs, liftBaseExps, dif_pos j.isLt, Fin.eta,
          evalLaurentMono_expVec_eq]
  -- Verify Jacobian invertibility at y₀ q (block lower triangular!)
  have hy₀_inv : ∀ q, ∀ v, (rescaledJGLim T.exps T.coeffs δ_prev m hm 0 (y₀ q)).mulVec v = 0 → v = 0 := by
    intro q
    refine blockLowerTri_ker_eq_zero _ ?_ ?_ ?_
    · intro v hv
      have hker := ((isNondegenPosLaurentRoot_expVec_iff _ _).mp (hu_root q)).2
      apply hker v
      funext i₀
      have hi := hv i₀
      simp only [Matrix.mulVec, dotProduct, logJac, Matrix.of_apply, towerPrefixSys, prefixIdx]
      have heq : ∀ j : Fin n,
          logDerivLaurent (indexedLaurentPoly T.exps (Finset.univ.filter (fun a : Fin (n + k + 1) => a.val ≤ n + m)) (T.coeffs i₀)) j (expVec (u_roots q)) =
          rescaledJGLim T.exps T.coeffs δ_prev m hm 0 (y₀ q) (Fin.castSucc i₀) (Fin.castSucc j) := by
        intro j
        rw [logDerivLaurent_indexedLaurentPoly _ T.exps_inj]
        simp only [rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc, y₀, Fin.init_snoc,
          zero_mul, add_zero]
        refine Finset.sum_nbij (fun a : Fin (n + k + 1) => (⟨a.val, by omega⟩ : Fin (n + 1 + k + 1))) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          have hble : b.val ≤ n + m := (Finset.mem_filter.mp hb).2
          exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hble⟩, Fin.ext rfl⟩
        · intro a _
          simp only [liftBaseCoeffs, liftBaseExps, dif_pos a.isLt, Fin.eta,
            evalLaurentMono_expVec_eq]
      simp_rw [heq]
      exact hi
    · intro i₀
      simp [rescaledJGLim]
    · simp only [rescaledJGLim, Matrix.of_apply, Fin.lastCases_last, y₀, Fin.init_snoc, Fin.snoc_last]
      exact neg_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
  -- Continuity of rescaledJGLim(..., 0)
  have hcont₀ : ∀ q i r, ContinuousAt (fun y => rescaledJGLim T.exps T.coeffs δ_prev m hm 0 y i r) (y₀ q) := by
    intro q i r
    refine Continuous.continuousAt ?_
    unfold rescaledJGLim
    simp only [Matrix.of_apply]
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.lastCases_last]; unfold expDot Fin.init; fun_prop
      · intro r₀; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; unfold expDot Fin.init; fun_prop
    · intro i₀
      refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul]; fun_prop
      · intro r₀; simp only [Fin.lastCases_castSucc, zero_mul, add_zero]; unfold expDot Fin.init; fun_prop
  -- Apply exists_roots_near_of_c1_limit as M → ∞ with radius r = 1/2
  have hpers := exists_roots_near_of_c1_limit (l := Filter.atTop)
    (fun M : ℝ => rescaledGLim T.exps T.coeffs δ_prev m hm (1 / M))
    (fun M : ℝ => rescaledJGLim T.exps T.coeffs δ_prev m hm (1 / M))
    (rescaledGLim T.exps T.coeffs δ_prev m hm 0)
    (rescaledJGLim T.exps T.coeffs δ_prev m hm 0)
    y₀ hy₀_inj hy₀_root hy₀_inv hcont₀ 1 zero_lt_one
    (fun _ => Filter.Eventually.of_forall (fun M y _ => hasFDerivAt_rescaledGLim _ _ _ _ _ _ y))
    (fun q => by
      rw [tendsto_pi_nhds]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [rescaledGLim, Fin.snoc_last]; exact tendsto_const_nhds
      · intro i₀
        simp only [rescaledGLim, Fin.snoc_castSucc, zero_mul, add_zero]
        have h0 : Filter.Tendsto (fun M : ℝ => (1 / M) * liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩ *
            Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init (y₀ q)) + y₀ q (Fin.last n)))
            Filter.atTop (nhds 0) := by
          have hinv : Filter.Tendsto (fun M : ℝ => 1 / M) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop Filter.tendsto_id
          simpa using (hinv.mul_const _).mul_const _
        simpa using tendsto_const_nhds.add h0)
    (fun q ε hε => by
      -- Uniform bound on closedBall (y₀ q) 1
      have hcomp : IsCompact (Metric.closedBall (y₀ q) 1) := isCompact_closedBall _ _
      have hne : (Metric.closedBall (y₀ q) 1).Nonempty := ⟨y₀ q, Metric.mem_closedBall_self zero_le_one⟩
      have hcont_g : Continuous (fun y : Fin (n + 1) → ℝ =>
          Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))) :=
        Real.continuous_exp.comp (((continuous_expDot _).comp (continuous_init n)).add (continuous_apply _))
      obtain ⟨ym, _, hym⟩ := hcomp.exists_isMaxOn hne hcont_g.continuousOn
      set Bg : ℝ := Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init ym) + ym (Fin.last n)) + 1
      set Cmax : ℝ := 1 +
        (∑ i₀ : Fin n, |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩|) *
        (1 + ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)|)
      have hBg_pos : 0 < Bg := by positivity
      have hCmax_pos : 0 < Cmax := by
        have h1 : 0 ≤ ∑ i₀ : Fin n, |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have h2 : 0 ≤ ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        positivity
      filter_upwards [Filter.eventually_ge_atTop (max 1 (Cmax * Bg / ε))] with M hM y hy i r
      have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM)
      have hMB : Cmax * Bg / ε ≤ M := le_trans (le_max_right _ _) hM
      have hinv_le : 1 / M * (Cmax * Bg) ≤ ε := by
        rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
        have := (div_le_iff₀ hε).mp hMB
        linarith
      have hgy : Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) ≤ Bg := by
        have h : Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) ≤
            Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init ym) + ym (Fin.last n)) := hym hy
        have hBg_def : Bg = Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init ym) + ym (Fin.last n)) + 1 := rfl
        linarith only [h, hBg_def]
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ r
        · simp [rescaledJGLim, le_of_lt hε]
        · intro r₀; simp [rescaledJGLim, le_of_lt hε]
      · intro i₀
        have hc_le : |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| ≤
            ∑ a : Fin n, |liftBaseCoeffs T.coeffs a ⟨n + m + 1, by omega⟩| :=
          Finset.single_le_sum (f := fun a : Fin n => |liftBaseCoeffs T.coeffs a ⟨n + m + 1, by omega⟩|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i₀)
        refine Fin.lastCases ?_ ?_ r
        · simp only [rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            zero_mul, sub_zero, abs_mul, abs_of_pos (show 0 < 1 / M by positivity),
            abs_of_pos (Real.exp_pos _)]
          have hcC : |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| ≤ Cmax := by
            have h2 : 0 ≤ ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            nlinarith [abs_nonneg (liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩)]
          calc 1 / M * |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| * _
              ≤ 1 / M * Cmax * Bg := by
                have hm1 : 1 / M * |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| ≤ 1 / M * Cmax :=
                  mul_le_mul_of_nonneg_left hcC (by positivity)
                exact mul_le_mul hm1 hgy (le_of_lt (Real.exp_pos _)) (by positivity)
            _ = 1 / M * (Cmax * Bg) := by ring
            _ ≤ ε := hinv_le
        · intro r₀
          simp only [rescaledJGLim, Matrix.of_apply, Fin.lastCases_castSucc, zero_mul, add_zero,
            add_sub_cancel_left, abs_mul, abs_of_pos (show 0 < 1 / M by positivity),
            abs_of_pos (Real.exp_pos _)]
          have ha_le : |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)| ≤
              ∑ a : Fin n, |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ a : ℝ)| :=
            Finset.single_le_sum (f := fun a : Fin n => |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ a : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ r₀)
          have hca : |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| *
              |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)| ≤ Cmax := by
            have h1 : 0 ≤ ∑ a : Fin n, |liftBaseCoeffs T.coeffs a ⟨n + m + 1, by omega⟩| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            have h2 : 0 ≤ ∑ a : Fin n, |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ a : ℝ)| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            nlinarith [abs_nonneg (liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩),
              abs_nonneg (liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)]
          calc 1 / M * |liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| *
                |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)| *
                Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n))
              = 1 / M * (|liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| *
                |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)|) *
                Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 1, by omega⟩) (Fin.init y) + y (Fin.last n)) := by ring
            _ ≤ 1 / M * Cmax * Bg := by
                have hm1 : 1 / M * (|liftBaseCoeffs T.coeffs i₀ ⟨n + m + 1, by omega⟩| *
                    |(liftBaseExps T.exps ⟨n + m + 1, by omega⟩ r₀ : ℝ)|) ≤ 1 / M * Cmax :=
                  mul_le_mul_of_nonneg_left hca (by positivity)
                exact mul_le_mul hm1 hgy (le_of_lt (Real.exp_pos _)) (by positivity)
            _ = 1 / M * (Cmax * Bg) := by ring
            _ ≤ ε := hinv_le)
    (1 / 2) (by norm_num)
  -- Also require log M > max_q (t₀ q + 2), so t < log M - 1 on closedBall (y₀ q) (1/2)
  set Tmax : ℝ := ∑ q : Fin (R ⟨m, by omega⟩), |t₀ q|
  have hlogM_ev : ∀ᶠ M : ℝ in Filter.atTop, Real.exp (Tmax + 2) < M :=
    Filter.eventually_gt_atTop (Real.exp (Tmax + 2))
  filter_upwards [hpers, hlogM_ev] with M ⟨y_roots, hy_inj, hy_ball, hy_ok⟩ hM_gt
  have hM_pos : 0 < M := lt_trans (Real.exp_pos _) hM_gt
  refine ⟨hM_pos, y_roots, hy_inj, ?_, hy_ok⟩
  intro q
  have hdist : |y_roots q (Fin.last n) - t₀ q| ≤ 1 / 2 := by
    have h1 : ‖y_roots q - y₀ q‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hy_ball q)
    have h2 := (norm_le_pi_norm (y_roots q - y₀ q) (Fin.last n)).trans h1
    simpa [y₀, Fin.snoc_last] using h2
  have htq_le : t₀ q ≤ Tmax :=
    (le_abs_self (t₀ q)).trans
      (Finset.single_le_sum (f := fun a => |t₀ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q))
  have hlog : Tmax + 2 < Real.log M := by
    rw [← Real.exp_lt_exp, Real.exp_log hM_pos]
    exact hM_gt
  linarith [(abs_le.mp hdist).2]

/-- Uniform positivity of `switchPhi` at the next floor `m + 1` as `M = δ_{n+m+1} / δ_lead → ∞`. -/
lemma switchPhi_next_pos_eventually {n k : ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (δ_prev : Fin (n + 1 + k + 1) → ℝ)
    (m : ℕ) (hm1 : m + 1 ≤ k)
    (hδ_lead : 0 < switchLead n k δ_prev m (by omega))
    {Q : ℕ} (u_next : Fin Q → (Fin n → ℝ)) :
    ∀ᶠ M : ℝ in Filter.atTop,
      let δ_new : Fin (n + 1 + k + 1) → ℝ :=
        Function.update δ_prev ⟨n + m + 1, by omega⟩ (M * switchLead n k δ_prev m (by omega))
      ∀ q : Fin Q, 0 < switchPhi exps δ_new (m + 1) hm1 (u_next q) := by
  rw [Filter.eventually_all]
  intro q
  set δ_lead : ℝ := switchLead n k δ_prev m (by omega)
  set e_top : ℝ := Real.exp (expDot (liftBaseExps exps ⟨n + m + 1, by omega⟩) (u_next q))
  have he_top_pos : 0 < e_top := Real.exp_pos _
  set tail_abs : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
      |switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q))|
  have htail_nn : 0 ≤ tail_abs := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  filter_upwards [Filter.eventually_gt_atTop (max 1 (2 * tail_abs / (δ_lead * e_top) + 1))] with M hM
  have hM_pos : 0 < M := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hM)
  have hM_big : 2 * tail_abs / (δ_lead * e_top) < M := by
    have := lt_of_le_of_lt (le_max_right _ _) hM; linarith
  set δ_new : Fin (n + 1 + k + 1) → ℝ := Function.update δ_prev ⟨n + m + 1, by omega⟩ (M * δ_lead)
  have hlead_new : switchLead n k δ_new (m + 1) hm1 = M * δ_lead := by
    unfold switchLead
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hidx : (⟨n + (m + 1), by omega⟩ : Fin (n + 1 + k + 1)) = ⟨n + m + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]; simp [δ_new]
  have hsplit :
      Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + (m + 1)) =
        insert ⟨n + m + 1, by omega⟩
          (Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hnotmem : ⟨n + m + 1, by omega⟩ ∉
      Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m) := by simp
  have hsign_top : switchSign n (n + m + 1) = (-1 : ℝ) ^ (m + 1) := by
    rw [switchSign_hi (by omega)]
    congr 1; omega
  have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have htail_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        switchSign n j.val * δ_new j * Real.exp (expDot (liftBaseExps exps j) (u_next q)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hne : j ≠ ⟨n + m + 1, by omega⟩ := by
      intro h; have hle := (Finset.mem_filter.mp hj).2; have hv := congrArg Fin.val h; simp at hv; omega
    simp [δ_new, Function.update_of_ne hne]
  unfold switchPhi
  rw [hlead_new, hsplit, Finset.sum_insert hnotmem, htail_eq]
  simp only [δ_new, Function.update_self, hsign_top]
  have hval :
      (-1 : ℝ) ^ (m + 1) / (M * δ_lead) *
        ((-1 : ℝ) ^ (m + 1) * (M * δ_lead) * e_top +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
            switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q))) =
      e_top + ((-1 : ℝ) ^ (m + 1) / (M * δ_lead)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
          switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q))) := by
    have hMd : M * δ_lead ≠ 0 := ne_of_gt (mul_pos hM_pos hδ_lead)
    have hsd : (-1 : ℝ) ^ (m + 1) / (M * δ_lead) * ((-1 : ℝ) ^ (m + 1) * (M * δ_lead)) = 1 := by
      rw [div_mul_eq_mul_div, show (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * (M * δ_lead)) =
        ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * (M * δ_lead) by ring, hsq, one_mul, div_self hMd]
    rw [mul_add, ← mul_assoc, hsd, one_mul]
  rw [hval]
  have herr : |((-1 : ℝ) ^ (m + 1) / (M * δ_lead)) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q)))| ≤ e_top / 2 := by
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hM_pos hδ_lead)]
    have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m),
        switchSign n j.val * δ_prev j * Real.exp (expDot (liftBaseExps exps j) (u_next q))| ≤ tail_abs :=
      Finset.abs_sum_le_sum_abs _ _
    have h1 : 1 / (M * δ_lead) * tail_abs ≤ e_top / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos hM_pos hδ_lead)]
      have h2 := (div_lt_iff₀ (mul_pos hδ_lead he_top_pos)).mp hM_big
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans h1
  linarith [(abs_le.mp herr).1]

set_option maxHeartbeats 1600000 in
/-- **Universal Nested Elevator Lift Theorem (Main Dimensional Lifting Theorem)**:
    Every `n`-dimensional nested tower `T : NestedTower n k R` lifts to an `(n + 1)`-dimensional
    nested tower `T' : NestedTower (n + 1) k (liftCounts R)` whose `L`-th floor has
    `∑ l ≤ L, R l` distinct nondegenerate positive roots! -/
theorem NestedTower.elevatorLift {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower n k R) :
    Nonempty (NestedTower (n + 1) k (liftCounts R)) := by
  -- Extract log-coordinates of the base tower's roots for every floor l : Fin (k + 1)
  have hlog_roots : ∀ l : Fin (k + 1),
      ∃ u : Fin (R l) → (Fin n → ℝ),
        Function.Injective u ∧
        ∀ q, IsNondegenPosLaurentRoot (towerPrefixSys T.exps T.coeffs l) (expVec (u q)) := by
    intro l
    obtain ⟨roots, hinj, hok⟩ := T.prefix_roots l
    refine ⟨fun q j => Real.log (roots q j), ?_, ?_⟩
    · intro q₁ q₂ heq
      apply hinj; funext j
      have h1 := (hok q₁).1 j; have h2 := (hok q₂).1 j
      have hj : Real.log (roots q₁ j) = Real.log (roots q₂ j) := congrFun heq j
      rw [← Real.exp_log h1, ← Real.exp_log h2, hj]
    · intro q
      have heq : expVec (fun j => Real.log (roots q j)) = roots q := by
        funext j; exact Real.exp_log ((hok q).1 j)
      rw [heq]; exact hok q
  choose u_base hu_inj hu_root using hlog_roots
  -- Inductive statement over stage m ≤ k:
  -- There exist d, δ agreeing on j ≤ n + m + 1, strictly increasing d on n..n+m+1,
  -- δ_0 > 0, δ_{n+1..n+m+1} > 0, every lifted prefix L ≤ m has liftCounts R L distinct
  -- nondegenerate log-roots with last coord < 0, and if m + 1 ≤ k then switchPhi > 0 on u_base (m + 1).
  suffices hstage : ∀ m : ℕ, (hm : m ≤ k) →
      ∃ (d : Fin (n + 1 + k + 1) → ℕ) (δ : Fin (n + 1 + k + 1) → ℝ),
        (∀ j : Fin (n + 1 + k + 1), j.val ≤ n → d j = 0) ∧
        (∀ j₁ j₂ : Fin (n + 1 + k + 1), n ≤ j₁.val → j₁.val < j₂.val → j₂.val ≤ n + m + 1 → d j₁ < d j₂) ∧
        (0 < δ ⟨0, by omega⟩) ∧
        (∀ j : Fin (n + 1 + k + 1), n < j.val → j.val ≤ n + m + 1 → 0 < δ j) ∧
        (∀ L : Fin (k + 1), L.val ≤ m →
          ∃ x_roots : Fin (liftCounts R L) → (Fin (n + 1) → ℝ),
            Function.Injective x_roots ∧
            (∀ q, x_roots q (Fin.last n) < 0) ∧
            (∀ q, evalLiftedPrefix T.exps T.coeffs d δ L.val (x_roots q) = 0 ∧
              (∀ v, (jacLiftedPrefix T.exps T.coeffs d δ L.val (x_roots q)).mulVec v = 0 → v = 0))) ∧
        (∀ (hm1 : m + 1 ≤ k), ∀ q : Fin (R ⟨m + 1, by omega⟩),
          0 < switchPhi T.exps δ (m + 1) hm1 (u_base ⟨m + 1, by omega⟩ q)) by
    obtain ⟨d, δ, hd0, hd_strict, _, _, hroots, _⟩ := hstage k le_rfl
    have hexp_inj : Function.Injective (liftedExps T.exps d) :=
      liftedExps_injective T.exps T.exps_inj d hd0 (fun j₁ j₂ h1 h2 => hd_strict j₁ j₂ h1 h2 (by omega))
    have hexp_zero : liftedExps T.exps d ⟨0, by omega⟩ = 0 :=
      liftedExps_zero T.exps T.exps_zero d (hd0 ⟨0, by omega⟩ (Nat.zero_le n))
    refine ⟨⟨liftedExps T.exps d, hexp_inj, hexp_zero, liftedCoeffs T.coeffs δ, ?_⟩⟩
    intro L
    obtain ⟨x_roots, hx_inj, _, hx_ok⟩ := hroots L (by omega)
    refine ⟨fun q => expVec (x_roots q), expVec_injective.comp hx_inj, fun q => ?_⟩
    rw [isNondegenPosLaurentRoot_expVec_iff]
    rw [jacLiftedPrefix_eq_logJac T.exps T.coeffs d δ hexp_inj L (x_roots q)]
    have hev := evalLiftedPrefix_eq_towerPrefixSys T.exps T.coeffs d δ hexp_inj L (x_roots q)
    exact ⟨fun i => by simpa using congrFun (hev.trans (hx_ok q).1) i, (hx_ok q).2⟩
  -- Induction on m
  intro m
  induction m with
  | zero =>
    intro hm
    -- Base case m = 0: d_prev = 0, δ_prev = 1, pick M large enough via exists_rescaledGLim_roots + switchPhi_next_pos
    let d_prev : Fin (n + 1 + k + 1) → ℕ := fun _ => 0
    let δ_prev : Fin (n + 1 + k + 1) → ℝ := fun _ => 1
    have hlead0 : switchLead n k δ_prev 0 hm = 1 := by simp [switchLead, δ_prev]
    have hPhi0 : ∀ q : Fin (R ⟨0, Nat.zero_lt_succ k⟩), 0 < switchPhi T.exps δ_prev 0 hm (u_base ⟨0, Nat.zero_lt_succ k⟩ q) := by
      intro q
      rw [switchPhi_zero T.exps T.exps_zero δ_prev (by simp [δ_prev])]
      exact zero_lt_one
    have hres0 := exists_rescaledGLim_roots T δ_prev 0 hm (by rw [hlead0]; exact one_ne_zero)
      (u_base ⟨0, by omega⟩) (hu_inj _) (hu_root _) hPhi0
    have hnext_ev : ∀ᶠ M : ℝ in Filter.atTop,
        ∀ (hm1 : 0 + 1 ≤ k), ∀ q : Fin (R ⟨0 + 1, by omega⟩),
          0 < switchPhi T.exps
            (Function.update δ_prev ⟨n + 0 + 1, by omega⟩ (M * switchLead n k δ_prev 0 hm))
            (0 + 1) hm1 (u_base ⟨0 + 1, by omega⟩ q) := by
      by_cases hk1 : 0 + 1 ≤ k
      · have h := switchPhi_next_pos_eventually T.exps δ_prev 0 hk1 (by rw [hlead0]; exact zero_lt_one)
          (u_base ⟨0 + 1, by omega⟩)
        exact h.mono (fun M hM _ q => hM q)
      · exact Filter.Eventually.of_forall (fun _ hm1 => False.elim (hk1 hm1))
    obtain ⟨M, ⟨hM_pos, y_roots, hy_inj, hy_lt, hy_ok⟩, hnext⟩ := (hres0.and hnext_ev).exists
    -- Set d(n + 1) = 1 (Δ = 1 works directly because d_prev = 0 everywhere!)
    let d : Fin (n + 1 + k + 1) → ℕ := Function.update d_prev ⟨n + 1, by omega⟩ 1
    let δ : Fin (n + 1 + k + 1) → ℝ := Function.update δ_prev ⟨n + 1, by omega⟩ (M * switchLead n k δ_prev 0 hm)
    refine ⟨d, δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ ⟨n + 1, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
      simp [d, d_prev, Function.update_of_ne hne]
    · intro j₁ j₂ h1 h2 h3
      have hj1 : j₁.val = n := by omega
      have hj2 : j₂ = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hne1 : j₁ ≠ ⟨n + 1, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
      rw [hj2]
      simp [d, d_prev, Function.update_of_ne hne1]
    · have hne0 : (⟨0, by omega⟩ : Fin (n + 1 + k + 1)) ≠ ⟨n + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [δ, δ_prev, Function.update_of_ne hne0]
    · intro j h1 h2
      have hj : j = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj]; simp [δ, hlead0, hM_pos]
    · intro L hL
      have hL0 : L = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (by dsimp only; omega)
      rw [hL0]
      -- Note: when d_prev = 0, Δ = 1, rescaledG(..., M, 1) IS IDENTICAL to rescaledGLim(..., 1/M)!
      have hG_eq : ∀ y, rescaledG T.exps T.coeffs d_prev δ_prev 0 hm M (1 : ℝ) y =
          rescaledGLim T.exps T.coeffs δ_prev 0 hm (1 / M) y := by
        intro y; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [rescaledG, rescaledGLim, d_prev, switchPhi]
        · intro i₀; simp [rescaledG, rescaledGLim, d_prev]; ring
      have hJG_eq : ∀ y, rescaledJG T.exps T.coeffs d_prev δ_prev 0 hm M (1 : ℝ) y =
          rescaledJGLim T.exps T.coeffs δ_prev 0 hm (1 / M) y := by
        intro y; ext i r
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ r
          · simp [rescaledJG, rescaledJGLim, d_prev]
          · intro r₀; simp [rescaledJG, rescaledJGLim, d_prev]
        · intro i₀
          refine Fin.lastCases ?_ ?_ r
          · simp [rescaledJG, rescaledJGLim, d_prev]; ring
          · intro r₀; simp [rescaledJG, rescaledJGLim, d_prev]; ring
      let x_of_y : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
        fun y => Fin.snoc (Fin.init y) ((y (Fin.last n) - Real.log M) / (1 : ℝ))
      have hx_of_y_inj : Function.Injective x_of_y := by
        intro y₁ y₂ heq
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have h := congrFun heq (Fin.last n)
          simp only [x_of_y, Fin.snoc_last, div_one] at h; linarith
        · intro i₀
          have h := congrFun heq (Fin.castSucc i₀)
          simpa [x_of_y, Fin.snoc_castSucc, Fin.init] using h
      refine ⟨fun q => x_of_y (y_roots (Fin.cast (liftCounts_zero R) q)),
        hx_of_y_inj.comp (hy_inj.comp (Fin.cast_injective _)), ?_, ?_⟩
      · intro q
        simp only [x_of_y, Fin.snoc_last, div_one]
        linarith [hy_lt (Fin.cast (liftCounts_zero R) q)]
      · intro q
        set q' := Fin.cast (liftCounts_zero R) q
        have hconv := rescaledG_root_to_lifted T.exps T.coeffs d_prev d δ_prev δ 0 hm M hM_pos 1 zero_lt_one
          (fun j hj => by
            have hne : j ≠ ⟨n + 1, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
            simp [d, Function.update_of_ne hne])
          (by simp [d])
          (fun j hj => by
            have hne : j ≠ ⟨n + 1, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
            simp [δ, Function.update_of_ne hne])
          (by simp [δ])
          (by rw [hlead0]; exact one_ne_zero)
          (y_roots q')
          (by rw [Nat.cast_one, hG_eq]; exact (hy_ok q').1)
          (by rw [Nat.cast_one, hJG_eq]; exact (hy_ok q').2)
        simpa [x_of_y, q', Nat.cast_one, div_one] using hconv
    · exact hnext
  | succ m ih =>
    intro hm1
    have hm : m ≤ k := by omega
    obtain ⟨d_prev, δ_prev, hd0_prev, hd_strict_prev, hδ0_prev, hδ_pos_prev, hroots_prev, hPhi_prev⟩ := ih hm
    -- Step 1: Pick M > 0 large enough for:
    --   (a) rescaledGLim(..., 1/M) has R(m+1) distinct nondegenerate roots y_roots with t < log M - 1
    --   (b) if m + 2 ≤ k, switchPhi at floor m + 2 is positive on u_base (m + 2)
    have hlead_pos : 0 < switchLead n k δ_prev (m + 1) hm1 := by
      unfold switchLead
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact hδ_pos_prev ⟨n + (m + 1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hres_M := exists_rescaledGLim_roots T δ_prev (m + 1) hm1 (ne_of_gt hlead_pos)
      (u_base ⟨m + 1, by omega⟩) (hu_inj _) (hu_root _) (hPhi_prev hm1)
    have hnext_ev : ∀ᶠ M : ℝ in Filter.atTop,
        ∀ (hm2 : m + 2 ≤ k), ∀ q : Fin (R ⟨m + 2, by omega⟩),
          0 < switchPhi T.exps
            (Function.update δ_prev ⟨n + (m + 1) + 1, by omega⟩ (M * switchLead n k δ_prev (m + 1) hm1))
            (m + 2) hm2 (u_base ⟨m + 2, by omega⟩ q) := by
      by_cases hk2 : m + 2 ≤ k
      · have h := switchPhi_next_pos_eventually T.exps δ_prev (m + 1) hk2 hlead_pos
          (u_base ⟨m + 2, by omega⟩)
        exact h.mono (fun M hM _ q => hM q)
      · exact Filter.Eventually.of_forall (fun _ hm2 => False.elim (hk2 hm2))
    obtain ⟨M, ⟨hM_pos, y_lim, hylim_inj, hylim_lt, hylim_ok⟩, hnext⟩ := (hres_M.and hnext_ev).exists
    set δ : Fin (n + 1 + k + 1) → ℝ :=
      Function.update δ_prev ⟨n + m + 2, by omega⟩ (M * switchLead n k δ_prev (m + 1) hm1)
    -- Step 2: Get Group 1 roots from previous stage m (all with last coord < 0!)
    obtain ⟨x_prev, hxprev_inj, hxprev_neg, hxprev_ok⟩ := hroots_prev ⟨m, by omega⟩ le_rfl
    -- Choose w_max < 0 upper-bounding all x_prev q (Fin.last n), and radius r1 > 0 so w ≤ w_max / 2 < 0 on balls
    have hw_max_ex : ∃ w_max : ℝ, w_max < 0 ∧ ∀ q, x_prev q (Fin.last n) ≤ w_max := by
      by_cases hne : (Finset.univ : Finset (Fin (liftCounts R ⟨m, by omega⟩))).Nonempty
      · let wm := Finset.univ.sup' hne (fun q => x_prev q (Fin.last n))
        have hwm_neg : wm < 0 := (Finset.sup'_lt_iff hne).mpr (fun q _ => hxprev_neg q)
        exact ⟨wm, hwm_neg, fun q => Finset.le_sup' (fun q => x_prev q (Fin.last n)) (Finset.mem_univ q)⟩
      · refine ⟨-1, by norm_num, fun q => False.elim (hne ⟨q, Finset.mem_univ q⟩)⟩
    obtain ⟨w_max, hwmax_neg, hwmax_le⟩ := hw_max_ex
    set r1 : ℝ := -w_max / 3
    have hr1_pos : 0 < r1 := by dsimp only [r1]; linarith
    -- For any Δ : ℕ, define d_of Δ := Function.update d_prev ⟨n + m + 2, _⟩ (d_prev ⟨n + m + 1, _⟩ + Δ)
    let d_last : ℕ := d_prev ⟨n + m + 1, by omega⟩
    let d_of : ℕ → Fin (n + 1 + k + 1) → ℕ :=
      fun Δ => Function.update d_prev ⟨n + m + 2, by omega⟩ (d_last + Δ)
    -- Step 2A: Group 1 persistence as Δ → ∞!
    -- On closedBall (x_prev q) r1, w ≤ w_max + r1 = (2/3)*w_max < 0, so the new monomial (n+m+2)
    -- and its derivatives decay exponentially to 0 uniformly as Δ → ∞!
    have hgroup1_ev : ∀ᶠ Δ : ℕ in Filter.atTop,
        ∃ x1 : Fin (liftCounts R ⟨m, by omega⟩) → (Fin (n + 1) → ℝ),
          Function.Injective x1 ∧
          (∀ q, x1 q (Fin.last n) ≤ w_max / 2) ∧
          (∀ q, evalLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) (x1 q) = 0 ∧
            (∀ v, (jacLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) (x1 q)).mulVec v = 0 → v = 0)) := by
      have hsplit_m :
          Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + (m + 1) + 1) =
            insert ⟨n + m + 2, by omega⟩
              (Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem_m : ⟨n + m + 2, by omega⟩ ∉
          Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1) := by simp
      have hdiff_eval : ∀ Δ x i,
          evalLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) x i =
          evalLiftedPrefix T.exps T.coeffs d_prev δ_prev m x i +
            liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩ *
              Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x) +
                ((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)) := by
        intro Δ x i
        unfold evalLiftedPrefix
        rw [hsplit_m, Finset.sum_insert hnotmem_m, add_comm]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hle := (Finset.mem_filter.mp hj).2; have hv := congrArg Fin.val h; simp at hv; omega
          have hd_eq : d_of Δ j = d_prev j := Function.update_of_ne hne _ _
          have hδ_eq : δ j = δ_prev j := Function.update_of_ne hne _ _
          have hc_eq : liftedCoeffs T.coeffs δ i j = liftedCoeffs T.coeffs δ_prev i j := by
            refine Fin.lastCases ?_ ?_ i
            · simp [liftedCoeffs, hδ_eq]
            · intro i₀; simp [liftedCoeffs]
          have he_eq : liftedExps T.exps (d_of Δ) j = liftedExps T.exps d_prev j := by
            simp [liftedExps, hd_eq]
          rw [hc_eq, he_eq]
        · congr 2
          have hdot : expDot (liftedExps T.exps (d_of Δ) ⟨n + m + 2, by omega⟩) x =
              expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x) +
                ((d_last + Δ : ℕ) : ℝ) * x (Fin.last n) := by
            have hx_eq : x = Fin.snoc (Fin.init x) (x (Fin.last n)) := (Fin.snoc_init_self x).symm
            conv_lhs => rw [hx_eq]
            rw [liftedExps, expDot_snoc]
            simp [d_of]
          exact hdot
      have hdiff_jac : ∀ Δ x i r,
          jacLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) x i r -
          jacLiftedPrefix T.exps T.coeffs d_prev δ_prev m x i r =
            liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩ *
              (liftedExps T.exps (d_of Δ) ⟨n + m + 2, by omega⟩ r : ℝ) *
              Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x) +
                ((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)) := by
        intro Δ x i r
        unfold jacLiftedPrefix
        simp only [Matrix.of_apply]
        rw [hsplit_m, Finset.sum_insert hnotmem_m]
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
              liftedCoeffs T.coeffs δ i j * (liftedExps T.exps (d_of Δ) j r : ℝ) *
                Real.exp (expDot (liftedExps T.exps (d_of Δ) j) x) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1 + k + 1) => j.val ≤ n + m + 1),
              liftedCoeffs T.coeffs δ_prev i j * (liftedExps T.exps d_prev j r : ℝ) *
                Real.exp (expDot (liftedExps T.exps d_prev j) x) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hle := (Finset.mem_filter.mp hj).2; have hv := congrArg Fin.val h; simp at hv; omega
          have hd_eq : d_of Δ j = d_prev j := Function.update_of_ne hne _ _
          have hδ_eq : δ j = δ_prev j := Function.update_of_ne hne _ _
          have hc_eq : liftedCoeffs T.coeffs δ i j = liftedCoeffs T.coeffs δ_prev i j := by
            refine Fin.lastCases ?_ ?_ i
            · simp [liftedCoeffs, hδ_eq]
            · intro i₀; simp [liftedCoeffs]
          have he_eq : liftedExps T.exps (d_of Δ) j = liftedExps T.exps d_prev j := by
            simp [liftedExps, hd_eq]
          rw [hc_eq, he_eq]
        rw [hsum_eq, add_sub_cancel_right]
        congr 2
        have hx_eq : x = Fin.snoc (Fin.init x) (x (Fin.last n)) := (Fin.snoc_init_self x).symm
        conv_lhs => rw [hx_eq]
        rw [liftedExps, expDot_snoc]
        simp [d_of]
      have hpers1 := exists_roots_near_of_c1_limit
        (fun Δ : ℕ => evalLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1))
        (fun Δ : ℕ => jacLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1))
        (evalLiftedPrefix T.exps T.coeffs d_prev δ_prev m)
        (jacLiftedPrefix T.exps T.coeffs d_prev δ_prev m)
        x_prev hxprev_inj (fun q => (hxprev_ok q).1) (fun q => (hxprev_ok q).2)
        (fun q i r => by
          refine Continuous.continuousAt ?_
          unfold jacLiftedPrefix; simp only [Matrix.of_apply]
          exact continuous_finset_sum _ (fun j _ =>
            continuous_const.mul (Real.continuous_exp.comp (continuous_expDot _))))
        r1 hr1_pos
        (fun _ => Filter.Eventually.of_forall (fun Δ x _ => hasFDerivAt_evalLiftedPrefix _ _ _ _ _ x))
        (fun q => by
          rw [tendsto_pi_nhds]
          intro i
          simp_rw [hdiff_eval _ _ i]
          have hexp0 : Filter.Tendsto (fun Δ : ℕ =>
              liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩ *
                Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init (x_prev q)) +
                  ((d_last + Δ : ℕ) : ℝ) * x_prev q (Fin.last n)))
              Filter.atTop (nhds 0) := by
            have h1 : Filter.Tendsto (fun Δ : ℕ => Real.exp (((d_last + Δ : ℕ) : ℝ) * x_prev q (Fin.last n)))
                Filter.atTop (nhds 0) := tendsto_exp_neg_nat d_last (hxprev_neg q)
            have h2 := h1.const_mul (liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩ *
              Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init (x_prev q))))
            simpa only [mul_zero, Real.exp_add, mul_assoc] using h2
          simpa using tendsto_const_nhds.add hexp0)
        (fun q ε hε => by
          -- Uniform bound on closedBall (x_prev q) r1 where x (Fin.last n) ≤ w_max / 2 < 0
          have hcomp : IsCompact (Metric.closedBall (x_prev q) r1) := isCompact_closedBall _ _
          have hne : (Metric.closedBall (x_prev q) r1).Nonempty := ⟨x_prev q, Metric.mem_closedBall_self (le_of_lt hr1_pos)⟩
          have hcont_b : Continuous (fun x : Fin (n + 1) → ℝ =>
              Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x))) :=
            Real.continuous_exp.comp ((continuous_expDot _).comp (continuous_init n))
          obtain ⟨xm, _, hxm⟩ := hcomp.exists_isMaxOn hne hcont_b.continuousOn
          set Bx : ℝ := Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init xm)) + 1
          set C1 : ℝ := (1 + ∑ i : Fin (n + 1), |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩|) *
            (1 + ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)|) * Bx
          have hC1_pos : 0 < C1 := by
            have h1 : 0 ≤ ∑ i : Fin (n + 1), |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            have h2 : 0 ≤ ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            positivity
          have ht1 := (Metric.tendsto_nhds.mp (tendsto_exp_neg_nat d_last (show w_max / 2 < 0 by linarith)))
            (ε / C1) (div_pos hε hC1_pos)
          have ht2 := (Metric.tendsto_nhds.mp (tendsto_nat_mul_exp_neg d_last (show w_max / 2 < 0 by linarith)))
            (ε / C1) (div_pos hε hC1_pos)
          filter_upwards [ht1, ht2] with Δ hΔ1 hΔ2 x hx i r
          simp only [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))] at hΔ1 hΔ2
          rw [hdiff_jac Δ x i r, Real.exp_add, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hx_last : x (Fin.last n) ≤ w_max / 2 := by
            have hd : |x (Fin.last n) - x_prev q (Fin.last n)| ≤ r1 := by
              have h1 : ‖x - x_prev q‖ ≤ r1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
              exact (norm_le_pi_norm (x - x_prev q) (Fin.last n)).trans h1
            have hle_abs := (abs_le.mp hd).2
            have hr1_eq : r1 = -w_max / 3 := rfl
            linarith [hwmax_le q]
          have hexp_mono : Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)) ≤
              Real.exp (((d_last + Δ : ℕ) : ℝ) * (w_max / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_last (Nat.cast_nonneg _))
          have hbx : Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) ≤ Bx := by
            have h : Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) ≤
                Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init xm)) := hxm hx
            have hBx_def : Bx = Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init xm)) + 1 := rfl
            linarith only [h, hBx_def]
          have hc_le : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| ≤
              1 + ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩| := by
            have := Finset.single_le_sum (f := fun a => |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            linarith
          have h12 : 1 ≤ 1 + ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| := by
            have : 0 ≤ ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            linarith
          refine Fin.lastCases ?_ ?_ r
          · simp only [liftedExps, Fin.snoc_last, d_of, Function.update_self, Int.cast_natCast,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d_last + Δ))]
            have hcBx : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| * Bx ≤ C1 := by
              have h1 : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| ≤
                  (1 + ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩|) *
                  (1 + ∑ r₀ : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)|) := by
                have hpos : 0 ≤ 1 + ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩| := by
                  have : 0 ≤ ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩| :=
                    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                  linarith
                nlinarith
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            calc |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| * ((d_last + Δ : ℕ) : ℝ) *
                  (Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) *
                    Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)))
                = (|liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                    Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x))) *
                  (((d_last + Δ : ℕ) : ℝ) * Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n))) := by ring
              _ ≤ C1 * (((d_last + Δ : ℕ) : ℝ) * Real.exp (((d_last + Δ : ℕ) : ℝ) * (w_max / 2))) := by
                  have hm1 : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                      Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) ≤ C1 :=
                    (mul_le_mul_of_nonneg_left hbx (abs_nonneg _)).trans hcBx
                  have hm2 : ((d_last + Δ : ℕ) : ℝ) * Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)) ≤
                      ((d_last + Δ : ℕ) : ℝ) * Real.exp (((d_last + Δ : ℕ) : ℝ) * (w_max / 2)) :=
                    mul_le_mul_of_nonneg_left hexp_mono (Nat.cast_nonneg _)
                  exact mul_le_mul hm1 hm2 (by positivity) (le_of_lt hC1_pos)
              _ ≤ C1 * (ε / C1) := mul_le_mul_of_nonneg_left (le_of_lt hΔ2) (le_of_lt hC1_pos)
              _ = ε := mul_div_cancel₀ ε (ne_of_gt hC1_pos)
          · intro r₀
            simp only [liftedExps, Fin.snoc_castSucc]
            have ha_le : |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| ≤
                1 + ∑ a : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ a : ℝ)| := by
              have := Finset.single_le_sum (f := fun a => |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ a : ℝ)|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ r₀)
              linarith
            have hcaBx : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| *
                Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) ≤ C1 := by
              have hm1 : |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                  |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| ≤
                  (1 + ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩|) *
                  (1 + ∑ a : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ a : ℝ)|) :=
                mul_le_mul hc_le ha_le (abs_nonneg _) (by
                  have : 0 ≤ ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩| :=
                    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                  linarith)
              exact mul_le_mul hm1 hbx (le_of_lt (Real.exp_pos _)) (by
                have h1 : 0 ≤ ∑ a : Fin (n + 1), |liftedCoeffs T.coeffs δ a ⟨n + m + 2, by omega⟩| :=
                  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                have h2 : 0 ≤ ∑ a : Fin n, |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ a : ℝ)| :=
                  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                positivity)
            calc |liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                  |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| *
                  (Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x)) *
                    Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)))
                = (|liftedCoeffs T.coeffs δ i ⟨n + m + 2, by omega⟩| *
                    |(liftBaseExps T.exps ⟨n + m + 2, by omega⟩ r₀ : ℝ)| *
                    Real.exp (expDot (liftBaseExps T.exps ⟨n + m + 2, by omega⟩) (Fin.init x))) *
                  Real.exp (((d_last + Δ : ℕ) : ℝ) * x (Fin.last n)) := by ring
              _ ≤ C1 * Real.exp (((d_last + Δ : ℕ) : ℝ) * (w_max / 2)) :=
                  mul_le_mul hcaBx hexp_mono (le_of_lt (Real.exp_pos _)) (le_of_lt hC1_pos)
              _ ≤ C1 * (ε / C1) := mul_le_mul_of_nonneg_left (le_of_lt hΔ1) (le_of_lt hC1_pos)
              _ = ε := mul_div_cancel₀ ε (ne_of_gt hC1_pos))
        r1 hr1_pos
      exact hpers1.mono (fun Δ ⟨x1, hx1_inj, hx1_ball, hx1_ok⟩ => ⟨x1, hx1_inj, fun q => by
        have hd : |x1 q (Fin.last n) - x_prev q (Fin.last n)| ≤ r1 := by
          have h1 : ‖x1 q - x_prev q‖ ≤ r1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hx1_ball q)
          exact (norm_le_pi_norm (x1 q - x_prev q) (Fin.last n)).trans h1
        have hr1_eq : r1 = -w_max / 3 := rfl
        linarith [(abs_le.mp hd).2, hwmax_le q], hx1_ok⟩)
    -- Step 2B: Group 2 persistence as Δ → ∞!
    -- From y_lim (roots of rescaledGLim(..., 1/M)) to rescaledG(..., M, Δ), mapped to w = (t - log M)/Δ ∈ (w_max/4, 0)
    have hgroup2_ev : ∀ᶠ Δ : ℕ in Filter.atTop,
        ∃ x2 : Fin (R ⟨m + 1, by omega⟩) → (Fin (n + 1) → ℝ),
          Function.Injective x2 ∧
          (∀ q, w_max / 4 < x2 q (Fin.last n) ∧ x2 q (Fin.last n) < 0) ∧
          (∀ q, evalLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) (x2 q) = 0 ∧
            (∀ v, (jacLiftedPrefix T.exps T.coeffs (d_of Δ) δ (m + 1) (x2 q)).mulVec v = 0 → v = 0)) := by
      have hcont_lim : ∀ q i r,
          ContinuousAt (fun y => rescaledJGLim T.exps T.coeffs δ_prev (m + 1) hm1 (1 / M) y i r) (y_lim q) := by
        intro q i r
        refine Continuous.continuousAt ?_
        unfold rescaledJGLim; simp only [Matrix.of_apply]
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ r
          · simp only [Fin.lastCases_last]; unfold expDot Fin.init; fun_prop
          · intro r₀; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; unfold expDot Fin.init; fun_prop
        · intro i₀
          refine Fin.lastCases ?_ ?_ r
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; unfold expDot Fin.init; fun_prop
          · intro r₀; simp only [Fin.lastCases_castSucc]; unfold expDot Fin.init; fun_prop
      have hpers2 := exists_roots_near_of_c1_limit
        (fun Δ : ℕ => rescaledG T.exps T.coeffs d_prev δ_prev (m + 1) hm1 M (Δ : ℝ))
        (fun Δ : ℕ => rescaledJG T.exps T.coeffs d_prev δ_prev (m + 1) hm1 M (Δ : ℝ))
        (rescaledGLim T.exps T.coeffs δ_prev (m + 1) hm1 (1 / M))
        (rescaledJGLim T.exps T.coeffs δ_prev (m + 1) hm1 (1 / M))
        y_lim hylim_inj (fun q => (hylim_ok q).1) (fun q => (hylim_ok q).2) hcont_lim
        1 zero_lt_one
        (fun _ => by
          filter_upwards [Filter.eventually_ge_atTop 1] with Δ hΔ y _
          exact hasFDerivAt_rescaledG _ _ _ _ _ _ _ _ (Nat.cast_ne_zero.mpr (by omega)) y)
        (fun q => (rescaledG_tendsto_lim T.exps T.coeffs d_prev δ_prev (m + 1) hm1 M hM_pos (y_lim q) 1).1)
        (fun q => (rescaledG_tendsto_lim T.exps T.coeffs d_prev δ_prev (m + 1) hm1 M hM_pos (y_lim q) 1).2)
        (1 / 2) (by norm_num)
      -- Bound |t - log M| ≤ C_low on closedBall (y_lim q) (1/2) for all q
      set C_low : ℝ := (∑ q : Fin (R ⟨m + 1, by omega⟩), |y_lim q (Fin.last n)|) + |Real.log M| + 2
      have hClow_pos : 0 < C_low := by
        have : 0 ≤ ∑ q : Fin (R ⟨m + 1, by omega⟩), |y_lim q (Fin.last n)| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        positivity
      obtain ⟨N_low, hN_low⟩ := exists_nat_gt (4 * C_low / (-w_max) + 1)
      filter_upwards [hpers2, Filter.eventually_ge_atTop (max N_low 1)] with Δ ⟨y2, hy2_inj, hy2_ball, hy2_ok⟩ hΔ
      have hΔpos : 0 < Δ := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hΔ)
      have hΔR_pos : 0 < (Δ : ℝ) := Nat.cast_pos.mpr hΔpos
      let x_of_y : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
        fun y => Fin.snoc (Fin.init y) ((y (Fin.last n) - Real.log M) / (Δ : ℝ))
      have hx_of_y_inj : Function.Injective x_of_y := by
        intro y₁ y₂ heq
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have h := congrFun heq (Fin.last n)
          simp only [x_of_y, Fin.snoc_last] at h
          have hmul := (div_eq_div_iff (ne_of_gt hΔR_pos) (ne_of_gt hΔR_pos)).mp h
          nlinarith
        · intro i₀
          have h := congrFun heq (Fin.castSucc i₀)
          simpa [x_of_y, Fin.snoc_castSucc, Fin.init] using h
      refine ⟨fun q => x_of_y (y2 q), hx_of_y_inj.comp hy2_inj, ?_, ?_⟩
      · intro q
        have hdist : |y2 q (Fin.last n) - y_lim q (Fin.last n)| ≤ 1 / 2 := by
          have h1 : ‖y2 q - y_lim q‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hy2_ball q)
          exact (norm_le_pi_norm (y2 q - y_lim q) (Fin.last n)).trans h1
        have ht_lt : y2 q (Fin.last n) - Real.log M < 0 := by
          linarith [(abs_le.mp hdist).2, hylim_lt q]
        have ht_gt : -C_low < y2 q (Fin.last n) - Real.log M := by
          have hyl : |y_lim q (Fin.last n)| ≤ ∑ a : Fin (R ⟨m + 1, by omega⟩), |y_lim a (Fin.last n)| :=
            Finset.single_le_sum (f := fun a => |y_lim a (Fin.last n)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
          have h1 := (abs_le.mp hdist).1
          have h2 := neg_abs_le (y_lim q (Fin.last n))
          have h3 := le_abs_self (Real.log M)
          linarith
        simp only [x_of_y, Fin.snoc_last]
        constructor
        · rw [lt_div_iff₀ hΔR_pos]
          have hNle : (N_low : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hΔ)
          have h4 : 4 * C_low / (-w_max) < (Δ : ℝ) := by linarith
          have h5 := (div_lt_iff₀ (show 0 < -w_max by linarith)).mp h4
          linarith
        · exact div_neg_of_neg_of_pos ht_lt hΔR_pos
      · intro q
        have hconv := rescaledG_root_to_lifted T.exps T.coeffs d_prev (d_of Δ) δ_prev δ (m + 1) hm1 M hM_pos Δ hΔpos
          (fun j hj => by
            have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
            simp [d_of, Function.update_of_ne hne])
          (by
            have hidx : (⟨n + (m + 1) + 1, by omega⟩ : Fin (n + 1 + k + 1)) = ⟨n + m + 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; simp only [d_of, Function.update_self, d_last, Nat.succ_ne_zero, ↓reduceIte]
            exact congrArg (· + Δ) (congrArg d_prev (Fin.ext (by dsimp only; omega))))
          (fun j hj => by
            have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
            simp [δ, Function.update_of_ne hne])
          (by
            have hidx : (⟨n + (m + 1) + 1, by omega⟩ : Fin (n + 1 + k + 1)) = ⟨n + m + 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; simp [δ])
          (ne_of_gt hlead_pos)
          (y2 q) (hy2_ok q).1 (hy2_ok q).2
        simpa [x_of_y] using hconv
    -- Step 3: Pick ONE Δ ≥ 1 satisfying BOTH Group 1 and Group 2 simultaneously!
    obtain ⟨Δ, ⟨x1, hx1_inj, hx1_le, hx1_ok⟩, ⟨x2, hx2_inj, hx2_rng, hx2_ok⟩, hΔ1⟩ :=
      (hgroup1_ev.and (hgroup2_ev.and (Filter.eventually_ge_atTop 1))).exists
    set d : Fin (n + 1 + k + 1) → ℕ := d_of Δ
    refine ⟨d, δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
      rw [show d j = d_prev j from Function.update_of_ne hne _ _]
      exact hd0_prev j hj
    · intro j₁ j₂ h1 h2 h3
      by_cases hj2 : j₂.val ≤ n + m + 1
      · have hne1 : j₁ ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
        have hne2 : j₂ ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
        rw [show d j₁ = d_prev j₁ from Function.update_of_ne hne1 _ _,
            show d j₂ = d_prev j₂ from Function.update_of_ne hne2 _ _]
        exact hd_strict_prev j₁ j₂ h1 h2 hj2
      · have hj2_eq : j₂ = ⟨n + m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hne1 : j₁ ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
        rw [hj2_eq, show d j₁ = d_prev j₁ from Function.update_of_ne hne1 _ _]
        simp only [d, d_of, Function.update_self, d_last]
        by_cases hlt : j₁.val < n + m + 1
        · have := hd_strict_prev j₁ ⟨n + m + 1, by omega⟩ h1 hlt le_rfl; omega
        · have hj1_eq : j₁ = ⟨n + m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj1_eq]; omega
    · have hne0 : (⟨0, by omega⟩ : Fin (n + 1 + k + 1)) ≠ ⟨n + m + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      rw [show δ ⟨0, by omega⟩ = δ_prev ⟨0, by omega⟩ from Function.update_of_ne hne0 _ _]
      exact hδ0_prev
    · intro j h1 h2
      by_cases hlt : j.val ≤ n + m + 1
      · have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
        rw [show δ j = δ_prev j from Function.update_of_ne hne _ _]
        exact hδ_pos_prev j h1 hlt
      · have hj_eq : j = ⟨n + m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq]; simp only [δ, Function.update_self]; exact mul_pos hM_pos hlead_pos
    · -- Roots for ALL L ≤ m + 1!
      intro L hL
      by_cases hLm : L.val ≤ m
      · -- Floor L ≤ m: identical to previous stage because d and δ only changed at n + m + 2 > n + L + 1!
        obtain ⟨xL, hxL_inj, hxL_neg, hxL_ok⟩ := hroots_prev L hLm
        refine ⟨xL, hxL_inj, hxL_neg, fun q => ?_⟩
        have hev_eq : evalLiftedPrefix T.exps T.coeffs d δ L.val (xL q) =
            evalLiftedPrefix T.exps T.coeffs d_prev δ_prev L.val (xL q) := by
          funext i; unfold evalLiftedPrefix
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hle := (Finset.mem_filter.mp hj).2; have hv := congrArg Fin.val h; simp at hv; omega
          have hd_eq : d j = d_prev j := Function.update_of_ne hne _ _
          have hδ_eq : δ j = δ_prev j := Function.update_of_ne hne _ _
          have hc_eq : liftedCoeffs T.coeffs δ i j = liftedCoeffs T.coeffs δ_prev i j := by
            refine Fin.lastCases (by simp [liftedCoeffs, hδ_eq]) (fun _ => by simp [liftedCoeffs]) i
          rw [hc_eq, show liftedExps T.exps d j = liftedExps T.exps d_prev j by simp [liftedExps, hd_eq]]
        have hjac_eq : jacLiftedPrefix T.exps T.coeffs d δ L.val (xL q) =
            jacLiftedPrefix T.exps T.coeffs d_prev δ_prev L.val (xL q) := by
          ext i r; unfold jacLiftedPrefix; simp only [Matrix.of_apply]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hne : j ≠ ⟨n + m + 2, by omega⟩ := fun h => by have hle := (Finset.mem_filter.mp hj).2; have hv := congrArg Fin.val h; simp at hv; omega
          have hd_eq : d j = d_prev j := Function.update_of_ne hne _ _
          have hδ_eq : δ j = δ_prev j := Function.update_of_ne hne _ _
          have hc_eq : liftedCoeffs T.coeffs δ i j = liftedCoeffs T.coeffs δ_prev i j := by
            refine Fin.lastCases (by simp [liftedCoeffs, hδ_eq]) (fun _ => by simp [liftedCoeffs]) i
          rw [hc_eq, show liftedExps T.exps d j = liftedExps T.exps d_prev j by simp [liftedExps, hd_eq]]
        rw [hev_eq, hjac_eq]; exact hxL_ok q
      · -- Floor L = m + 1: combine disjoint Group 1 (w ≤ w_max/2) and Group 2 (w ∈ (w_max/4, 0))!
        have hLeq : L = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hLeq]
        have hcard := liftCounts_succ R m hm1
        let combine : Fin (liftCounts R ⟨m, by omega⟩ + R ⟨m + 1, by omega⟩) → (Fin (n + 1) → ℝ) :=
          Fin.addCases x1 x2
        have hcomb_inj : Function.Injective combine := by
          intro a b
          refine Fin.addCases ?_ ?_ a
          · intro a1
            refine Fin.addCases ?_ ?_ b
            · intro b1 hab
              simp only [combine, Fin.addCases_left] at hab
              rw [hx1_inj hab]
            · intro b2 hab
              simp only [combine, Fin.addCases_left, Fin.addCases_right] at hab
              exfalso
              have h1 := hx1_le a1
              have h2 := (hx2_rng b2).1
              have hlast := congrFun hab (Fin.last n)
              linarith only [h1, h2, hlast, hwmax_neg]
          · intro a2
            refine Fin.addCases ?_ ?_ b
            · intro b1 hab
              simp only [combine, Fin.addCases_left, Fin.addCases_right] at hab
              exfalso
              have h1 := hx1_le b1
              have h2 := (hx2_rng a2).1
              have hlast := congrFun hab (Fin.last n)
              linarith only [h1, h2, hlast, hwmax_neg]
            · intro b2 hab
              simp only [combine, Fin.addCases_right] at hab
              rw [hx2_inj hab]
        have hcomb_neg : ∀ i, combine i (Fin.last n) < 0 := by
          intro i
          refine Fin.addCases ?_ ?_ i
          · intro a1; simp only [combine, Fin.addCases_left]; linarith only [hx1_le a1, hwmax_neg]
          · intro a2; simp only [combine, Fin.addCases_right]; exact (hx2_rng a2).2
        have hcomb_ok : ∀ i,
            evalLiftedPrefix T.exps T.coeffs d δ (m + 1) (combine i) = 0 ∧
            (∀ v, (jacLiftedPrefix T.exps T.coeffs d δ (m + 1) (combine i)).mulVec v = 0 → v = 0) := by
          intro i
          refine Fin.addCases ?_ ?_ i
          · intro a1; simp only [combine, Fin.addCases_left]; exact hx1_ok a1
          · intro a2; simp only [combine, Fin.addCases_right]; exact hx2_ok a2
        refine ⟨fun q => combine (Fin.cast hcard q),
          hcomb_inj.comp (Fin.cast_injective _),
          fun q => hcomb_neg (Fin.cast hcard q),
          fun q => hcomb_ok (Fin.cast hcard q)⟩
    · exact hnext

/-! ## Section 6: Iterated Elevator Lift, Persistence Tail & All-`k` Asymptotic Dominance -/

/-- Iterate `liftCounts` `m` times. -/
def iterLiftCounts {k : ℕ} (m : ℕ) (R : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ :=
  Nat.rec R (fun _ acc => liftCounts acc) m

lemma iterLiftCounts_zero {k : ℕ} (R : Fin (k + 1) → ℕ) :
    iterLiftCounts 0 R = R := rfl

lemma iterLiftCounts_succ {k : ℕ} (m : ℕ) (R : Fin (k + 1) → ℕ) :
    iterLiftCounts (m + 1) R = liftCounts (iterLiftCounts m R) := rfl

/-- Iterated Elevator Lift into dimension `n + m` for any `m : ℕ`. -/
theorem NestedTower.iteratedLift {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (T : NestedTower n k R) (m : ℕ) :
    Nonempty (NestedTower (n + m) k (iterLiftCounts m R)) := by
  induction m with
  | zero => exact ⟨T⟩
  | succ m ih =>
    obtain ⟨Tm⟩ := ih
    exact Tm.elevatorLift

/-- Exact Pascal binomial expansion of `iterLiftCounts`:
    lifting `m ≥ 1` times from `R` gives `∑ j ≤ L, Nat.choose (m - 1 + L - j) (L - j) * R j`. -/
lemma liftCounts_add {k : ℕ} (R₁ R₂ : Fin (k + 1) → ℕ) (L : Fin (k + 1)) :
    liftCounts (fun l => R₁ l + R₂ l) L = liftCounts R₁ L + liftCounts R₂ L := by
  unfold liftCounts
  exact Finset.sum_add_distrib

lemma liftCounts_mono {k : ℕ} {R₁ R₂ : Fin (k + 1) → ℕ} (h : ∀ l, R₁ l ≤ R₂ l) (L : Fin (k + 1)) :
    liftCounts R₁ L ≤ liftCounts R₂ L :=
  Finset.sum_le_sum (fun l _ => h l)

lemma iterLiftCounts_mono {k : ℕ} (m : ℕ) {R₁ R₂ : Fin (k + 1) → ℕ}
    (h : ∀ l, R₁ l ≤ R₂ l) (L : Fin (k + 1)) :
    iterLiftCounts m R₁ L ≤ iterLiftCounts m R₂ L := by
  induction m generalizing L with
  | zero => exact h L
  | succ m ih => exact liftCounts_mono ih L

/-- Hockey-stick identity for `liftCounts` applied to `l ↦ Nat.choose (n + l) n`:
    `liftCounts (fun l => Nat.choose (n + l) n) L = Nat.choose (n + 1 + L) (n + 1)`. -/
lemma liftCounts_choose (n k : ℕ) (L : Fin (k + 1)) :
    liftCounts (fun l : Fin (k + 1) => Nat.choose (n + l.val) n) L =
      Nat.choose (n + 1 + L.val) (n + 1) := by
  rcases L with ⟨v, hv⟩
  induction v with
  | zero =>
    rw [liftCounts_zero]; simp
  | succ v ih =>
    rw [liftCounts_succ _ v (by omega), ih (by omega)]
    have h1 : n + 1 + (v + 1) = (n + 1 + v) + 1 := by omega
    have h2 : n + (v + 1) = n + 1 + v := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

lemma iterLiftCounts_choose (n k m : ℕ) (L : Fin (k + 1)) :
    iterLiftCounts m (fun l : Fin (k + 1) => Nat.choose (n + l.val) n) L =
      Nat.choose (n + m + L.val) (n + m) := by
  induction m generalizing L with
  | zero => simp [iterLiftCounts_zero]
  | succ m ih =>
    rw [iterLiftCounts_succ]
    have heq : iterLiftCounts m (fun l : Fin (k + 1) => Nat.choose (n + l.val) n) =
        fun l : Fin (k + 1) => Nat.choose (n + m + l.val) (n + m) := funext ih
    rw [heq, liftCounts_choose]
    have h1 : n + m + 1 = n + (m + 1) := by omega
    rw [h1]

/-- **Persistence Append**: Any `NestedTower n k R` can be extended by one fresh monomial
    (with tiny coefficient) to a `NestedTower n (k + 1) (Fin.snoc R (R ⟨k, _⟩))`, keeping
    at least `R k` nondegenerate positive roots on the new floor. -/
theorem NestedTower.appendPersistence {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (hn : 0 < n) (T : NestedTower n k R) :
    Nonempty (NestedTower n (k + 1) (Fin.snoc R (R ⟨k, Nat.lt_succ_self k⟩))) := by
  -- Pick a fresh exponent α_new ∉ range T.exps (e.g. coordinate 0 strictly larger than max over T.exps)
  let M_exp : ℤ := (∑ j : Fin (n + k + 1), |T.exps j ⟨0, hn⟩|) + 1
  let α_new : Fin n → ℤ := fun i => if i.val = 0 then M_exp else 0
  have hα_fresh : ∀ j : Fin (n + k + 1), T.exps j ≠ α_new := by
    intro j heq
    have h0 := congrFun heq ⟨0, hn⟩
    simp only [α_new, ↓reduceIte] at h0
    have hle : T.exps j ⟨0, hn⟩ ≤ ∑ a : Fin (n + k + 1), |T.exps a ⟨0, hn⟩| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun a : Fin (n + k + 1) => |T.exps a ⟨0, hn⟩|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    linarith
  let exps' : Fin (n + (k + 1) + 1) → (Fin n → ℤ) :=
    fun j => if h : j.val < n + k + 1 then T.exps ⟨j.val, h⟩ else α_new
  have hexp'_inj : Function.Injective exps' := by
    intro a b hab
    by_cases ha : a.val < n + k + 1
    · by_cases hb : b.val < n + k + 1
      · simp only [exps', dif_pos ha, dif_pos hb] at hab
        have hfin : (⟨a.val, ha⟩ : Fin (n + k + 1)) = ⟨b.val, hb⟩ := T.exps_inj hab
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      · simp only [exps', dif_pos ha, dif_neg hb] at hab
        exact False.elim (hα_fresh ⟨a.val, ha⟩ hab)
    · by_cases hb : b.val < n + k + 1
      · simp only [exps', dif_neg ha, dif_pos hb] at hab
        exact False.elim (hα_fresh ⟨b.val, hb⟩ hab.symm)
      · exact Fin.ext (by omega)
  have hexp'_zero : exps' ⟨0, by omega⟩ = 0 := by
    simp only [exps', dif_pos (show 0 < n + k + 1 by omega)]
    exact T.exps_zero
  -- Set coeff of new monomial to 0! Wait: coeff = 0 is ALREADY a valid LaurentSystem whose
  -- support is a subset of {exps' 0, ..., exps' (n + k + 1)} with IDENTICAL evaluation and roots!
  let coeffs' : Fin n → Fin (n + (k + 1) + 1) → ℝ :=
    fun i j => if h : j.val < n + k + 1 then T.coeffs i ⟨j.val, h⟩ else 0
  refine ⟨⟨exps', hexp'_inj, hexp'_zero, coeffs', ?_⟩⟩
  intro L
  by_cases hLk : L.val ≤ k
  · obtain ⟨roots, hinj, hok⟩ := T.prefix_roots ⟨L.val, by omega⟩
    have hfin : Fin.snoc (α := fun _ => ℕ) R (R ⟨k, Nat.lt_succ_self k⟩) L = R ⟨L.val, by omega⟩ := by
      have hL : L = Fin.castSucc ⟨L.val, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [hL]
      rw [Fin.snoc_castSucc]
    refine ⟨fun q => roots (Fin.cast hfin q), hinj.comp (Fin.cast_injective _), fun q => ?_⟩
    set r0 := roots (Fin.cast hfin q)
    have hr := hok (Fin.cast hfin q)
    have hev : ∀ i, evalLaurent (towerPrefixSys exps' coeffs' L i) r0 =
        evalLaurent (towerPrefixSys T.exps T.coeffs ⟨L.val, by omega⟩ i) r0 := by
      intro i; unfold towerPrefixSys prefixIdx
      rw [evalLaurent_indexedLaurentPoly _ hexp'_inj, evalLaurent_indexedLaurentPoly _ T.exps_inj]
      refine (Finset.sum_nbij (fun j : Fin (n + k + 1) => (⟨j.val, by omega⟩ : Fin (n + (k + 1) + 1))) ?_ ?_ ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb
        have hle1 : b.val ≤ n + L.val := (Finset.mem_filter.mp hb).2
        have hlt1 : b.val < n + k + 1 := by omega
        exact ⟨⟨b.val, hlt1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩, Fin.ext rfl⟩
      · intro j _; simp only [coeffs', exps', dif_pos j.isLt, Fin.eta]
    have hld : ∀ i r, logDerivLaurent (towerPrefixSys exps' coeffs' L i) r r0 =
        logDerivLaurent (towerPrefixSys T.exps T.coeffs ⟨L.val, by omega⟩ i) r r0 := by
      intro i r; unfold towerPrefixSys prefixIdx
      rw [logDerivLaurent_indexedLaurentPoly _ hexp'_inj, logDerivLaurent_indexedLaurentPoly _ T.exps_inj]
      refine (Finset.sum_nbij (fun j : Fin (n + k + 1) => (⟨j.val, by omega⟩ : Fin (n + (k + 1) + 1))) ?_ ?_ ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb
        have hle1 : b.val ≤ n + L.val := (Finset.mem_filter.mp hb).2
        have hlt1 : b.val < n + k + 1 := by omega
        exact ⟨⟨b.val, hlt1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩, Fin.ext rfl⟩
      · intro j _; simp only [coeffs', exps', dif_pos j.isLt, Fin.eta]
    exact ⟨hr.1, fun i => by rw [hev i]; exact hr.2.1 i,
      fun v hv => hr.2.2 v (fun i => by
        have hi : ∑ j : Fin n, logDerivLaurent (towerPrefixSys exps' coeffs' L i) j r0 * v j = 0 := hv i
        simp_rw [hld i] at hi
        exact hi)⟩
  · -- L = k + 1: the extra term has coeff = 0, so evaluation & logDeriv equal floor k identically!
    have hLeq : L = Fin.last (k + 1) := Fin.ext (by simp; omega)
    subst hLeq
    obtain ⟨roots, hinj, hok⟩ := T.prefix_roots ⟨k, Nat.lt_succ_self k⟩
    have hlast_snoc : Fin.snoc (α := fun _ => ℕ) R (R ⟨k, Nat.lt_succ_self k⟩) (Fin.last (k + 1)) =
        R ⟨k, Nat.lt_succ_self k⟩ := Fin.snoc_last _ _
    refine ⟨fun q => roots (Fin.cast hlast_snoc q), hinj.comp (Fin.cast_injective _), fun q => ?_⟩
    set r0 := roots (Fin.cast hlast_snoc q)
    have hr := hok (Fin.cast hlast_snoc q)
    have hsplit : prefixIdx n (k + 1) (k + 1) =
        insert ⟨n + k + 1, by omega⟩ (Finset.univ.filter (fun j : Fin (n + (k + 1) + 1) => j.val < n + k + 1)) := by
      ext j; simp only [prefixIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnm : ⟨n + k + 1, by omega⟩ ∉ Finset.univ.filter (fun j : Fin (n + (k + 1) + 1) => j.val < n + k + 1) := by simp
    have hev : ∀ i, evalLaurent (towerPrefixSys exps' coeffs' (Fin.last (k + 1)) i) r0 =
        evalLaurent (towerPrefixSys T.exps T.coeffs ⟨k, Nat.lt_succ_self k⟩ i) r0 := by
      intro i; unfold towerPrefixSys
      rw [evalLaurent_indexedLaurentPoly _ hexp'_inj, evalLaurent_indexedLaurentPoly _ T.exps_inj]
      simp only [Fin.val_last, hsplit, Finset.sum_insert hnm, coeffs', dif_neg (lt_irrefl _), zero_mul, zero_add]
      refine (Finset.sum_nbij (fun j : Fin (n + k + 1) => (⟨j.val, by omega⟩ : Fin (n + (k + 1) + 1))) ?_ ?_ ?_ ?_).symm
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; have hlt := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.ext rfl⟩
      · intro j _; simp only [exps', dif_pos j.isLt, Fin.eta]
    have hld : ∀ i r, logDerivLaurent (towerPrefixSys exps' coeffs' (Fin.last (k + 1)) i) r r0 =
        logDerivLaurent (towerPrefixSys T.exps T.coeffs ⟨k, Nat.lt_succ_self k⟩ i) r r0 := by
      intro i r; unfold towerPrefixSys
      rw [logDerivLaurent_indexedLaurentPoly _ hexp'_inj, logDerivLaurent_indexedLaurentPoly _ T.exps_inj]
      simp only [Fin.val_last, hsplit, Finset.sum_insert hnm, coeffs', dif_neg (lt_irrefl _), zero_mul, zero_add]
      refine (Finset.sum_nbij (fun j : Fin (n + k + 1) => (⟨j.val, by omega⟩ : Fin (n + (k + 1) + 1))) ?_ ?_ ?_ ?_).symm
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; have hlt := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.ext rfl⟩
      · intro j _; simp only [exps', dif_pos j.isLt, Fin.eta]
    exact ⟨hr.1, fun i => by rw [hev i]; exact hr.2.1 i,
      fun v hv => hr.2.2 v (fun i => by
        have hi : ∑ j : Fin n, logDerivLaurent (towerPrefixSys exps' coeffs' (Fin.last (k + 1)) i) j r0 * v j = 0 := hv i
        simp_rw [hld i] at hi
        exact hi)⟩

/-- Iterate `appendPersistence` `d` times to extend a tower from `k` to `k + d`. -/
def extendCountsConst {k : ℕ} (R : Fin (k + 1) → ℕ) (d : ℕ) : Fin (k + d + 1) → ℕ :=
  fun l => if h : l.val ≤ k then R ⟨l.val, by omega⟩ else R ⟨k, Nat.lt_succ_self k⟩

theorem NestedTower.appendPersistenceMany {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (hn : 0 < n) (T : NestedTower n k R) (d : ℕ) :
    Nonempty (NestedTower n (k + d) (extendCountsConst R d)) := by
  induction d with
  | zero =>
    have heq : extendCountsConst R 0 = R := by
      funext l; simp only [extendCountsConst, dif_pos (show l.val ≤ k by omega), Fin.eta]
    rw [heq]; exact ⟨T⟩
  | succ d ih =>
    obtain ⟨Td⟩ := ih
    obtain ⟨Td1⟩ := Td.appendPersistence hn
    have heq : Fin.snoc (extendCountsConst R d) (extendCountsConst R d ⟨k + d, Nat.lt_succ_self _⟩) =
        extendCountsConst R (d + 1) := by
      funext l
      refine Fin.lastCases ?_ ?_ l
      · simp only [Fin.snoc_last, extendCountsConst, Fin.val_last]
        split_ifs with h1 h2
        · omega
        · have hd0 : d = 0 := by omega
          subst hd0; rfl
        · omega
        · rfl
      · intro l₀
        simp only [Fin.snoc_castSucc, extendCountsConst, Fin.val_castSucc]
    rw [heq] at Td1
    exact ⟨Td1⟩

/-- Exact formula for `iterLiftCounts m` on the Dirac delta `δ_j` at index `j`:
    for `m ≥ 1` and `j ≤ L`, lifting `m` times yields `Nat.choose (m - 1 + (L - j)) (L - j)`. -/
lemma iterLiftCounts_dirac {k : ℕ} (j : Fin (k + 1)) (m : ℕ) (hm : 1 ≤ m) (L : Fin (k + 1)) :
    iterLiftCounts m (fun l : Fin (k + 1) => if l = j then 1 else 0) L =
      if j.val ≤ L.val then Nat.choose (m - 1 + (L.val - j.val)) (L.val - j.val) else 0 := by
  induction m generalizing L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [iterLiftCounts_succ, iterLiftCounts_zero]
      unfold liftCounts
      by_cases hle : j.val ≤ L.val
      · rw [if_pos hle]
        have hmem : j ∈ Finset.univ.filter (fun l : Fin (k + 1) => l.val ≤ L.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        rw [Finset.sum_eq_single j (fun b _ hne => if_neg hne) (fun h => False.elim (h hmem)), if_pos rfl]
        simp
      · rw [if_neg hle]
        refine Finset.sum_eq_zero (fun l hl => ?_)
        have h1 := (Finset.mem_filter.mp hl).2
        exact if_neg (fun heq => by subst heq; exact hle h1)
    | succ m =>
      rw [iterLiftCounts_succ]
      have hih : iterLiftCounts (m + 1) (fun l : Fin (k + 1) => if l = j then 1 else 0) =
          fun l : Fin (k + 1) => if j.val ≤ l.val then Nat.choose (m + (l.val - j.val)) (l.val - j.val) else 0 := by
        funext l; simpa using ih (Nat.succ_le_succ (Nat.zero_le m)) l
      rw [hih]
      rcases L with ⟨v, hv⟩
      induction v with
      | zero =>
        rw [liftCounts_zero]
        by_cases hj0 : j.val ≤ 0
        · simp [hj0]
        · simp [hj0]
      | succ v ihv =>
        rw [liftCounts_succ _ v (by omega), ihv (by omega)]
        by_cases hj : j.val ≤ v
        · have hj1 : j.val ≤ v + 1 := by omega
          simp only [hj, hj1, ↓reduceIte, Nat.add_sub_cancel]
          have hsub : v + 1 - j.val = (v - j.val) + 1 := by omega
          have h1 : m + 1 + ((v - j.val) + 1) = (m + (v - j.val) + 1) + 1 := by omega
          have h2 : m + 1 + (v - j.val) = m + (v - j.val) + 1 := by omega
          have h3 : m + ((v - j.val) + 1) = m + (v - j.val) + 1 := by omega
          rw [hsub, h1, h2, h3]
          exact (Nat.choose_succ_succ (m + (v - j.val) + 1) (v - j.val)).symm
        · by_cases hj1 : j.val ≤ v + 1
          · have hjeq : j.val = v + 1 := by omega
            simp [hj, hj1, hjeq]
          · simp [hj, hj1]

/-- Linear decomposition of `iterLiftCounts m R` into Dirac deltas for `m ≥ 1`. -/
lemma iterLiftCounts_eq_sum {k : ℕ} (m : ℕ) (hm : 1 ≤ m) (R : Fin (k + 1) → ℕ) (L : Fin (k + 1)) :
    iterLiftCounts m R L =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ L.val),
        R j * Nat.choose (m - 1 + (L.val - j.val)) (L.val - j.val) := by
  have hlin : ∀ (r : ℕ) (f : Fin (k + 1) → ℕ) (c : ℕ) (L' : Fin (k + 1)),
      iterLiftCounts r (fun l => c * f l) L' = c * iterLiftCounts r f L' := by
    intro r f c
    induction r with
    | zero => intro _; rfl
    | succ r ihr =>
      intro L'
      rw [iterLiftCounts_succ, iterLiftCounts_succ]
      unfold liftCounts
      simp_rw [ihr, ← Finset.mul_sum]
  have hzero_lift : ∀ (r : ℕ) (L' : Fin (k + 1)), iterLiftCounts r (fun _ => 0) L' = 0 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ihr =>
      intro L'
      rw [iterLiftCounts_succ]
      unfold liftCounts
      exact Finset.sum_eq_zero (fun l _ => ihr l)
  have hadd : ∀ (r : ℕ) (f₁ f₂ : Fin (k + 1) → ℕ) (L' : Fin (k + 1)),
      iterLiftCounts r (fun l => f₁ l + f₂ l) L' = iterLiftCounts r f₁ L' + iterLiftCounts r f₂ L' := by
    intro r f₁ f₂
    induction r with
    | zero => intro _; rfl
    | succ r ihr =>
      intro L'
      rw [iterLiftCounts_succ, iterLiftCounts_succ, iterLiftCounts_succ]
      have heq : iterLiftCounts r (fun l => f₁ l + f₂ l) = fun l => iterLiftCounts r f₁ l + iterLiftCounts r f₂ l :=
        funext ihr
      rw [heq]
      exact liftCounts_add _ _ L'
  have hsum : ∀ (S : Finset (Fin (k + 1))) (g : Fin (k + 1) → Fin (k + 1) → ℕ),
      iterLiftCounts m (fun l => ∑ a ∈ S, g a l) L = ∑ a ∈ S, iterLiftCounts m (g a) L := by
    intro S g
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero_lift m L
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      rw [hadd m, ih]
  have hdecomp : R = fun l => ∑ j : Fin (k + 1), R j * (if l = j then 1 else 0) := by
    funext l
    rw [Finset.sum_eq_single l (fun j _ hne => by simp [hne.symm]) (fun h => False.elim (h (Finset.mem_univ l)))]
    simp
  conv_lhs => rw [hdecomp]
  rw [hsum]
  simp_rw [hlin m, iterLiftCounts_dirac _ m hm L, mul_ite, mul_zero]
  rw [Finset.sum_filter]

/-- **All-`k` Asymptotic Dominance Theorem over Bihan (`arXiv:2612.02674`)**:
    Given ANY 2D nested tower with prefix counts `(1, 3, 7)` (codimension `k = 2`), for EVERY
    fixed `k ≥ 2`, there exists `N₀` such that for ALL `n ≥ N₀`:
    `∃ R > Nat.choose (n + k) n, AttainsFewnomialBound n k R`!
    Proof: extend the `(1, 3, 7)` tower to codimension `k` by `appendPersistenceMany` (giving
    floor counts `1, 3, 7, 7, ..., 7`), then lift `m = n - 2` times; the excess over
    `Nat.choose (n + k) n` is `Nat.choose (n + k - 5) (k - 2) - O(n^(k - 3)) > 0` for large `n`! -/
theorem eventually_beats_bihan_of_tower22
    (T22 : NestedTower 2 2 ![1, 3, 7])
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ R : ℕ, Nat.choose (n + k) n < R ∧ AttainsFewnomialBound n k R := by
  -- Extend T22 from codimension 2 to codimension k = 2 + (k - 2)
  obtain ⟨Tk⟩ := T22.appendPersistenceMany (by norm_num) (k - 2)
  have hk_eq : 2 + (k - 2) = k := by omega
  -- Lift Tk into dimension 2 + m = n for any n ≥ 3
  -- Compare iterLiftCounts m (extendCountsConst ![1,3,7] (k-2)) ⟨k, _⟩ vs Nat.choose (2 + m + k) (2 + m)
  -- Key: at j = 0,1 they agree (1, 3); at j = 2 ours has +1 excess (7 vs 6); at j ≥ 3 ours has 7 vs C(j+2,2).
  -- Sum over j ≥ 3 of C(j+2, 2) * C(m - 1 + k - j, k - j) is bounded by C_def * C(m - 1 + k - 3, k - 3)
  -- whereas the j = 2 excess is C(m - 1 + k - 2, k - 2) = ((m - 1 + k - 2) / (k - 2)) * C(m - 2 + k - 2, k - 3)!
  set D_def : ℕ := ∑ j : Fin (k + 1), Nat.choose (2 + j.val) 2
  refine ⟨max 4 ((k - 2) * (D_def + 1) + 5), fun n hn => ?_⟩
  set m : ℕ := n - 2
  have hm1 : 1 ≤ m := by omega
  have hnm : 2 + m = n := by omega
  obtain ⟨Tnm⟩ := Tk.iteratedLift m
  have hbound : AttainsFewnomialBound n k
      (iterLiftCounts m (extendCountsConst ![1, 3, 7] (k - 2)) ⟨2 + (k - 2), Nat.lt_succ_self _⟩) := by
    generalize hR_def :
      iterLiftCounts m (extendCountsConst ![1, 3, 7] (k - 2)) ⟨2 + (k - 2), Nat.lt_succ_self _⟩ = R_val
    have hb := Tnm.toAttainsFewnomialBound
    rw [hR_def, hnm, hk_eq] at hb
    exact hb
  refine ⟨_, ?_, hbound⟩
  -- Prove strict inequality: Nat.choose (n + k) n < iterLiftCounts m R' ⟨k, _⟩
  let R_ext : Fin (k + 1) → ℕ := fun l =>
    extendCountsConst ![1, 3, 7] (k - 2) ⟨l.val, by omega⟩
  have hval_eq :
      iterLiftCounts m (extendCountsConst ![1, 3, 7] (k - 2)) ⟨2 + (k - 2), Nat.lt_succ_self _⟩ =
      iterLiftCounts m R_ext ⟨k, Nat.lt_succ_self k⟩ := by
    rw [iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
    refine Finset.sum_nbij (fun j : Fin (2 + (k - 2) + 1) => (⟨j.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro j _; simp; omega
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, by simp; omega, Fin.ext rfl⟩
    · intro j _; simp [R_ext, hk_eq]
  rw [hval_eq]
  have hbihan : Nat.choose (n + k) n =
      iterLiftCounts m (fun l : Fin (k + 1) => Nat.choose (2 + l.val) 2) ⟨k, Nat.lt_succ_self k⟩ := by
    rw [iterLiftCounts_choose 2 k m ⟨k, Nat.lt_succ_self k⟩, hnm]
  rw [hbihan, iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
  have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => j.val ≤ k) = Finset.univ := by
    ext j; simp; omega
  rw [hfilt]
  -- Check k = 2 separately (zero deficit terms!) vs k ≥ 3
  by_cases hk2 : k = 2
  · subst hk2
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : R_ext 0 = 1 := by simp [R_ext, extendCountsConst]
    have h1 : R_ext 1 = 3 := by simp [R_ext, extendCountsConst]
    have h2 : R_ext 2 = 7 := by simp [R_ext, extendCountsConst]
    have hb0 : Nat.choose (2 + (0 : Fin 3).val) 2 = 1 := by decide
    have hb1 : Nat.choose (2 + (1 : Fin 3).val) 2 = 3 := by decide
    have hb2 : Nat.choose (2 + (2 : Fin 3).val) 2 = 6 := by decide
    rw [h0, h1, h2, hb0, hb1, hb2]
    have hc2 : Nat.choose (m - 1 + (2 - (2 : Fin 3).val)) (2 - (2 : Fin 3).val) = 1 := by simp
    rw [hc2]
    omega
  · have hk3 : 3 ≤ k := by omega
    -- Compare the j = 2 excess (+1 * C(m - 1 + k - 2, k - 2)) against all j ≥ 3 deficits!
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
    have hR0 : R_ext ⟨0, by omega⟩ = 1 := by simp [R_ext, extendCountsConst]
    have hR1 : R_ext ⟨1, by omega⟩ = 3 := by simp [R_ext, extendCountsConst]
    have hR2 : R_ext ⟨2, by omega⟩ = 7 := by simp [R_ext, extendCountsConst]
    have hB0 : Nat.choose (2 + 0) 2 = 1 := by decide
    have hB1 : Nat.choose (2 + 1) 2 = 3 := by decide
    have hB2 : Nat.choose (2 + 2) 2 = 6 := by decide
    simp only [hR0, hR1, hR2, hB0, hB1, hB2]
    -- Show: ∑_{j ≥ 3} C(2+j, 2) * C(m-1 + k-j, k-j) < C(m-1 + k-2, k-2)!
    have hmono_c : ∀ j : Fin (k + 1), 3 ≤ j.val →
        Nat.choose (m - 1 + (k - j.val)) (k - j.val) ≤ Nat.choose (m - 1 + (k - 3)) (k - 3) := by
      intro j hj
      have hsym : ∀ a b, Nat.choose (a + b) b = Nat.choose (a + b) a := fun a b => by
        rw [Nat.choose_symm_add]
      rw [hsym (m - 1) (k - j.val), hsym (m - 1) (k - 3)]
      exact Nat.choose_le_choose (m - 1) (by omega)
    have hdef_le :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - j.val)) (k - j.val) ≤
        D_def * Nat.choose (m - 1 + (k - 3)) (k - 3) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
            Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - j.val)) (k - j.val)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
              Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - 3)) (k - 3) :=
            Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (hmono_c j (Finset.mem_filter.mp hj).2))
        _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val), Nat.choose (2 + j.val) 2) *
              Nat.choose (m - 1 + (k - 3)) (k - 3) := (Finset.sum_mul _ _ _).symm
        _ ≤ D_def * Nat.choose (m - 1 + (k - 3)) (k - 3) :=
            Nat.mul_le_mul_right _ (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    -- Key absorption identity: (k - 2) * C(m - 1 + (k - 2), k - 2) = (m - 1 + (k - 2)) * C(m - 1 + (k - 3), k - 3)
    have habs : (k - 2) * Nat.choose (m - 1 + (k - 2)) (k - 2) =
        (m - 1 + (k - 2)) * Nat.choose (m - 1 + (k - 3)) (k - 3) := by
      have h1 : m - 1 + (k - 2) = (m - 1 + (k - 3)) + 1 := by omega
      have h2 : k - 2 = (k - 3) + 1 := by omega
      rw [h1, h2]
      have hid := Nat.add_one_mul_choose_eq (m - 1 + (k - 3)) (k - 3)
      linarith
    have hc_pos : 0 < Nat.choose (m - 1 + (k - 3)) (k - 3) :=
      Nat.choose_pos (by omega)
    have hlt_main : D_def * Nat.choose (m - 1 + (k - 3)) (k - 3) <
        Nat.choose (m - 1 + (k - 2)) (k - 2) := by
      have hmul_lt : (k - 2) * (D_def * Nat.choose (m - 1 + (k - 3)) (k - 3)) <
          (k - 2) * Nat.choose (m - 1 + (k - 2)) (k - 2) := by
        rw [habs]
        have hcoeff : (k - 2) * D_def < m - 1 + (k - 2) := by
          have h1 : (k - 2) * (D_def + 1) + 5 ≤ n := le_trans (le_max_right _ _) hn
          have h2 : (k - 2) * D_def + (k - 2) = (k - 2) * (D_def + 1) := by ring
          omega
        calc (k - 2) * (D_def * Nat.choose (m - 1 + (k - 3)) (k - 3))
            = ((k - 2) * D_def) * Nat.choose (m - 1 + (k - 3)) (k - 3) := by ring
          _ < (m - 1 + (k - 2)) * Nat.choose (m - 1 + (k - 3)) (k - 3) :=
              Nat.mul_lt_mul_of_pos_right hcoeff hc_pos
      exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
    have hgt : 6 * Nat.choose (m - 1 + (k - 2)) (k - 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          Nat.choose (2 + j.val) 2 * Nat.choose (m - 1 + (k - j.val)) (k - j.val) <
        7 * Nat.choose (m - 1 + (k - 2)) (k - 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
          R_ext j * Nat.choose (m - 1 + (k - j.val)) (k - j.val) := by
      linarith [Nat.zero_le (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 3 ≤ j.val),
        R_ext j * Nat.choose (m - 1 + (k - j.val)) (k - j.val))]
    linarith

/-! ## Section 7: Exponent-Shift Constructor for `NestedTower` -/

/-- Build a `NestedTower n k R` from any injective exponent list `exps` (not necessarily
    having `exps 0 = 0`) by shifting every exponent by `-exps 0`. Multiplying every equation
    by the positive monomial `x^(-exps 0)` preserves all positive roots and log-Jacobian
    invertibility identically. -/
noncomputable def NestedTower.ofUnshifted {n k : ℕ} {R : Fin (k + 1) → ℕ}
    (exps : Fin (n + k + 1) → (Fin n → ℤ))
    (hexp : Function.Injective exps)
    (coeffs : Fin n → Fin (n + k + 1) → ℝ)
    (hroots : ∀ l : Fin (k + 1),
      ∃ roots : Fin (R l) → (Fin n → ℝ),
        Function.Injective roots ∧
        ∀ q : Fin (R l), IsNondegenPosLaurentRoot (towerPrefixSys exps coeffs l) (roots q)) :
    NestedTower n k R := by
  let e0 : Fin n → ℤ := exps ⟨0, by omega⟩
  let exps' : Fin (n + k + 1) → (Fin n → ℤ) := fun j r => exps j r - e0 r
  have hexp' : Function.Injective exps' := by
    intro a b hab
    apply hexp
    funext r
    have hr := congrFun hab r
    dsimp only [exps'] at hr
    linarith
  have hexp'_zero : exps' ⟨0, by omega⟩ = 0 := by
    funext r; simp [exps', e0]
  refine ⟨exps', hexp', hexp'_zero, coeffs, ?_⟩
  intro l
  obtain ⟨roots, hinj, hok⟩ := hroots l
  refine ⟨roots, hinj, fun q => ?_⟩
  set x := roots q
  have hr := hok q
  have hxpos : ∀ r : Fin n, 0 < x r := hr.1
  set cx : ℝ := ∏ r : Fin n, (x r) ^ (-e0 r)
  have hcx_pos : 0 < cx := Finset.prod_pos (fun r _ => zpow_pos (hxpos r) _)
  have hmono : ∀ j : Fin (n + k + 1),
      evalLaurentMono (exps' j) x = cx * evalLaurentMono (exps j) x := by
    intro j
    unfold evalLaurentMono
    simp only [cx, exps', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [sub_eq_add_neg, zpow_add₀ (ne_of_gt (hxpos r)), mul_comm]
  have hev : ∀ i : Fin n,
      evalLaurent (towerPrefixSys exps' coeffs l i) x =
        cx * evalLaurent (towerPrefixSys exps coeffs l i) x := by
    intro i; unfold towerPrefixSys
    rw [evalLaurent_indexedLaurentPoly _ hexp', evalLaurent_indexedLaurentPoly _ hexp,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [hmono j]; ring)
  have hld : ∀ i r : Fin n,
      logDerivLaurent (towerPrefixSys exps' coeffs l i) r x =
        cx * logDerivLaurent (towerPrefixSys exps coeffs l i) r x := by
    intro i r; unfold towerPrefixSys
    rw [logDerivLaurent_indexedLaurentPoly _ hexp', logDerivLaurent_indexedLaurentPoly _ hexp]
    have hzi : ∑ j ∈ prefixIdx n k l.val, coeffs i j * evalLaurentMono (exps j) x = 0 := by
      have h := hr.2.1 i
      unfold towerPrefixSys at h
      rw [evalLaurent_indexedLaurentPoly _ hexp] at h
      exact h
    have hsplit :
        ∑ j ∈ prefixIdx n k l.val, coeffs i j * (exps' j r : ℝ) * evalLaurentMono (exps' j) x =
        cx * (∑ j ∈ prefixIdx n k l.val, coeffs i j * (exps j r : ℝ) * evalLaurentMono (exps j) x) -
        cx * (e0 r : ℝ) * (∑ j ∈ prefixIdx n k l.val, coeffs i j * evalLaurentMono (exps j) x) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hmono j]
      simp only [exps', Int.cast_sub]
      ring
    rw [hsplit, hzi, mul_zero, sub_zero]
  refine ⟨hxpos, fun i => by rw [hev i, hr.2.1 i, mul_zero], fun v hv => ?_⟩
  apply hr.2.2 v
  intro i
  have hi : ∑ r : Fin n, logDerivLaurent (towerPrefixSys exps' coeffs l i) r x * v r = 0 := hv i
  simp_rw [hld i, mul_assoc, ← Finset.mul_sum] at hi
  exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hcx_pos)

end FewnomialElevator
