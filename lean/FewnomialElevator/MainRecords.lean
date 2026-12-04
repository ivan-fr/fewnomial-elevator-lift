import FewnomialElevator.NestedTower
import FewnomialElevator.Tower11
import FewnomialElevator.WitnessB23
import FewnomialElevator.WitnessB23Tower

/-!
# Main Headline Records Exceeding Bihan's Binomial Lower Bound (`arXiv:2612.02674`)

This file assembles all headline theorems of the **Universal Nested Elevator Lift**
and **Origin-Spike** constructions, strictly improving upon the general lower bound
`B(n, k) ≥ C(n + k, n)` of Bihan (Dec. 2026, `arXiv:2612.02674`, which noted `(n, k) = (2, 2)`
— first established by El Hilany, *Rev. Mat. Complut.* 2018, `arXiv:1703.02272` — as the only
known exception) across infinite families of dimensions `n` and codimensions `k`.

All proofs are 100% pure kernel-checked Lean 4 using only standard axioms (see `Audit.lean`).
-/

namespace FewnomialElevator
namespace MainRecords

/-! ## 1. Exact Closed-Form Infinite Families (`k = 2`, `k = 3`, `k = 4`) -/

/-- For EVERY dimension `n ≥ 2` and codimension `k = 2`:
    `B(n, 2) ≥ C(n + 2, 2) + 1`, beating Bihan's `C(n + 2, 2)` for ALL `n ≥ 2`! -/
theorem beats_bihan_k2 (n : ℕ) (hn : 2 ≤ n) :
    AttainsFewnomialBound n 2 (Nat.choose (n + 2) 2 + 1) := by
  have hT : Nonempty (NestedTower (2 + (n - 2)) 2 (iterLiftCounts (n - 2) ![1, 3, 7])) :=
    Tower11.tower22_base.iteratedLift (n - 2)
  obtain ⟨T⟩ := hT
  have hval : iterLiftCounts (n - 2) ![1, 3, 7] ⟨2, by omega⟩ = Nat.choose (n + 2) 2 + 1 := by
    cases hm : n - 2 with
    | zero =>
      have hn2 : n = 2 := by omega
      subst hn2; decide
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have hch : iterLiftCounts (r + 1) (fun l : Fin 3 => Nat.choose (2 + l.val) 2) ⟨2, by omega⟩ =
          Nat.choose (n + 2) 2 := by
        have h := iterLiftCounts_choose 2 2 (r + 1) ⟨2, by omega⟩
        have heq : 2 + (r + 1) + 2 = n + 2 := by omega
        have heq2 : 2 + (r + 1) = n := by omega
        rw [heq, heq2, ← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega] at h
        exact h
      rw [← hch, iterLiftCounts_eq_sum (r + 1) hm1, iterLiftCounts_eq_sum (r + 1) hm1]
      have hfilt : (Finset.univ.filter fun j : Fin 3 => j.val ≤ (⟨2, by omega⟩ : Fin 3).val) = Finset.univ :=
        Finset.filter_true_of_mem (fun x _ => Nat.le_of_lt_succ x.isLt)
      rw [hfilt, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Fin.val_two,
        show (![1, 3, 7] : Fin 3 → ℕ) 2 = 7 by decide]
      have hc0 : Nat.choose (2 + 0) 2 = 1 := by decide
      have hc1 : Nat.choose (2 + 1) 2 = 3 := by decide
      have hc2 : Nat.choose (2 + 2) 2 = 6 := by decide
      have hd : Nat.choose (r + 1 - 1 + (2 - 2)) (2 - 2) = 1 := by
        simp only [Nat.sub_self, Nat.add_zero, Nat.choose_zero_right]
      rw [hc0, hc1, hc2, hd]
  have hAtt := T.toAttainsFewnomialBound
  have hcast : 2 + (n - 2) = n := by omega
  rw [hval] at hAtt
  simpa [hcast] using hAtt

/-- For EVERY dimension `n ≥ 2` and codimension `k = 3`:
    `B(n, 3) ≥ C(n + 3, 3) + (n - 1)`, beating Bihan's `C(n + 3, 3)` by a linearly growing
    excess `+(n - 1)` for ALL `n ≥ 2` (`11, 22, 38, 60, 89, ...`)! -/
theorem beats_bihan_k3 (n : ℕ) (hn : 2 ≤ n) :
    AttainsFewnomialBound n 3 (Nat.choose (n + 3) 3 + (n - 1)) := by
  have hT : Nonempty (NestedTower (2 + (n - 2)) 3 (iterLiftCounts (n - 2) ![1, 3, 7, 11])) :=
    Tower11.tower11_base.iteratedLift (n - 2)
  obtain ⟨T⟩ := hT
  have hval : iterLiftCounts (n - 2) ![1, 3, 7, 11] ⟨3, by omega⟩ = Nat.choose (n + 3) 3 + (n - 1) := by
    cases hm : n - 2 with
    | zero =>
      have hn2 : n = 2 := by omega
      subst hn2; decide
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have hch : iterLiftCounts (r + 1) (fun l : Fin 4 => Nat.choose (2 + l.val) 2) ⟨3, by omega⟩ =
          Nat.choose (n + 3) 3 := by
        have h := iterLiftCounts_choose 2 3 (r + 1) ⟨3, by omega⟩
        have heq : 2 + (r + 1) + 3 = n + 3 := by omega
        have heq2 : 2 + (r + 1) = n := by omega
        rw [heq, heq2, ← Nat.choose_symm (by omega : n ≤ n + 3), show n + 3 - n = 3 by omega] at h
        exact h
      rw [← hch, iterLiftCounts_eq_sum (r + 1) hm1, iterLiftCounts_eq_sum (r + 1) hm1]
      have hfilt : (Finset.univ.filter fun j : Fin 4 => j.val ≤ (⟨3, by omega⟩ : Fin 4).val) = Finset.univ :=
        Finset.filter_true_of_mem (fun x _ => Nat.le_of_lt_succ x.isLt)
      rw [hfilt, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
        show (![1, 3, 7, 11] : Fin 4 → ℕ) 2 = 7 by decide,
        show (![1, 3, 7, 11] : Fin 4 → ℕ) 3 = 11 by decide]
      have hc0 : Nat.choose (2 + 0) 2 = 1 := by decide
      have hc1 : Nat.choose (2 + 1) 2 = 3 := by decide
      have hc2 : Nat.choose (2 + 2) 2 = 6 := by decide
      have hc3 : Nat.choose (2 + 3) 2 = 10 := by decide
      have hd2 : Nat.choose (r + 1 - 1 + (3 - 2)) (3 - 2) = r + 1 := by
        have : r + 1 - 1 + (3 - 2) = r + 1 := by omega
        rw [this, show 3 - 2 = 1 by decide, Nat.choose_one_right]
      have hd3 : Nat.choose (r + 1 - 1 + (3 - 3)) (3 - 3) = 1 := by
        simp only [Nat.sub_self, Nat.add_zero, Nat.choose_zero_right]
      have hnr : n - 1 = r + 2 := by omega
      rw [hc0, hc1, hc2, hc3, hd2, hd3, hnr]; ring
  have hAtt := T.toAttainsFewnomialBound
  have hcast : 2 + (n - 2) = n := by omega
  rw [hval] at hAtt
  simpa [hcast] using hAtt

/-- **2D Codimension-3 Record:** `B(2, 3) ≥ 13 > 10 = C(5, 3)`. -/
theorem record_B23_13 : AttainsFewnomialBound 2 3 13 :=
  bound_B23_ge_13

/-- **2D Codimension-4 World Record (Origin-Spike):** `B(2, 4) ≥ 16 > 15 = C(6, 4)`. -/
theorem record_B24_16 : AttainsFewnomialBound 2 4 16 :=
  WitnessB23Tower.bound_B24_ge_16

/-- **3D Codimension-4 World Record (Elevator Lift of Origin-Spike):** `B(3, 4) ≥ 36 > 35 = C(7, 4)`. -/
theorem record_B34_36 : AttainsFewnomialBound 3 4 36 :=
  WitnessB23Tower.bound_B34_ge_36

/-- **Codimension `k = 4` Beaten for EVERY Dimension `n ≥ 2`:**
    - `n = 2`: `16 > 15` (Origin-Spike),
    - `n = 3`: `36 > 35` (Elevator Lift of Origin-Spike),
    - `n ≥ 4`: `C(n + 4, 4) + (n - 3)(n + 2) / 2 > C(n + 4, 4)` (Elevator Lift of `T_11` 7-monomial tower `1 → 3 → 7 → 11 → 13`, giving `73 > 70`, `133 > 126`, `222 > 210`, ...)! -/
theorem beats_bihan_k4_all_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ R, Nat.choose (n + 4) 4 < R ∧ AttainsFewnomialBound n 4 R := by
  by_cases hn2 : n = 2
  · subst hn2; exact ⟨16, by decide, record_B24_16⟩
  · by_cases hn3 : n = 3
    · subst hn3; exact ⟨36, by decide, record_B34_36⟩
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨T0⟩ := Tower11.tower11_inf 1
      have hR : Tower11.tailFloorCount 1 = ![1, 3, 7, 11, 13] := by
        funext l; fin_cases l <;> rfl
      rw [hR] at T0
      obtain ⟨T⟩ := T0.iteratedLift (n - 2)
      set m := n - 2
      have hm2 : 2 ≤ m := by omega
      have hm1 : 1 ≤ m := by omega
      have hcast : 2 + m = n := by omega
      have hAtt : AttainsFewnomialBound n 4 (iterLiftCounts m ![1, 3, 7, 11, 13] ⟨4, by omega⟩) := by
        have h := T.toAttainsFewnomialBound
        simpa [hcast] using h
      refine ⟨iterLiftCounts m ![1, 3, 7, 11, 13] ⟨4, by omega⟩, ?_, hAtt⟩
      have hch : iterLiftCounts m (fun l : Fin 5 => Nat.choose (2 + l.val) 2) ⟨4, by omega⟩ =
          Nat.choose (n + 4) 4 := by
        have h := iterLiftCounts_choose 2 4 m ⟨4, by omega⟩
        have heq : 2 + m + 4 = n + 4 := by omega
        rw [heq, hcast, ← Nat.choose_symm (by omega : n ≤ n + 4), show n + 4 - n = 4 by omega] at h
        exact h
      rw [← hch, iterLiftCounts_eq_sum m hm1, iterLiftCounts_eq_sum m hm1]
      have hfilt : (Finset.univ.filter fun j : Fin 5 => j.val ≤ (⟨4, by omega⟩ : Fin 5).val) = Finset.univ :=
        Finset.filter_true_of_mem (fun x _ => Nat.le_of_lt_succ x.isLt)
      rw [hfilt, Fin.sum_univ_five, Fin.sum_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by decide,
        show (4 : Fin 5).val = 4 by decide,
        show (![1, 3, 7, 11, 13] : Fin 5 → ℕ) 2 = 7 by decide,
        show (![1, 3, 7, 11, 13] : Fin 5 → ℕ) 3 = 11 by decide,
        show (![1, 3, 7, 11, 13] : Fin 5 → ℕ) 4 = 13 by decide]
      have hc0 : Nat.choose (2 + 0) 2 = 1 := by decide
      have hc1 : Nat.choose (2 + 1) 2 = 3 := by decide
      have hc2 : Nat.choose (2 + 2) 2 = 6 := by decide
      have hc3 : Nat.choose (2 + 3) 2 = 10 := by decide
      have hc4 : Nat.choose (2 + 4) 2 = 15 := by decide
      have hd2 : 3 ≤ Nat.choose (m - 1 + (4 - 2)) (4 - 2) := by
        have h2 : 3 = Nat.choose 3 2 := by decide
        rw [show 4 - 2 = 2 by decide, h2]
        exact Nat.choose_le_choose 2 (by omega)
      have hd3 : 2 ≤ Nat.choose (m - 1 + (4 - 3)) (4 - 3) := by
        rw [show 4 - 3 = 1 by decide, Nat.choose_one_right]; omega
      have hd4 : Nat.choose (m - 1 + (4 - 4)) (4 - 4) = 1 := by
        simp only [Nat.sub_self, Nat.add_zero, Nat.choose_zero_right]
      rw [hc0, hc1, hc2, hc3, hc4, hd4]
      omega

/-! ## 2. Five Consecutive Diagonal Records (`n = k = 2, 3, 4, 5, 6`) -/

/-- **Diagonal `n = k = 2`:** `B(2, 2) ≥ 7 > 6 = C(4, 2)`. -/
theorem record_diag_2 : AttainsFewnomialBound 2 2 7 := by
  have h := beats_bihan_k2 2 le_rfl
  rwa [show Nat.choose (2 + 2) 2 + 1 = 7 by decide] at h

/-- **Diagonal `n = k = 3`:** `B(3, 3) ≥ 22 > 20 = C(6, 3)`. -/
theorem record_diag_3 : AttainsFewnomialBound 3 3 22 := by
  have h := beats_bihan_k3 3 (by omega)
  rwa [show Nat.choose (3 + 3) 3 + (3 - 1) = 22 by decide] at h

/-- **Diagonal `n = k = 4`:** `B(4, 4) ≥ 73 > 70 = C(8, 4)`. -/
theorem record_diag_4 : AttainsFewnomialBound 4 4 73 := by
  obtain ⟨T0⟩ := Tower11.tower11_inf 1
  have hR : Tower11.tailFloorCount 1 = ![1, 3, 7, 11, 13] := by
    funext l; fin_cases l <;> rfl
  rw [hR] at T0
  obtain ⟨T⟩ := T0.iteratedLift 2
  have hval : iterLiftCounts 2 ![1, 3, 7, 11, 13] ⟨4, by omega⟩ = 73 := by decide
  rw [← hval]
  exact T.toAttainsFewnomialBound

/-- **Diagonal `n = k = 5`:** `B(5, 5) ≥ 257 > 252 = C(10, 5)`. -/
theorem record_diag_5 : AttainsFewnomialBound 5 5 257 := by
  obtain ⟨T0⟩ := Tower11.tower11_inf 2
  have hR : Tower11.tailFloorCount 2 = ![1, 3, 7, 11, 13, 16] := by
    funext l; fin_cases l <;> rfl
  rw [hR] at T0
  obtain ⟨T⟩ := T0.iteratedLift 3
  have hval : iterLiftCounts 3 ![1, 3, 7, 11, 13, 16] ⟨5, by omega⟩ = 257 := by decide
  rw [← hval]
  exact T.toAttainsFewnomialBound

/-- **Diagonal `n = k = 6`:** `B(6, 6) ≥ 930 > 924 = C(12, 6)`. -/
theorem record_diag_6 : AttainsFewnomialBound 6 6 930 := by
  obtain ⟨T0⟩ := Tower11.tower11_k6
  obtain ⟨T⟩ := T0.iteratedLift 4
  have hval : iterLiftCounts 4 ![1, 3, 7, 11, 13, 16, 19] ⟨6, by omega⟩ = 930 := by decide
  rw [← hval]
  exact T.toAttainsFewnomialBound

/-! ## 3. Universal Asymptotic Theorem: Every Codimension `k ≥ 2` Beaten for All Large `n` -/

/-- **Universal Theorem:** For EVERY codimension `k ≥ 2`, there exists `N₀` such that for
    ALL dimensions `n ≥ N₀`, `B(n, k) > C(n + k, n)` strictly beats Bihan (`arXiv:2612.02674`)! -/
theorem beats_bihan_all_k_eventually (k : ℕ) (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ R : ℕ, Nat.choose (n + k) n < R ∧ AttainsFewnomialBound n k R :=
  eventually_beats_bihan_of_tower22 Tower11.tower22_base k hk

end MainRecords
end FewnomialElevator
