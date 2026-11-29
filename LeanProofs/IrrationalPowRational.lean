/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# 無理数の無理数乗が有理数になる例
-/

public section

namespace IrrationalPowRational

theorem exists_irrational_rpow_irrational_eq_rat :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ∃ q : ℚ, a ^ b = q := by
  -- √2 ^ √2 が無理数かどうかで場合分け（排中律）
  by_cases h : Irrational (Real.sqrt 2 ^ Real.sqrt 2)
  · -- ケース1: √2 ^ √2 が無理数のとき
    -- a = √2 ^ √2, b = √2 とする
    use Real.sqrt 2 ^ Real.sqrt 2, Real.sqrt 2
    refine ⟨h, irrational_sqrt_two, 2, ?_⟩
    -- (√2 ^ √2) ^ √2 = √2 ^ (√2 * √2) = √2 ^ 2 = 2 を計算
    rw [← Real.rpow_mul (Real.sqrt_nonneg 2)]
    rw [Real.mul_self_sqrt (by norm_num)]
    rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  · -- ケース2: √2 ^ √2 が有理数（無理数でない）のとき
    -- a = √2, b = √2 とする
    use Real.sqrt 2, Real.sqrt 2
    refine ⟨irrational_sqrt_two, irrational_sqrt_two, ?_⟩
    -- ¬ Irrational x から ∃ q : ℚ, x = q を取り出す
    unfold Irrational at h
    push Not at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq.symm⟩

end IrrationalPowRational
