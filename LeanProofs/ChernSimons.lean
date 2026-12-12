/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

public import Mathlib

/-!
# Chern–Simons 形式のトランスグレッション公式

抽象的な「微分形式の代数」Ω の上で、行列値 1-形式（接続）A に対し

  d tr(A·dA + ⅔ A·A·A) = tr(F·F),   F = dA + A·A

を示す。系として tr(F·F) が閉形式であること（Chern–Weil）も得る。

## 設計
次数ごとに別の型を作ると添字の付け替えが大変になるので、
Ω を 1 つの環とし、「偶」「奇」は部分群 `evens` / `odds` で表す。
公理は超可換 DGA の基本的な性質のうち、次のものだけを仮定する（一部は証明で使わない）：
* 偶×偶, 奇×奇 は偶、偶×奇, 奇×偶 は奇
* 偶元は何とでも可換、奇元どうしは反可換
* d は加法的で偶 ↔ 奇 を入れ替え、d² = 0、符号付きライプニッツ則
tr(A⁴) = 0 の証明で 2 で割るので、Ω は ℚ 上の代数とする。
-/

public section

namespace ChernSimons

open Matrix

/-- 超可換な微分次数付き代数（必要最小限の公理だけを持つ版）。 -/
structure SuperDGA (Ω : Type*) [Ring Ω] where
  evens : AddSubgroup Ω
  odds : AddSubgroup Ω
  mul_even_even : ∀ a ∈ evens, ∀ b ∈ evens, a * b ∈ evens
  mul_even_odd : ∀ a ∈ evens, ∀ b ∈ odds, a * b ∈ odds
  mul_odd_even : ∀ a ∈ odds, ∀ b ∈ evens, a * b ∈ odds
  mul_odd_odd : ∀ a ∈ odds, ∀ b ∈ odds, a * b ∈ evens
  /-- 偶元は中心的 -/
  even_comm : ∀ a ∈ evens, ∀ b : Ω, a * b = b * a
  /-- 奇元どうしは反可換 -/
  odd_anticomm : ∀ a ∈ odds, ∀ b ∈ odds, a * b = -(b * a)
  /-- 外微分 -/
  d : Ω →+ Ω
  d_even : ∀ a ∈ evens, d a ∈ odds
  d_odd : ∀ a ∈ odds, d a ∈ evens
  d_d : ∀ a : Ω, d (d a) = 0
  leibniz_even : ∀ a ∈ evens, ∀ b : Ω, d (a * b) = d a * b + a * d b
  leibniz_odd : ∀ a ∈ odds, ∀ b : Ω, d (a * b) = d a * b - a * d b

variable {Ω : Type*} [Ring Ω] (D : SuperDGA Ω)
variable {n : Type*} [Fintype n]

/-! ## 行列への持ち上げ -/

/-- 行列に成分ごとに d を作用させたもの。 -/
def dM (A : Matrix n n Ω) : Matrix n n Ω := A.map D.d

omit [Fintype n] in
@[simp] theorem dM_apply (A : Matrix n n Ω) (i j : n) :
    dM D A i j = D.d (A i j) := (rfl)

/-- すべての成分が奇（1-形式など）。 -/
def IsOddMat (A : Matrix n n Ω) : Prop := ∀ i j, A i j ∈ D.odds

/-- すべての成分が偶（2-形式など）。 -/
def IsEvenMat (A : Matrix n n Ω) : Prop := ∀ i j, A i j ∈ D.evens

/-- 曲率 F = dA + A·A -/
def curv (A : Matrix n n Ω) : Matrix n n Ω := dM D A + A * A

/-- Chern–Simons 形式 CS(A) = tr(A·dA + ⅔ A·A·A) -/
def csForm [Algebra ℚ Ω] (A : Matrix n n Ω) : Ω :=
  trace (A * dM D A) + ((2 : ℚ) / 3) • trace (A * A * A)

/-! ## d の基本性質（行列版） -/

omit [Fintype n] in
theorem dM_dM (A : Matrix n n Ω) : dM D (dM D A) = 0 := by
  ext i j
  simp [D.d_d]

theorem d_trace (A : Matrix n n Ω) : D.d (trace A) = trace (dM D A) := by
  simp [Matrix.trace, map_sum]

/-- 奇行列に対するライプニッツ則 -/
theorem dM_mul_of_odd {A : Matrix n n Ω} (hA : IsOddMat D A) (B : Matrix n n Ω) :
    dM D (A * B) = dM D A * B - A * dM D B := by
  ext i j
  simp only [dM_apply, Matrix.mul_apply, Matrix.sub_apply, map_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => D.leibniz_odd _ (hA i k) _)

/-- 偶行列に対するライプニッツ則 -/
theorem dM_mul_of_even {A : Matrix n n Ω} (hA : IsEvenMat D A) (B : Matrix n n Ω) :
    dM D (A * B) = dM D A * B + A * dM D B := by
  ext i j
  simp only [dM_apply, Matrix.mul_apply, Matrix.add_apply, map_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => D.leibniz_even _ (hA i k) _)

/-! ## 偶奇の閉性 -/

theorem isEven_mul_odd_odd {A B : Matrix n n Ω}
    (hA : IsOddMat D A) (hB : IsOddMat D B) : IsEvenMat D (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem (fun k _ => D.mul_odd_odd _ (hA i k) _ (hB k j))

theorem isOdd_mul_odd_even {A B : Matrix n n Ω}
    (hA : IsOddMat D A) (hB : IsEvenMat D B) : IsOddMat D (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem (fun k _ => D.mul_odd_even _ (hA i k) _ (hB k j))

omit [Fintype n] in
theorem isEven_dM_of_odd {A : Matrix n n Ω} (hA : IsOddMat D A) :
    IsEvenMat D (dM D A) :=
  fun i j => D.d_odd _ (hA i j)

/-! ## トレースの（符号付き）巡回性 -/

/-- 奇行列どうし：tr(A·B) = −tr(B·A) -/
theorem trace_mul_odd_odd {A B : Matrix n n Ω}
    (hA : IsOddMat D A) (hB : IsOddMat D B) :
    trace (A * B) = -trace (B * A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => D.odd_anticomm _ (hA i k) _ (hB k i))

/-- 偶行列は普通に巡回する：tr(A·B) = tr(B·A) -/
theorem trace_mul_even {A : Matrix n n Ω} (hA : IsEvenMat D A) (B : Matrix n n Ω) :
    trace (A * B) = trace (B * A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun i _ => D.even_comm _ (hA i k) _))

/-! ## ここから Ω の ℚ 代数構造を使う -/

variable [Algebra ℚ Ω]

/-- ℚ 上の加群では x = −x なら x = 0。 -/
theorem eq_zero_of_eq_neg {x : Ω} (h : x = -x) : x = 0 := by
  have hxx : x + x = 0 := by
    calc x + x = x + -x := by rw [← h]
      _ = 0 := add_neg_cancel x
  have h2 : (2 : ℚ) • x = 0 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact hxx
  calc x = ((2 : ℚ)⁻¹ * 2) • x := by norm_num
    _ = (2 : ℚ)⁻¹ • ((2 : ℚ) • x) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- 奇行列 A について tr(A⁴) = 0 -/
theorem trace_A4 {A : Matrix n n Ω} (hA : IsOddMat D A) :
    trace ((A * A) * (A * A)) = 0 := by
  have h3 : IsOddMat D (A * (A * A)) :=
    isOdd_mul_odd_even D hA (isEven_mul_odd_odd D hA hA)
  have h := trace_mul_odd_odd D hA h3
  have e1 : (A * A) * (A * A) = A * (A * (A * A)) := by simp only [Matrix.mul_assoc]
  have e2 : (A * (A * A)) * A = A * (A * (A * A)) := by simp only [Matrix.mul_assoc]
  rw [e2] at h
  rw [e1]
  exact eq_zero_of_eq_neg h

/-! ## トランスグレッション公式の各項 -/

omit [Algebra ℚ Ω] in
/-- d tr(A·dA) = tr(dA·dA) -/
theorem d_trace_A_dA {A : Matrix n n Ω} (hA : IsOddMat D A) :
    D.d (trace (A * dM D A)) = trace (dM D A * dM D A) := by
  rw [d_trace, dM_mul_of_odd D hA, dM_dM, Matrix.mul_zero, sub_zero]

/-- d tr(A·A·A) = 3 tr(dA·A·A) -/
theorem d_trace_A3 {A : Matrix n n Ω} (hA : IsOddMat D A) :
    D.d (trace (A * A * A)) = (3 : ℚ) • trace (dM D A * (A * A)) := by
  have hAA : IsEvenMat D (A * A) := isEven_mul_odd_odd D hA hA
  have hdA : IsEvenMat D (dM D A) := isEven_dM_of_odd D hA
  have hAdA : IsOddMat D (A * dM D A) := isOdd_mul_odd_even D hA hdA
  -- d((A·A)·A) = (dA·A − A·dA)·A + (A·A)·dA
  rw [d_trace, dM_mul_of_even D hAA, dM_mul_of_odd D hA,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
  -- 3 つの項をすべて tr(dA·(A·A)) に揃える
  have t1 : trace (dM D A * A * A) = trace (dM D A * (A * A)) := by
    rw [Matrix.mul_assoc]
  have t2 : trace (A * dM D A * A) = -trace (dM D A * (A * A)) := by
    rw [trace_mul_odd_odd D hAdA hA, ← Matrix.mul_assoc, trace_mul_even D hAA]
  have t3 : trace (A * A * dM D A) = trace (dM D A * (A * A)) :=
    trace_mul_even D hAA _
  rw [t1, t2, t3, sub_neg_eq_add,
    show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

/-- tr(F·F) = tr(dA·dA) + 2 tr(dA·A·A) -/
theorem trace_curv_sq {A : Matrix n n Ω} (hA : IsOddMat D A) :
    trace (curv D A * curv D A)
      = trace (dM D A * dM D A) + (2 : ℚ) • trace (dM D A * (A * A)) := by
  have hAA : IsEvenMat D (A * A) := isEven_mul_odd_odd D hA hA
  unfold curv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_A4 D hA, trace_mul_even D hAA (dM D A),
    show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
  abel

/-! ## 主定理 -/

/-- **Chern–Simons 形式のトランスグレッション公式**：d CS(A) = tr(F·F) -/
theorem chernSimons_transgression {A : Matrix n n Ω} (hA : IsOddMat D A) :
    D.d (csForm D A) = trace (curv D A * curv D A) := by
  unfold csForm
  rw [map_add, map_rat_smul, d_trace_A_dA D hA, d_trace_A3 D hA, smul_smul,
    trace_curv_sq D hA]
  norm_num

/-- 系（Chern–Weil）：tr(F·F) は閉形式。 -/
theorem trace_curv_sq_closed {A : Matrix n n Ω} (hA : IsOddMat D A) :
    D.d (trace (curv D A * curv D A)) = 0 := by
  rw [← chernSimons_transgression D hA, D.d_d]

end ChernSimons
