/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

public import Mathlib

/-!
# Kraft の不等式と情報源符号化定理（下界）

2 進の語頭符号（どの符号語も他の符号語の先頭部分にならない符号）
`c : ι → List Bool` について次を示す。

1. **Kraft の不等式**：`∑ i, (1/2)^(c i).length ≤ 1`
2. **情報源符号化定理（下界）**：確率分布 `p` に対し、平均符号長はエントロピー以上。
   `H(p) ≤ log 2 · L(c)`（自然対数）、つまり `H(p) / log 2 ≤ L(c)`（ビット単位）。

## 証明の方針
* Kraft：符号語の長さの上界 `L` についての帰納法。空語を含めば符号は空語だけ。
  そうでなければ先頭ビットで符号を 2 つに分け、先頭を取り除いた符号に帰納法の仮定を
  使うと、それぞれの和が `1/2` 以下になる。
* 符号化定理：各項のギブスの不等式 `-p log p ≤ -p log q + (q - p)`（`q = 2^(-ℓ)`）を
  足し合わせ、Kraft の不等式で `∑ q ≤ 1` を使う。
-/

public section

namespace KraftInequality

variable {ι : Type*}

/-! ## 定義 -/

/-- 添字集合 `s` 上で語頭符号になっている。 -/
def PrefixFreeOn (s : Finset ι) (c : ι → List Bool) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ c i <+: c j

/-- 語頭符号。 -/
def PrefixFree (c : ι → List Bool) : Prop :=
  ∀ i j, i ≠ j → ¬ c i <+: c j

/-! ## リストの補題 -/

/-- 先頭が等しい空でないリストは、末尾が語頭関係なら全体も語頭関係。 -/
theorem prefix_of_tail_prefix {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hh : u.head? = v.head?) (h : u.tail <+: v.tail) : u <+: v := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  simp only [List.tail_cons] at ht
  rw [List.cons_append, ht]

/-- 空でなく先頭が `false` でない 2 進列の先頭は `true`。 -/
theorem head_eq_true {u : List Bool} (hu : u ≠ []) (h : ¬ u.head? = some false) :
    u.head? = some true := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  cases a <;> simp_all

/-! ## Kraft の不等式 -/

/-- 空語を含む語頭符号は空語だけからなり、Kraft 和はちょうど 1。 -/
theorem sum_eq_one_of_nil {s : Finset ι} {c : ι → List Bool} (hpf : PrefixFreeOn s c)
    {i : ι} (hi : i ∈ s) (hci : c i = []) :
    ∑ j ∈ s, (1 / 2 : ℝ) ^ (c j).length = 1 := by
  have hs : s = {i} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      have hpre : c i <+: c j := by rw [hci]; simp
      exact hpf i hi j hj (Ne.symm hji) hpre
    · rintro rfl
      exact hi
  rw [hs, Finset.sum_singleton, hci, List.length_nil, pow_zero]

/-- Kraft の不等式（長さの上界 `L` についての帰納法で示す本体）。 -/
theorem kraft_aux (L : ℕ) : ∀ (s : Finset ι) (c : ι → List Bool),
    (∀ i ∈ s, (c i).length ≤ L) → PrefixFreeOn s c →
    ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  induction L with
  | zero =>
    intro s c hlen hpf
    rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
    · simp [hs]
    · have hci : c i = [] :=
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen i hi))
      exact (sum_eq_one_of_nil hpf hi hci).le
  | succ L ih =>
    intro s c hlen hpf
    by_cases hnil : ∃ i ∈ s, c i = []
    · obtain ⟨i, hi, hci⟩ := hnil
      exact (sum_eq_one_of_nil hpf hi hci).le
    push Not at hnil
    -- 先頭ビットがそろった部分符号の Kraft 和は 1/2 以下
    have half : ∀ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, (c i).head? = (c j).head?) →
        ∑ i ∈ t, (1 / 2 : ℝ) ^ (c i).length ≤ 1 / 2 := by
      intro t hts hhead
      have hrw : ∀ i ∈ t, (1 / 2 : ℝ) ^ (c i).length
          = 1 / 2 * (1 / 2 : ℝ) ^ (c i).tail.length := by
        intro i hi
        obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil (hnil i (hts hi))
        rw [hu, List.length_cons, List.tail_cons, pow_succ, mul_comm]
      rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
      have hle : ∑ i ∈ t, (1 / 2 : ℝ) ^ (c i).tail.length ≤ 1 := by
        apply ih t (fun i => (c i).tail)
        · intro i hi
          simp only [List.length_tail]
          have := hlen i (hts hi)
          omega
        · intro i hi j hj hij hpre
          exact hpf i (hts hi) j (hts hj) hij
            (prefix_of_tail_prefix (hnil i (hts hi)) (hnil j (hts hj))
              (hhead i hi j hj) hpre)
      linarith
    have h0 := half (s.filter fun i => (c i).head? = some false)
      (Finset.filter_subset _ _) (by
        intro i hi j hj
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
    have h1 := half (s.filter fun i => ¬ (c i).head? = some false)
      (Finset.filter_subset _ _) (by
        intro i hi j hj
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        rw [head_eq_true (hnil i hi1) hi2, head_eq_true (hnil j hj1) hj2])
    calc ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length
        = ∑ i ∈ s.filter (fun i => (c i).head? = some false),
              (1 / 2 : ℝ) ^ (c i).length
          + ∑ i ∈ s.filter (fun i => ¬ (c i).head? = some false),
              (1 / 2 : ℝ) ^ (c i).length :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h0 h1
      _ = 1 := by norm_num

/-- **Kraft の不等式**：2 進語頭符号について `∑ i, 2^(-ℓᵢ) ≤ 1`。 -/
theorem kraft [Fintype ι] {c : ι → List Bool} (hc : PrefixFree c) :
    ∑ i, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  obtain ⟨L, hL⟩ : ∃ L, ∀ i ∈ (Finset.univ : Finset ι), (c i).length ≤ L :=
    ⟨Finset.univ.sup (fun i => (c i).length),
      fun i hi => Finset.le_sup (f := fun i => (c i).length) hi⟩
  exact kraft_aux L Finset.univ c hL (fun i _ j _ hij => hc i j hij)

/-! ## ギブスの不等式（各項版） -/

/-- `p ≥ 0`, `q > 0` に対し `-p log p ≤ -p log q + (q - p)`。
`log x ≤ x - 1` を `x = q / p` に使う。 -/
theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -(p * Real.log q) + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa [Real.negMulLog] using hq.le
  · have hp0 : p ≠ 0 := hp'.ne'
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp')
    rw [Real.log_div hq.ne' hp0] at h
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left h hp
    have h3 : p * (q / p - 1) = q - p := by field_simp
    unfold Real.negMulLog
    linarith

/-! ## 情報源符号化定理（下界） -/

/-- エントロピー（自然対数）：`H(p) = -∑ pᵢ log pᵢ`。 -/
noncomputable def entropy [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- 平均符号長：`L(c) = ∑ pᵢ ℓᵢ`。 -/
def avgLength [Fintype ι] (p : ι → ℝ) (c : ι → List Bool) : ℝ :=
  ∑ i, p i * (c i).length

/-- **情報源符号化定理（下界）**：語頭符号の平均符号長はエントロピー以上
（自然対数で `H(p) ≤ log 2 · L(c)`）。 -/
theorem entropy_le_log_two_mul_avgLength [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {c : ι → List Bool} (hc : PrefixFree c) :
    entropy p ≤ Real.log 2 * avgLength p c := by
  have hterm : ∀ i, Real.negMulLog (p i) ≤
      Real.log 2 * (p i * (c i).length) + ((1 / 2 : ℝ) ^ (c i).length - p i) := by
    intro i
    have h := gibbs_term (hp0 i)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (c i).length)
    have hlog : -(p i * Real.log ((1 / 2 : ℝ) ^ (c i).length))
        = Real.log 2 * (p i * (c i).length) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      ring
    linarith
  have hsum : ∑ i, Real.negMulLog (p i) ≤
      ∑ i, (Real.log 2 * (p i * (c i).length)
        + ((1 / 2 : ℝ) ^ (c i).length - p i)) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1] at hsum
  have hk := kraft hc
  unfold entropy avgLength
  linarith

/-- ビット単位の版：`H(p) / log 2 ≤ L(c)`。 -/
theorem entropy_bits_le_avgLength [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {c : ι → List Bool} (hc : PrefixFree c) :
    entropy p / Real.log 2 ≤ avgLength p c := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ h2]
  linarith [entropy_le_log_two_mul_avgLength hp0 hp1 hc]

/-! ## 例 -/

/-- 符号 {0, 10, 11}。 -/
def exampleCode : Fin 3 → List Bool := ![[false], [true, false], [true, true]]

example : PrefixFree exampleCode := by
  unfold PrefixFree exampleCode
  decide

/-- この符号では Kraft の不等式が等号になる。 -/
example : ∑ i, (1 / 2 : ℝ) ^ (exampleCode i).length = 1 := by
  norm_num [exampleCode, Fin.sum_univ_three]

end KraftInequality
