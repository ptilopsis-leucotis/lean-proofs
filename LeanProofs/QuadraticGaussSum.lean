/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

public import Mathlib

/-!
  2次 Gauss 和（Mathlib のみ）

    N ∈ ℕ について  G := ∑_{r<N} e^{2πi r²/N} = (1+i)/2 · (1+(-i)^N) · √N
    すなわち
      G = (1+i)√N  (N ≡ 0 mod 4)
        = √N       (N ≡ 1 mod 4)
        = 0         (N ≡ 2 mod 4)
        = i√N      (N ≡ 3 mod 4)
    特に N が奇素数のときが、古典的な Gauss の符号決定にあたる。

  方針（シータ関数の変換公式）:
  √Y·θ(iY - N/2) を、偶奇分解と、変換公式＋法 N の剰余類分解の 2 通りで展開し、
  Y → 0⁺ の極限を比べる(q := N/2 - iY)。Landsberg–Schaar の関係式の (p, q) = (N, 1) にあたる。
   (A) θ(iY - N/2) を偶奇で分ける → θ(iY), θ(4iY) → 変換公式で √Y·(…) → (1+(-i)^N)/2
   (B) θ(iY - N/2) = (−i/q)^{1/2} θ(1/q),  1/q = 2/N + w として n を N で割った余りで分け、
       各剰余類にヤコビの関数等式を適用 → (−i/q)^{1/2}/(2N/q)^{1/2} · ∑_r e(r²/N) θ₂(r/N, …)
                                          → (1−i)/(2√N) · G
  両者の極限を比べて G を得る。
  使う Mathlib の主な定理:
    jacobiTheta₂_functional_equation, hasSum_jacobiTheta₂_term, norm_jacobiTheta₂_term,
    summable_jacobiTheta₂_term_iff, tendsto_tsum_of_dominated_convergence
-/

public section

open Complex Filter Topology
open scoped Real

namespace QuadraticGaussSum

/-! ## 1. 複素冪 `(·)^(1/2)` の補題 -/

lemma cpow_half_ofReal {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt a : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  norm_num

lemma ofReal_mul_cpow {Y : ℝ} (hY : 0 < Y) {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ((Y : ℂ) * u) ^ s = (Y : ℂ) ^ s * u ^ s := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hY0 hu), Complex.cpow_def_of_ne_zero hY0,
    Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add, Complex.log_ofReal_mul hY hu]
  congr 1
  rw [Complex.ofReal_log hY.le]
  ring

/-- 実部が正の `x` について `(x²)^(1/2) = x`（主値）。 -/
lemma cpow_half_eq {z x : ℂ} (hx : 0 < x.re) (hz : x ^ 2 = z) : z ^ (1 / 2 : ℂ) = x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hz0 : z ≠ 0 := by rw [← hz]; exact pow_ne_zero 2 hx0
  have hs2 : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow z two_ne_zero
  have hre : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
    have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      rw [Complex.mul_im, Complex.log_im]; norm_num; ring
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, him]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have h2 : (z ^ (1 / 2 : ℂ) - x) * (z ^ (1 / 2 : ℂ) + x) = 0 := by
    linear_combination hs2 - hz
  rcases mul_eq_zero.mp h2 with h | h
  · linear_combination h
  · have hneg : z ^ (1 / 2 : ℂ) = -x := by linear_combination h
    rw [hneg] at hre
    simp at hre
    linarith

/-! ## 2. θ₂ の極限:Im τ → ∞ で θ₂(実数, τ) → 1 -/

lemma tendsto_theta (z₀ x c : ℝ) (hc : 0 < c) :
    Tendsto (fun Y : ℝ => jacobiTheta₂ (z₀ : ℂ) ((x : ℂ) + I * ((c / Y : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
  have him : ∀ Y : ℝ, ((x : ℂ) + I * ((c / Y : ℝ) : ℂ)).im = c / Y := by
    intro Y; simp
  have hbound : Summable (fun n : ℤ => ‖jacobiTheta₂_term n 0 (I * c)‖) :=
    ((summable_jacobiTheta₂_term_iff 0 (I * c)).mpr (by simpa using hc)).norm
  have key : Tendsto
      (fun Y : ℝ => ∑' n : ℤ, jacobiTheta₂_term n (z₀ : ℂ) ((x : ℂ) + I * ((c / Y : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left rfl]
        have h0 : ∀ Y : ℝ,
            jacobiTheta₂_term 0 (z₀ : ℂ) ((x : ℂ) + I * ((c / Y : ℝ) : ℂ)) = 1 := by
          intro Y; simp [jacobiTheta₂_term]
        simp only [h0]
        exact tendsto_const_nhds
      · rw [ite_eq_right hn, tendsto_zero_iff_norm_tendsto_zero]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have hk : (0 : ℝ) < (n : ℝ) ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hn'))
        have h1 : Tendsto (fun Y : ℝ => c * Y⁻¹) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.const_mul_atTop hc
        have h2 : Tendsto (fun Y : ℝ => (-π * (n : ℝ) ^ 2) * (c * Y⁻¹)) (𝓝[>] 0) atBot :=
          h1.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
        refine (Real.tendsto_exp_atBot.comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with Y _
        simp only [Function.comp_apply]
        rw [norm_jacobiTheta₂_term, him Y, Complex.ofReal_im]
        congr 1
        ring
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with Y hY n
      rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, him Y, Complex.ofReal_im,
        Complex.zero_im, show (I * (c : ℂ)).im = c by simp]
      apply Real.exp_le_exp.mpr
      have h1 : c ≤ c / Y := le_div_self hc.le hY.1 hY.2.le
      have h2 : 0 ≤ π * (n : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  rw [tsum_ite_eq] at key
  exact key

/-! ## 3. 純虚数点での変換公式:√a · θ(ia) = θ(i/a) -/

lemma theta_imag (a : ℝ) (ha : 0 < a) :
    ((Real.sqrt a : ℝ) : ℂ) * jacobiTheta₂ 0 (I * a) = jacobiTheta₂ 0 (I / a) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have h1 : -I * (I * (a : ℂ)) = a := by linear_combination (-(a : ℂ)) * I_sq
  have h2 : -1 / (I * (a : ℂ)) = I / a := by
    rw [div_eq_div_iff (mul_ne_zero I_ne_zero ha0) ha0]
    linear_combination (-(a : ℂ)) * I_sq
  rw [jacobiTheta₂_functional_equation 0 (I * a), h1, h2, cpow_half_ofReal ha.le, zero_div]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  field_simp

/-! ## 4. 偶奇分解:θ(iY - N/2) = (-i)^N θ(iY) + (1-(-i)^N) θ(4iY)(任意の N) -/

lemma theta_shift (N : ℕ) (Y : ℝ) (hY : 0 < Y) :
    jacobiTheta₂ 0 (I * Y - N / 2) =
      (-I) ^ N * jacobiTheta₂ 0 (I * Y) + (1 - (-I) ^ N) * jacobiTheta₂ 0 (4 * (I * Y)) := by
  have him1 : 0 < (I * (Y : ℂ)).im := by simpa using hY
  have him4 : 0 < (4 * (I * (Y : ℂ))).im := by
    have : (4 * (I * (Y : ℂ))).im = 4 * Y := by simp [Complex.mul_im]
    rw [this]; linarith
  have himσ : 0 < (I * (Y : ℂ) - N / 2).im := by simpa using hY
  have hI : cexp (-((π : ℂ) / 2) * I) = -I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  let E : ℤ → ℂ := fun n => if Even n then jacobiTheta₂_term n 0 (I * Y) else 0
  have hE : HasSum E (jacobiTheta₂ 0 (4 * (I * Y))) := by
    have inj : Function.Injective (fun m : ℤ => 2 * m) := by
      intro a b h; simpa using h
    have hz : ∀ n ∉ Set.range (fun m : ℤ => 2 * m), E n = 0 := by
      intro n hn
      simp only [E]
      rw [ite_eq_right]
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by change 2 * k = k + k; ring⟩
    rw [← inj.hasSum_iff hz]
    convert hasSum_jacobiTheta₂_term 0 him4 using 1
    funext m
    simp only [Function.comp_apply, E]
    rw [ite_eq_left (even_two_mul m)]
    simp only [jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hsum := ((hasSum_jacobiTheta₂_term 0 him1).mul_left ((-I) ^ N)).add
    (hE.mul_left (1 - (-I) ^ N))
  refine (hasSum_jacobiTheta₂_term 0 himσ).unique ?_
  convert hsum using 1
  funext n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- n 偶数:e^{-πi n² N/2} = 1
    have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [E, ite_eq_left hev]
    have key : jacobiTheta₂_term (k + k) 0 (I * Y - N / 2) =
        jacobiTheta₂_term (k + k) 0 (I * Y) := by
      simp only [jacobiTheta₂_term]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(N * k ^ 2), by push_cast; ring⟩
    rw [key]; ring
  · -- n 奇数:e^{-πi n² N/2} = (-i)^N
    have hod : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [E, ite_eq_right hod]
    have key : jacobiTheta₂_term (2 * k + 1) 0 (I * Y - N / 2) =
        (-I) ^ N * jacobiTheta₂_term (2 * k + 1) 0 (I * Y) := by
      rw [← hI, ← Complex.exp_nat_mul]
      simp only [jacobiTheta₂_term]
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(N * (k ^ 2 + k)), by push_cast; ring⟩
    rw [key]; ring

/-! ## 5. 剰余類分解:θ(2/N + w) を n mod N で分け、各類に関数等式を適用 -/

lemma theta_residue (N : ℕ) (hN0 : 0 < N) (w : ℂ) (hw : 0 < w.im) :
    jacobiTheta₂ 0 (2 / N + w) =
      1 / (-I * ((N : ℂ) ^ 2 * w)) ^ (1 / 2 : ℂ) *
        ∑ r ∈ Finset.range N,
          cexp (2 * π * I * r ^ 2 / N) * jacobiTheta₂ (r / N) (-1 / ((N : ℂ) ^ 2 * w)) := by
  have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h2N : (2 / (N : ℂ)).im = 0 := by
    rw [show (2 : ℂ) / N = ((2 / N : ℝ) : ℂ) by norm_num, Complex.ofReal_im]
  have hτ : 0 < (2 / (N : ℂ) + w).im := by
    rw [Complex.add_im, h2N, zero_add]; exact hw
  have hT : 0 < ((N : ℂ) ^ 2 * w).im := by
    rw [show (N : ℂ) ^ 2 * w = (((N : ℝ) ^ 2 : ℝ) : ℂ) * w by norm_num,
      Complex.im_ofReal_mul]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hN0) 2) hw
  let f : ℤ → ℂ := fun n => jacobiTheta₂_term n 0 (2 / (N : ℂ) + w)
  -- 剰余類 r の部分和
  have hA : ∀ r : ℕ, HasSum (fun m : ℤ => f (N * m + r))
      (cexp (2 * π * I * r ^ 2 / N) * cexp (π * I * r ^ 2 * w) *
        jacobiTheta₂ (r * N * w) ((N : ℂ) ^ 2 * w)) := by
    intro r
    have h := (hasSum_jacobiTheta₂_term ((r : ℂ) * N * w) hT).mul_left
      (cexp (2 * π * I * r ^ 2 / N) * cexp (π * I * r ^ 2 * w))
    convert h using 1
    funext m
    simp only [f, jacobiTheta₂_term]
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨N * m ^ 2 + 2 * m * r, ?_⟩
    push_cast
    field_simp
    ring
  -- 各剰余類に関数等式
  have hA' : ∀ r : ℕ,
      cexp (2 * π * I * r ^ 2 / N) * cexp (π * I * r ^ 2 * w) *
        jacobiTheta₂ (r * N * w) ((N : ℂ) ^ 2 * w) =
      1 / (-I * ((N : ℂ) ^ 2 * w)) ^ (1 / 2 : ℂ) *
        (cexp (2 * π * I * r ^ 2 / N) * jacobiTheta₂ (r / N) (-1 / ((N : ℂ) ^ 2 * w))) := by
    intro r
    have e1 : π * I * (r : ℂ) ^ 2 * w + -π * I * ((r : ℂ) * N * w) ^ 2 / ((N : ℂ) ^ 2 * w) = 0 := by
      field_simp; ring
    have e2 : (r : ℂ) * N * w / ((N : ℂ) ^ 2 * w) = r / N := by field_simp
    have hexp : cexp (π * I * r ^ 2 * w) *
        cexp (-π * I * ((r : ℂ) * N * w) ^ 2 / ((N : ℂ) ^ 2 * w)) = 1 := by
      rw [← Complex.exp_add, e1, Complex.exp_zero]
    rw [jacobiTheta₂_functional_equation ((r : ℂ) * N * w) ((N : ℂ) ^ 2 * w), e2]
    linear_combination (1 / (-I * ((N : ℂ) ^ 2 * w)) ^ (1 / 2 : ℂ) *
      cexp (2 * π * I * r ^ 2 / N) * jacobiTheta₂ (r / N) (-1 / ((N : ℂ) ^ 2 * w))) * hexp
  -- 剰余類の和で全体を書く
  have hfull : HasSum f (∑ r ∈ Finset.range N,
      cexp (2 * π * I * r ^ 2 / N) * cexp (π * I * r ^ 2 * w) *
        jacobiTheta₂ (r * N * w) ((N : ℂ) ^ 2 * w)) := by
    let F : ℕ → ℤ → ℂ := fun r n => if (n % (N : ℤ)).toNat = r then f n else 0
    have hF : ∀ r ∈ Finset.range N, HasSum (F r)
        (cexp (2 * π * I * r ^ 2 / N) * cexp (π * I * r ^ 2 * w) *
          jacobiTheta₂ (r * N * w) ((N : ℂ) ^ 2 * w)) := by
      intro r hr
      have hr' : r < N := Finset.mem_range.mp hr
      have inj : Function.Injective (fun m : ℤ => (N : ℤ) * m + r) := by
        intro a b h
        simp only at h
        exact mul_left_cancel₀ hNz (add_right_cancel h)
      have hz : ∀ n ∉ Set.range (fun m : ℤ => (N : ℤ) * m + r), F r n = 0 := by
        intro n hn
        simp only [F]
        rw [ite_eq_right]
        intro h
        apply hn
        refine ⟨n / N, ?_⟩
        have h0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg _ hNz
        have h1 : n % (N : ℤ) = r := by rw [← h, Int.toNat_of_nonneg h0]
        change (N : ℤ) * (n / N) + r = n
        rw [← h1]
        exact Int.mul_ediv_add_emod n N
      rw [← inj.hasSum_iff hz]
      convert hA r using 1
      funext m
      simp only [Function.comp_apply, F]
      rw [ite_eq_left]
      rw [show (N : ℤ) * m + r = r + N * m by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr'), Int.toNat_natCast]
    have hs := hasSum_sum hF
    convert hs using 1
    funext n
    simp only [F]
    rw [Finset.sum_ite_eq, ite_eq_left]
    rw [Finset.mem_range]
    have h0 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg _ hNz
    have h1 : n % (N : ℤ) < N := Int.emod_lt_of_pos _ hNpos
    generalize n % (N : ℤ) = k at h0 h1 ⊢
    omega
  rw [(hasSum_jacobiTheta₂_term 0 hτ).unique hfull, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => hA' r)

/-! ## 6. 主定理 -/

/-- **2次 Gauss 和**:任意の `N : ℕ` について（`N = 0` では両辺とも `0`）
  `∑_{r mod N} e^{2πi r²/N} = (1+i)/2 · (1+(-i)^N) · √N`。 -/
theorem gauss_sum (N : ℕ) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) =
      (1 + I) / 2 * (1 + (-I) ^ N) * ((Real.sqrt N : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hI : I ≠ 0 := I_ne_zero
  let K : ℝ → ℂ := fun Y => (-I * (1 / ((N : ℂ) / 2 - I * Y))) ^ (1 / 2 : ℂ) /
      (2 * N / ((N : ℂ) / 2 - I * Y)) ^ (1 / 2 : ℂ)
  ---- (A) 偶奇分解側
  have hA : ∀ Y : ℝ, 0 < Y → ((Real.sqrt Y : ℝ) : ℂ) * jacobiTheta₂ 0 (I * Y - N / 2) =
      (-I) ^ N * jacobiTheta₂ 0 (I / Y) +
        (1 - (-I) ^ N) / 2 * jacobiTheta₂ 0 (I / ((4 * Y : ℝ) : ℂ)) := by
    intro Y hY
    rw [theta_shift N Y hY, ← theta_imag Y hY, ← theta_imag (4 * Y) (by linarith),
      show Real.sqrt (4 * Y) = 2 * Real.sqrt Y by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)],
      show (4 : ℂ) * (I * Y) = I * ((4 * Y : ℝ) : ℂ) by push_cast; ring]
    push_cast
    ring
  ---- (B) 剰余類側
  have hB : ∀ Y : ℝ, 0 < Y → ((Real.sqrt Y : ℝ) : ℂ) * jacobiTheta₂ 0 (I * Y - N / 2) =
      K Y * ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) *
        jacobiTheta₂ (r / N) (1 / (2 * N) + I / ((4 * Y : ℝ) : ℂ)) := by
    intro Y hY
    simp only [K]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have hsY : ((Real.sqrt Y : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hY).ne'
    set q : ℂ := (N : ℂ) / 2 - I * Y with hq
    have hq0 : q ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [hq] at this; omega
    set w : ℂ := 2 * I * Y / (N * q) with hw
    have hsum_w : 2 / (N : ℂ) + w = 1 / q := by
      rw [hw]; field_simp; rw [hq]; ring
    have hw_im : 0 < w.im := by
      have h1 : w = 1 / q - 2 / N := by rw [← hsum_w]; ring
      have h2N : (2 / (N : ℂ)).im = 0 := by
        rw [show (2 : ℂ) / N = ((2 / N : ℝ) : ℂ) by norm_num, Complex.ofReal_im]
      have hqim : q.im = -Y := by rw [hq]; simp
      rw [h1, Complex.sub_im, h2N, sub_zero, one_div, Complex.inv_im, hqim, neg_neg]
      exact div_pos hY (Complex.normSq_pos.mpr hq0)
    have hT1 : -I * ((N : ℂ) ^ 2 * w) = (Y : ℂ) * (2 * N / q) := by
      have : -I * ((N : ℂ) ^ 2 * w) = -(I * I) * ((Y : ℂ) * (2 * N / q)) := by
        rw [hw]; field_simp
      rw [this, I_mul_I]; ring
    have hT2 : -1 / ((N : ℂ) ^ 2 * w) = 1 / (2 * N) + I / ((4 * Y : ℝ) : ℂ) := by
      have hden : (2 * N * I * Y : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hN') hI) hY'
      have h1 : -1 / ((N : ℂ) ^ 2 * w) = -q / (2 * N * I * Y) := by
        rw [hw]; field_simp
      have h2 : (1 / (2 * (N : ℂ)) + I / ((4 * Y : ℝ) : ℂ)) * (2 * N * I * Y) =
          I * Y + I * I * N / 2 := by
        push_cast; field_simp; ring
      rw [h1, div_eq_iff hden, h2, I_mul_I, hq]
      ring
    have hu : (2 * (N : ℂ) / q) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hN') hq0
    have hcp : (-I * (1 / q)) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h; exact absurd h (mul_ne_zero (neg_ne_zero.mpr hI) (one_div_ne_zero hq0))
    have hcu : (2 * (N : ℂ) / q) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h; exact absurd h hu
    -- θ(iY - N/2) = (−i/q)^{1/2} θ(1/q)
    have hfe := jacobiTheta₂_functional_equation 0 (1 / q)
    rw [show (-1 : ℂ) / (1 / q) = I * Y - N / 2 by
        rw [div_div_eq_mul_div, div_one, hq]; ring, zero_div] at hfe
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at hfe
    have hσ : jacobiTheta₂ 0 (I * Y - N / 2) =
        (-I * (1 / q)) ^ (1 / 2 : ℂ) * jacobiTheta₂ 0 (1 / q) := by
      rw [hfe, ← mul_assoc, mul_one_div_cancel hcp, one_mul]
    -- θ(1/q) = θ(2/N + w) を剰余類分解
    have hres := theta_residue N hN0 w hw_im
    rw [hsum_w, hT1, hT2, ofReal_mul_cpow hY hu, cpow_half_ofReal hY.le] at hres
    rw [hσ, hres]
    generalize (2 * (N : ℂ) / q) ^ (1 / 2 : ℂ) = B at hcu ⊢
    generalize (-I * (1 / q)) ^ (1 / 2 : ℂ) = A
    field_simp
  ---- 極限
  have TA1 : Tendsto (fun Y : ℝ => jacobiTheta₂ 0 (I / Y)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_theta 0 0 1 one_pos).congr (fun Y => by congr 1; push_cast; ring)
  have TA4 : Tendsto (fun Y : ℝ => jacobiTheta₂ 0 (I / ((4 * Y : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_theta 0 0 (1 / 4) (by norm_num)).congr
      (fun Y => by congr 1; push_cast; ring)
  have TB : ∀ r : ℕ, Tendsto (fun Y : ℝ => jacobiTheta₂ ((r : ℂ) / N)
      (1 / (2 * N) + I / ((4 * Y : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := fun r =>
    (tendsto_theta ((r : ℝ) / N) (1 / (2 * (N : ℝ))) (1 / 4) (by norm_num)).congr
      (fun Y => by congr 1 <;> push_cast <;> ring)
  -- K の連続性と K(0) の値
  have hq0' : ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ)) ≠ 0 := by simpa using hN0.ne'
  have hqc : ContinuousAt (fun Y : ℝ => (N : ℂ) / 2 - I * Y) 0 :=
    continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
  have ha0 : -I * (1 / ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ))) = ((2 / N : ℝ) : ℂ) * (-I) := by
    rw [Complex.ofReal_zero, mul_zero, sub_zero, one_div_div]; push_cast; ring
  have hu0 : 2 * (N : ℂ) / ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ)) = 4 := by
    rw [Complex.ofReal_zero, mul_zero, sub_zero, div_eq_iff (by simpa using hN0.ne')]; ring
  have hv1 : (((2 / N : ℝ) : ℂ) * (-I)) ^ (1 / 2 : ℂ) = (1 - I) / ((Real.sqrt N : ℝ) : ℂ) := by
    apply cpow_half_eq
    · rw [Complex.div_ofReal_re]; simp [hN0]
    · rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        show (1 - I) ^ 2 = -2 * I by linear_combination I_sq]
      push_cast; ring
  have hv2 : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := cpow_half_eq (by norm_num) (by norm_num)
  have hKc : ContinuousAt K 0 := by
    have h1 : ContinuousAt (fun Y : ℝ => -I * (1 / ((N : ℂ) / 2 - I * Y))) 0 :=
      continuousAt_const.mul
        (ContinuousAt.div (f := fun _ : ℝ => (1 : ℂ)) continuousAt_const hqc hq0')
    have h2 : ContinuousAt (fun Y : ℝ => 2 * (N : ℂ) / ((N : ℂ) / 2 - I * Y)) 0 :=
      ContinuousAt.div (f := fun _ : ℝ => 2 * (N : ℂ)) continuousAt_const hqc hq0'
    have hs1 : (-I * (1 / ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ)))) ∈ Complex.slitPlane := by
      rw [ha0, Complex.mem_slitPlane_iff]; right; simp [hN0.ne']
    have hs2 : (2 * (N : ℂ) / ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ))) ∈ Complex.slitPlane := by
      rw [hu0, Complex.mem_slitPlane_iff]; left; norm_num
    have hne : (2 * (N : ℂ) / ((N : ℂ) / 2 - I * ((0 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [hu0, hv2]; norm_num
    exact (h1.cpow continuousAt_const hs1).div (h2.cpow continuousAt_const hs2) hne
  have hK0 : K 0 = (1 - I) / ((Real.sqrt N : ℝ) : ℂ) / 2 := by
    simp only [K]; rw [ha0, hu0, hv1, hv2]
  -- 同じ関数の 2 つの極限
  have hLA : Tendsto (fun Y : ℝ => ((Real.sqrt Y : ℝ) : ℂ) * jacobiTheta₂ 0 (I * Y - N / 2))
      (𝓝[>] 0) (𝓝 ((-I) ^ N * 1 + (1 - (-I) ^ N) / 2 * 1)) := by
    refine ((TA1.const_mul ((-I) ^ N)).add (TA4.const_mul ((1 - (-I) ^ N) / 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact (hA Y hY).symm
  have hLB : Tendsto (fun Y : ℝ => ((Real.sqrt Y : ℝ) : ℂ) * jacobiTheta₂ 0 (I * Y - N / 2))
      (𝓝[>] 0) (𝓝 (K 0 * ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) * 1)) := by
    refine ((hKc.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_finsetSum _ (fun r _ => (TB r).const_mul _))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact (hB Y hY).symm
  have hlim := tendsto_nhds_unique hLA hLB
  rw [hK0] at hlim
  simp only [mul_one] at hlim
  have hs : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN0)).ne'
  have hs1 : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination (-(1 + I) * ((Real.sqrt N : ℝ) : ℂ)) * hlim +
    ((∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N)) / 2) * I_sq +
    (-(1 - I ^ 2) * (∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N)) / 2) * hs1

/-! ## 7. 符号決定（N mod 4 による場合分け） -/

lemma neg_I_pow_mod_four (N : ℕ) : (-I : ℂ) ^ N = (-I) ^ (N % 4) := by
  have h4 : (-I : ℂ) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
  conv_lhs => rw [← Nat.div_add_mod N 4, pow_add, pow_mul, h4, one_pow, one_mul]

/-- 奇数 `N` について
  `∑_{r mod N} e^{2πi r²/N} = √N`(`N ≡ 1 mod 4`)、`i√N`(`N ≡ 3 mod 4`)。 -/
theorem gauss_sum_odd (N : ℕ) (hN : Odd N) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) =
      if N % 4 = 1 then ((Real.sqrt N : ℝ) : ℂ) else I * ((Real.sqrt N : ℝ) : ℂ) := by
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  rw [gauss_sum N, neg_I_pow_mod_four]
  split_ifs with h
  · rw [h, pow_one]
    linear_combination (-(1 : ℂ) / 2 * ((Real.sqrt N : ℝ) : ℂ)) * I_sq
  · rw [show N % 4 = 3 by omega]
    linear_combination ((1 - I - I ^ 2) / 2 * ((Real.sqrt N : ℝ) : ℂ)) * I_sq

/-- 偶数 `N` について
  `∑_{r mod N} e^{2πi r²/N} = (1+i)√N`(`N ≡ 0 mod 4`)、`0`(`N ≡ 2 mod 4`)。 -/
theorem gauss_sum_even (N : ℕ) (hN : Even N) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) =
      if N % 4 = 0 then (1 + I) * ((Real.sqrt N : ℝ) : ℂ) else 0 := by
  have hmod : N % 2 = 0 := Nat.even_iff.mp hN
  rw [gauss_sum N, neg_I_pow_mod_four]
  split_ifs with h
  · rw [h, pow_zero]
    ring
  · rw [show N % 4 = 2 by omega]
    linear_combination ((1 + I) / 2 * ((Real.sqrt N : ℝ) : ℂ)) * I_sq

end QuadraticGaussSum
