/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

public import Mathlib

/-!
# 3 本の組みひも群と三葉結び目群

3 本の組みひも群
  B₃ = ⟨σ₁, σ₂ | σ₁σ₂σ₁ = σ₂σ₁σ₂⟩
について次を示す。

1. **三葉結び目群との同型**：B₃ ≅ ⟨x, y | x² = y³⟩
   （x ↦ σ₁σ₂σ₁, y ↦ σ₁σ₂、逆向きは σ₁ ↦ y⁻¹x, σ₂ ↦ x⁻¹y²）
2. **非可換性**：置換群 S₃ への準同型を使って、B₃ も三葉結び目群も非可換であることを示す。
   系として三葉結び目群は ℤ（自明な結び目の群）と同型でない。
3. **モジュラー群への全射**：σ₁ ↦ [[1, 1], [0, 1]], σ₂ ↦ [[1, 0], [-1, 1]] は
   B₃ → SL(2, ℤ) の全射を与える。

## 物理との関係
2+1 次元では粒子の入れ替えが組みひも群を生成し（エニオン統計）、
SL(2, ℤ) は 2 次元共形場理論のモジュラー不変性や S 双対性に現れる。
-/

public section

namespace BraidTrefoil

open Matrix
open scoped MatrixGroups

/-! ## 表示群の補題 -/

/-- 関係子 `a * b⁻¹` が関係式に含まれれば、表示群の中で `a = b`。 -/
theorem eq_of_rel {α : Type*} {rels : Set (FreeGroup α)} (a b : FreeGroup α)
    (h : a * b⁻¹ ∈ rels) :
    (QuotientGroup.mk a : PresentedGroup rels) = QuotientGroup.mk b := by
  have h1 : (QuotientGroup.mk (a * b⁻¹) : FreeGroup α ⧸ Subgroup.normalClosure rels) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
  exact mul_inv_eq_one.mp h1

/-! ## 組みひも群 B₃ -/

/-- B₃ の生成元。 -/
inductive BraidGen
  | g1
  | g2

/-- 組みひも関係式 σ₁σ₂σ₁ = σ₂σ₁σ₂。 -/
def braidRels : Set (FreeGroup BraidGen) :=
  {FreeGroup.of BraidGen.g1 * FreeGroup.of BraidGen.g2 * FreeGroup.of BraidGen.g1 *
    (FreeGroup.of BraidGen.g2 * FreeGroup.of BraidGen.g1 * FreeGroup.of BraidGen.g2)⁻¹}

/-- 3 本の組みひも群。 -/
abbrev B3 := PresentedGroup braidRels

def σ₁ : B3 := PresentedGroup.of BraidGen.g1
def σ₂ : B3 := PresentedGroup.of BraidGen.g2

theorem braid_rel : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ := by
  have h := eq_of_rel (rels := braidRels)
    (FreeGroup.of BraidGen.g1 * FreeGroup.of BraidGen.g2 * FreeGroup.of BraidGen.g1)
    (FreeGroup.of BraidGen.g2 * FreeGroup.of BraidGen.g1 * FreeGroup.of BraidGen.g2)
    (Set.mem_singleton _)
  simp only [QuotientGroup.mk_mul] at h
  exact h

/-! ## 三葉結び目群 -/

/-- 三葉結び目群の生成元。 -/
inductive TrefoilGen
  | gx
  | gy

/-- 関係式 x² = y³。 -/
def trefoilRels : Set (FreeGroup TrefoilGen) :=
  {FreeGroup.of TrefoilGen.gx ^ 2 * (FreeGroup.of TrefoilGen.gy ^ 3)⁻¹}

/-- 三葉結び目群 ⟨x, y | x² = y³⟩。 -/
abbrev Trefoil := PresentedGroup trefoilRels

def tx : Trefoil := PresentedGroup.of TrefoilGen.gx
def ty : Trefoil := PresentedGroup.of TrefoilGen.gy

theorem trefoil_rel : tx ^ 2 = ty ^ 3 := by
  have h := eq_of_rel (rels := trefoilRels)
    (FreeGroup.of TrefoilGen.gx ^ 2) (FreeGroup.of TrefoilGen.gy ^ 3)
    (Set.mem_singleton _)
  simp only [QuotientGroup.mk_pow] at h
  exact h

/-! ## B₃ → 三葉結び目群 -/

/-- σ₁ ↦ y⁻¹x, σ₂ ↦ x⁻¹y² -/
def phiGen : BraidGen → Trefoil
  | .g1 => ty⁻¹ * tx
  | .g2 => tx⁻¹ * ty ^ 2

theorem phiGen_rel : ∀ r ∈ braidRels, FreeGroup.lift phiGen r = 1 := by
  intro r hr
  rw [braidRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, phiGen]
  rw [mul_inv_eq_one]
  -- a = y⁻¹x, b = x⁻¹y² とすると aba = x、bab = x⁻¹y³ = x⁻¹x² = x
  have key : tx⁻¹ * ty ^ 3 = tx := by rw [← trefoil_rel]; group
  calc _ = tx := by group
    _ = tx⁻¹ * ty ^ 3 := key.symm
    _ = _ := by group

def phi : B3 →* Trefoil := PresentedGroup.toGroup phiGen_rel

theorem phi_σ₁ : phi σ₁ = ty⁻¹ * tx := by simp [phi, σ₁, phiGen]
theorem phi_σ₂ : phi σ₂ = tx⁻¹ * ty ^ 2 := by simp [phi, σ₂, phiGen]

/-! ## 三葉結び目群 → B₃ -/

/-- x ↦ σ₁σ₂σ₁, y ↦ σ₁σ₂ -/
def psiGen : TrefoilGen → B3
  | .gx => σ₁ * σ₂ * σ₁
  | .gy => σ₁ * σ₂

theorem psiGen_rel : ∀ r ∈ trefoilRels, FreeGroup.lift psiGen r = 1 := by
  intro r hr
  rw [trefoilRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, psiGen]
  rw [mul_inv_eq_one]
  -- (σ₁σ₂σ₁)² = (σ₁σ₂σ₁)(σ₂σ₁σ₂) = (σ₁σ₂)³
  calc _ = (σ₁ * σ₂ * σ₁) * (σ₂ * σ₁ * σ₂) := by rw [← braid_rel, sq]
    _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

def psi : Trefoil →* B3 := PresentedGroup.toGroup psiGen_rel

theorem psi_tx : psi tx = σ₁ * σ₂ * σ₁ := by simp [psi, tx, psiGen]
theorem psi_ty : psi ty = σ₁ * σ₂ := by simp [psi, ty, psiGen]

/-! ## 同型 -/

theorem psi_comp_phi : psi.comp phi = MonoidHom.id B3 := by
  apply PresentedGroup.ext
  intro g
  cases g with
  | g1 =>
    change psi (phi σ₁) = σ₁
    rw [phi_σ₁, map_mul, map_inv, psi_tx, psi_ty]
    group
  | g2 =>
    change psi (phi σ₂) = σ₂
    rw [phi_σ₂, map_mul, map_inv, map_pow, psi_tx, psi_ty, sq]
    group

theorem phi_comp_psi : phi.comp psi = MonoidHom.id Trefoil := by
  apply PresentedGroup.ext
  intro g
  cases g with
  | gx =>
    change phi (psi tx) = tx
    rw [psi_tx, map_mul, map_mul, phi_σ₁, phi_σ₂]
    group
  | gy =>
    change phi (psi ty) = ty
    rw [psi_ty, map_mul, phi_σ₁, phi_σ₂]
    group

/-- **B₃ と三葉結び目群の同型**。 -/
def braidTrefoilEquiv : B3 ≃* Trefoil :=
  MonoidHom.toMulEquiv phi psi psi_comp_phi phi_comp_psi

/-! ## 非可換性 -/

/-- ひもの置換：σ₁ ↦ (0 1), σ₂ ↦ (1 2) -/
def permGen : BraidGen → Equiv.Perm (Fin 3)
  | .g1 => Equiv.swap 0 1
  | .g2 => Equiv.swap 1 2

theorem permGen_rel : ∀ r ∈ braidRels, FreeGroup.lift permGen r = 1 := by
  intro r hr
  rw [braidRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, permGen]
  decide

/-- 組みひもに、端点の置換を対応させる準同型 B₃ → S₃。 -/
def toPerm : B3 →* Equiv.Perm (Fin 3) := PresentedGroup.toGroup permGen_rel

theorem toPerm_σ₁ : toPerm σ₁ = Equiv.swap 0 1 := by simp [toPerm, σ₁, permGen]
theorem toPerm_σ₂ : toPerm σ₂ = Equiv.swap 1 2 := by simp [toPerm, σ₂, permGen]

/-- B₃ は非可換。 -/
theorem braid_not_comm : σ₁ * σ₂ ≠ σ₂ * σ₁ := by
  intro h
  have h' := congrArg toPerm h
  rw [map_mul, map_mul, toPerm_σ₁, toPerm_σ₂] at h'
  exact absurd h' (by decide)

/-- x ↦ 互換 (0 1), y ↦ 3-サイクル (0 1)(1 2) -/
def s3Gen : TrefoilGen → Equiv.Perm (Fin 3)
  | .gx => Equiv.swap 0 1
  | .gy => Equiv.swap 0 1 * Equiv.swap 1 2

theorem s3Gen_rel : ∀ r ∈ trefoilRels, FreeGroup.lift s3Gen r = 1 := by
  intro r hr
  rw [trefoilRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, s3Gen]
  decide

def toS3 : Trefoil →* Equiv.Perm (Fin 3) := PresentedGroup.toGroup s3Gen_rel

theorem toS3_tx : toS3 tx = Equiv.swap 0 1 := by simp [toS3, tx, s3Gen]
theorem toS3_ty : toS3 ty = Equiv.swap 0 1 * Equiv.swap 1 2 := by simp [toS3, ty, s3Gen]

/-- 三葉結び目群は非可換。 -/
theorem trefoil_not_comm : tx * ty ≠ ty * tx := by
  intro h
  have h' := congrArg toS3 h
  rw [map_mul, map_mul, toS3_tx, toS3_ty] at h'
  exact absurd h' (by decide)

/-- 三葉結び目群は、自明な結び目の群 ℤ と同型でない。 -/
theorem trefoil_not_iso_int (e : Trefoil ≃* Multiplicative ℤ) : False := by
  apply trefoil_not_comm
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-! ## モジュラー群 SL(2, ℤ) への全射 -/

/-- [[1, 0], [-1, 1]] -/
def Um : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by norm_num [Matrix.det_fin_two_of]⟩

theorem coe_Um : (Um : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := (rfl)

/-- T = [[1, 1], [0, 1]] と U は組みひも関係式を満たす。 -/
theorem T_Um_braid :
    ModularGroup.T * Um * ModularGroup.T = Um * ModularGroup.T * Um := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, coe_Um]
  norm_num [Matrix.mul_fin_two]

/-- TUT = S⁻¹（S = [[0, -1], [1, 0]]）。 -/
theorem TUT_mul_S : ModularGroup.T * Um * ModularGroup.T * ModularGroup.S = 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    ModularGroup.coe_T, ModularGroup.coe_S, coe_Um]
  norm_num [Matrix.mul_fin_two]
  exact Matrix.one_fin_two.symm

theorem TUT_inv : (ModularGroup.T * Um * ModularGroup.T)⁻¹ = ModularGroup.S :=
  inv_eq_of_mul_eq_one_right TUT_mul_S

def sl2Gen : BraidGen → SL(2, ℤ)
  | .g1 => ModularGroup.T
  | .g2 => Um

theorem sl2Gen_rel : ∀ r ∈ braidRels, FreeGroup.lift sl2Gen r = 1 := by
  intro r hr
  rw [braidRels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, sl2Gen]
  rw [mul_inv_eq_one]
  exact T_Um_braid

/-- B₃ → SL(2, ℤ) -/
def toSL2 : B3 →* SL(2, ℤ) := PresentedGroup.toGroup sl2Gen_rel

theorem toSL2_σ₁ : toSL2 σ₁ = ModularGroup.T := by simp [toSL2, σ₁, sl2Gen]
theorem toSL2_σ₂ : toSL2 σ₂ = Um := by simp [toSL2, σ₂, sl2Gen]

/-- **B₃ → SL(2, ℤ) は全射**。SL(2, ℤ) が S, T で生成されることと、
T = ρ(σ₁), S = ρ((σ₁σ₂σ₁)⁻¹) から従う。 -/
theorem toSL2_surjective : Function.Surjective toSL2 := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact MonoidHom.mem_range.mpr ⟨(σ₁ * σ₂ * σ₁)⁻¹, by
      rw [map_inv, map_mul, map_mul, toSL2_σ₁, toSL2_σ₂, TUT_inv]⟩
  · exact MonoidHom.mem_range.mpr ⟨σ₁, toSL2_σ₁⟩

end BraidTrefoil
