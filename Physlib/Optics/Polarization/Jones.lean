/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!

# Jones and Coherency Calculus

Bundled `JonesVector`, `JonesMatrix`, and positive-semidefinite `CoherencyMatrix` types
for classical polarization optics.

## i. Overview

Following the bundled design of `Optics.StokesVector`, this module separates complex Jones
vectors (`JonesVector`), `2 × 2` optical transfer matrices (`JonesMatrix`), and Hermitian
positive-semidefinite coherency matrices (`CoherencyMatrix`) into distinct structures so
that incompatible objects cannot be added together directly.

We define the linear/algebraic operations on each type (`AddCommMonoid` and `Module ℂ` on
`JonesVector`, `Monoid` on `JonesMatrix`, `AddCommMonoid` and `Module ℝ≥0` on
`CoherencyMatrix`), the action of a `JonesMatrix` on `JonesVector` and `CoherencyMatrix`,
and compatibility with the rank-one embedding `JonesVector.toCoherency`.

## ii. Key results

- `Optics.JonesVector` : Two-component complex transverse electric-field amplitude.
- `Optics.JonesMatrix` : Deterministic `2 × 2` complex Jones optical element.
- `Optics.CoherencyMatrix` : Bundled `2 × 2` complex positive-semidefinite coherency matrix.
- `Optics.JonesVector.toCoherency` : Rank-one positive-semidefinite coherency embedding.
- `Optics.JonesMatrix.actCoherency` : Congruence action `J C Jᴴ` preserving `PosSemidef`.
- `Optics.JonesMatrix.actCoherency_toCoherency` : Equivariance with `JonesMatrix.act`.

## iii. Table of contents

- A. Bundled Jones vectors
- B. Bundled Jones matrices
- C. Positive-semidefinite coherency matrices

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped ComplexOrder Matrix NNReal

namespace Optics

/-!

## A. Bundled Jones vectors

-/

/-- A bundled two-component complex Jones vector representing transverse electric field
amplitudes. -/
@[ext]
structure JonesVector where
  /-- Transverse complex amplitude components. -/
  val : Fin 2 → ℂ

namespace JonesVector

instance : Zero JonesVector where
  zero := ⟨0⟩

@[simp]
lemma zero_val : (0 : JonesVector).val = 0 := rfl

instance : Add JonesVector where
  add u v := ⟨u.val + v.val⟩

@[simp]
lemma add_val (u v : JonesVector) : (u + v).val = u.val + v.val := rfl

instance instAddCommMonoid : AddCommMonoid JonesVector where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  add_comm u v := by ext i; exact add_comm _ _
  nsmul := nsmulRec

instance : SMul ℂ JonesVector where
  smul c v := ⟨c • v.val⟩

@[simp]
lemma smul_val (c : ℂ) (v : JonesVector) : (c • v).val = c • v.val := rfl

instance instModuleComplex : Module ℂ JonesVector where
  one_smul v := by ext i; simp
  mul_smul a b v := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a u v := by ext i; simp [mul_add]
  add_smul a b v := by ext i; simp [add_mul]
  zero_smul v := by ext i; simp

/-- Total intensity `‖v 0‖² + ‖v 1‖²` of a Jones vector. -/
def intensity (v : JonesVector) : ℝ :=
  Complex.normSq (v.val 0) + Complex.normSq (v.val 1)

/-- The intensity of a Jones vector is nonnegative. -/
lemma intensity_nonneg (v : JonesVector) : 0 ≤ v.intensity :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

end JonesVector

/-!

## B. Bundled Jones matrices

-/

/-- A bundled deterministic `2 × 2` complex Jones matrix acting on `JonesVector`. -/
@[ext]
structure JonesMatrix where
  /-- Underlying `2 × 2` complex transfer matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

namespace JonesMatrix

instance : One JonesMatrix where
  one := ⟨1⟩

@[simp]
lemma one_mat : (1 : JonesMatrix).mat = 1 := rfl

instance : Mul JonesMatrix where
  mul A B := ⟨A.mat * B.mat⟩

@[simp]
lemma mul_mat (A B : JonesMatrix) : (A * B).mat = A.mat * B.mat := rfl

instance instMonoid : Monoid JonesMatrix where
  mul_assoc A B C := by ext i j; simp [Matrix.mul_assoc]
  one_mul A := by ext i j; simp
  mul_one A := by ext i j; simp
  npow := npowRec

/-- Action of a Jones matrix on a Jones vector. -/
def act (J : JonesMatrix) (v : JonesVector) : JonesVector :=
  ⟨J.mat *ᵥ v.val⟩

/-- The identity Jones matrix acts trivially on any Jones vector. -/
@[simp]
lemma one_act (v : JonesVector) : (1 : JonesMatrix).act v = v := by
  ext i
  simp [act]

/-- Multiplicative Jones matrices act associatively on Jones vectors. -/
lemma mul_act (A B : JonesMatrix) (v : JonesVector) :
    (A * B).act v = A.act (B.act v) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

end JonesMatrix

/-!

## C. Positive-semidefinite coherency matrices

-/

/-- A bundled `2 × 2` complex coherency matrix carrying a positive-semidefiniteness proof. -/
@[ext]
structure CoherencyMatrix where
  /-- Underlying `2 × 2` complex coherency matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ
  /-- Physical positive-semidefiniteness (and hence Hermiticity) of the coherency matrix. -/
  posSemidef : mat.PosSemidef

namespace CoherencyMatrix

instance : Zero CoherencyMatrix where
  zero := ⟨0, Matrix.PosSemidef.zero⟩

@[simp]
lemma zero_mat : (0 : CoherencyMatrix).mat = 0 := rfl

instance : Add CoherencyMatrix where
  add C D := ⟨C.mat + D.mat, C.posSemidef.add D.posSemidef⟩

@[simp]
lemma add_mat (C D : CoherencyMatrix) : (C + D).mat = C.mat + D.mat := rfl

instance instAddCommMonoid : AddCommMonoid CoherencyMatrix where
  add_assoc C D E := by ext i j; simp [add_assoc]
  zero_add C := by ext i j; simp
  add_zero C := by ext i j; simp
  add_comm C D := by ext i j; simp [add_comm]
  nsmul := nsmulRec

instance : SMul ℝ≥0 CoherencyMatrix where
  smul a C :=
    ⟨(a : ℂ) • C.mat, C.posSemidef.smul (RCLike.ofReal_nonneg.mpr a.coe_nonneg)⟩

@[simp]
lemma smul_mat (a : ℝ≥0) (C : CoherencyMatrix) : (a • C).mat = (a : ℂ) • C.mat := rfl

instance instModuleNNReal : Module ℝ≥0 CoherencyMatrix where
  one_smul C := by ext i j; simp
  mul_smul a b C := by ext i j; simp; ring
  smul_zero a := by ext i j; simp
  smul_add a C D := by ext i j; simp; ring
  add_smul a b C := by ext i j; simp; ring
  zero_smul C := by ext i j; simp

end CoherencyMatrix

/-- Rank-one coherency matrix induced by a pure Jones vector. -/
def JonesVector.toCoherency (v : JonesVector) : CoherencyMatrix where
  mat := Matrix.of fun i j => v.val i * star (v.val j)
  posSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [star_mul]
    · intro x
      let w : ℂ := star (v.val 0) * x 0 + star (v.val 1) * x 1
      have hq :
          star x ⬝ᵥ (Matrix.of fun i j => v.val i * star (v.val j)) *ᵥ x = star w * w := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
          w, star_add, star_mul, star_star]
        ring
      rw [hq]
      exact star_mul_self_nonneg w

/-- Congruence action `J C Jᴴ` of a Jones matrix on a coherency matrix, preserving
positive semidefiniteness. -/
def JonesMatrix.actCoherency (J : JonesMatrix) (C : CoherencyMatrix) : CoherencyMatrix where
  mat := J.mat * C.mat * J.matᴴ
  posSemidef := C.posSemidef.mul_mul_conjTranspose_same J.mat

/-- Congruence action of a Jones matrix commutes with embedding a Jones vector into
`CoherencyMatrix`. -/
lemma JonesMatrix.actCoherency_toCoherency (J : JonesMatrix) (v : JonesVector) :
    J.actCoherency v.toCoherency = (J.act v).toCoherency := by
  ext i j
  simp [JonesMatrix.actCoherency, JonesMatrix.act, JonesVector.toCoherency, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul]
  ring

end Optics
