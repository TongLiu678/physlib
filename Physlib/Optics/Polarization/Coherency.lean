/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Jones
public import Mathlib.Analysis.Matrix.PosDef

/-!

# Polarization Coherency Matrices

Positive-semidefinite coherency matrices and their transformation under Jones matrices.

## i. Overview

Following the bundled design of `Optics.StokesVector` and `Optics.JonesVector`, this module
introduces `CoherencyMatrix` as a structure bundling a `2 × 2` complex matrix with a proof of
positive semidefiniteness (`Matrix.PosSemidef`). Because `PosSemidef` matrices over `ℂ` are closed
under addition, nonnegative real scaling, and congruence `J C Jᴴ`, `CoherencyMatrix` forms an
`ℝ≥0`-module representing incoherent optical superposition.

The outer product `v vᴴ` has rank one for a nonzero Jones vector and vanishes for the zero
vector. Multiplication by a global phase leaves this matrix unchanged.

## ii. Key results

- `Optics.CoherencyMatrix` : Bundled `2 × 2` complex positive-semidefinite coherency matrix.
- `Optics.JonesVector.toCoherency` : Coherency matrix given by the outer product `v vᴴ`.
- `Optics.JonesMatrix.actCoherency` : Congruence action `J C Jᴴ` preserving `PosSemidef`.
- `Optics.JonesMatrix.actCoherency_one` : Identity Jones matrix acts trivially.
- `Optics.JonesMatrix.actCoherency_mul` : Composition law for successive Jones matrices.
- `Optics.JonesMatrix.actCoherency_toCoherency` : Equivariance with `J • v`.

## iii. Table of contents

- A. Bundled positive-semidefinite coherency matrices
- B. Jones outer products and congruence action

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped ComplexOrder Matrix NNReal

namespace Optics

/-!

## A. Bundled positive-semidefinite coherency matrices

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
lemma mat_zero : (0 : CoherencyMatrix).mat = 0 := rfl

instance : Add CoherencyMatrix where
  add C D := ⟨C.mat + D.mat, C.posSemidef.add D.posSemidef⟩

@[simp]
lemma mat_add (C D : CoherencyMatrix) : (C + D).mat = C.mat + D.mat := rfl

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
lemma mat_smul (a : ℝ≥0) (C : CoherencyMatrix) : (a • C).mat = (a : ℂ) • C.mat := rfl

instance instModuleNNReal : Module ℝ≥0 CoherencyMatrix where
  one_smul C := by ext i j; simp
  mul_smul a b C := by ext i j; simp; ring
  smul_zero a := by ext i j; simp
  smul_add a C D := by ext i j; simp; ring
  add_smul a b C := by ext i j; simp; ring
  zero_smul C := by ext i j; simp

end CoherencyMatrix

/-!

## B. Jones outer products and congruence action

-/

/-- The coherency matrix `v vᴴ` of a Jones vector `v`. -/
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

@[simp]
lemma JonesMatrix.actCoherency_one (C : CoherencyMatrix) :
    (1 : JonesMatrix).actCoherency C = C := by
  ext i j
  simp [JonesMatrix.actCoherency]

lemma JonesMatrix.actCoherency_mul (A B : JonesMatrix) (C : CoherencyMatrix) :
    (A * B).actCoherency C = A.actCoherency (B.actCoherency C) := by
  ext i j
  simp [JonesMatrix.actCoherency, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Applying a Jones matrix before taking the outer product gives the same coherency
matrix as applying the congruence action to the outer product. -/
lemma JonesMatrix.actCoherency_toCoherency (J : JonesMatrix) (v : JonesVector) :
    J.actCoherency v.toCoherency = (J • v).toCoherency := by
  ext i j
  simp [JonesMatrix.actCoherency, JonesMatrix.val_smul, JonesVector.toCoherency,
    Matrix.mul_apply, Matrix.conjTranspose_apply, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul]
  ring

end Optics
