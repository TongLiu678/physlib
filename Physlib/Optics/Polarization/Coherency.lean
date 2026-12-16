/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Physlib.Optics.Polarization.Jones

/-!

# Polarization coherency matrices

Coherency matrices describe polarization and incoherent mixtures of light.

## i. Overview

In a fixed transverse basis, a Jones vector `v` gives the outer product `v vᴴ`. Its trace
is the intensity of the beam. Multiplying both amplitudes by a common phase leaves this
matrix unchanged. The zero vector gives the zero matrix.

For mutually incoherent beams, we add the coherency matrices. Adding the Jones vectors
first would retain interference terms. A Jones matrix `J` transforms a coherency matrix
`C` into `J C Jᴴ`, which remains positive semidefinite even when `J` is singular.

## ii. Key results

- `Optics.CoherencyMatrix` : A positive semidefinite complex matrix in two dimensions.
- `Optics.JonesVector.toCoherency` : Coherency matrix of a Jones vector.
- `Optics.JonesVector.toCoherency_trace` : The trace recovers the Jones intensity.
- `Optics.JonesVector.toCoherency_globalPhase` : Invariance under a common phase.
- `Optics.JonesMatrix.actCoherency_toCoherency` : Agreement of the two propagation laws.

## iii. Table of contents

- A. Coherency matrices and incoherent superposition
- B. Coherency matrix of a Jones vector
- C. Propagation through optical elements

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed. [ref: born_wolf_optics]

-/

@[expose] public section

open scoped ComplexOrder Matrix NNReal

namespace Optics

/-!

## A. Coherency matrices and incoherent superposition

-/

/-- A coherency matrix in a fixed pair of transverse directions. -/
@[ext]
structure CoherencyMatrix where
  /-- Underlying `2 × 2` complex coherency matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ
  /-- Positive semidefiniteness ensures nonnegative intensity in every polarization state. -/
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
  mul_smul a b C := by ext i j; simp [mul_assoc]
  smul_zero a := by ext i j; simp
  smul_add a C D := by ext i j; simp [mul_add]
  add_smul a b C := by ext i j; simp [add_mul]
  zero_smul C := by ext i j; simp

/-- Total intensity of a beam, given by the real trace of its coherency matrix. -/
def intensity (C : CoherencyMatrix) : ℝ := C.mat.trace.re

/-- Every beam has nonnegative total intensity. -/
lemma intensity_nonneg (C : CoherencyMatrix) : 0 ≤ C.intensity :=
  (Complex.nonneg_iff.mp C.posSemidef.trace_nonneg).1

/-- Intensities add for incoherent superposition. -/
@[simp]
lemma intensity_add (C D : CoherencyMatrix) :
    (C + D).intensity = C.intensity + D.intensity := by
  simp [intensity]

end CoherencyMatrix

/-!

## B. Coherency matrix of a Jones vector

-/

namespace JonesVector

/-- The outer product `v vᴴ` of a Jones vector with its conjugate transpose. -/
def toCoherency (v : JonesVector) : CoherencyMatrix where
  mat := Matrix.vecMulVec v.val (star v.val)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star v.val

@[simp]
lemma toCoherency_apply (v : JonesVector) (i j : Fin 2) :
    v.toCoherency.mat i j = v.val i * star (v.val j) := rfl

/-- The trace of the outer product recovers the total Jones intensity. -/
@[simp]
lemma toCoherency_trace (v : JonesVector) :
    v.toCoherency.mat.trace = (v.intensity : ℂ) := by
  simp [Matrix.trace_fin_two, intensity, Complex.mul_conj]

@[simp]
lemma toCoherency_intensity (v : JonesVector) :
    v.toCoherency.intensity = v.intensity := by
  simp [CoherencyMatrix.intensity]

/-- A common phase factor on both amplitudes leaves the coherency matrix unchanged. -/
lemma toCoherency_globalPhase (v : JonesVector) (a : ℂ) (ha : ‖a‖ = 1) :
    (a • v).toCoherency = v.toCoherency := by
  have h : a * star a = 1 := by
    simpa [Complex.star_def, ha] using Complex.mul_conj' a
  ext i j
  simp only [toCoherency_apply, smul_val, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (a * star a) * (v.val i * star (v.val j)) := by ac_rfl
    _ = _ := by rw [h, one_mul]

end JonesVector

/-!

## C. Propagation through optical elements

-/

namespace JonesMatrix

/-- A Jones matrix propagates a coherency matrix by congruence. -/
def actCoherency (J : JonesMatrix) (C : CoherencyMatrix) : CoherencyMatrix where
  mat := J.mat * C.mat * J.matᴴ
  posSemidef := C.posSemidef.mul_mul_conjTranspose_same J.mat

/-- The identity optical element leaves every coherency matrix unchanged. -/
@[simp]
lemma one_actCoherency (C : CoherencyMatrix) : (1 : JonesMatrix).actCoherency C = C := by
  apply CoherencyMatrix.ext
  simp [actCoherency]

/-- A Jones matrix preserves incoherent superposition. -/
lemma actCoherency_add (J : JonesMatrix) (C D : CoherencyMatrix) :
    J.actCoherency (C + D) = J.actCoherency C + J.actCoherency D := by
  apply CoherencyMatrix.ext
  simp [actCoherency, Matrix.mul_add, Matrix.add_mul]

/-- In a product of optical elements, the rightmost element acts first. -/
lemma mul_actCoherency (A B : JonesMatrix) (C : CoherencyMatrix) :
    (A * B).actCoherency C = A.actCoherency (B.actCoherency C) := by
  apply CoherencyMatrix.ext
  simp [actCoherency, Matrix.mul_assoc]

/-- Propagating a Jones vector and then taking its outer product gives the same
coherency matrix as propagating the outer product directly. -/
lemma actCoherency_toCoherency (J : JonesMatrix) (v : JonesVector) :
    J.actCoherency v.toCoherency = (J.act v).toCoherency := by
  apply CoherencyMatrix.ext
  simp only [actCoherency, act, JonesVector.toCoherency, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]

end JonesMatrix

end Optics
