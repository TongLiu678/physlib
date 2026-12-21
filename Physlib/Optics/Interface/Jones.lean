/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Interface.Fresnel
public import Physlib.Optics.Polarization.Jones

/-!

# Fresnel Jones Matrices for Planar Interfaces

Diagonal Jones-matrix representation of Fresnel reflection and transmission at a lossless planar
dielectric interface in the `(s, p)` plane-of-incidence basis, yielding vector-level energy
conservation for arbitrary incident polarization states.

## i. Overview

Given a `Optics.Interface.PlanarDielectricInterface` and `Optics.Interface.SnellGeometry`, the
eigenpolarizations aligned with the plane of incidence are `s` (index `0`) and `p` (index `1`).
Reflection and transmission are therefore represented by diagonal `Optics.JonesMatrix` operators
`reflectionJonesMatrix` and `transmissionJonesMatrix` acting on `Optics.JonesVector`.

## ii. Key results

- `Optics.Interface.SnellGeometry.reflectionJonesMatrix` : Diagonal `(r_s, r_p)` Jones matrix.
- `Optics.Interface.SnellGeometry.transmissionJonesMatrix` : Diagonal `(t_s, t_p)` Jones matrix.
- `Optics.Interface.SnellGeometry.intensity_balance` : Vector-level Fresnel energy balance.

## iii. Table of contents

- A. Diagonal reflection and transmission Jones matrices
- B. Vector-level Fresnel intensity conservation

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.5. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

namespace Optics
namespace Interface
namespace SnellGeometry

variable {I : PlanarDielectricInterface}

/-!

## A. Diagonal reflection and transmission Jones matrices

-/

/-- Reflection Jones matrix in the `(s, p)` basis (`0 ↦ s`, `1 ↦ p`). -/
noncomputable def reflectionJonesMatrix (g : SnellGeometry I) : JonesMatrix :=
  ⟨Matrix.diagonal ![(g.reflectionCoeff .s : ℂ), (g.reflectionCoeff .p : ℂ)]⟩

/-- Transmission Jones matrix in the `(s, p)` basis (`0 ↦ s`, `1 ↦ p`). -/
noncomputable def transmissionJonesMatrix (g : SnellGeometry I) : JonesMatrix :=
  ⟨Matrix.diagonal ![(g.transmissionCoeff .s : ℂ), (g.transmissionCoeff .p : ℂ)]⟩

@[simp]
lemma reflectionJonesMatrix_smul_s (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).val 0 = (g.reflectionCoeff .s : ℂ) * v.val 0 := by
  simp [JonesMatrix.val_smul, reflectionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma reflectionJonesMatrix_smul_p (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).val 1 = (g.reflectionCoeff .p : ℂ) * v.val 1 := by
  simp [JonesMatrix.val_smul, reflectionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma transmissionJonesMatrix_smul_s (g : SnellGeometry I) (v : JonesVector) :
    (g.transmissionJonesMatrix • v).val 0 = (g.transmissionCoeff .s : ℂ) * v.val 0 := by
  simp [JonesMatrix.val_smul, transmissionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma transmissionJonesMatrix_smul_p (g : SnellGeometry I) (v : JonesVector) :
    (g.transmissionJonesMatrix • v).val 1 = (g.transmissionCoeff .p : ℂ) * v.val 1 := by
  simp [JonesMatrix.val_smul, transmissionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-!

## B. Vector-level Fresnel intensity conservation

-/

/-- Vector-level energy conservation `‖r • v‖² + (n₂ cos θ₂ / (n₁ cos θ₁)) ‖t • v‖² = ‖v‖²`
for an arbitrary incident Jones vector. -/
lemma intensity_balance (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).intensity +
        ((I.n₂ * Real.cos g.θ₂) / (I.n₁ * Real.cos g.θ₁)) *
          (g.transmissionJonesMatrix • v).intensity =
      v.intensity := by
  rw [JonesVector.intensity, JonesVector.intensity, JonesVector.intensity,
    JonesVector.norm_eq_val, JonesVector.norm_eq_val, JonesVector.norm_eq_val,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [g.reflectionJonesMatrix_smul_s, g.reflectionJonesMatrix_smul_p,
    g.transmissionJonesMatrix_smul_s, g.transmissionJonesMatrix_smul_p]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs := g.reflectance_add_transmittance .s
  have hp := g.reflectance_add_transmittance .p
  rw [reflectance, transmittance] at hs hp
  linear_combination ‖v.val 0‖ ^ 2 * hs + ‖v.val 1‖ ^ 2 * hp

end SnellGeometry
end Interface
end Optics
