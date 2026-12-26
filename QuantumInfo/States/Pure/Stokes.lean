/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.StokesBargmann
public import QuantumInfo.States.Pure.BlochSphere

/-!

# Pancharatnam phase and the solid angle on the Poincaré sphere

For three pairwise nonorthogonal states the projection phase is minus half the solid angle.

## i. Overview

Dividing the spatial Stokes vector of a fully polarized beam by its intensity gives
a point on the unit sphere. We use the Pauli coordinates `(S₂, S₃, S₁)` to identify
this sphere with the Bloch sphere, preserving orientation.

The intensity factors in the Bargmann invariant are positive and drop out of its argument.
We use the algebraic solid angle `BlochSphere.solidAngle`. Its real representative is
halved before passing to angles modulo `2π`. For antipodal points the return amplitude
vanishes and there is no phase, even though Lean assigns a value to the argument of zero.

## ii. Key results

- `StokesVector.toBlochSphere` normalizes a fully polarized beam.
- `StokesVector.solidAngle_toBlochSphere` relates the solid angle to the Bargmann invariant.
- `StokesVector.pancharatnamPhase_eq_neg_half_solidAngle_iff` gives the phase and its domain.

## iii. Table of contents

- A. Normalized Stokes vectors
- B. Solid angle and projection phase

## iv. References

- S. Pancharatnam, *Generalized theory of interference, and its applications*,
  Proc. Indian Acad. Sci. A **44** (1956), 247–262. [ref: pancharatnam1956]

-/

@[expose] public noncomputable section

open Matrix

namespace Optics
namespace StokesVector

/-!

## A. Normalized Stokes vectors

-/

/-- The normalized Stokes direction of a fully polarized beam in Pauli coordinates. -/
def toBlochSphere (s : StokesVector) (hs : s.IsFullyPolarized) : BlochSphere :=
  ⟨s.s0⁻¹ • WithLp.toLp 2 s.pauliVector, by
    have h : ‖WithLp.toLp 2 s.pauliVector‖ = s.s0 := by
      apply (sq_eq_sq₀ (norm_nonneg _) hs.s0_pos.le).mp
      rw [EuclideanSpace.real_norm_sq_eq, ← hs.stokes_eq]
      simp [pauliVector, Fin.sum_univ_three, add_assoc, add_comm]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hs.s0_pos.le, h,
      inv_mul_cancel₀ hs.s0_pos.ne']⟩

/-- Multiplying the direction by the total intensity recovers the spatial Stokes vector. -/
lemma smul_toBlochSphere (s : StokesVector) (hs : s.IsFullyPolarized) :
    s.s0 • (s.toBlochSphere hs).val.ofLp = s.pauliVector :=
  smul_inv_smul₀ hs.s0_pos.ne' s.pauliVector

/-!

## B. Solid angle and projection phase

-/

variable {s t r : StokesVector}

/-- The Bargmann invariant is the complex number in the solid angle formula multiplied
by one quarter of the product of the three intensities. -/
lemma bargmannInvariant_eq_intensity_mul (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) (hr : r.IsFullyPolarized) :
    let a := (s.toBlochSphere hs).val.ofLp
    let b := (t.toBlochSphere ht).val.ofLp
    let c := (r.toBlochSphere hr).val.ofLp
    bargmannInvariant s t r = ↑(s.s0 * t.s0 * r.s0 / 4) *
      (↑(1 + a ⬝ᵥ b + b ⬝ᵥ c + c ⬝ᵥ a) + ↑(a ⬝ᵥ b ⨯₃ c) * Complex.I) := by
  rw [bargmannInvariant, ← smul_toBlochSphere s hs, ← smul_toBlochSphere t ht,
    ← smul_toBlochSphere r hr]
  simp only [smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [dotProduct_comm (_ ⨯₃ _), triple_product_permutation]
  push_cast
  ring

/-- The algebraic solid angle is twice the argument of the invariant in the same order. -/
lemma solidAngle_toBlochSphere (hs : s.IsFullyPolarized) (ht : t.IsFullyPolarized)
    (hr : r.IsFullyPolarized) :
    BlochSphere.solidAngle (s.toBlochSphere hs) (t.toBlochSphere ht) (r.toBlochSphere hr) =
      2 * (bargmannInvariant s t r).arg := by
  have h : 0 < s.s0 * t.s0 * r.s0 / 4 :=
    div_pos (mul_pos (mul_pos hs.s0_pos ht.s0_pos) hr.s0_pos) (by norm_num)
  rw [bargmannInvariant_eq_intensity_mul hs ht hr, Complex.arg_ofReal_mul h]
  rfl

/-- The projection phase is minus half the solid angle modulo `2π` precisely when
no two polarization directions are antipodal. -/
lemma pancharatnamPhase_eq_neg_half_solidAngle_iff (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) (hr : r.IsFullyPolarized) :
    pancharatnamPhase s t r =
      some (-((BlochSphere.solidAngle (s.toBlochSphere hs) (t.toBlochSphere ht)
        (r.toBlochSphere hr) / 2 : ℝ) : Real.Angle)) ↔
      ¬ s.IsOrthogonal t ∧ ¬ t.IsOrthogonal r ∧ ¬ r.IsOrthogonal s := by
  rw [solidAngle_toBlochSphere hs ht hr, mul_div_cancel_left₀ _ two_ne_zero,
    ← bargmannInvariant_ne_zero_iff hs ht hr]
  simp [pancharatnamPhase, hs, ht, hr]

end StokesVector

namespace JonesVector

/-- A closed Jones projection cycle gives minus half the solid angle of the three
Stokes directions exactly when its Bargmann invariant is nonzero. -/
lemma pancharatnamPhase_eq_neg_half_solidAngle_iff {u v w : JonesVector}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let a := u.toStokes.toBlochSphere ((isFullyPolarized_toStokes_iff u).mpr hu)
    let b := v.toStokes.toBlochSphere ((isFullyPolarized_toStokes_iff v).mpr hv)
    let c := w.toStokes.toBlochSphere ((isFullyPolarized_toStokes_iff w).mpr hw)
    pancharatnamPhase u v w = some (-((BlochSphere.solidAngle a b c / 2 : ℝ) : Real.Angle)) ↔
      bargmannInvariant u v w ≠ 0 := by
  have hs := (isFullyPolarized_toStokes_iff u).mpr hu
  have ht := (isFullyPolarized_toStokes_iff v).mpr hv
  have hr := (isFullyPolarized_toStokes_iff w).mpr hw
  dsimp only
  rw [← pancharatnamPhase_toStokes, ← bargmannInvariant_toStokes,
    StokesVector.pancharatnamPhase_eq_neg_half_solidAngle_iff hs ht hr,
    StokesVector.bargmannInvariant_ne_zero_iff hs ht hr]

end JonesVector

end Optics
