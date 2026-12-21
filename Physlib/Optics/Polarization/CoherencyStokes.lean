/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Basic
public import Physlib.Optics.Polarization.Coherency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Equivalence Between Stokes Vectors and Coherency Matrices

Exact isomorphism of `ℝ≥0`-cones between bundled physical `Optics.StokesVector` states and
bundled positive-semidefinite `2 × 2` complex `Optics.CoherencyMatrix` states.

## i. Overview

Under the convention `C₀₁ = (S₂ - i S₃) / 2` (equivalently `S₃ = -2 * Im C₀₁`), every physical
Stokes vector `(s0, s1, s2, s3)` obeying `s0 ≥ 0` and `s1² + s2² + s3² ≤ s0²` determines a `2 × 2`
positive-semidefinite coherency matrix, and conversely every `CoherencyMatrix` extracts a valid
`StokesVector`.

The forward/backward maps use a constructive principal-minor criterion for `2 × 2` complex
Hermitian matrices via explicit `L * D * Lᴴ` factorization on the positive first-pivot regime.

## ii. Key results

- `Optics.StokesVector.toCoherency` : Map from bundled `StokesVector` to `CoherencyMatrix`.
- `Optics.CoherencyMatrix.toStokes` : Coordinate map from `CoherencyMatrix` to `StokesVector`.
- `Optics.CoherencyMatrix.toStokes_toCoherency` : Left inverse `s.toCoherency.toStokes = s`.
- `Optics.StokesVector.toCoherency_toStokes` : Right inverse `C.toStokes.toCoherency = C`.
- `Optics.CoherencyMatrix.toStokes_add` : Additivity of coordinate extraction.
- `Optics.CoherencyMatrix.toStokes_smul` : `ℝ≥0`-equivariance of coordinate extraction.
- `Optics.CoherencyMatrix.toStokes_toCoherency_s0` : Total Stokes intensity equals `v.intensity`.

## iii. Table of contents

- A. Principal-minor criterion for `2 × 2` Hermitian matrices
- B. Cone maps and round-trip equivalence

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open Matrix
open scoped ComplexOrder NNReal

namespace Optics

/-!

## A. Principal-minor criterion for `2 × 2` Hermitian matrices

-/

lemma posSemidef_fin_two_iff (a d : ℝ) (z : ℂ) :
    (!![(a : ℂ), z; star z, (d : ℂ)]).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d := by
  constructor
  · intro hM
    have haC : (0 : ℂ) ≤ (a : ℂ) := by
      simpa using hM.diag_nonneg (i := (0 : Fin 2))
    have hdC : (0 : ℂ) ≤ (d : ℂ) := by
      simpa using hM.diag_nonneg (i := (1 : Fin 2))
    have ha : 0 ≤ a := by simpa using haC
    have hd : 0 ≤ d := by simpa using hdC
    have hdetC : (0 : ℂ) ≤ ((a * d - Complex.normSq z : ℝ) : ℂ) := by
      simpa [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj] using hM.det_nonneg
    have hdet : 0 ≤ a * d - Complex.normSq z := by
      simpa using (RCLike.nonneg_iff.mp hdetC).1
    exact ⟨ha, hd, by linarith⟩
  · rintro ⟨ha, hd, hz⟩
    by_cases ha0 : a = 0
    · have hnormSq : Complex.normSq z = 0 := by
        apply le_antisymm
        · simpa [ha0] using hz
        · exact Complex.normSq_nonneg z
      have hz0 : z = 0 := Complex.normSq_eq_zero.mp hnormSq
      subst a
      subst z
      have hdiag : (Matrix.diagonal ![(0 : ℂ), (d : ℂ)]).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> simp [hd]
      have hmatrix :
          Matrix.diagonal ![(0 : ℂ), (d : ℂ)] = !![(0 : ℂ), 0; 0, (d : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      have htarget := hmatrix ▸ hdiag
      simpa using htarget
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let r : ℝ := d - Complex.normSq z / a
      have hr : 0 ≤ r := by
        dsimp [r]
        rw [sub_nonneg, div_le_iff₀ haPos]
        simpa [mul_comm] using hz
      let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (r : ℂ)]
      let L : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; star z / (a : ℂ), 1]
      have hD : D.PosSemidef := by
        dsimp [D]
        apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> simp [ha, hr]
      have hfactor : L * D * Lᴴ = !![(a : ℂ), z; star z, (d : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j
        all_goals
          simp [L, D, Matrix.mul_apply, Matrix.vecMul_eq_sum, Matrix.diagonal_apply,
            Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self, r]
        all_goals field_simp [ha0]
        ring
      rw [← hfactor]
      exact hD.mul_mul_conjTranspose_same L

/-!

## B. Cone maps and round-trip equivalence

-/

/-- Construct the positive-semidefinite `2 × 2` complex coherency matrix associated with a physical
Stokes vector under `C₀₁ = (S₂ - i S₃) / 2`. -/
noncomputable def StokesVector.toCoherency (s : StokesVector) : CoherencyMatrix where
  mat := !![
    (((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
    ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2, (((s.s0 - s.s1) / 2 : ℝ) : ℂ)
  ]
  posSemidef := by
    have hstar :
        star (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2) =
          ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2 := by
      apply Complex.ext <;> simp
    have hmat :
        !![(((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
          ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2, (((s.s0 - s.s1) / 2 : ℝ) : ℂ)] =
          !![(((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
            star (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2),
            (((s.s0 - s.s1) / 2 : ℝ) : ℂ)] := by
      rw [hstar]
    rw [hmat, posSemidef_fin_two_iff]
    have hs1sq : s.s1 ^ 2 ≤ s.s0 ^ 2 := by
      linarith [s.stokes_ineq, sq_nonneg s.s2, sq_nonneg s.s3]
    have hbounds := abs_le_of_sq_le_sq' hs1sq s.s0_nonneg
    refine ⟨by linarith [hbounds.1], by linarith [hbounds.2], ?_⟩
    have hnorm :
        Complex.normSq (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2) =
          (s.s2 ^ 2 + s.s3 ^ 2) / 4 := by
      have hzre : (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2).re = s.s2 / 2 := by simp
      have hzim : (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2).im = -(s.s3 / 2) := by
        simp [neg_div]
      rw [Complex.normSq_apply, hzre, hzim]
      ring
    rw [hnorm]
    linarith [s.stokes_ineq]

/-- Extract the physical Stokes vector from a positive-semidefinite coherency matrix under the
convention `S₃ = -2 * Im C₀₁`. -/
def CoherencyMatrix.toStokes (C : CoherencyMatrix) : StokesVector :=
  have hH : C.mat.IsHermitian := C.posSemidef.isHermitian
  have h00 : (((C.mat 0 0).re : ℝ) : ℂ) = C.mat 0 0 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hH.apply 0 0
  have h11 : (((C.mat 1 1).re : ℝ) : ℂ) = C.mat 1 1 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hH.apply 1 1
  have hmat :
      C.mat = !![((C.mat 0 0).re : ℂ), C.mat 0 1;
        star (C.mat 0 1), ((C.mat 1 1).re : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · rfl
    · exact (hH.apply 1 0).symm
    · exact h11.symm
  have hcrit : 0 ≤ (C.mat 0 0).re ∧ 0 ≤ (C.mat 1 1).re ∧
      Complex.normSq (C.mat 0 1) ≤ (C.mat 0 0).re * (C.mat 1 1).re :=
    (posSemidef_fin_two_iff (C.mat 0 0).re (C.mat 1 1).re (C.mat 0 1)).mp
      (hmat ▸ C.posSemidef)
  { s0 := (C.mat 0 0).re + (C.mat 1 1).re
    s1 := (C.mat 0 0).re - (C.mat 1 1).re
    s2 := 2 * (C.mat 0 1).re
    s3 := -2 * (C.mat 0 1).im
    s0_nonneg := add_nonneg hcrit.1 hcrit.2.1
    stokes_ineq := by
      have hnorm :
          Complex.normSq (C.mat 0 1) = (C.mat 0 1).re ^ 2 + (C.mat 0 1).im ^ 2 := by
        rw [Complex.normSq_apply]
        ring
      linarith [hcrit.2.2, hnorm] }

@[simp]
lemma CoherencyMatrix.toStokes_toCoherency (s : StokesVector) :
    s.toCoherency.toStokes = s := by
  ext <;> simp [CoherencyMatrix.toStokes, StokesVector.toCoherency] <;> ring

@[simp]
lemma StokesVector.toCoherency_toStokes (C : CoherencyMatrix) :
    C.toStokes.toCoherency = C := by
  have hH : C.mat.IsHermitian := C.posSemidef.isHermitian
  have h00 : (((C.mat 0 0).re : ℝ) : ℂ) = C.mat 0 0 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hH.apply 0 0
  have h11 : (((C.mat 1 1).re : ℝ) : ℂ) = C.mat 1 1 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hH.apply 1 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [StokesVector.toCoherency, CoherencyMatrix.toStokes] using h00
  · change C.toStokes.toCoherency.mat 0 1 = C.mat 0 1
    rw [← Complex.re_add_im (C.mat 0 1)]
    apply Complex.ext <;> simp [StokesVector.toCoherency, CoherencyMatrix.toStokes]
  · change C.toStokes.toCoherency.mat 1 0 = C.mat 1 0
    rw [← hH.apply 1 0]
    apply Complex.ext <;> simp [StokesVector.toCoherency, CoherencyMatrix.toStokes]
    ring
  · simpa [StokesVector.toCoherency, CoherencyMatrix.toStokes] using h11

lemma CoherencyMatrix.toStokes_add (C D : CoherencyMatrix) :
    (C + D).toStokes = C.toStokes + D.toStokes := by
  ext <;> simp [CoherencyMatrix.toStokes] <;> ring

lemma CoherencyMatrix.toStokes_smul (a : ℝ≥0) (C : CoherencyMatrix) :
    (a • C).toStokes = a • C.toStokes := by
  ext <;> simp [CoherencyMatrix.toStokes] <;> ring

/-- The total intensity `s0` of `v.toCoherency.toStokes` matches `v.intensity`. -/
lemma CoherencyMatrix.toStokes_toCoherency_s0 (v : JonesVector) :
    v.toCoherency.toStokes.s0 = v.intensity := by
  rw [CoherencyMatrix.toStokes, JonesVector.intensity, JonesVector.norm_eq_val,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [JonesVector.toCoherency, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

end Optics
