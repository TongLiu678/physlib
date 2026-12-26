/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Bargmann
public import Physlib.Optics.Polarization.CoherencyStokes
public import Physlib.Relativity.PauliMatrices.Basic

/-!

# Geometric phase from Stokes vectors

Stokes vectors determine the Pancharatnam–Berry phase of a cycle of three ideal polarizers.

## i. Overview

For Jones fields, the Bargmann invariant is the trace of three coherency matrices
multiplied in order. The Pauli expansion separates pairwise overlaps from orientation.
At unit intensity the invariant is `(1 + a · b + b · c + c · a + i (a × b) · c) / 4`.
The general formula requires no normalization.

For pure states the phase is defined exactly when no pair is antipodal on the Poincaré sphere.

## ii. Key results

- `StokesVector.trace_mul_mul_eq_bargmannInvariant` gives the Stokes formula.
- `StokesVector.bargmannInvariant_ne_zero_iff` characterizes the nondegenerate triples.
- `JonesVector.pancharatnamPhase_toStokes` recovers the phase of a Jones projection cycle.

## iii. Table of contents

- A. Pauli expansion of the coherency matrix
- B. Fully polarized triples
- C. Jones projection cycles

## iv. References

- S. Pancharatnam, *Generalized theory of interference, and its applications*,
  Proc. Indian Acad. Sci. A **44** (1956), 247–262. [ref: pancharatnam1956]

-/

@[expose] public noncomputable section

open Matrix PauliMatrix

namespace Optics
namespace StokesVector

/-!
## A. Pauli expansion of the coherency matrix
-/

/-- The spatial Stokes coordinates in Pauli order. The cyclic permutation preserves
orientation and gives the upper right entry `(S₂ - i S₃) / 2`. -/
def pauliVector (s : StokesVector) : Fin 3 → ℝ := ![s.s2, s.s3, s.s1]

/-- The intensity fixes the scalar part of the coherency matrix. -/
lemma mat_toCoherencyMatrix_eq_pauli (s : StokesVector) :
    s.toCoherencyMatrix.mat =
      (1 / 2 : ℂ) • ((s.s0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        vectorMatrix s.pauliVector) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toCoherencyMatrix, pauliVector, vectorMatrix, Fin.sum_univ_three, pauliMatrix] <;>
    ring

/-- The three-state Bargmann invariant in Stokes coordinates. The scalar triple product
changes sign when the order of traversal is reversed. -/
def bargmannInvariant (s t r : StokesVector) : ℂ :=
  let a := s.pauliVector
  let b := t.pauliVector
  let c := r.pauliVector
  (↑(s.s0 * t.s0 * r.s0 + s.s0 * (b ⬝ᵥ c) + t.s0 * (c ⬝ᵥ a) + r.s0 * (a ⬝ᵥ b)) +
    Complex.I * ↑((a ⨯₃ b) ⬝ᵥ c)) / 4

/-- The Stokes formula computes the trace of the ordered product, even for mixed states. -/
lemma trace_mul_mul_eq_bargmannInvariant (s t r : StokesVector) :
    trace (s.toCoherencyMatrix.mat * t.toCoherencyMatrix.mat * r.toCoherencyMatrix.mat) =
      bargmannInvariant s t r := by
  have h (a : Fin 3 → ℝ) : trace (vectorMatrix a) = 0 := by
    simp [vectorMatrix, Fin.sum_univ_three]
  simp only [mat_toCoherencyMatrix_eq_pauli, add_mul, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, one_mul, mul_one, vectorMatrix_mul_vectorMatrix, trace_add,
    trace_smul, h, trace_one, Fintype.card_fin, smul_eq_mul, bargmannInvariant,
    dotProduct_comm r.pauliVector s.pauliVector]
  push_cast
  ring

/-!
## B. Fully polarized triples
-/

private lemma pauliVector_dot_self {s : StokesVector} (hs : s.IsFullyPolarized) :
    s.pauliVector ⬝ᵥ s.pauliVector = s.s0 ^ 2 := by
  rw [← hs.stokes_eq]
  simp [pauliVector, dotProduct, Fin.sum_univ_three]
  ring

private lemma triple_product_sq (a b c : Fin 3 → ℝ) :
    ((a ⨯₃ b) ⬝ᵥ c) ^ 2 =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * (a ⬝ᵥ b) * (b ⬝ᵥ c) * (c ⬝ᵥ a) -
      (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (c ⬝ᵥ a) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
  have h := cross_dot_cross (a ⨯₃ b) c (a ⨯₃ b) c
  rw [cross_dot_cross a b a b, dotProduct_comm c (a ⨯₃ b), cross_cross_eq_smul_sub_smul] at h
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b a, dotProduct_comm a c] at h
  linear_combination h

/-- For pure states the squared modulus factors into three polarization overlaps. -/
lemma normSq_bargmannInvariant {s t r : StokesVector} (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) (hr : r.IsFullyPolarized) :
    Complex.normSq (bargmannInvariant s t r) =
      (s.s0 * t.s0 + s.pauliVector ⬝ᵥ t.pauliVector) *
      (t.s0 * r.s0 + t.pauliVector ⬝ᵥ r.pauliVector) *
      (r.s0 * s.s0 + r.pauliVector ⬝ᵥ s.pauliVector) / 8 := by
  have h := triple_product_sq s.pauliVector t.pauliVector r.pauliVector
  rw [pauliVector_dot_self hs, pauliVector_dot_self ht, pauliVector_dot_self hr] at h
  simp [bargmannInvariant, map_div₀, Complex.normSq_apply]
  linear_combination h / 16

private lemma overlap_eq_zero_iff {s t : StokesVector} (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) :
    s.s0 * t.s0 + s.pauliVector ⬝ᵥ t.pauliVector = 0 ↔ s.IsOrthogonal t := by
  simp only [pauliVector, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
  constructor
  · intro h
    exact ⟨hs.s0_pos, ht.s0_pos, by linarith only [h]⟩
  · intro h
    linarith only [h.orthogonal_eq]

/-- The invariant of three fully polarized beams is nonzero exactly when no pair
is antipodal on the Poincaré sphere. -/
lemma bargmannInvariant_ne_zero_iff {s t r : StokesVector} (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) (hr : r.IsFullyPolarized) :
    bargmannInvariant s t r ≠ 0 ↔ ¬ s.IsOrthogonal t ∧ ¬ t.IsOrthogonal r ∧ ¬ r.IsOrthogonal s := by
  rw [Ne, ← Complex.normSq_eq_zero, normSq_bargmannInvariant hs ht hr]
  simp only [div_eq_zero_iff, mul_eq_zero, overlap_eq_zero_iff hs ht, overlap_eq_zero_iff ht hr,
    overlap_eq_zero_iff hr hs, not_or, and_assoc]
  norm_num

open scoped Classical in
/-- Phase of a closed cycle of three pure polarizations, modulo `2π`.
This pure-state phase is undefined for mixed states, zero intensities and orthogonal pairs. -/
def pancharatnamPhase (s t r : StokesVector) : Option Real.Angle :=
  if s.IsFullyPolarized ∧ t.IsFullyPolarized ∧ r.IsFullyPolarized ∧
      bargmannInvariant s t r ≠ 0 then
    some (-(Complex.arg (bargmannInvariant s t r) : Real.Angle))
  else none

/-- The phase of three fully polarized beams exists exactly when no two are orthogonal. -/
lemma pancharatnamPhase_ne_none_iff {s t r : StokesVector} (hs : s.IsFullyPolarized)
    (ht : t.IsFullyPolarized) (hr : r.IsFullyPolarized) :
    pancharatnamPhase s t r ≠ none ↔
      ¬ s.IsOrthogonal t ∧ ¬ t.IsOrthogonal r ∧ ¬ r.IsOrthogonal s := by
  simp [pancharatnamPhase, hs, ht, hr, bargmannInvariant_ne_zero_iff hs ht hr]

end StokesVector

/-!
## C. Jones projection cycles
-/

namespace JonesVector

/-- The trace of three outer products contracts the Jones fields in cyclic order. -/
lemma trace_mul_mul_eq_bargmannInvariant (u v w : JonesVector) :
    trace (u.toCoherencyMatrix.mat * v.toCoherencyMatrix.mat * w.toCoherencyMatrix.mat) =
      bargmannInvariant u v w := by
  simp only [mat_toCoherencyMatrix, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [bargmannInvariant, inner_eq_val, PiLp.inner_apply, RCLike.inner_apply, dotProduct,
    Pi.star_apply, starRingEnd_apply, mul_comm]

/-- Passing to Stokes coordinates preserves the entire complex invariant. -/
lemma bargmannInvariant_toStokes (u v w : JonesVector) :
    StokesVector.bargmannInvariant u.toStokes v.toStokes w.toStokes = bargmannInvariant u v w := by
  rw [← StokesVector.trace_mul_mul_eq_bargmannInvariant, ← trace_mul_mul_eq_bargmannInvariant]
  simp only [toStokes, StokesVector.toCoherencyMatrix_toStokes]

/-- The Stokes formula recovers the phase of the projection cycle `u → v → w → u`,
including the undefined case when no light returns. -/
lemma pancharatnamPhase_toStokes (u v w : JonesVector) :
    StokesVector.pancharatnamPhase u.toStokes v.toStokes w.toStokes =
      pancharatnamPhase u v w := by
  by_cases h : bargmannInvariant u v w = 0
  · simp [StokesVector.pancharatnamPhase, bargmannInvariant_toStokes, pancharatnamPhase, h]
  obtain ⟨huv, hvw, hwu⟩ := (bargmannInvariant_ne_zero_iff u v w).mp h
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at hvw
  have hw : w ≠ 0 := by rintro rfl; simp at hwu
  simp [StokesVector.pancharatnamPhase, bargmannInvariant_toStokes, pancharatnamPhase,
    isFullyPolarized_toStokes_iff, h, hu, hv, hw]

end JonesVector
end Optics
