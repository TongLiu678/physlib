/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import QuantumInfo.States.Pure.BlochSphere

/-!

# Spherical excess on the Bloch sphere

The algebraic solid angle of a nondegenerate triangle is its signed spherical excess.

## i. Overview

At each vertex, the normals to the two great circles are obtained from the outgoing
tangents by the same quarter turn. Their angle is therefore the interior angle.
The triangle inequality for these normals bounds the sum of the interior angles
from below. This fixes the real representative when comparing complex arguments.

The signed formula excludes triples on a common great circle. A circuit of that circle
can have solid angle `2π` even though its scalar triple product vanishes.

## ii. Key results

- `BlochSphere.vertexAngle_eq_angle_tangent` identifies the angle of the tangent directions.
- `BlochSphere.sphericalExcess_nonneg` bounds the sum of the three interior angles.
- `BlochSphere.solidAngle_eq_signed_sphericalExcess` determines the sign by the vertex order.

## iii. Table of contents

- A. Angles of great circles
- B. Complex representatives of the interior angles
- C. The signed spherical excess formula

## iv. References

- The algebraic convention is the one in `QuantumInfo.States.Pure.BlochSphere`.

-/

@[expose] public noncomputable section

open InnerProductGeometry Matrix Real
open scoped RealInnerProductSpace

namespace BlochSphere

/-!

## A. Angles of great circles

-/

/-- The normal to the oriented great circle through two distinct, nonantipodal points. -/
def greatCircleNormal (a b : BlochSphere) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (a.val.ofLp ⨯₃ b.val.ofLp)

/-- The interior angle at `a` between the short arcs towards `b` and `c`.
If either normal vanishes, this uses Mathlib's convention for the angle with zero. -/
def vertexAngle (a b c : BlochSphere) : ℝ :=
  angle (greatCircleNormal a b) (greatCircleNormal a c)

/-- The sum of the three interior angles minus `π`, independent of orientation. -/
def sphericalExcess (a b c : BlochSphere) : ℝ :=
  vertexAngle a b c + vertexAngle b c a + vertexAngle c a b - π

variable (a b c : BlochSphere)

lemma greatCircleNormal_swap : greatCircleNormal b a = -greatCircleNormal a b := by
  unfold greatCircleNormal
  rw [← cross_anticomm a.val.ofLp b.val.ofLp]
  rfl

lemma sphericalExcess_swap : sphericalExcess a c b = sphericalExcess a b c := by
  have swap (p q r : BlochSphere) : vertexAngle p q r = vertexAngle p r q := angle_comm _ _
  rw [sphericalExcess, sphericalExcess, swap a c b, swap c b a, swap b a c]
  ring

/-- The triangle inequality for the three normals gives the lower bound on the angle sum. -/
lemma sphericalExcess_nonneg : 0 ≤ sphericalExcess a b c := by
  have h := angle_le_angle_add_angle (greatCircleNormal a c) (greatCircleNormal a b)
    (greatCircleNormal c b)
  unfold sphericalExcess vertexAngle
  rw [greatCircleNormal_swap a b, greatCircleNormal_swap c b, angle_neg_neg,
    greatCircleNormal_swap a c, angle_neg_left, angle_comm (greatCircleNormal c b),
    angle_comm (greatCircleNormal a b) (greatCircleNormal a c)]
  linarith

lemma sphericalExcess_le_two_pi : sphericalExcess a b c ≤ 2 * π := by
  have bound (p q r : BlochSphere) : vertexAngle p q r ≤ π := angle_le_pi _ _
  unfold sphericalExcess
  linarith [bound a b c, bound b c a, bound c a b]

/-!

## B. Complex representatives of the interior angles

-/

private lemma dot_self (p : BlochSphere) : p.val.ofLp ⬝ᵥ p.val.ofLp = 1 := by
  have h := real_inner_self_eq_norm_sq p.val
  rw [EuclideanSpace.inner_eq_star_dotProduct, mem_sphere_zero_iff_norm.mp p.property] at h
  simpa using h

private lemma normal_inner :
    ⟪greatCircleNormal a b, greatCircleNormal a c⟫ =
      b.val.ofLp ⬝ᵥ c.val.ofLp - a.val.ofLp ⬝ᵥ b.val.ofLp * (c.val.ofLp ⬝ᵥ a.val.ofLp) := by
  simp only [greatCircleNormal, EuclideanSpace.inner_toLp_toLp, star_trivial,
    cross_dot_cross, dot_self, one_mul, dotProduct_comm c.val.ofLp b.val.ofLp]

private lemma tangent_inner :
    ⟪b.val - ⟪a.val, b.val⟫ • a.val, c.val - ⟪a.val, c.val⟫ • a.val⟫ =
      ⟪greatCircleNormal a b, greatCircleNormal a c⟫ := by
  rw [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, normal_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dot_self,
    dotProduct_comm b.val.ofLp a.val.ofLp, dotProduct_comm c.val.ofLp b.val.ofLp]
  ring

/-- The interior angle is also the angle between the projections of the endpoints
onto the plane tangent to the sphere at `a`. -/
lemma vertexAngle_eq_angle_tangent :
    vertexAngle a b c = angle (b.val - ⟪a.val, b.val⟫ • a.val)
      (c.val - ⟪a.val, c.val⟫ • a.val) := by
  have h (p : BlochSphere) :
      ‖p.val - ⟪a.val, p.val⟫ • a.val‖ = ‖greatCircleNormal a p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, tangent_inner]
  unfold vertexAngle angle
  rw [tangent_inner, h, h]

private lemma normal_norm_sq :
    ‖greatCircleNormal a b‖ ^ 2 = 1 - (a.val.ofLp ⬝ᵥ b.val.ofLp) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, normal_inner, dot_self, dotProduct_comm b.val.ofLp,
    sq]

/-- The Gram determinant of the three unit directions is the squared triple product. -/
private lemma gram :
    let x := a.val.ofLp ⬝ᵥ b.val.ofLp
    let y := b.val.ofLp ⬝ᵥ c.val.ofLp
    let z := c.val.ofLp ⬝ᵥ a.val.ofLp
    let t := a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp
    t ^ 2 = 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 := by
  have h := cross_dot_cross (a.val.ofLp ⨯₃ b.val.ofLp) (a.val.ofLp ⨯₃ c.val.ofLp)
    (a.val.ofLp ⨯₃ b.val.ofLp) (a.val.ofLp ⨯₃ c.val.ofLp)
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul, sub_zero,
    dotProduct_comm _ c.val.ofLp, triple_product_permutation, cross_dot_cross,
    cross_dot_cross, cross_dot_cross, cross_dot_cross] at h
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_self,
    dotProduct_comm b.val.ofLp a.val.ofLp, dotProduct_comm a.val.ofLp c.val.ofLp,
    dotProduct_comm c.val.ofLp b.val.ofLp] at h
  dsimp only
  linear_combination h

private lemma norm_vertex :
    ‖(⟨b.val.ofLp ⬝ᵥ c.val.ofLp - a.val.ofLp ⬝ᵥ b.val.ofLp * (c.val.ofLp ⬝ᵥ a.val.ofLp),
      a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp⟩ : ℂ)‖ =
      ‖greatCircleNormal a b‖ * ‖greatCircleNormal a c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, normal_norm_sq,
    normal_norm_sq, dotProduct_comm a.val.ofLp c.val.ofLp]
  dsimp only
  linear_combination gram a b c

variable {a b c}

private lemma vertexAngle_eq_arg (ht : 0 < a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp) :
    vertexAngle a b c =
      Complex.arg ⟨b.val.ofLp ⬝ᵥ c.val.ofLp - a.val.ofLp ⬝ᵥ b.val.ofLp * (c.val.ofLp ⬝ᵥ a.val.ofLp),
        a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp⟩ := by
  rw [Complex.arg_of_im_pos ht, norm_vertex]
  unfold vertexAngle angle
  rw [normal_inner]

private lemma dot_lt_one (ht : 0 < a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp) :
    a.val.ofLp ⬝ᵥ b.val.ofLp < 1 := by
  have h := norm_vertex a b c
  have hn : ‖greatCircleNormal a b‖ ≠ 0 := by
    intro hz
    rw [hz, zero_mul, norm_eq_zero] at h
    exact ht.ne' (congrArg Complex.im h)
  nlinarith [sq_pos_of_ne_zero hn, normal_norm_sq a b]

/-!

## C. The signed spherical excess formula

-/

/-- The product of the three complex angle representatives is a negative real
multiple of the square of the complex number defining the solid angle. -/
private lemma vertex_product (x y z t : ℝ)
    (h : t ^ 2 = 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    (⟨y - x * z, t⟩ : ℂ) * ⟨z - y * x, t⟩ * ⟨x - z * y, t⟩ =
      -(↑((1 - x) * (1 - y) * (1 - z) / 2) *
        ((⟨1 + x + y + z, t⟩ : ℂ) * ⟨1 + x + y + z, t⟩)) := by
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination -(y - x * z + (z - y * x) + (x - z * y) +
      (1 - x) * (1 - y) * (1 - z) / 2) * h
  · simp only [Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    linear_combination -t * h

private lemma arg_product {u v w d : ℂ} {r : ℝ}
    (hu : u.im ≠ 0) (hv : v.im ≠ 0) (hw : w.im ≠ 0) (hd : d.im ≠ 0)
    (hr : 0 < r) (h : u * v * w = -(↑r * (d * d))) :
    ((u.arg + v.arg + w.arg - π : ℝ) : Real.Angle) = ↑(2 * d.arg : ℝ) := by
  have ne {z : ℂ} (hz : z.im ≠ 0) : z ≠ 0 := fun h => hz (congrArg Complex.im h)
  have hu' := ne hu
  have hv' := ne hv
  have hw' := ne hw
  have hd' := ne hd
  rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_add,
    ← Complex.arg_mul_coe_angle hu' hv',
    ← Complex.arg_mul_coe_angle (mul_ne_zero hu' hv') hw', h,
    Complex.arg_neg_coe_angle (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
      (mul_ne_zero hd' hd')), Complex.arg_ofReal_mul hr, add_sub_cancel_right,
    Complex.arg_mul_coe_angle hd' hd', two_mul, Real.Angle.coe_add]

/-- A representative in the open interval `(0, 2π)` has no other representative in
the closed interval `[0, 2π]`. -/
private lemma lift_angle {s d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2 * π)
    (hd : 0 < d) (hd' : d < 2 * π) (h : (s : Real.Angle) = ↑d) : s = d := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  rcases lt_trichotomy k 0 with hn | rfl | hp
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · simpa [sub_eq_zero] using hk
  · have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.pi_pos]

private lemma coe_sphericalExcess (ht : 0 < a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp) :
    (sphericalExcess a b c : Real.Angle) =
      ↑(2 * Complex.arg ⟨1 + a.val.ofLp ⬝ᵥ b.val.ofLp + b.val.ofLp ⬝ᵥ c.val.ofLp +
        c.val.ofLp ⬝ᵥ a.val.ofLp, a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp⟩ : ℝ) := by
  have ht' := ht
  rw [triple_product_permutation] at ht'
  have ht'' := ht'
  rw [triple_product_permutation] at ht''
  have h := vertex_product _ _ _ _ (gram a b c)
  have hr := div_pos (mul_pos (mul_pos (sub_pos.mpr (dot_lt_one ht))
    (sub_pos.mpr (dot_lt_one ht'))) (sub_pos.mpr (dot_lt_one ht''))) (by norm_num : (0 : ℝ) < 2)
  rw [sphericalExcess, vertexAngle_eq_arg ht, vertexAngle_eq_arg ht',
    vertexAngle_eq_arg ht'', ← triple_product_permutation a.val.ofLp b.val.ofLp c.val.ofLp,
    triple_product_permutation c.val.ofLp a.val.ofLp b.val.ofLp]
  exact arg_product ht.ne' ht.ne' ht.ne' ht.ne' hr h

private lemma solidAngle_arg (a b c : BlochSphere) :
    solidAngle a b c =
      2 * Complex.arg ⟨1 + a.val.ofLp ⬝ᵥ b.val.ofLp + b.val.ofLp ⬝ᵥ c.val.ofLp +
        c.val.ofLp ⬝ᵥ a.val.ofLp, a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp⟩ := by
  unfold solidAngle
  dsimp only
  congr 2
  apply Complex.ext <;> simp

/-- For positive orientation the solid angle is the excess as a real number. -/
lemma solidAngle_eq_sphericalExcess_of_pos (ht : 0 < a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp) :
    solidAngle a b c = sphericalExcess a b c := by
  rw [solidAngle_arg]
  symm
  refine lift_angle (sphericalExcess_nonneg a b c) (sphericalExcess_le_two_pi a b c)
    (mul_pos two_pos ?_) (mul_lt_mul_of_pos_left ?_ two_pos) (coe_sphericalExcess ht)
  · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr ht.le)
      (fun h => ht.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr ht.ne')

/-- Reversing a nondegenerate triangle negates its real solid angle. -/
lemma solidAngle_swap (ht : a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp ≠ 0) :
    solidAngle a c b = -solidAngle a b c := by
  have swap : 1 + a.val.ofLp ⬝ᵥ c.val.ofLp + c.val.ofLp ⬝ᵥ b.val.ofLp +
      b.val.ofLp ⬝ᵥ a.val.ofLp = 1 + a.val.ofLp ⬝ᵥ b.val.ofLp + b.val.ofLp ⬝ᵥ c.val.ofLp +
      c.val.ofLp ⬝ᵥ a.val.ofLp := by
    rw [dotProduct_comm a.val.ofLp c.val.ofLp, dotProduct_comm c.val.ofLp b.val.ofLp,
      dotProduct_comm b.val.ofLp a.val.ofLp]
    ring
  have arg (r t : ℝ) (h : t ≠ 0) :
      Complex.arg ⟨r, -t⟩ = -Complex.arg ⟨r, t⟩ := by
    rw [show (⟨r, -t⟩ : ℂ) = starRingEnd ℂ (⟨r, t⟩ : ℂ) from rfl,
      Complex.arg_conj, ite_eq_right (fun he => h (Complex.arg_eq_pi_iff.mp he).2)]
  rw [solidAngle_arg, solidAngle_arg, swap, ← cross_anticomm b.val.ofLp c.val.ofLp,
    dotProduct_neg, arg _ _ ht, mul_neg]

/-- For vertices not on a common great circle, the solid angle is the spherical excess
with the sign of the scalar triple product. The equality holds in `ℝ`, before reducing
a phase modulo `2π`. -/
lemma solidAngle_eq_signed_sphericalExcess (ht : a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp ≠ 0) :
    solidAngle a b c = if 0 < a.val.ofLp ⬝ᵥ b.val.ofLp ⨯₃ c.val.ofLp then
      sphericalExcess a b c else -sphericalExcess a b c := by
  split_ifs with h
  · exact solidAngle_eq_sphericalExcess_of_pos h
  · have hp : 0 < a.val.ofLp ⬝ᵥ c.val.ofLp ⨯₃ b.val.ofLp := by
      rw [← cross_anticomm b.val.ofLp c.val.ofLp, dotProduct_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) ht)
    rw [← sphericalExcess_swap a b c, ← solidAngle_eq_sphericalExcess_of_pos hp,
      solidAngle_swap ht, neg_neg]

end BlochSphere
