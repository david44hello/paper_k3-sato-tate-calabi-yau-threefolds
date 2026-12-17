-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import K3SatoTate.Proofs.Semicircle
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Moments of the two laws and the generating function on the negative component

The moments of `μ` and of `x y` under `μ ⊗ μ` (§4.4, (1.4)), and the algebra behind (4.2) on
the negative determinant component.
-/

@[expose] public section

open MeasureTheory

namespace K3SatoTate

theorem sec4_4_semicircle_probability_proved : IsProbabilityMeasure semicircle :=
  semicircle_isProbabilityMeasure

theorem thmA_moment_even_neg_proved (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂semicircle = (catalan j : ℝ) :=
  semicircle_moment_even j

theorem thmA_moment_odd_neg_proved (j : ℕ) :
    ∫ x, x ^ (2 * j + 1) ∂semicircle = 0 :=
  semicircle_moment_odd j

/-- Moments of the product `x y` factor through the two semicircle moments. -/
lemma integral_prod_pow (n : ℕ) :
    ∫ p, (p.1 * p.2) ^ n ∂(semicircle.prod semicircle) =
      (∫ x, x ^ n ∂semicircle) * ∫ y, y ^ n ∂semicircle := by
  simp_rw [mul_pow]
  exact integral_prod_mul (fun x : ℝ ↦ x ^ n) (fun y : ℝ ↦ y ^ n)

theorem thmA_moment_even_pos_proved (j : ℕ) :
    ∫ p, (p.1 * p.2) ^ (2 * j) ∂(semicircle.prod semicircle) = (catalan j : ℝ) ^ 2 := by
  rw [integral_prod_pow, semicircle_moment_even, sq]

theorem thmA_moment_odd_pos_proved (j : ℕ) :
    ∫ p, (p.1 * p.2) ^ (2 * j + 1) ∂(semicircle.prod semicircle) = 0 := by
  rw [integral_prod_pow, semicircle_moment_odd, zero_mul]

theorem thmA_mean_variance_fourth_proved :
    ∫ x, x ∂semicircle = 0 ∧ ∫ x, x ^ 2 ∂semicircle = 1 ∧ ∫ x, x ^ 4 ∂semicircle = 2 ∧
    ∫ p, p.1 * p.2 ∂(semicircle.prod semicircle) = 0 ∧
    ∫ p, (p.1 * p.2) ^ 2 ∂(semicircle.prod semicircle) = 1 ∧
    ∫ p, (p.1 * p.2) ^ 4 ∂(semicircle.prod semicircle) = 4 := by
  have m1 := semicircle_moment_odd 0
  have m2 := semicircle_moment_even 1
  have m4 := semicircle_moment_even 2
  have p1 := thmA_moment_odd_pos_proved 0
  have p2 := thmA_moment_even_pos_proved 1
  have p4 := thmA_moment_even_pos_proved 2
  simp only [mul_zero, zero_add, pow_one] at m1 p1
  norm_num [catalan_one, catalan_two] at m2 m4 p2 p4
  exact ⟨m1, m2, m4, p1, p2, p4⟩

theorem sec4_4_det_neg_proved (u : ℂ) (hu : u ≠ 0) :
    (1 - Polynomial.X ^ 2) *
        (1 - Polynomial.C (u + u⁻¹) * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) =
      (1 - Polynomial.X) * (1 + Polynomial.X) * (1 - Polynomial.C u * Polynomial.X) *
        (1 - Polynomial.C u⁻¹ * Polynomial.X) := by
  have h : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial ℂ) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1]
  rw [Polynomial.C_add]
  linear_combination (-(1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 : Polynomial ℂ) * h

theorem sec4_4_chebU_generating_proved (z : ℝ) :
    PowerSeries.mk (fun m ↦ chebU m z) *
        (1 - PowerSeries.C z * PowerSeries.X + PowerSeries.X ^ 2) = 1 := by
  set c : PowerSeries ℝ := PowerSeries.mk (fun m ↦ chebU m z)
  have e : c * (1 - PowerSeries.C z * PowerSeries.X + PowerSeries.X ^ 2) =
      c - PowerSeries.C z * (PowerSeries.X * c) + PowerSeries.X ^ 2 * c := by ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp [c, chebU]
  · simp [c, chebU, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul]
    ring
  · have hU := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
    have hcast : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    simp [c, chebU, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, hcast, hcast1,
      hU]
    ring

end K3SatoTate
