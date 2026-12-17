-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import K3SatoTate.Defs
public import K3SatoTate.Proofs.Moments
public import K3SatoTate.Proofs.SignBounds
public import K3SatoTate.Proofs.Laws
public import K3SatoTate.Proofs.Section8
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace

/-!
# Statements

One theorem per formalized claim of the paper *The Sato–Tate conjecture for K3 surfaces of
geometric Picard rank at least eighteen over the rationals, and Frobenius laws for Calabi–Yau
threefolds*. Each docstring names the claim of the paper.

Prime samples. A claim about primes is stated for an arbitrary sequence of finite samples
`S n` (the primes of norm at most `n` in a fixed relative class) and observations at each prime
(normalized traces, or the traces `x, y` of the two spin factors, or the two reciprocal-pair
traces). The analytic input of the paper (the vanishing prime means of §§3–4 and §§6–7, §10.3)
and the Weil bound (all normalized eigenvalues have absolute value one) enter as explicit
hypotheses of these theorems.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace K3SatoTate

/-! ## Theorem A, §4.4 and the table (1.4): the two explicit laws -/

/-- §4.4: `μ` is a probability measure. -/
theorem sec4_4_semicircle_probability : IsProbabilityMeasure semicircle :=
  sec4_4_semicircle_probability_proved

/-- (1.4), row `det = -1`, and §4.4: the even moments of the semicircle law are the Catalan
numbers, `∫ x^{2j} dμ = C_j`. -/
theorem thmA_moment_even_neg (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂semicircle = (catalan j : ℝ) :=
  thmA_moment_even_neg_proved j

/-- §4.4: the odd moments of the semicircle law vanish. -/
theorem thmA_moment_odd_neg (j : ℕ) :
    ∫ x, x ^ (2 * j + 1) ∂semicircle = 0 :=
  thmA_moment_odd_neg_proved j

/-- (1.4), row `det = +1`, and §4.4: the even moments of the product `xy` of two independent
semicircle variables are `C_j²`. -/
theorem thmA_moment_even_pos (j : ℕ) :
    ∫ p, (p.1 * p.2) ^ (2 * j) ∂(semicircle.prod semicircle) = (catalan j : ℝ) ^ 2 :=
  thmA_moment_even_pos_proved j

/-- §4.4: the odd moments of the product `xy` vanish. -/
theorem thmA_moment_odd_pos (j : ℕ) :
    ∫ p, (p.1 * p.2) ^ (2 * j + 1) ∂(semicircle.prod semicircle) = 0 :=
  thmA_moment_odd_pos_proved j

/-- Abstract and §4.4: both laws have mean zero and variance one, and the fourth moments are
four (positive determinant, `xy`) and two (negative determinant, `x`). -/
theorem thmA_mean_variance_fourth :
    ∫ x, x ∂semicircle = 0 ∧ ∫ x, x ^ 2 ∂semicircle = 1 ∧ ∫ x, x ^ 4 ∂semicircle = 2 ∧
    ∫ p, p.1 * p.2 ∂(semicircle.prod semicircle) = 0 ∧
    ∫ p, (p.1 * p.2) ^ 2 ∂(semicircle.prod semicircle) = 1 ∧
    ∫ p, (p.1 * p.2) ^ 4 ∂(semicircle.prod semicircle) = 4 :=
  thmA_mean_variance_fourth_proved

/-- §4.4: there is no atom; each sign has probability one half, for `x` and for `xy`. -/
theorem sec4_4_no_atom_sign_half :
    (∀ a : ℝ, semicircle {a} = 0) ∧
    semicircle (Set.Ioi 0) = 2⁻¹ ∧ semicircle (Set.Iio 0) = 2⁻¹ ∧
    (semicircle.prod semicircle) {p | p.1 * p.2 = 0} = 0 ∧
    (semicircle.prod semicircle) {p | 0 < p.1 * p.2} = 2⁻¹ ∧
    (semicircle.prod semicircle) {p | p.1 * p.2 < 0} = 2⁻¹ :=
  sec4_4_no_atom_sign_half_proved

/-- §4.4, negative component: the generating function (4.2) there is `1 / (1 - z t + t²)` and
its coefficients are the monic semicircle polynomials `U_m(z / 2)`. First the factorization:
for eigenvalues `1, -1, u, u⁻¹` with `z = u + u⁻¹`,
`(1 - t²)(1 - z t + t²) = (1 - t)(1 + t)(1 - u t)(1 - u⁻¹ t)`. -/
theorem sec4_4_det_neg (u : ℂ) (hu : u ≠ 0) :
    (1 - Polynomial.X ^ 2) *
        (1 - Polynomial.C (u + u⁻¹) * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) =
      (1 - Polynomial.X) * (1 + Polynomial.X) * (1 - Polynomial.C u * Polynomial.X) *
        (1 - Polynomial.C u⁻¹ * Polynomial.X) :=
  sec4_4_det_neg_proved u hu

/-- §4.4, negative component: `∑_m U_m(z / 2) t^m = 1 / (1 - z t + t²)`. -/
theorem sec4_4_chebU_generating (z : ℝ) :
    PowerSeries.mk (fun m ↦ chebU m z) *
        (1 - PowerSeries.C z * PowerSeries.X + PowerSeries.X ^ 2) = 1 :=
  sec4_4_chebU_generating_proved z

/-- Theorem A, §4.4, negative determinant component (also the `SU(2)` case of the rigid
threefolds in §7.3, "giving the semicircle trace on `[-2, 2]`"): if the normalized traces `z v`
lie in `[-2, 2]` and every nonconstant character `U_m(z / 2)`, `m ≥ 1`, has prime mean tending to
zero, then the traces are equidistributed for the semicircle law `μ`. -/
theorem thmA_law_neg {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hz : ∀ v, z v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU m (z v)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ f (z v)) atTop (𝓝 (∫ x, f x ∂semicircle)) :=
  thmA_law_neg_proved S z hS hz hU f hf

/-- Theorem A, Theorem 4.1 and §4.4, positive determinant component: the class in `SO(4)` is
recorded by the traces `x v, y v ∈ [-2, 2]` of its two spin factors (defined up to a common
sign). If every nonconstant character `U_a(x / 2) U_b(y / 2)` of `SO(4)` (`a + b` even) has prime
mean tending to zero, then for every continuous class function `F` (`F(-x, -y) = F(x, y)`) the
prime means converge to the integral against `μ ⊗ μ`: the two spin factors are independent
semicircle variables. -/
theorem thmA_law_pos {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0))
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hFeven : ∀ p : ℝ × ℝ, F (-p.1, -p.2) = F p) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ F (x v, y v)) atTop
      (𝓝 (∫ p, F p ∂(semicircle.prod semicircle))) :=
  thmA_law_pos_proved S x y hS hx hy hU F hF hFeven

/-- Abstract, §4.4: on the positive determinant component the normalized trace `x y` is
distributed as the product of two independent semicircle variables. -/
theorem thmA_trace_law_pos {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ g (x v * y v)) atTop
      (𝓝 (∫ p, g (p.1 * p.2) ∂(semicircle.prod semicircle))) :=
  thmA_trace_law_pos_proved S x y hS hx hy hU g hg

/-- §4.4: "Each sign of the transcendental trace has relative density one half", negative
determinant component. -/
theorem sec4_4_sign_density_neg {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hz : ∀ v, z v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU m (z v)) atTop (𝓝 0)) :
    HasDensity S {v | 0 < z v} (1 / 2) ∧ HasDensity S {v | z v < 0} (1 / 2) :=
  sec4_4_sign_density_neg_proved S z hS hz hU

/-- §4.4: "Each sign of the transcendental trace has relative density one half", positive
determinant component (trace `x y`). -/
theorem sec4_4_sign_density_pos {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0)) :
    HasDensity S {v | 0 < x v * y v} (1 / 2) ∧ HasDensity S {v | x v * y v < 0} (1 / 2) :=
  sec4_4_sign_density_pos_proved S x y hS hx hy hU

/-! ## Theorem B, §7.5: the sharp sign bound for `h^{2,1} = 1` with full `Sp_4` -/

/-- §7.5: for reciprocal-pair traces `x, y ∈ [-2, 2]`, `t = x + y` and `b = 1 + x y` satisfy
`2 |t| ≤ 3 + b`. -/
theorem sec7_5_support (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    2 * |x + y| ≤ 3 + (1 + x * y) :=
  sec7_5_support_proved x y hx hy

/-- Theorem B, (7.5): if the two traces `t = x + y`, `b = 1 + x y` of the prime samples (with
`x v, y v ∈ [-2, 2]`) satisfy the five mean identities of §7.4 in the limit (means zero, identity
covariance), then each strict sign of `t` has lower natural density at least
`(21 - 6√6) / 100`. -/
theorem thmB_sign_density {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h_t : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ x v + y v) atTop (𝓝 0))
    (h_b : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ 1 + x v * y v) atTop (𝓝 0))
    (h_tt : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (x v + y v) ^ 2) atTop (𝓝 1))
    (h_bb : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (1 + x v * y v) ^ 2) atTop (𝓝 1))
    (h_tb : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (x v + y v) * (1 + x v * y v)) atTop
      (𝓝 0)) :
    HasLowerDensityAtLeast S {v | 0 < x v + y v} ((21 - 6 * Real.sqrt 6) / 100) ∧
    HasLowerDensityAtLeast S {v | x v + y v < 0} ((21 - 6 * Real.sqrt 6) / 100) :=
  thmB_sign_density_proved S x y hx hy h_t h_b h_tt h_bb h_tb

/-- Theorem B, §7.5: the bound holds for every probability measure on the symplectic square with
the five moments. -/
theorem thmB_measure_bound (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ symplecticSquare)
    (h_t : ∫ p, (p.1 + p.2) ∂ν = 0) (h_b : ∫ p, (1 + p.1 * p.2) ∂ν = 0)
    (h_tt : ∫ p, (p.1 + p.2) ^ 2 ∂ν = 1) (h_bb : ∫ p, (1 + p.1 * p.2) ^ 2 ∂ν = 1)
    (h_tb : ∫ p, (p.1 + p.2) * (1 + p.1 * p.2) ∂ν = 0) :
    (21 - 6 * Real.sqrt 6) / 100 ≤ (ν {p | 0 < p.1 + p.2}).toReal ∧
    (21 - 6 * Real.sqrt 6) / 100 ≤ (ν {p | p.1 + p.2 < 0}).toReal :=
  thmB_measure_bound_proved ν hsupp h_t h_b h_tt h_bb h_tb

/-- Theorem B, §7.5: the bound is optimal for measures with these moments on the symplectic
support: some probability measure on the square has the five moments and gives each strict sign
of `t` exactly `(21 - 6√6) / 100`. -/
theorem thmB_sharp :
    ∃ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p ∈ symplecticSquare) ∧
      ∫ p, (p.1 + p.2) ∂ν = 0 ∧ ∫ p, (1 + p.1 * p.2) ∂ν = 0 ∧
      ∫ p, (p.1 + p.2) ^ 2 ∂ν = 1 ∧ ∫ p, (1 + p.1 * p.2) ^ 2 ∂ν = 1 ∧
      ∫ p, (p.1 + p.2) * (1 + p.1 * p.2) ∂ν = 0 ∧
      (ν {p | 0 < p.1 + p.2}).toReal = (21 - 6 * Real.sqrt 6) / 100 ∧
      (ν {p | p.1 + p.2 < 0}).toReal = (21 - 6 * Real.sqrt 6) / 100 :=
  thmB_sharp_proved

/-! ## Theorem C, §10.3: the sign bounds for rank 17 -/

/-- §10.3: the trace `1 + x + y` of a class of `SO(5)` (with `x, y ∈ [-2, 2]` the traces of its
two rotation blocks) lies in `[-3, 5]`. -/
theorem sec10_3_support (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    1 + x + y ∈ Set.Icc (-3 : ℝ) 5 :=
  sec10_3_support_proved x y hx hy

/-- Theorem C, §10.3: if the oriented traces `s v ∈ [-3, 5]` have prime means tending to zero and
second moments tending to one, the lower densities of `s > 0` and `s < 0` are at least `1/40` and
`1/24`. -/
theorem thmC_sign_density {ι : Type*} (S : ℕ → Finset ι) (s : ι → ℝ)
    (hs : ∀ v, s v ∈ Set.Icc (-3 : ℝ) 5)
    (h1 : Tendsto (fun n ↦ sampleMean (S n) s) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ s v ^ 2) atTop (𝓝 1)) :
    HasLowerDensityAtLeast S {v | 0 < s v} (1 / 40) ∧
    HasLowerDensityAtLeast S {v | s v < 0} (1 / 24) :=
  thmC_sign_density_proved S s hs h1 h2

/-- Theorem C, §10.3: the same bounds for every probability measure on `[-3, 5]` with mean zero
and second moment one. -/
theorem thmC_measure_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ s ∂ν, s ∈ Set.Icc (-3 : ℝ) 5)
    (h1 : ∫ s, s ∂ν = 0) (h2 : ∫ s, s ^ 2 ∂ν = 1) :
    1 / 40 ≤ (ν (Set.Ioi 0)).toReal ∧ 1 / 24 ≤ (ν (Set.Iio 0)).toReal :=
  thmC_measure_bound_proved ν hsupp h1 h2

/-- §10.3: the bounds are sharp given the first two moments and `[-3, 5]`: mass `1/40` at `5`,
`1/24` at `-3` and `14/15` at `0`; each of `5, -3, 0` is a trace `1 + x + y` in `SO(5)`. -/
theorem thmC_sharp :
    ∃ ν : Measure ℝ,
      ν = (40 : ENNReal)⁻¹ • Measure.dirac 5 + (24 : ENNReal)⁻¹ • Measure.dirac (-3) +
          (14 / 15 : ENNReal) • Measure.dirac 0 ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ s ∂ν, s ∈ Set.Icc (-3 : ℝ) 5) ∧
      ∫ s, s ∂ν = 0 ∧ ∫ s, s ^ 2 ∂ν = 1 ∧
      (ν (Set.Ioi 0)).toReal = 1 / 40 ∧ (ν (Set.Iio 0)).toReal = 1 / 24 ∧
      (∀ s ∈ ({5, -3, 0} : Set ℝ),
        ∃ x ∈ Set.Icc (-2 : ℝ) 2, ∃ y ∈ Set.Icc (-2 : ℝ) 2, s = 1 + x + y) :=
  thmC_sharp_proved

/-! ## Theorem C, §8: the real sign criterion -/

/-- §8, the Betti test after (8.1): for an involution `s` of a five-dimensional real space whose
`+1`-eigenspace has dimension `p`, `det s · tr s = (-1)^(p+1) (2p - 5)`. With `p = a + 1` (the
plane from `H^{2,0} ⊕ H^{0,2}` contributes one eigenvalue of each sign) this is
`tr W(s) = (-1)^a (2a - 3)`: it is `1` for `a = 1, 2` and `-3` for `a = 0, 3`. -/
theorem sec8_betti_test (s : Matrix (Fin 5) (Fin 5) ℝ) (hs : s * s = 1) (p : ℕ)
    (hp : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (s - 1))) = p) :
    s.det * s.trace = (-1) ^ (p + 1) * (2 * (p : ℝ) - 5) ∧
    ((p = 2 ∨ p = 3) → s.det * s.trace = 1) ∧
    ((p = 1 ∨ p = 4) → s.det * s.trace = -3) :=
  sec8_betti_test_proved s hs p hp

/-- §8, (8.3) and the obstruction: an involution `A` of a four-dimensional space with multiplier
`-1` for a nondegenerate bilinear form `J` (`A^T J A = -J`; the paper's `J` is alternating, which
is not needed) has trace `0`, and its trace on the exterior square `∧² S` is `-2`; so its trace on
the primitive five `(∧² S) μ⁻¹ - 1`, `μ = -1`, is `1`. Hence a real conjugation with trace `-3` on
`W` has no lift of order two with multiplier `-1`. -/
theorem sec8_odd_lift_trace (A J : Matrix (Fin 4) (Fin 4) ℂ) (hJ : IsUnit J.det)
    (hA : A * A = 1) (hAJ : A.transpose * J * A = -J) :
    A.trace = 0 ∧
    LinearMap.trace ℂ (ExteriorAlgebra.exteriorPower ℂ 2 (Fin 4 → ℂ))
      (exteriorPower.map 2 (Matrix.toLin' A)) = -2 ∧
    LinearMap.trace ℂ (ExteriorAlgebra.exteriorPower ℂ 2 (Fin 4 → ℂ))
      (exteriorPower.map 2 (Matrix.toLin' A)) / (-1) - 1 = 1 :=
  sec8_odd_lift_trace_proved A J hJ hA hAJ

end K3SatoTate
