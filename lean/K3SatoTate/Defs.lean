-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions

The objects of the paper used in the formalized statements.

* `semicircle`: the measure `dμ(x) = √(4 - x²) dx / (2π)` on `[-2, 2]` (§4.4 and the table (1.4)).
* `chebU m x = U_m(x / 2)`: the character of the `m`-th symmetric power of the standard
  representation of `SU(2)` at an element of trace `x` (§4.1, the coefficients of (4.2) on the
  negative component, "the monic semicircle polynomials" of §4.4).
* `sampleMean S f`: the prime mean `(∑_{v ∈ S} f v) / #S` of a finite sample `S`. In the paper
  `S` is the set of primes `v` of `M` with `q_v ≤ x` whose finite coordinate lies in a fixed class
  (the quotient in (1.3)). A sequence `S : ℕ → Finset ι` stands for `x → ∞`.
* `sampleProportion S P`: the proportion of the sample lying in `P`.
* `HasLowerDensityAtLeast S P c`: the lower natural density of `P` along `S` is at least `c`.
* `HasDensity S P c`: the natural density of `P` along `S` exists and equals `c`.
* `symplecticSquare`: the square `[-2, 2]²` of the two reciprocal-pair traces `(x, y)` of a
  unitary symplectic class in dimension four (§7.5).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace K3SatoTate

/-- The semicircle measure `dμ(x) = √(4 - x²) dx / (2π)` on `[-2, 2]` (§4.4). -/
noncomputable def semicircle : Measure ℝ :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))).restrict
    (Set.Icc (-2) 2)

/-- `chebU m x = U_m(x / 2)`, the character of `Sym^m` of the standard representation of `SU(2)`
at an element of trace `x ∈ [-2, 2]`. -/
noncomputable def chebU (m : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2)

/-- The prime mean `(∑_{v ∈ S} f v) / #S` of a finite sample `S` (the quotient in (1.3)). -/
noncomputable def sampleMean {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ v ∈ S, f v) / (S.card : ℝ)

/-- The proportion `#(S ∩ P) / #S` of a finite sample `S` lying in `P`. -/
noncomputable def sampleProportion {ι : Type*} (S : Finset ι) (P : Set ι) : ℝ :=
  sampleMean S (P.indicator fun _ ↦ (1 : ℝ))

/-- The lower natural density of `P` along the samples `S n` is at least `c`:
`liminf_n #(S n ∩ P) / #(S n) ≥ c`, written without `liminf`. -/
def HasLowerDensityAtLeast {ι : Type*} (S : ℕ → Finset ι) (P : Set ι) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε ≤ sampleProportion (S n) P

/-- The natural density of `P` along the samples `S n` exists and equals `c`. -/
def HasDensity {ι : Type*} (S : ℕ → Finset ι) (P : Set ι) (c : ℝ) : Prop :=
  Tendsto (fun n ↦ sampleProportion (S n) P) atTop (𝓝 c)

/-- The square `[-2, 2]²` of the two reciprocal-pair traces `(x, y)` (§7.5). -/
def symplecticSquare : Set (ℝ × ℝ) :=
  Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2

end K3SatoTate
