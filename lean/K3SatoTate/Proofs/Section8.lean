-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import K3SatoTate.Defs
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Module
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Complex.Basic

/-! The exterior trace of a four-dimensional involution and the real sign obstruction. -/

@[expose] public section

open Matrix Set
namespace K3SatoTate.Spin

private def pairs : Fin 6 → Fin 2 → Fin 4 :=
  ![![0,1], ![0,2], ![0,3], ![1,2], ![1,3], ![2,3]]

private def emb (i : Fin 6) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (pairs i) (by
    have h : ∀ k : Fin 6, ∀ j : Fin 1, pairs k j.castSucc < pairs k j.succ := by decide
    exact Fin.strictMono_iff_lt_succ.mpr (h i))

private noncomputable def twoSubsets : Fin 6 ≃ powersetCard (Fin 4) 2 :=
  Equiv.ofBijective (fun i => powersetCard.ofFinEmbEquiv (emb i)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j he
      have hh := powersetCard.ofFinEmbEquiv.injective he
      have hi : ∀ a b, pairs a 0 = pairs b 0 → pairs a 1 = pairs b 1 → a = b := by decide
      exact hi i j (congrArg (fun f : Fin 2 ↪o Fin 4 => f 0) hh)
        (congrArg (fun f : Fin 2 ↪o Fin 4 => f 1) hh)
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, powersetCard.card,
        Nat.card_fin, Nat.card_fin]
      decide)

private theorem pair_enum (i : Fin 6) :
    powersetCard.ofFinEmbEquiv.symm (twoSubsets i) = emb i :=
  Equiv.symm_apply_apply _ _

/-- The diagonal entry in the exterior basis is a principal minor. -/
private theorem entry (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 6) :
    let b := (Pi.basisFun ℂ (Fin 4)).exteriorPower 2
    (LinearMap.toMatrix b b (exteriorPower.map 2 A.toLin')) (twoSubsets i) (twoSubsets i) =
      A (pairs i 0) (pairs i 0) * A (pairs i 1) (pairs i 1) -
      A (pairs i 1) (pairs i 0) * A (pairs i 0) (pairs i 1) := by
  dsimp only
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti, det_fin_two]
  simp only [of_apply, Function.comp_apply, pair_enum, Module.Basis.coord_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, toLin'_apply, mulVec_single_one]
  rfl

/-- The trace identity is evaluated on the exterior power itself. -/
theorem trace_exterior (A : Matrix (Fin 4) (Fin 4) ℂ) :
    2 * LinearMap.trace ℂ _ (exteriorPower.map 2 A.toLin') =
      A.trace ^ 2 - (A * A).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin 4)).exteriorPower 2),
    Matrix.trace, ← twoSubsets.sum_comp]
  simp only [diag_apply, entry]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, pairs, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_one]
  ring!

theorem odd_trace (A J : Matrix (Fin 4) (Fin 4) ℂ) (hJ : IsUnit J.det)
    (hA : A * A = 1) (hodd : Aᵀ * J * A = -J) : A.trace = 0 := by
  have he : Aᵀ * J = -J * A := by
    calc
      _ = Aᵀ * J * (A * A) := by rw [hA, mul_one]
      _ = -J * A := by rw [← Matrix.mul_assoc, hodd]
  have ht := congrArg Matrix.trace (congrArg (fun M => J⁻¹ * M) he)
  change (J⁻¹ * (Aᵀ * J)).trace = (J⁻¹ * (-J * A)).trace at ht
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv J hJ, one_mul,
    Matrix.trace_transpose, ← Matrix.mul_assoc, mul_neg, Matrix.nonsing_inv_mul J hJ,
    neg_mul, one_mul, Matrix.trace_neg] at ht
  linear_combination ht / 2

theorem exterior_of_involution (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : A * A = 1) (ht : A.trace = 0) :
    LinearMap.trace ℂ _ (exteriorPower.map 2 A.toLin') = -2 := by
  have hh := trace_exterior A
  rw [ht, hA, trace_one, Fintype.card_fin] at hh
  norm_num at hh
  linear_combination hh / 2

end K3SatoTate.Spin

namespace K3SatoTate

theorem sec8_odd_lift_trace_proved (A J : Matrix (Fin 4) (Fin 4) ℂ) (hJ : IsUnit J.det)
    (hA : A * A = 1) (hAJ : A.transpose * J * A = -J) :
    A.trace = 0 ∧
    LinearMap.trace ℂ (ExteriorAlgebra.exteriorPower ℂ 2 (Fin 4 → ℂ)) (exteriorPower.map 2 (Matrix.toLin' A)) = -2 ∧
    LinearMap.trace ℂ (ExteriorAlgebra.exteriorPower ℂ 2 (Fin 4 → ℂ)) (exteriorPower.map 2 (Matrix.toLin' A)) /
      (-1) - 1 = 1 := by
  have ht := Spin.odd_trace A J hJ hA hAJ
  have he := Spin.exterior_of_involution A hA ht
  exact ⟨ht, he, by rw [he]; norm_num⟩

theorem sec8_betti_test_proved (s : Matrix (Fin 5) (Fin 5) ℝ) (hs : s * s = 1) (p : ℕ)
    (hp : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (s - 1))) = p) :
    s.det * s.trace = (-1) ^ (p + 1) * (2 * (p : ℝ) - 5) ∧
    ((p = 2 ∨ p = 3) → s.det * s.trace = 1) ∧
    ((p = 1 ∨ p = 4) → s.det * s.trace = -3) := by
  let F := Matrix.toLin' s
  let P := LinearMap.ker (F - LinearMap.id)
  let N := LinearMap.ker (F + LinearMap.id)
  have hF (v) : F (F v) = v := by
    change ((Matrix.toLin' s) ∘ₗ (Matrix.toLin' s)) v = v
    rw [← Matrix.toLin'_mul, hs, Matrix.toLin'_one, LinearMap.id_apply]
  have p_mem (x) : x ∈ P ↔ F x = x := by
    simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have n_mem (x) : x ∈ N ↔ F x = -x := by
    simp only [N, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, eq_neg_iff_add_eq_zero]
  have hPN : IsCompl P N := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    constructor
    · intro x hx hn
      have he := ((p_mem x).mp hx).symm.trans ((n_mem x).mp hn)
      ext i
      have hi := congrFun he i
      rw [Pi.neg_apply] at hi
      change x i = 0
      linarith only [hi]
    · intro x
      refine Submodule.mem_sup.mpr ⟨(1/2 : ℝ) • (x + F x), (p_mem _).mpr ?_,
        (1/2 : ℝ) • (x - F x), (n_mem _).mpr ?_, ?_⟩
      · rw [map_smul, map_add, hF, add_comm]
      · rw [map_smul, map_sub, hF]
        module
      · module
  let e := P.prodEquivOfIsCompl N hPN
  let g : (P × N) →ₗ[ℝ] (P × N) :=
    LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id)
  have hc : F = e.conj g := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    change F ((x : Fin 5 → ℝ) + y) = (x : Fin 5 → ℝ) + ((-1 : ℝ) • (y : Fin 5 → ℝ))
    rw [map_add, (p_mem _).mp x.property, (n_mem _).mp y.property, neg_one_smul]
  have hP : Module.finrank ℝ P = p := by
    rwa [map_sub, Matrix.toLin'_one] at hp
  have hdim : p + Module.finrank ℝ N = 5 := by
    simpa [hP] using Submodule.finrank_add_eq_of_isCompl hPN
  have htr : s.trace = (p : ℝ) - Module.finrank ℝ N := by
    have hh : LinearMap.trace ℝ _ F = s.trace := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 5)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rw [← hh, hc, LinearMap.trace_conj']
    unfold g
    rw [LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, LinearMap.trace_id,
      hP, neg_one_smul, sub_eq_add_neg]
  have hdet : s.det = (-1 : ℝ) ^ Module.finrank ℝ N := by
    rw [← LinearMap.det_toLin', show Matrix.toLin' s = e.conj g from hc]
    have hd : LinearMap.det (e.conj g) = LinearMap.det g := LinearMap.det_conj g e
    rw [hd]
    unfold g
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      one_mul]
  have hle : p ≤ 5 := by omega
  have he : s.det * s.trace = (-1) ^ (p+1) * (2 * (p : ℝ) - 5) := by
    rw [hdet, htr, show Module.finrank ℝ N = 5 - p from by omega]
    interval_cases p <;> norm_num
  refine ⟨he, ?_, ?_⟩
  · rintro (rfl | rfl) <;> rw [he] <;> norm_num
  · rintro (rfl | rfl) <;> rw [he] <;> norm_num

end K3SatoTate
