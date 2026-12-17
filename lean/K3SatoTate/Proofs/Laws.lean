-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import K3SatoTate.Defs
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import K3SatoTate.Proofs.Semicircle
import Mathlib.Tactic.Finiteness

@[expose] public section

/-! Density of products of semicircle polynomials. A subalgebra of multipliers
lets us apply Stone–Weierstrass using only the three-term recurrence. -/

open Filter Topology MeasureTheory
namespace K3SatoTate
namespace Laws

theorem cheb_zero (x : ℝ) : chebU 0 x = 1 := by simp [chebU]

theorem cheb_one (x : ℝ) : chebU 1 x = x := by
  simp [chebU]
  ring

theorem cheb_mul (a : ℕ) (x : ℝ) : x * chebU (a+1) x = chebU (a+2) x + chebU a x := by
  simp only [chebU, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Polynomial.Chebyshev.U_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

theorem cheb_cont (a : ℕ) : Continuous (chebU a) :=
  (Polynomial.continuous _).comp (continuous_id.div_const 2)

theorem cheb_flip (a : ℕ) (x : ℝ) : chebU a (-x) = (-1)^a * chebU a x := by
  unfold chebU
  rw [neg_div, Polynomial.Chebyshev.U_eval_neg]
  rcases Nat.even_or_odd a with he | ho
  · rw [he.neg_one_pow, Int.negOnePow_even _ (by exact_mod_cast he)]
    simp
  · rw [ho.neg_one_pow, Int.negOnePow_odd _ (by exact_mod_cast ho)]
    simp

variable {X : Type*} [TopologicalSpace X]
variable (P : (X → ℝ) → Prop) (u v : C(X, ℝ))

private def allModes (g : X → ℝ) : Prop :=
  ∀ a b : ℕ, P (fun x => g x * (chebU a (u x) * chebU b (v x)))

variable (hadd : ∀ f g, P f → P g → P (fun x => f x + g x))
    (hsc : ∀ (c : ℝ) f, P f → P (fun x => c * f x))

private def multipliers (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (hc : ∀ (c : ℝ) f, P f → P (fun x => c * f x)) : Subalgebra ℝ C(X, ℝ) where
  carrier := {f | ∀ g, allModes P u v g → allModes P u v (fun x => f x * g x)}
  one_mem' := by
    intro g hg
    simpa using hg
  zero_mem' := by
    intro g hg a b
    simpa using hc 0 _ (hg a b)
  add_mem' := by
    intro f h hf hh g hg a b
    simpa only [ContinuousMap.add_apply, add_mul] using ha _ _ (hf g hg a b) (hh g hg a b)
  mul_mem' := by
    intro f h hf hh g hg
    simp only [ContinuousMap.mul_apply, mul_assoc]
    exact hf _ (hh g hg)
  algebraMap_mem' := by
    intro c g hg a b
    change P (fun x => c * g x * _)
    simpa only [mul_assoc] using hc c _ (hg a b)

include hadd hsc in
theorem dense_tests (sep : ∀ x y, u x = u y → v x = v y → x = y)
    (h0 : ∀ a b, P (fun x => chebU a (u x) * chebU b (v x)))
    (f : X → ℝ) (hf : Continuous f) {K : Set X} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → ℝ, P g ∧ ∀ x ∈ K, |g x - f x| < ε := by
  let A := multipliers P u v hadd hsc
  have hu : u ∈ A := by
    intro g hg a b
    cases a with
    | zero =>
      simpa only [cheb_zero, cheb_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using hg 1 b
    | succ a =>
      convert hadd _ _ (hg (a+2) b) (hg a b) using 1
      funext x
      rw [← mul_add, ← add_mul, ← cheb_mul]
      ring
  have hv : v ∈ A := by
    intro g hg a b
    cases b with
    | zero =>
      simpa only [cheb_zero, cheb_one, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using hg a 1
    | succ b =>
      convert hadd _ _ (hg a (b+2)) (hg a b) using 1
      funext x
      rw [← mul_add, ← mul_add, ← cheb_mul]
      ring
  have hs : A.SeparatesPoints := by
    intro x y hxy
    by_cases h : u x = u y
    · exact ⟨v, ⟨v, hv, rfl⟩, fun h' => hxy (sep x y h h')⟩
    · exact ⟨u, ⟨u, hu, rfl⟩, h⟩
  obtain ⟨g, hg, he'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hs ⟨f, hf⟩ hK he
  have hconst : allModes P u v (fun _ => 1) := by
    intro a b
    simpa only [one_mul] using h0 a b
  refine ⟨g, ?_, ?_⟩
  · simpa only [cheb_zero, mul_one] using hg _ hconst 0 0
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact he' x hx

end Laws
end K3SatoTate

/-! From polynomial tests to continuous tests for a pair of observations in a compact set. -/

open Filter Topology MeasureTheory
namespace K3SatoTate
namespace Laws

variable {ι X : Type*}

noncomputable def pairTest (p q : ι → X) (f : X → ℝ) (i : ι) : ℝ :=
  (f (p i) + f (q i)) / 2

theorem mean_one (S : ℕ → Finset ι) (hs : ∀ᶠ n in atTop, (S n).Nonempty) :
    Tendsto (fun n => sampleMean (S n) (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with n hn
  simp [sampleMean, hn.card_pos.ne']

private theorem sample_bound (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ)
    {d : ℝ} (h : ∀ i, |f i - g i| ≤ d) :
    |sampleMean s f - sampleMean s g| ≤ d := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  unfold sampleMean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh := Finset.sum_le_sum (s := s) (fun i _ => h i)
  simpa [mul_comm] using hh

private theorem pair_bound {K : Set X} (p q : ι → X) (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K)
    (f g : X → ℝ) {d : ℝ} (h : ∀ x ∈ K, |g x - f x| < d) (i : ι) :
    |pairTest p q g i - pairTest p q f i| ≤ d := by
  have h₁ := abs_lt.mp (h _ (hp i))
  have h₂ := abs_lt.mp (h _ (hq i))
  unfold pairTest
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X]

theorem continuous_law (S : ℕ → Finset ι) (hs : ∀ᶠ n in atTop, (S n).Nonempty)
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Set X} (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (p q : ι → X) (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K)
    (u v : C(X, ℝ)) (sep : ∀ x y, u x = u y → v x = v y → x = y)
    (modes : ∀ a b, Tendsto (fun n => sampleMean (S n)
      (pairTest p q (fun x => chebU a (u x) * chebU b (v x)))) atTop
      (𝓝 (∫ x, chebU a (u x) * chebU b (v x) ∂μ)))
    (f : X → ℝ) (hf : Continuous f) :
    Tendsto (fun n => sampleMean (S n) (pairTest p q f)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let P := fun g : X → ℝ => Continuous g ∧
    Tendsto (fun n => sampleMean (S n) (pairTest p q g)) atTop (𝓝 (∫ x, g x ∂μ))
  have hint : ∀ {g : X → ℝ}, Continuous g → Integrable g μ := by
    intro g hg
    have hi : IntegrableOn g K μ := ContinuousOn.integrableOn_compact hk hg.continuousOn
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi
  have ha : ∀ g h, P g → P h → P (fun x => g x + h x) := by
    intro g h hg hh
    refine ⟨hg.1.add hh.1, ?_⟩
    rw [integral_add (hint hg.1) (hint hh.1)]
    apply (hg.2.add hh.2).congr'
    refine Eventually.of_forall fun n => ?_
    have he : pairTest p q (fun x => g x + h x) = fun i => pairTest p q g i + pairTest p q h i := by
      funext i
      unfold pairTest
      ring
    rw [he]
    simp only [sampleMean, Finset.sum_add_distrib, add_div]
  have hc : ∀ (c : ℝ) g, P g → P (fun x => c * g x) := by
    intro c g hg
    refine ⟨continuous_const.mul hg.1, ?_⟩
    rw [integral_const_mul]
    apply (hg.2.const_mul c).congr'
    refine Eventually.of_forall fun n => ?_
    simp only [sampleMean, pairTest, ← mul_add, ← Finset.mul_sum, mul_div_assoc]
  have h0 : ∀ a b, P (fun x => chebU a (u x) * chebU b (v x)) :=
    fun a b => ⟨((cheb_cont a).comp u.continuous).mul ((cheb_cont b).comp v.continuous), modes a b⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨g, hg, hclose⟩ := dense_tests P u v ha hc sep h0 f hf hk hδ
  have hi : |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ ε/3 := by
    rw [← integral_sub (hint hg.1) (hint hf), ← Real.norm_eq_abs]
    have hnorm : ∀ᵐ x ∂μ, ‖g x - f x‖ ≤ ε/3 :=
      hm.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hclose x hx).le
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hnorm
  filter_upwards [hs, Metric.tendsto_nhds.mp hg.2 (ε/3) hδ] with n hn hn'
  have hsample := sample_bound (S n) hn _ _ (pair_bound p q hp hq f g hclose)
  rw [Real.dist_eq] at hn' ⊢
  apply abs_lt.mpr
  constructor <;> linarith [abs_le.mp hi, abs_le.mp hsample, abs_lt.mp hn']

end Laws
end K3SatoTate

open Filter Topology MeasureTheory
namespace K3SatoTate
namespace Laws

theorem supported : ∀ᵐ x ∂semicircle, x ∈ Set.Icc (-2 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Icc

theorem mode_flip (a b : ℕ) (x y : ℝ) :
    chebU a (-x) * chebU b (-y) = (-1)^(a+b) * (chebU a x * chebU b y) := by
  rw [cheb_flip, cheb_flip, pow_add]
  ring

private theorem pair_same (a b : ℝ) (h : b = a) : (a+b)/2 = a := by rw [h]; ring

end Laws

open Laws

theorem thmA_law_neg_proved {ι : Type*}
    (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hz : ∀ v, z v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU m (z v)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ f (z v)) atTop (𝓝 (∫ x, f x ∂semicircle)) := by
  have law (m : ℕ) : Tendsto (fun n => sampleMean (S n) fun i => chebU m (z i)) atTop
      (𝓝 (∫ x, chebU m x ∂semicircle)) := by
    by_cases hm : m = 0
    · subst m
      simpa [cheb_zero, integral_const] using mean_one S hS
    · rw [integral_chebU_semicircle m (by omega)]
      exact hU m (by omega)
  have hd : pairTest z z f = fun i => f (z i) := by
    funext i
    exact pair_same _ _ rfl
  rw [← hd]
  apply continuous_law S hS semicircle isCompact_Icc supported z z hz hz
    ⟨id, continuous_id⟩ ⟨fun _ => 0, continuous_const⟩ (fun _ _ h _ => h) _ f hf
  intro a b
  change Tendsto (fun n => sampleMean (S n)
    (pairTest z z (fun x => chebU a x * chebU b 0))) atTop
    (𝓝 (∫ x, chebU a x * chebU b 0 ∂semicircle))
  rw [integral_mul_const]
  apply ((law a).mul_const (chebU b 0)).congr'
  refine Eventually.of_forall fun n => ?_
  have he : pairTest z z (fun x => chebU a x * chebU b 0) = fun i => chebU a (z i) * chebU b 0 := by
    funext i
    exact pair_same _ _ rfl
  rw [he]
  simp only [sampleMean, ← Finset.sum_mul]
  ring

theorem thmA_law_pos_proved {ι : Type*}
    (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0))
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hFeven : ∀ p : ℝ × ℝ, F (-p.1, -p.2) = F p) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ F (x v, y v)) atTop
      (𝓝 (∫ p, F p ∂(semicircle.prod semicircle))) := by
  let p := fun i => (x i, y i)
  let q := fun i => (-x i, -y i)
  have supp : ∀ᵐ w ∂(semicircle.prod semicircle), w ∈ symplecticSquare := by
    exact (Measure.quasiMeasurePreserving_fst.ae supported).and
      (Measure.quasiMeasurePreserving_snd.ae supported)
  have hp (i) : p i ∈ symplecticSquare := ⟨hx i, hy i⟩
  have hq (i) : q i ∈ symplecticSquare := by
    have h {r : ℝ} (hr : r ∈ Set.Icc (-2 : ℝ) 2) : -r ∈ Set.Icc (-2 : ℝ) 2 :=
      ⟨neg_le_neg hr.2, neg_le.mp hr.1⟩
    exact ⟨h (hx i), h (hy i)⟩
  have hd : pairTest p q F = fun i => F (x i, y i) := by
    funext i
    exact pair_same _ _ (hFeven (p i))
  rw [← hd]
  apply continuous_law S hS _ (isCompact_Icc.prod isCompact_Icc) supp p q hp hq
    ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩
    (fun _ _ h k => Prod.ext h k) _ F hF
  intro a b
  change Tendsto (fun n => sampleMean (S n) (pairTest p q
    (fun w : ℝ × ℝ => chebU a w.1 * chebU b w.2))) atTop
    (𝓝 (∫ w, chebU a w.1 * chebU b w.2 ∂(semicircle.prod semicircle)))
  rw [integral_prod_mul]
  by_cases hzero : (a,b) = (0,0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzero
    have hconst : pairTest p q (fun _ => 1) = fun _ => 1 := by
      funext i
      exact pair_same _ _ rfl
    simpa [hconst, cheb_zero, integral_const] using mean_one S hS
  have ho : (∫ x, chebU a x ∂semicircle) * (∫ y, chebU b y ∂semicircle) = 0 := by
    by_cases ha : 1 ≤ a
    · rw [integral_chebU_semicircle a ha, zero_mul]
    · have hb : 1 ≤ b := by
        by_contra! h
        exact hzero (Prod.ext (show a = 0 by omega) (show b = 0 by omega))
      rw [integral_chebU_semicircle b hb, mul_zero]
  rw [ho]
  by_cases he : Even (a+b)
  · have hf : pairTest p q (fun w : ℝ × ℝ => chebU a w.1 * chebU b w.2) =
        fun i => chebU a (x i) * chebU b (y i) := by
      funext i
      apply pair_same
      dsimp only [q, p]
      rw [mode_flip, he.neg_one_pow, one_mul]
    rw [hf]
    exact hU a b hzero he
  · have hf : pairTest p q (fun w : ℝ × ℝ => chebU a w.1 * chebU b w.2) = fun _ => 0 := by
      funext i
      dsimp only [pairTest, p, q]
      rw [mode_flip, (Nat.not_even_iff_odd.mp he).neg_one_pow]
      ring
    rw [hf]
    simp [sampleMean]

theorem thmA_trace_law_pos_proved {ι : Type*}
    (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun n ↦ sampleMean (S n) fun v ↦ g (x v * y v)) atTop
      (𝓝 (∫ p, g (p.1 * p.2) ∂(semicircle.prod semicircle))) := by
  exact thmA_law_pos_proved S x y hS hx hy hU (fun p => g (p.1 * p.2))
    (hg.comp (continuous_fst.mul continuous_snd)) (by intro p; simp)

end K3SatoTate

/-! Approximating strict signs from below by continuous tests. -/

open Filter Topology MeasureTheory
namespace K3SatoTate
namespace Laws

private noncomputable def ramp (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 ((n : ℝ) * x))

private theorem ramp_cont (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

private theorem ramp_zero (n : ℕ) (x : ℝ) (hx : x ≤ 0) : ramp n x = 0 := by
  rw [ramp, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx)]
  norm_num

private theorem ramp_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ramp n x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/x))] with n hn
  exact (min_eq_left (le_max_of_le_right ((div_le_iff₀ hx).mp hn))).symm

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem ramp_integral (μ : Measure X) [IsProbabilityMeasure μ] (t : X → ℝ)
    (ht : Continuous t) :
    Tendsto (fun n => ∫ x, ramp n (t x) ∂μ) atTop (𝓝 ((μ {x | 0 < t x}).toReal)) := by
  rw [← Measure.real_def, ← integral_indicator_one (isOpen_lt continuous_const ht).measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((ramp_cont n).comp ht).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ramp n (t x) by unfold ramp; positivity)]
    exact min_le_left _ _
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : 0 < t x
    · rw [Set.indicator_of_mem (show x ∈ {y | 0 < t y} from hx)]
      exact ramp_limit _ hx
    · rw [Set.indicator_of_notMem (show x ∉ {y | 0 < t y} from hx)]
      simp only [ramp_zero _ _ (le_of_not_gt hx)]
      exact tendsto_const_nhds

private theorem positive_lower (S : ℕ → Finset ι) (w : ι → ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ] (t : X → ℝ) (ht : Continuous t)
    (mass : (μ {x | 0 < t x}).toReal = 1/2)
    (law : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => sampleMean (S n) fun i => f (w i)) atTop (𝓝 (∫ x, f (t x) ∂μ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1/2 - ε < sampleProportion (S n) {i | 0 < w i} := by
  have hlim := ramp_integral μ t ht
  rw [mass] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_const_lt (sub_lt_self _ hε)).exists
  filter_upwards [(law _ (ramp_cont k)).eventually_const_lt hk] with n hn
  apply hn.trans_le
  unfold sampleProportion sampleMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : 0 < w i
  · rw [Set.indicator_of_mem (show i ∈ {j | 0 < w j} from hi)]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem (show i ∉ {j | 0 < w j} from hi)]
    exact (ramp_zero _ _ (le_of_not_gt hi)).le

theorem sign_half (S : ℕ → Finset ι) (w : ι → ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ] (t : X → ℝ) (ht : Continuous t)
    (pos : (μ {x | 0 < t x}).toReal = 1/2) (neg : (μ {x | t x < 0}).toReal = 1/2)
    (law : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => sampleMean (S n) fun i => f (w i)) atTop (𝓝 (∫ x, f (t x) ∂μ))) :
    HasDensity S {i | 0 < w i} (1/2) ∧ HasDensity S {i | w i < 0} (1/2) := by
  have hp := positive_lower S w μ t ht pos law
  have hn := positive_lower S (fun i => -w i) μ (fun x => -t x) ht.neg
    (by simpa only [neg_pos] using neg)
    (fun f hf => law (fun z => f (-z)) (hf.comp continuous_neg))
  simp only [neg_pos] at hn
  have hb (n : ℕ) : sampleProportion (S n) {i | 0 < w i} +
      sampleProportion (S n) {i | w i < 0} ≤ 1 := by
    unfold sampleProportion sampleMean
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_one_of_le₀ _ (by positivity)
    have hi (i : ι) :
        {j | 0 < w j}.indicator (fun _ => (1 : ℝ)) i +
        {j | w j < 0}.indicator (fun _ => (1 : ℝ)) i ≤ 1 := by
      rcases lt_trichotomy (w i) 0 with h | h | h
      · simp [Set.indicator, h, not_lt.mpr h.le]
      · simp [Set.indicator, h]
      · simp [Set.indicator, h, not_lt.mpr h.le]
    simpa using Finset.sum_le_sum (s := S n) (fun i _ => hi i)
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε hε
  all_goals
    filter_upwards [hp ε hε, hn ε hε] with n h₁ h₂
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hb n]

end Laws
end K3SatoTate

open MeasureTheory
namespace K3SatoTate

private theorem product_half {A B : Set ℝ} (hB : MeasurableSet B)
    (h₁ : semicircle A = 2⁻¹) (h₂ : semicircle B = 2⁻¹) :
    (semicircle.prod semicircle) ((Set.Ioi 0 ×ˢ A) ∪ (Set.Iio 0 ×ˢ B)) = 2⁻¹ := by
  have hd : Disjoint (Set.Ioi (0 : ℝ) ×ˢ A) (Set.Iio 0 ×ˢ B) :=
    Set.disjoint_left.mpr (fun p hp hn => (not_lt.mpr (le_of_lt (show (0 : ℝ) < p.1 from hp.1))) hn.1)
  rw [measure_union hd (measurableSet_Iio.prod hB), Measure.prod_prod, Measure.prod_prod,
    semicircle_Ioi, semicircle_Iio, h₁, h₂]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem sec4_4_no_atom_sign_half_proved :
    (∀ a : ℝ, semicircle {a} = 0) ∧
    semicircle (Set.Ioi 0) = 2⁻¹ ∧ semicircle (Set.Iio 0) = 2⁻¹ ∧
    (semicircle.prod semicircle) {p | p.1 * p.2 = 0} = 0 ∧
    (semicircle.prod semicircle) {p | 0 < p.1 * p.2} = 2⁻¹ ∧
    (semicircle.prod semicircle) {p | p.1 * p.2 < 0} = 2⁻¹ := by
  refine ⟨semicircle_singleton, semicircle_Ioi, semicircle_Iio, ?_, ?_, ?_⟩
  · have he : {p : ℝ × ℝ | p.1 * p.2 = 0} =
        (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
      ext p
      simp [mul_eq_zero]
    rw [he]
    exact measure_union_null (by rw [Measure.prod_prod, semicircle_singleton, zero_mul])
      (by rw [Measure.prod_prod, semicircle_singleton, mul_zero])
  · have he : {p : ℝ × ℝ | 0 < p.1 * p.2} =
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∪ (Set.Iio 0 ×ˢ Set.Iio 0) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio, mul_pos_iff]
    rw [he]
    exact product_half measurableSet_Iio semicircle_Ioi semicircle_Iio
  · have he : {p : ℝ × ℝ | p.1 * p.2 < 0} =
        (Set.Ioi 0 ×ˢ Set.Iio 0) ∪ (Set.Iio 0 ×ˢ Set.Ioi 0) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio, mul_neg_iff]
    rw [he]
    exact product_half measurableSet_Ioi semicircle_Iio semicircle_Ioi

end K3SatoTate

namespace K3SatoTate
open Filter Topology MeasureTheory

theorem sec4_4_sign_density_neg_proved {ι : Type*} (S : ℕ → Finset ι) (z : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hz : ∀ v, z v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU m (z v)) atTop (𝓝 0)) :
    HasDensity S {v | 0 < z v} (1 / 2) ∧ HasDensity S {v | z v < 0} (1 / 2) := by
  have hp : (semicircle (Set.Ioi 0)).toReal = 1/2 := by rw [semicircle_Ioi]; norm_num
  have hn : (semicircle (Set.Iio 0)).toReal = 1/2 := by rw [semicircle_Iio]; norm_num
  exact Laws.sign_half S z semicircle id continuous_id hp hn (thmA_law_neg_proved S z hS hz hU)

theorem sec4_4_sign_density_pos_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (hU : ∀ a b : ℕ, (a, b) ≠ (0, 0) → Even (a + b) →
      Tendsto (fun n ↦ sampleMean (S n) fun v ↦ chebU a (x v) * chebU b (y v)) atTop (𝓝 0)) :
    HasDensity S {v | 0 < x v * y v} (1 / 2) ∧ HasDensity S {v | x v * y v < 0} (1 / 2) := by
  obtain ⟨_, _, _, _, hp, hn⟩ := sec4_4_no_atom_sign_half_proved
  apply Laws.sign_half S (fun i => x i * y i) (semicircle.prod semicircle)
    (fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
  · rw [hp]; norm_num
  · rw [hn]; norm_num
  · exact thmA_trace_law_pos_proved S x y hS hx hy hU

end K3SatoTate
