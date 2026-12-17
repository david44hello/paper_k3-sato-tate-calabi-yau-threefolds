-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import K3SatoTate.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic lower bound for the strict sign indicator on the symplectic
trace region. Its expectation depends only on the five prescribed moments.
The decomposition exhibits the slack on both halves, including the atom at zero. -/

@[expose] public section

namespace K3SatoTate.Signs
open Filter Topology

theorem support_of_pair (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    2 * |x + y| ≤ 3 + (1 + x * y) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  obtain ⟨kl, kr⟩ := abs_le.mp hy
  rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul, abs_le]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr kl)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr kr)]

/-- Linear in the six raw moments, including the total mass. -/
noncomputable def score (z mass t b tt tb bb : ℝ) : ℝ :=
  (75 + 20*z)*t - 15*tb + (40 + 10*z)*tt + (3 - 3*z)*mass -
    (18 + 2*z)*b - (13 + 7*z)*bb

private theorem sq_three (z : ℝ) (hz : z^2 = 6) : z^3 = 6*z := by
  rw [pow_succ, hz]

set_option maxHeartbeats 800000 in
private theorem pos_split (z t b : ℝ) (hz : z^2 = 6) :
    (280 + 80*z) * 1 - score z 1 t b (t^2) (t*b) (b^2) =
      60 * (t - (2 + z / 3))^2 +
      (55 + 10*z)*t*(3 + b - 2*t) +
      (10 + 10*z)*(t - (6-z)/10 - (2+3*z)/10*b)^2 := by
  unfold score
  ring_nf
  rw [sq_three z hz, hz]
  ring

set_option maxHeartbeats 800000 in
private theorem neg_split (z t b : ℝ) (hz : z^2 = 6) :
    (280 + 80*z) * 0 - score z 1 t b (t^2) (t*b) (b^2) =
      (25 + 10*z)*(-t)*(3 + b - 2*(-t)) +
      (10 + 10*z)*(-t - (6-z)/10 - (2+3*z)/10*b)^2 := by
  unfold score
  ring_nf
  rw [sq_three z hz, hz]
  ring

theorem score_le (t b : ℝ) (h : 2 * |t| ≤ 3 + b) :
    score (Real.sqrt 6) 1 t b (t^2) (t*b) (b^2) ≤
    (280 + 80*Real.sqrt 6) * (if 0 < t then 1 else 0) := by
  have hz := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  apply sub_nonneg.mp
  split
  · rename_i ht
    rw [pos_split _ _ _ hz]
    rw [abs_of_pos ht] at h
    have hh := sub_nonneg.mpr h
    positivity
  · rename_i ht
    rw [neg_split _ _ _ hz]
    have hn := neg_nonneg.mpr (le_of_not_gt ht)
    rw [abs_of_nonpos (le_of_not_gt ht)] at h
    have hh := sub_nonneg.mpr h
    positivity

theorem score_limit :
    score (Real.sqrt 6) 1 0 0 1 0 1 / (280 + 80*Real.sqrt 6) =
      (21 - 6*Real.sqrt 6)/100 := by
  apply (div_eq_iff (by positivity)).mpr
  unfold score
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

theorem oriented_pos_le (t : ℝ) (hl : -3 ≤ t) (hu : t ≤ 5) :
    t^2 + 3*t ≤ 40 * (if 0 < t then 1 else 0) := by
  split <;> nlinarith

theorem oriented_neg_le (t : ℝ) (hl : -3 ≤ t) (hu : t ≤ 5) :
    t^2 - 5*t ≤ 24 * (if t < 0 then 1 else 0) := by
  split <;> nlinarith

variable {α : Type*}

private theorem freq_mono (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (d : ℝ) (hd : 0 < d)
    (h : ∀ i ∈ s, f i ≤ d * (if p i then 1 else 0)) :
    sampleMean s f / d ≤ sampleProportion s {i | p i} := by
  have hh := Finset.sum_le_sum h
  rw [← Finset.mul_sum] at hh
  unfold sampleProportion sampleMean
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ hd).mpr
  rw [mul_comm]
  simpa [Set.indicator] using hh

private theorem freq_limit (s : ℕ → Finset α) (p : α → Prop)
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c))
    (h : ∀ n, f n ≤ sampleProportion (s n) {i | p i}) :
    HasLowerDensityAtLeast s {i | p i} c := by
  intro ε hε
  filter_upwards [hf.eventually_const_le (sub_lt_self c hε)] with n hn
  exact hn.trans (h n)

private theorem sample_score (s : Finset α) (t b : α → ℝ) (z : ℝ) :
    score z (sampleMean s (fun _ => 1)) (sampleMean s t) (sampleMean s b)
      (sampleMean s (fun i => t i ^ 2)) (sampleMean s (fun i => t i * b i)) (sampleMean s (fun i => b i ^ 2)) =
    sampleMean s (fun i => score z 1 (t i) (b i) (t i ^ 2) (t i * b i) (b i ^ 2)) := by
  simp only [sampleMean, score, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem b_pos (s : ℕ → Finset α) (t b : α → ℝ)
    (hs : ∀ i, 2 * |t i| ≤ 3 + b i)
    (ht : Tendsto (fun n => sampleMean (s n) t) atTop (𝓝 0))
    (hb : Tendsto (fun n => sampleMean (s n) b) atTop (𝓝 0))
    (htt : Tendsto (fun n => sampleMean (s n) (fun i => t i ^ 2)) atTop (𝓝 1))
    (htb : Tendsto (fun n => sampleMean (s n) (fun i => t i * b i)) atTop (𝓝 0))
    (hbb : Tendsto (fun n => sampleMean (s n) (fun i => b i ^ 2)) atTop (𝓝 1)) :
    HasLowerDensityAtLeast s {i | 0 < t i} ((21 - 6*Real.sqrt 6)/100) := by
  have hm : Tendsto (fun n => sampleMean (s n) (fun _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [htt.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hne : (s n).card ≠ 0 := by
      intro he
      simp [sampleMean, he] at hn
    simp [sampleMean, hne]
  let z := Real.sqrt 6
  have hlim := ((((((ht.const_mul (75+20*z)).sub (htb.const_mul 15)).add
    (htt.const_mul (40+10*z))).add (hm.const_mul (3-3*z))).sub
    (hb.const_mul (18+2*z))).sub (hbb.const_mul (13+7*z))).div_const (280+80*z)
  rw [← score_limit]
  apply freq_limit s (fun i => 0 < t i) hlim
  intro n
  change score z _ _ _ _ _ _ / _ ≤ _
  rw [sample_score]
  exact freq_mono (s n) (fun i => 0 < t i) _ _ (by unfold z; positivity) (fun i _ => score_le _ _ (hs i))

theorem b_neg (s : ℕ → Finset α) (t b : α → ℝ)
    (hs : ∀ i, 2 * |t i| ≤ 3 + b i)
    (ht : Tendsto (fun n => sampleMean (s n) t) atTop (𝓝 0))
    (hb : Tendsto (fun n => sampleMean (s n) b) atTop (𝓝 0))
    (htt : Tendsto (fun n => sampleMean (s n) (fun i => t i ^ 2)) atTop (𝓝 1))
    (htb : Tendsto (fun n => sampleMean (s n) (fun i => t i * b i)) atTop (𝓝 0))
    (hbb : Tendsto (fun n => sampleMean (s n) (fun i => b i ^ 2)) atTop (𝓝 1)) :
    HasLowerDensityAtLeast s {i | t i < 0} ((21 - 6*Real.sqrt 6)/100) := by
  have hn : Tendsto (fun n => sampleMean (s n) (fun i => -t i)) atTop (𝓝 0) := by
    simpa [sampleMean, neg_div] using ht.neg
  have hnb : Tendsto (fun n => sampleMean (s n) (fun i => -t i * b i)) atTop (𝓝 0) := by
    simpa [sampleMean, neg_div] using htb.neg
  simpa using b_pos s (fun i => -t i) b (by simpa) hn hb (by simpa) hnb hbb

theorem c_signs (s : ℕ → Finset α) (t : α → ℝ)
    (hs : ∀ i, -3 ≤ t i ∧ t i ≤ 5)
    (ht : Tendsto (fun n => sampleMean (s n) t) atTop (𝓝 0))
    (htt : Tendsto (fun n => sampleMean (s n) (fun i => t i ^ 2)) atTop (𝓝 1)) :
    HasLowerDensityAtLeast s {i | 0 < t i} (1/40) ∧
    HasLowerDensityAtLeast s {i | t i < 0} (1/24) := by
  have hp := (htt.add (ht.const_mul 3)).div_const 40
  have hn := (htt.sub (ht.const_mul 5)).div_const 24
  simp only [mul_zero, add_zero, sub_zero] at hp hn
  constructor
  · apply freq_limit s (fun i => 0 < t i) hp
    intro n
    have hh := freq_mono (s n) (fun i => 0 < t i) (fun i => t i ^ 2 + 3*t i)
      40 (by norm_num) (fun i _ => oriented_pos_le _ (hs i).1 (hs i).2)
    simpa only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc] using hh
  · apply freq_limit s (fun i => t i < 0) hn
    intro n
    have hh := freq_mono (s n) (fun i => t i < 0) (fun i => t i ^ 2 - 5*t i)
      24 (by norm_num) (fun i _ => oriented_neg_le _ (hs i).1 (hs i).2)
    simpa only [sampleMean, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc] using hh

end K3SatoTate.Signs

namespace K3SatoTate
open Filter Topology

theorem sec7_5_support_proved (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    2 * |x + y| ≤ 3 + (1 + x * y) := by
  exact Signs.support_of_pair _ _ (abs_le.mpr hx) (abs_le.mpr hy)

theorem thmB_sign_density_proved {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (-2 : ℝ) 2) (hy : ∀ v, y v ∈ Set.Icc (-2 : ℝ) 2)
    (h_t : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ x v + y v) atTop (𝓝 0))
    (h_b : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ 1 + x v * y v) atTop (𝓝 0))
    (h_tt : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (x v + y v) ^ 2) atTop (𝓝 1))
    (h_bb : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (1 + x v * y v) ^ 2) atTop (𝓝 1))
    (h_tb : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ (x v + y v) * (1 + x v * y v)) atTop
      (𝓝 0)) :
    HasLowerDensityAtLeast S {v | 0 < x v + y v} ((21 - 6 * Real.sqrt 6) / 100) ∧
    HasLowerDensityAtLeast S {v | x v + y v < 0} ((21 - 6 * Real.sqrt 6) / 100) := by
  have hs := fun i => sec7_5_support_proved _ _ (hx i) (hy i)
  exact ⟨Signs.b_pos S _ _ hs h_t h_b h_tt h_tb h_bb,
         Signs.b_neg S _ _ hs h_t h_b h_tt h_tb h_bb⟩

theorem sec10_3_support_proved (x y : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    1 + x + y ∈ Set.Icc (-3 : ℝ) 5 := by
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem thmC_sign_density_proved {ι : Type*} (S : ℕ → Finset ι) (s : ι → ℝ)
    (hs : ∀ v, s v ∈ Set.Icc (-3 : ℝ) 5)
    (h1 : Tendsto (fun n ↦ sampleMean (S n) s) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ sampleMean (S n) fun v ↦ s v ^ 2) atTop (𝓝 1)) :
    HasLowerDensityAtLeast S {v | 0 < s v} (1 / 40) ∧
    HasLowerDensityAtLeast S {v | s v < 0} (1 / 24) := by
  exact Signs.c_signs S s hs h1 h2

end K3SatoTate

/-! Integrating the pointwise sign bounds on compactly supported laws. -/


open MeasureTheory Filter
namespace K3SatoTate

private theorem of_compact_support {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {K : Set X} (hK : IsCompact K) (hs : ∀ᵐ p ∂ν, p ∈ K) {f : X → ℝ}
    (hf : Continuous f) : Integrable f ν := by
  have hh : IntegrableOn f K ν := ContinuousOn.integrableOn_compact hK hf.continuousOn
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hh

private theorem le_mass {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (f : X → ℝ) (hi : Integrable f ν)
    (d : ℝ) (hd : 0 < d)
    (h : ∀ᵐ x ∂ν, f x ≤ d * (if p x then 1 else 0)) :
    (∫ x, f x ∂ν) / d ≤ (ν {x | p x}).toReal := by
  have hh : (∫ x, f x ∂ν) ≤ ∫ x, {x | p x}.indicator (fun _ => d) x ∂ν := by
    apply integral_mono_ae hi ((integrable_const d).indicator hp)
    filter_upwards [h] with x hx
    by_cases hpx : p x <;> simpa [Set.indicator, hpx] using hx
  rw [integral_indicator_const d hp, smul_eq_mul, Measure.real_def] at hh
  exact (div_le_iff₀ hd).mpr hh

private theorem symplectic_tail (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ p ∂ν, p ∈ symplecticSquare)
    (t b : ℝ × ℝ → ℝ) (ct : Continuous t) (cb : Continuous b)
    (hsup : ∀ᵐ p ∂ν, 2 * |t p| ≤ 3 + b p)
    (ht : ∫ p, t p ∂ν = 0) (hb : ∫ p, b p ∂ν = 0)
    (htt : ∫ p, t p ^ 2 ∂ν = 1) (hbb : ∫ p, b p ^ 2 ∂ν = 1)
    (htb : ∫ p, t p * b p ∂ν = 0) :
    (21 - 6 * Real.sqrt 6) / 100 ≤ (ν {p | 0 < t p}).toReal := by
  let z := Real.sqrt 6
  let f := fun p => Signs.score z 1 (t p) (b p) (t p ^ 2) (t p * b p) (b p ^ 2)
  have int : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → Integrable g ν :=
    fun hg => of_compact_support (isCompact_Icc.prod isCompact_Icc) hs hg
  have hf : Integrable f ν := int (by unfold f Signs.score; fun_prop)
  have hev : (∫ p, f p ∂ν) = Signs.score z 1 0 0 1 0 1 := by
    unfold f Signs.score
    rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub]
    · simp only [integral_const_mul, integral_const, probReal_univ, one_smul, ht, hb, htt, htb, hbb]
    all_goals apply int; fun_prop
  rw [← Signs.score_limit, ← hev]
  apply le_mass (p := fun p => 0 < t p) (isOpen_lt continuous_const ct).measurableSet f hf _
    (by positivity)
  filter_upwards [hsup] with p hp
  exact Signs.score_le _ _ hp

theorem thmB_measure_bound_proved (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ symplecticSquare)
    (h_t : ∫ p, (p.1 + p.2) ∂ν = 0) (h_b : ∫ p, (1 + p.1 * p.2) ∂ν = 0)
    (h_tt : ∫ p, (p.1 + p.2) ^ 2 ∂ν = 1) (h_bb : ∫ p, (1 + p.1 * p.2) ^ 2 ∂ν = 1)
    (h_tb : ∫ p, (p.1 + p.2) * (1 + p.1 * p.2) ∂ν = 0) :
    (21 - 6 * Real.sqrt 6) / 100 ≤ (ν {p | 0 < p.1 + p.2}).toReal ∧
    (21 - 6 * Real.sqrt 6) / 100 ≤ (ν {p | p.1 + p.2 < 0}).toReal := by
  have ht : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  have hb : Continuous (fun p : ℝ × ℝ => 1 + p.1 * p.2) := by fun_prop
  have hh : ∀ᵐ p ∂ν, 2 * |p.1 + p.2| ≤ 3 + (1 + p.1 * p.2) := by
    filter_upwards [hsupp] with p hp
    exact sec7_5_support_proved _ _ hp.1 hp.2
  refine ⟨symplectic_tail ν hsupp _ _ ht hb hh h_t h_b h_tt h_bb h_tb, ?_⟩
  have hneg := symplectic_tail ν hsupp (fun p => -(p.1 + p.2)) _ ht.neg hb
    (by simpa only [abs_neg] using hh) (by simp only [integral_neg, h_t, neg_zero]) h_b
    (by simpa only [neg_sq] using h_tt) h_bb (by simp only [neg_mul, integral_neg, h_tb, neg_zero])
  simpa only [neg_pos] using hneg

theorem thmC_measure_bound_proved (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ s ∂ν, s ∈ Set.Icc (-3 : ℝ) 5)
    (h1 : ∫ s, s ∂ν = 0) (h2 : ∫ s, s ^ 2 ∂ν = 1) :
    1 / 40 ≤ (ν (Set.Ioi 0)).toReal ∧ 1 / 24 ≤ (ν (Set.Iio 0)).toReal := by
  have hi : Integrable (fun s : ℝ => s) ν :=
    of_compact_support isCompact_Icc hsupp continuous_id
  have hii : Integrable (fun s : ℝ => s ^ 2) ν :=
    of_compact_support isCompact_Icc hsupp (by fun_prop)
  constructor
  · have hh := le_mass (ν := ν) (p := fun s => 0 < s) measurableSet_Ioi (fun s => s^2 + 3*s)
      (hii.add (hi.const_mul 3)) 40 (by norm_num)
      (hsupp.mono fun s hs => Signs.oriented_pos_le s hs.1 hs.2)
    rwa [integral_add hii (hi.const_mul 3), integral_const_mul, h1, h2, mul_zero, add_zero] at hh
  · have hh := le_mass (ν := ν) (p := fun s => s < 0) measurableSet_Iio (fun s => s^2 - 5*s)
      (hii.sub (hi.const_mul 5)) 24 (by norm_num)
      (hsupp.mono fun s hs => Signs.oriented_neg_le s hs.1 hs.2)
    rwa [integral_sub hii (hi.const_mul 5), integral_const_mul, h1, h2, mul_zero, sub_zero] at hh

end K3SatoTate

/-! Three-point probability laws attaining the sign bounds. -/

namespace K3SatoTate
open MeasureTheory

section
variable {X : Type*} [MeasurableSpace X]

private noncomputable def atoms (a b c : ℝ) (x y z : X) : Measure X :=
  ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y +
  ENNReal.ofReal c • Measure.dirac z

private theorem atoms_prob {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) (x y z : X) : IsProbabilityMeasure (atoms a b c x y z) := by
  constructor
  simp [atoms, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, h]

variable [MeasurableSingletonClass X]

private theorem atoms_support {a b c : ℝ} {x y z : X} {s : Set X}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    ∀ᵐ u ∂(atoms a b c x y z), u ∈ s := by
  rw [ae_iff]
  simp [atoms, Measure.dirac_apply, Set.indicator, hx, hy, hz]

private theorem atoms_integral {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z : X) (f : X → ℝ) :
    ∫ u, f u ∂(atoms a b c x y z) = a*f x + b*f y + c*f z := by
  have ih (w : X) (d : ℝ) : Integrable f (ENNReal.ofReal d • Measure.dirac w) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold atoms
  rw [integral_add_measure ((ih x a).add_measure (ih y b)) (ih z c),
    integral_add_measure (ih x a) (ih y b)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc, smul_eq_mul]

end

theorem thmC_sharp_proved :
    ∃ ν : Measure ℝ,
      ν = (40 : ENNReal)⁻¹ • Measure.dirac 5 + (24 : ENNReal)⁻¹ • Measure.dirac (-3) +
          (14 / 15 : ENNReal) • Measure.dirac 0 ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ s ∂ν, s ∈ Set.Icc (-3 : ℝ) 5) ∧
      ∫ s, s ∂ν = 0 ∧ ∫ s, s ^ 2 ∂ν = 1 ∧
      (ν (Set.Ioi 0)).toReal = 1 / 40 ∧ (ν (Set.Iio 0)).toReal = 1 / 24 ∧
      (∀ s ∈ ({5, -3, 0} : Set ℝ),
        ∃ x ∈ Set.Icc (-2 : ℝ) 2, ∃ y ∈ Set.Icc (-2 : ℝ) 2, s = 1 + x + y) := by
  have ha : (0 : ℝ) ≤ 1 / 40 := by norm_num
  have hb : (0 : ℝ) ≤ 1 / 24 := by norm_num
  have hc : (0 : ℝ) ≤ 14 / 15 := by norm_num
  refine ⟨atoms (1/40) (1/24) (14/15) 5 (-3) 0, ?_,
    atoms_prob ha hb hc (by norm_num) _ _ _, atoms_support (by norm_num) (by norm_num)
      (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · unfold atoms
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 40),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 24),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 15)]
    norm_num
  · rw [atoms_integral ha hb hc]; norm_num
  · rw [atoms_integral ha hb hc]; norm_num
  · norm_num [atoms, Measure.dirac_apply, Set.indicator]
  · norm_num [atoms, Measure.dirac_apply, Set.indicator]
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨2, by norm_num, 2, by norm_num, by norm_num⟩
    · exact ⟨-2, by norm_num, -2, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩

/-- The nonzero traces have magnitude `2 + √6/3`. The third atom is chosen
on the anti-diagonal to have second coordinate `(3 - 2√6)/5` in trace space. -/
theorem thmB_sharp_proved :
    ∃ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p ∈ symplecticSquare) ∧
      ∫ p, (p.1 + p.2) ∂ν = 0 ∧ ∫ p, (1 + p.1 * p.2) ∂ν = 0 ∧
      ∫ p, (p.1 + p.2) ^ 2 ∂ν = 1 ∧ ∫ p, (1 + p.1 * p.2) ^ 2 ∂ν = 1 ∧
      ∫ p, (p.1 + p.2) * (1 + p.1 * p.2) ∂ν = 0 ∧
      (ν {p | 0 < p.1 + p.2}).toReal = (21 - 6 * Real.sqrt 6) / 100 ∧
      (ν {p | p.1 + p.2 < 0}).toReal = (21 - 6 * Real.sqrt 6) / 100 := by
  let z := Real.sqrt 6
  let w := (21 - 6*z) / 100
  let u := Real.sqrt ((2 + 2*z) / 5)
  have hz : z^2 = 6 := Real.sq_sqrt (by norm_num)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz3 : z ≤ 3 := by nlinarith
  have hw : 0 ≤ w := by unfold w; linarith
  have hr : 0 ≤ 1 - 2*w := by unfold w; linarith
  have hu : u^2 = (2+2*z)/5 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ≤ 2 := by nlinarith
  let x : ℝ × ℝ := (2, z/3)
  let y : ℝ × ℝ := (-2, -(z/3))
  let o : ℝ × ℝ := (u, -u)
  have hx : x ∈ symplecticSquare := by
    simp only [x, symplecticSquare, Set.mem_prod, Set.mem_Icc]; exact ⟨⟨by norm_num, le_rfl⟩,
      ⟨by linarith, by linarith⟩⟩
  have hy : y ∈ symplecticSquare := by
    simp only [y, symplecticSquare, Set.mem_prod, Set.mem_Icc]; exact ⟨⟨le_rfl, by norm_num⟩,
      ⟨by linarith, by linarith⟩⟩
  have ho : o ∈ symplecticSquare := by
    exact ⟨⟨by change -2 ≤ u; linarith, hu2⟩, ⟨neg_le_neg hu2, by change -u ≤ 2; linarith⟩⟩
  have haux : 1 + u * -u = (3 - 2*z)/5 := by nlinarith
  have hz' : z^3 = 6*z := by rw [pow_succ, hz]
  have hx0 : 0 < 2 + z/3 := by positivity
  have hy0 : -2 + -(z/3) < 0 := by linarith
  refine ⟨atoms w w (1-2*w) x y o, atoms_prob hw hw hr (by ring) _ _ _,
    atoms_support hx hy ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atoms_integral hw hw hr]; dsimp [x, y, o]; ring
  · rw [atoms_integral hw hw hr]; dsimp only [x, y, o, w]
    rw [haux]; ring_nf; rw [hz]; ring
  · rw [atoms_integral hw hw hr]; dsimp only [x, y, o, w]
    ring_nf; rw [hz', hz]; ring
  · rw [atoms_integral hw hw hr]; dsimp only [x, y, o, w]
    rw [haux]; ring_nf; rw [hz', hz]; ring
  · rw [atoms_integral hw hw hr]; dsimp [x, y, o]; ring
  · have hxp : x ∈ {p : ℝ × ℝ | 0 < p.1 + p.2} := hx0
    have hyp : y ∉ {p : ℝ × ℝ | 0 < p.1 + p.2} := not_lt.mpr hy0.le
    have hop : o ∉ {p : ℝ × ℝ | 0 < p.1 + p.2} := by simp [o]
    simp only [atoms, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.indicator_of_mem hxp, Set.indicator_of_notMem hyp, Set.indicator_of_notMem hop,
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hw]
    rfl
  · have hxn : x ∉ {p : ℝ × ℝ | p.1 + p.2 < 0} := not_lt.mpr hx0.le
    have hyn : y ∈ {p : ℝ × ℝ | p.1 + p.2 < 0} := hy0
    have hon : o ∉ {p : ℝ × ℝ | p.1 + p.2 < 0} := by simp [o]
    simp only [atoms, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.indicator_of_notMem hxn, Set.indicator_of_mem hyn, Set.indicator_of_notMem hon,
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, ENNReal.toReal_ofReal hw]
    rfl

end K3SatoTate
