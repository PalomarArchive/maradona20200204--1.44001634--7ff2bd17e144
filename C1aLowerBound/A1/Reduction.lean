/-
Copyright 2026 Pavel Akhtyamov.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import C1aLowerBound.Defs
public import C1aLowerBound.A1.NormBound

/-!
# Continuous Reduction to Bounded-Measure Analytic Family (`C1aLowerBound.A1.Reduction`)

Reduces a normalized density $h \ge 0$ ($\operatorname{supp} h \subseteq [-1/4, 1/4]$, $\int h = 1$,
$h * h \le M$ on $[-1/2, 1/2]$) to $\nu(t) = 1 - (h * h)(t) / M \in [0, 1]$ with $\int \nu = 1 - 1/M$
and $G_\nu(z) = S(z) - h_\nu(z) = \frac{1}{M} F(z)^2$ for continuous $F : \mathbb{C} \to \mathbb{C}$.
-/

@[expose] public section

namespace C1aLower.A1

open MeasureTheory Set Real Complex

noncomputable def conv (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, h (t - x) * h x

noncomputable def S_fun (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sin (Real.pi * z) / (Real.pi * z)

noncomputable def h_nu (ν : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * z * t) * (ν t : ℂ)

noncomputable def G_nu (ν : ℝ → ℝ) (z : ℂ) : ℂ :=
  S_fun z - h_nu ν z

lemma S_fun_eq_integral (z : ℂ) :
    S_fun z = ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * z * t) := by
  by_cases hz : z = 0
  · subst hz
    simp [S_fun]
    norm_num
  · unfold S_fun
    simp only [hz, ↓reduceIte]
    let c : ℂ := -2 * Real.pi * Complex.I * z
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero,
        Real.pi_ne_zero, I_ne_zero, hz, or_self, not_false_eq_true]
    have hd : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ => Complex.exp (c * x) / c) (Complex.exp (c * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul c)
      have h2 := (Complex.hasDerivAt_exp (c * t)).comp t h1
      simpa [mul_comm, mul_div_cancel_left₀ _ hc] using h2.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * t)) volume (-1 / 2 : ℝ) (1 / 2) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
        _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    have hfun : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * t)) =
        fun t : ℝ => Complex.exp (c * t) := by
      ext t; simp [c]
    rw [hfun, hftc]
    have harg1 : c * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * z * Complex.I) := by
      simp [c]; ring
    have harg2 : c * ((-1 / 2 : ℝ) : ℂ) = Real.pi * z * Complex.I := by
      simp [c]; ring
    rw [harg1, harg2, Complex.sin, show c = -2 * Real.pi * Complex.I * z by rfl]
    field_simp [hc, Real.pi_ne_zero, I_ne_zero, hz]
    rw [Complex.I_sq]; ring

lemma conv_nonneg {h : ℝ → ℝ} (hh0 : ∀ x, 0 ≤ h x) (t : ℝ) : 0 ≤ conv h t :=
  integral_nonneg (fun _ => mul_nonneg (hh0 _) (hh0 _))

lemma conv_eq_zero_of_lt {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {t : ℝ} (ht : 1 / 2 < |t|) : conv h t = 0 := by
  unfold conv
  have hz : ∀ x, h (t - x) * h x = 0 := by
    intro x
    by_cases hx : 1 / 4 < |x|
    · rw [hh_supp x hx, mul_zero]
    · have htx : 1 / 4 < |t - x| := by
        have htri : |t| ≤ |t - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (t - x) x
        linarith [not_lt.mp hx]
      rw [hh_supp (t - x) htx, zero_mul]
  simp [hz]

lemma conv_integrable_mul {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    Integrable (fun x => h (t - x) * h x) := by
  have h1 : MemLp (fun x => h (t - x)) 2 :=
    hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  exact h1.integrable_mul hh_l2

lemma conv_integrable_prod {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h) :
    Integrable (fun p : ℝ × ℝ => h (p.1 - p.2) * h p.2) := by
  change Integrable (fun p : ℝ × ℝ => h (p.1 - p.2) * h p.2) (volume.prod volume)
  rw [integrable_prod_iff']
  · refine ⟨Filter.Eventually.of_forall (fun x => ?_), ?_⟩
    · have hsub := hh_int.comp_sub_right x
      simpa [mul_comm] using hsub.const_mul (h x)
    · have heq : (fun x => ∫ t, ‖h (t - x) * h x‖) = fun x => (∫ u, h u) * h x := by
        ext x
        have heq1 : (fun t => ‖h (t - x) * h x‖) = fun t => h x * h (t - x) := by
          ext t
          rw [Real.norm_of_nonneg (mul_nonneg (hh0 _) (hh0 _)), mul_comm]
        rw [heq1, integral_const_mul, integral_sub_right_eq_self h x, mul_comm]
      rw [heq]
      exact hh_int.const_mul _
  · exact ((hh_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hh_meas.comp measurable_snd)).aestronglyMeasurable

lemma conv_integrable {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h) : Integrable (conv h) :=
  (conv_integrable_prod hh_meas hh0 hh_int).integral_prod_left

lemma integral_conv {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1) :
    ∫ t, conv h t = 1 := by
  rw [show (∫ t, conv h t) = ∫ t, ∫ x, h (t - x) * h x from rfl]
  rw [integral_integral_swap (conv_integrable_prod hh_meas hh0 hh_int)]
  have hin : ∀ x, (∫ t, h (t - x) * h x) = h x := by
    intro x
    rw [integral_mul_const, integral_sub_right_eq_self h x, hh_one, one_mul]
  simp_rw [hin, hh_one]

noncomputable def F_fun (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * (h x : ℂ)

lemma F_fun_continuous {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_int : Integrable h) :
    Continuous (F_fun h) := by
  refine continuous_iff_continuousAt.mpr (fun z₀ => ?_)
  let B : ℝ := Real.exp (2 * Real.pi * (‖z₀‖ + 1) * (1 / 4))
  refine continuousAt_of_dominated (bound := fun x => B * h x) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun z => ?_)
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hh_meas)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    filter_upwards with x
    by_cases hx : 1 / 4 < |x|
    · simp [hh_supp x hx]
    · have hxle : |x| ≤ 1 / 4 := not_lt.mp hx
      have hre : (-2 * Real.pi * Complex.I * z * (x : ℂ)).re ≤ 2 * Real.pi * (‖z₀‖ + 1) * (1 / 4) := by
        have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith [mem_ball_iff_norm.mp hz]
        have hre_eq : (-2 * Real.pi * Complex.I * z * (x : ℂ)).re = 2 * Real.pi * z.im * x := by
          simp [Complex.mul_re]
        rw [hre_eq]
        calc 2 * Real.pi * z.im * x ≤ |2 * Real.pi * z.im * x| := le_abs_self _
          _ = 2 * Real.pi * |z.im| * |x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ 2 * Real.pi * ‖z‖ * (1 / 4) := by
              gcongr; exact Complex.abs_im_le_norm z
          _ ≤ 2 * Real.pi * (‖z₀‖ + 1) * (1 / 4) := by gcongr
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hh0 x)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (hh0 x)
  · exact hh_int.const_mul B
  · refine Filter.Eventually.of_forall (fun x => ?_)
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).continuousAt.mul continuousAt_const

lemma F_fun_zero {h : ℝ → ℝ} (hh_one : ∫ x, h x = 1) : F_fun h 0 = 1 := by
  simp [F_fun, integral_complex_ofReal, hh_one]

lemma integral_conv_exp_eq_F_sq {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (_hh_l2 : MemLp h 2) (hh_int : Integrable h) (z : ℂ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * z * t) * (conv h t : ℂ)) =
      F_fun h z ^ 2 := by
  let E : ℝ → ℂ := fun u => Complex.exp (-2 * Real.pi * Complex.I * z * u)
  have hE_cont : Continuous E := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have h_prod : Integrable (fun p : ℝ × ℝ => E p.1 * ((h (p.1 - p.2) * h p.2 : ℝ) : ℂ)) := by
    let C : ℝ := Real.exp (Real.pi * |z.im|)
    refine ((conv_integrable_prod hh_meas hh0 hh_int).const_mul C).mono ?_ ?_
    · exact ((hE_cont.comp continuous_fst).measurable.mul
        (Complex.continuous_ofReal.measurable.comp
          ((hh_meas.comp (measurable_fst.sub measurable_snd)).mul (hh_meas.comp measurable_snd)))).aestronglyMeasurable
    · filter_upwards with p
      by_cases hp : 1 / 2 < |p.1|
      · have hzero : h (p.1 - p.2) * h p.2 = 0 := by
          by_cases hx : 1 / 4 < |p.2|
          · simp [hh_supp p.2 hx]
          · have htx : 1 / 4 < |p.1 - p.2| := by
              have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by simpa [sub_add_cancel] using abs_add_le (p.1 - p.2) p.2
              linarith [not_lt.mp hx]
            simp [hh_supp (p.1 - p.2) htx]
        simp [hzero]
      · have hle : |p.1| ≤ 1 / 2 := not_lt.mp hp
        have hre : (-2 * Real.pi * Complex.I * z * (p.1 : ℂ)).re ≤ Real.pi * |z.im| := by
          have hre_eq : (-2 * Real.pi * Complex.I * z * (p.1 : ℂ)).re = 2 * Real.pi * z.im * p.1 := by
            simp [Complex.mul_re]
          rw [hre_eq]
          calc 2 * Real.pi * z.im * p.1 ≤ |2 * Real.pi * z.im * p.1| := le_abs_self _
            _ = 2 * Real.pi * |z.im| * |p.1| := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ 2 * Real.pi * |z.im| * (1 / 2) := by gcongr
            _ = Real.pi * |z.im| := by ring
        rw [norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hh0 _) (hh0 _)), Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hh0 _) (hh0 _)))]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (mul_nonneg (hh0 _) (hh0 _))
  have hconv_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), E t * (conv h t : ℂ)) = ∫ t, E t * (conv h t : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
    have hlt : 1 / 2 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -1 / 2 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
    simp [conv_eq_zero_of_lt hh_supp hlt]
  rw [hconv_eq]
  have hpull : (fun t => E t * (conv h t : ℂ)) = fun t => ∫ x, E t * ((h (t - x) * h x : ℝ) : ℂ) := by
    ext t
    unfold conv
    rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hpull, integral_integral_swap h_prod]
  have hshift : ∀ x, (∫ t, E t * ((h (t - x) * h x : ℝ) : ℂ)) =
      F_fun h z * (E x * (h x : ℂ)) := by
    intro x
    have heq : (fun t => E t * ((h (t - x) * h x : ℝ) : ℂ)) =
        fun t => (E x * (h x : ℂ)) * (E (t - x) * (h (t - x) : ℂ)) := by
      ext t
      have hEadd : E t = E x * E (t - x) := by
        simp only [E, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hEadd, Complex.ofReal_mul]; ring
    rw [heq, integral_const_mul, integral_sub_right_eq_self (fun u => E u * (h u : ℂ)) x]
    change (E x * (h x : ℂ)) * F_fun h z = F_fun h z * (E x * (h x : ℂ))
    ring
  simp_rw [hshift, integral_const_mul]
  change F_fun h z * F_fun h z = F_fun h z ^ 2
  rw [sq]

lemma conv_measurable {h : ℝ → ℝ} (hh_meas : Measurable h) : Measurable (conv h) := by
  have hm : Measurable (fun p : ℝ × ℝ => h (p.1 - p.2) * h p.2) :=
    (hh_meas.comp (measurable_fst.sub measurable_snd)).mul (hh_meas.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

lemma S_fun_conj (z : ℂ) : S_fun (starRingEnd ℂ z) = starRingEnd ℂ (S_fun z) := by
  by_cases hz : z = 0
  · simp [S_fun, hz]
  · have hzc : starRingEnd ℂ z ≠ 0 := by simpa using hz
    simp only [S_fun, hz, hzc, ↓reduceIte, map_div₀, map_mul, Complex.conj_ofReal,
      ← Complex.sin_conj]

lemma h_nu_neg_conj {ν : ℝ → ℝ} (hν : IntervalIntegrable ν volume (-1 / 2 : ℝ) (1 / 2)) (z : ℂ) :
    h_nu ν (-starRingEnd ℂ z) = starRingEnd ℂ (h_nu ν z) := by
  unfold h_nu
  have hE_cont : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * t) * (ν t : ℂ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hνC : IntervalIntegrable (fun t : ℝ => (ν t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      ⟨Complex.ofRealCLM.integrable_comp hν.1, Complex.ofRealCLM.integrable_comp hν.2⟩
    simpa [mul_comm] using (hνC.continuousOn_mul hE_cont.continuousOn)
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint
  change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * z * t) * (ν t : ℂ))
  rw [← hc]
  congr 1; ext t
  change _ = starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * z * (t : ℂ)) * (ν t : ℂ))
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1; ring

lemma h_nu_reflect_conj {ν : ℝ → ℝ} (hν : IntervalIntegrable ν volume (-1 / 2 : ℝ) (1 / 2)) (z : ℂ) :
    h_nu (fun t => ν (-t)) (starRingEnd ℂ z) = starRingEnd ℂ (h_nu ν z) := by
  rw [← h_nu_neg_conj hν z]
  unfold h_nu
  let f : ℝ → ℂ := fun u => Complex.exp (2 * Real.pi * Complex.I * starRingEnd ℂ z * (u : ℂ)) * (ν u : ℂ)
  have heq : (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * starRingEnd ℂ z * (t : ℂ)) * (ν (-t) : ℂ)) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), f (-t) := by
    congr 1; ext t; dsimp only [f]; push_cast; congr 1; congr 1; ring
  rw [heq, intervalIntegral.integral_comp_neg f]
  have ha : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have hb : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [ha, hb]
  congr 1; ext t; dsimp only [f]; congr 1; congr 1; ring

lemma G_nu_reflect_conj {ν : ℝ → ℝ} (hν : IntervalIntegrable ν volume (-1 / 2 : ℝ) (1 / 2)) (z : ℂ) :
    G_nu (fun t => ν (-t)) (starRingEnd ℂ z) = starRingEnd ℂ (G_nu ν z) := by
  unfold G_nu; rw [S_fun_conj, h_nu_reflect_conj hν, map_sub]

lemma continuous_fourier_Icc {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :
    Continuous (fun z : ℂ => ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * z * t) * (g t : ℂ)) := by
  have heq : (fun z : ℂ => ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * z * t) * (g t : ℂ)) =
      fun z : ℂ => ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * z * t) * (g t : ℂ) := by
    ext z; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  rw [heq, continuous_iff_continuousAt]
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => Complex.exp (-2 * Real.pi * Complex.I * z * t) * (g t : ℂ)
  let bound : ℝ → ℝ := fun t => Real.exp (Real.pi * (|z₀.im| + 1)) * ‖g t‖
  refine MeasureTheory.continuousAt_of_dominated (F := F) (bound := bound) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun z => ?_)
    have hE_cont : Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hgC : AEStronglyMeasurable (fun t : ℝ => (g t : ℂ)) (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
    exact hE_cont.aestronglyMeasurable.mul hgC
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have htabs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz_im : |z.im| ≤ |z₀.im| + 1 := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h3 : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have hre : (-2 * Real.pi * Complex.I * z * (t : ℂ)).re ≤ Real.pi * (|z₀.im| + 1) := by
      have hre_eq : (-2 * Real.pi * Complex.I * z * (t : ℂ)).re = 2 * Real.pi * z.im * t := by
        simp [Complex.mul_re]
      rw [hre_eq]
      calc 2 * Real.pi * z.im * t ≤ |2 * Real.pi * z.im * t| := le_abs_self _
        _ = 2 * Real.pi * |z.im| * |t| := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 2 * Real.pi * (|z₀.im| + 1) * (1 / 2) := by gcongr
        _ = Real.pi * (|z₀.im| + 1) := by ring
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  · exact hg.norm.const_mul _
  · refine Filter.Eventually.of_forall (fun t => ?_)
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const |>.continuousAt

lemma S_fun_continuous : Continuous S_fun := by
  have heq : S_fun = fun z : ℂ => ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * z * t) * ((1 : ℝ) : ℂ) := by
    ext z; rw [S_fun_eq_integral z]; simp only [Complex.ofReal_one, mul_one]
  rw [heq]
  exact continuous_fourier_Icc (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))

lemma h_nu_continuous {ν : ℝ → ℝ} (hν : IntegrableOn ν (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :
    Continuous (h_nu ν) :=
  continuous_fourier_Icc hν

lemma G_nu_continuous {ν : ℝ → ℝ} (hν : IntegrableOn ν (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :
    Continuous (G_nu ν) :=
  S_fun_continuous.sub (h_nu_continuous hν)

lemma exists_nu_of_normalized {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2) (hh_int : Integrable h)
    (hh_one : ∫ x, h x = 1) {M : ℝ} (hMpos : 0 < M)
    (hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M) :
    ∃ (ν : ℝ → ℝ) (F : ℂ → ℂ),
      Measurable ν ∧ (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ ν t ∧ ν t ≤ 1) ∧
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), ν t) = 1 - 1 / M ∧
      Continuous F ∧ F 0 = 1 ∧
      (∀ z : ℂ, G_nu ν z = (1 / (M : ℂ)) * F z ^ 2) := by
  let ν : ℝ → ℝ := fun t => 1 - conv h t / M
  have hν_meas : Measurable ν := measurable_const.sub ((conv_measurable hh_meas).div_const M)
  refine ⟨ν, F_fun h, hν_meas, ?_, ?_, F_fun_continuous hh_meas hh0 hh_supp hh_int, F_fun_zero hh_one, ?_⟩
  · intro t ht
    have hc0 : 0 ≤ conv h t := conv_nonneg hh0 t
    have hcM : conv h t ≤ M := hM_bdd t ht
    constructor <;> [rw [sub_nonneg]; rw [sub_le_self_iff]]
    · exact (div_le_one hMpos).mpr hcM
    · exact div_nonneg hc0 hMpos.le
  · have hint_conv : IntervalIntegrable (conv h) volume (-1 / 2 : ℝ) (1 / 2) :=
      (conv_integrable hh_meas hh0 hh_int).intervalIntegrable
    have hi1 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ)) = 1 := by simp; norm_num
    have hi2 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv h t / M) = 1 / M := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]
      have heq : (∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t) = ∫ t, conv h t := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
        have hlt : 1 / 2 < |t| := by
          simp only [Set.mem_Icc, not_and, not_le] at ht
          by_cases h1 : -1 / 2 ≤ t
          · exact (ht h1).trans_le (le_abs_self t)
          · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
        exact conv_eq_zero_of_lt hh_supp hlt
      rw [heq, integral_conv hh_meas hh0 hh_int hh_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_conv.div_const M),
      hi1, hi2]
  · intro z
    let E : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * z * t)
    have hE_cont : Continuous E := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint1 : IntervalIntegrable E volume (-1 / 2 : ℝ) (1 / 2) := hE_cont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => E t * ((conv h t : ℂ) / (M : ℂ))) volume (-1 / 2 : ℝ) (1 / 2) := by
      have hconv_ii : IntervalIntegrable (conv h) volume (-1 / 2 : ℝ) (1 / 2) :=
        (conv_integrable hh_meas hh0 hh_int).intervalIntegrable
      have hcm : IntervalIntegrable (fun t => E t * (conv h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) := by
        have hconvC : IntervalIntegrable (fun t : ℝ => (conv h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
          ⟨Complex.ofRealCLM.integrable_comp hconv_ii.1, Complex.ofRealCLM.integrable_comp hconv_ii.2⟩
        simpa [mul_comm] using (hconvC.continuousOn_mul hE_cont.continuousOn)
      simpa [div_eq_mul_inv, mul_assoc] using hcm.mul_const ((M : ℂ)⁻¹)
    unfold G_nu h_nu
    rw [S_fun_eq_integral z]
    have hsplit : (∫ t in (-1 / 2 : ℝ)..(1 / 2), E t * (ν t : ℂ)) =
        (∫ t in (-1 / 2 : ℝ)..(1 / 2), E t) -
          (∫ t in (-1 / 2 : ℝ)..(1 / 2), E t * ((conv h t : ℂ) / (M : ℂ))) := by
      have hpt : (fun t => E t * (ν t : ℂ)) = fun t => E t - E t * ((conv h t : ℂ) / (M : ℂ)) := by
        ext t; simp only [ν]; push_cast; ring
      rw [hpt, intervalIntegral.integral_sub hint1 hint2]
    rw [hsplit, sub_sub_cancel]
    have hpull : (fun t => E t * ((conv h t : ℂ) / (M : ℂ))) =
        fun t => (1 / (M : ℂ)) * (E t * (conv h t : ℂ)) := by
      ext t; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_conv_exp_eq_F_sq hh_meas hh0 hh_supp hh_l2 hh_int z]

end C1aLower.A1
