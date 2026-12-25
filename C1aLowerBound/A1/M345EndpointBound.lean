/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.SineSDPMath

/-!
# Sharp Opposite-Edge Endpoint Bound (`1.58558`) for `M345`

Proves:
`(∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ^ 2 ≤ (158558 / 100000) ^ 2 * D.Ω / (2 * Real.pi * m)`
via the two-ray relaxation, four-variable `sech` AM-GM inequality,
Hölder `(4/3, 4)` via iterated Cauchy–Schwarz, and scaling invariance.
-/

@[expose] public section

namespace C1aLower.A1.M345

open MeasureTheory Set Real C1aLower.A1 C1aLower.A1.SineSDPMath

private noncomputable def xcorr (P Q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, P y * Q (y - t)

private noncomputable def laplace (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x, f x * Real.exp (-r * x)

private structure RayPair where
  P : ℝ → ℝ
  Q : ℝ → ℝ
  hP_meas : Measurable P
  hQ_meas : Measurable Q
  hP_nonneg : ∀ x, 0 ≤ P x
  hQ_nonneg : ∀ x, 0 ≤ Q x
  hP_supp : ∀ x, x ≤ 0 → P x = 0
  hQ_supp : ∀ x, x ≤ 0 → Q x = 0
  hP_int : Integrable P
  hQ_int : Integrable Q
  hP_l2 : MemLp P 2
  hQ_l2 : MemLp Q 2
  hU : ∀ t, conv P t ≤ 1
  hV : ∀ t, conv Q t ≤ 1
  hH : ∀ t, xcorr P Q t ≤ 1 / 2

private lemma one_sub_sin_le_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    1 - Real.sin t ≤ Real.exp (-t) := by
  let g : ℝ → ℝ := fun u => Real.exp u * (1 - Real.sin u)
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) :=
    (Real.continuous_exp.mul (continuous_const.sub Real.continuous_sin)).continuousOn
  have hg_deriv : ∀ u ∈ interior (Set.Icc 0 (Real.pi / 2)),
      HasDerivAt g (Real.exp u * (1 - Real.sin u - Real.cos u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun x => 1 - Real.sin x) (0 - Real.cos u) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_sin u)
    convert h1.mul h2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) hg_cont
    · exact fun u hu => (hg_deriv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hg_deriv u hu).deriv]
      rw [interior_Icc] at hu
      have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hu.1) (by linarith [Real.pi_pos, hu.2])
      have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], le_of_lt hu.2⟩
      have hsq : 1 ≤ (Real.sin u + Real.cos u) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq u; nlinarith
      have hsum : 1 ≤ Real.sin u + Real.cos u := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg u) (by linarith)
  have hle : g t ≤ g 0 := hg_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht0, ht1⟩ ht0
  have h0 : g 0 = 1 := by simp [g]
  rw [h0] at hle
  calc 1 - Real.sin t = Real.exp (-t) * (Real.exp t * (1 - Real.sin t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-t))
    _ = Real.exp (-t) := mul_one _

private lemma cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let a : ℝ := ∫ x, f x ^ 2 ∂μ
  let b : ℝ := ∫ x, f x * g x ∂μ
  let c : ℝ := ∫ x, g x ^ 2 ∂μ
  have ha0 : 0 ≤ a := integral_nonneg fun x => sq_nonneg (f x)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hpt : (fun x => (t * f x + g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by
      ext x; ring
    have hint1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have hint2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hint12 : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := hint1.add hint2
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rw [hpt, integral_add hint12 hg2, integral_add hint1 hint2,
        integral_const_mul, integral_const_mul] at hnn
    linarith
  by_cases ha : a = 0
  · have hb : b = 0 := by
      by_contra hbnz
      have h1 := hquad (-(c + 1) / (2 * b))
      rw [ha, zero_mul, zero_add] at h1
      have hmul : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hbnz
        field_simp [h2b]
      linarith
    change b ^ 2 ≤ a * c
    rw [ha, hb]; norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have h1 := hquad (-b / a)
    have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [ha]; ring
    rw [hcalc] at h1
    have h2 : b ^ 2 / a ≤ c := by linarith
    exact (div_le_iff₀ hapos).mp h2 |>.trans_eq (mul_comm c a)

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.exp (-r * x)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x)) = 1 / r := by
  have h := integral_exp_mul_Ioi (by linarith : -r < 0) 0
  simpa [mul_zero, Real.exp_zero, div_neg, neg_div] using h

private lemma integrable_sech_pow_four :
    Integrable (fun t : ℝ => (1 / Real.cosh t) ^ 4) := by
  have hcont : Continuous (fun t : ℝ => (1 / Real.cosh t) ^ 4) := by
    apply Continuous.pow
    exact continuous_const.div Real.continuous_cosh (fun t => ne_of_gt (Real.cosh_pos t))
  have hIoi : IntegrableOn (fun t : ℝ => (1 / Real.cosh t) ^ 4) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_mul_Ioi (r := 1) zero_lt_one |>.const_mul 16).mono'
      hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hinv : 1 / Real.cosh t ≤ 2 * Real.exp (-t) := by
      rw [div_le_iff₀ (Real.cosh_pos t)]
      calc (1 : ℝ) = Real.exp (-t) * Real.exp t := by rw [← Real.exp_add]; simp
        _ = 2 * Real.exp (-t) * (Real.exp t / 2) := by ring
        _ ≤ 2 * Real.exp (-t) * Real.cosh t := by gcongr
    have hnn : 0 ≤ 1 / Real.cosh t := by positivity
    rw [Real.norm_of_nonneg (pow_nonneg hnn 4)]
    calc (1 / Real.cosh t) ^ 4 ≤ (2 * Real.exp (-t)) ^ 4 := pow_le_pow_left₀ hnn hinv 4
      _ = 16 * (Real.exp (-t)) ^ 4 := by ring
      _ = 16 * Real.exp (4 * (-t)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ 16 * Real.exp (-1 * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp ht])) (by norm_num)
  have hIic : IntegrableOn (fun t : ℝ => (1 / Real.cosh t) ^ 4) (Set.Iic 0) := by
    refine ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul 16).mono'
      hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
    have hcosh : Real.exp (-t) / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos t]
    have hinv : 1 / Real.cosh t ≤ 2 * Real.exp t := by
      rw [div_le_iff₀ (Real.cosh_pos t)]
      calc (1 : ℝ) = Real.exp t * Real.exp (-t) := by rw [← Real.exp_add]; simp
        _ = 2 * Real.exp t * (Real.exp (-t) / 2) := by ring
        _ ≤ 2 * Real.exp t * Real.cosh t := by gcongr
    have hnn : 0 ≤ 1 / Real.cosh t := by positivity
    rw [Real.norm_of_nonneg (pow_nonneg hnn 4)]
    calc (1 / Real.cosh t) ^ 4 ≤ (2 * Real.exp t) ^ 4 := pow_le_pow_left₀ hnn hinv 4
      _ = 16 * (Real.exp t) ^ 4 := by ring
      _ = 16 * Real.exp (4 * t) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ 16 * Real.exp (1 * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Set.mem_Iic.mp ht])) (by norm_num)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi, integrableOn_union]
  exact ⟨hIic, hIoi⟩

private lemma integral_sech_pow_four :
    (∫ t : ℝ, (1 / Real.cosh t) ^ 4) = 4 / 3 := by
  let F : ℝ → ℝ := fun t => Real.tanh t - Real.tanh t ^ 3 / 3
  have hderiv : ∀ t : ℝ, HasDerivAt F ((1 / Real.cosh t) ^ 4) t := by
    intro t
    have hth : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
      have h1 : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
        ext x; exact Real.tanh_eq_sinh_div_cosh x
      rw [h1]
      have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (ne_of_gt (Real.cosh_pos t))
      convert hd using 1
      have hcs := Real.cosh_sq_sub_sinh_sq t
      have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
      field_simp [hc]; linarith
    have hpow : HasDerivAt (fun x => Real.tanh x ^ 3 / 3) (Real.tanh t ^ 2 * (1 / Real.cosh t ^ 2)) t := by
      have h1 := (hth.pow 3).div_const 3
      convert h1 using 1; ring
    have hF := hth.sub hpow
    convert hF using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    field_simp [hc]
    nlinarith [sq_nonneg (Real.cosh t), sq_nonneg (Real.sinh t)]
  have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
    have hrew : Real.tanh = fun t => (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
      ext t
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hc : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
      have hd : 1 + Real.exp (-2 * t) ≠ 0 := by positivity
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [div_eq_div_iff hc hd, h2]
      linear_combination (2 * Real.exp (-t)) * h3
    rw [hrew]
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * t)) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hexp
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    convert hdiv using 2; norm_num
  have htanh_bot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
    have hrew : Real.tanh = fun t => -Real.tanh (-t) := by
      ext t; simp [Real.tanh_neg]
    rw [hrew]
    simpa using (htanh_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have htop : Filter.Tendsto F Filter.atTop (nhds (2 / 3)) := by
    have h := htanh_top.sub ((htanh_top.pow 3).div_const 3)
    convert h using 2; norm_num
  have hbot : Filter.Tendsto F Filter.atBot (nhds (-2 / 3)) := by
    have h := htanh_bot.sub ((htanh_bot.pow 3).div_const 3)
    convert h using 2; norm_num
  have hint := integral_of_hasDerivAt_of_tendsto hderiv integrable_sech_pow_four hbot htop
  linarith

private lemma conv_eq_zero_of_nonpos {f : ℝ → ℝ} (hf_supp : ∀ x, x ≤ 0 → f x = 0)
    {t : ℝ} (ht : t ≤ 0) : conv f t = 0 := by
  unfold conv
  have hz : ∀ x, f (t - x) * f x = 0 := by
    intro x
    by_cases hx : x ≤ 0
    · rw [hf_supp x hx, mul_zero]
    · rw [hf_supp (t - x) (by linarith), zero_mul]
  simp [hz]

private lemma laplace_integrable {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf_supp : ∀ x, x ≤ 0 → f x = 0) (hf_int : Integrable f)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => f x * Real.exp (-r * x)) := by
  refine hf_int.mono' (hf_meas.mul (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ≤ 0
  · rw [hf_supp x hx, zero_mul, norm_zero]
  · have hpos : 0 < x := lt_of_not_ge hx
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (Real.exp_nonneg _))]
    have hexp : Real.exp (-r * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc f x * Real.exp (-r * x) ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp (hf0 x)
      _ = f x := mul_one _

private lemma laplace_nonneg {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (r : ℝ) :
    0 ≤ laplace f r :=
  integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_nonneg _)

private lemma integral_exp_mul_conv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf_supp : ∀ x, x ≤ 0 → f x = 0) (hf_int : Integrable f)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * conv f x) = laplace f r ^ 2 := by
  have hset : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * conv f x) =
      ∫ x, Real.exp (-r * x) * conv f x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hxle : x ≤ 0 := le_of_not_gt hx
    rw [conv_eq_zero_of_nonpos hf_supp hxle, mul_zero]
  rw [hset]
  have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-r * p.1) * (f (p.1 - p.2) * f p.2)) := by
    refine (conv_integrable_prod hf_meas hf0 hf_int).mono'
      (((by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (-r * p.1)).mul
        ((hf_meas.comp (measurable_fst.sub measurable_snd)).mul (hf_meas.comp measurable_snd)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp2 : p.2 ≤ 0
    · rw [hf_supp p.2 hp2, mul_zero, mul_zero, norm_zero]
    · by_cases hp12 : p.1 - p.2 ≤ 0
      · rw [hf_supp (p.1 - p.2) hp12, zero_mul, mul_zero, norm_zero]
      · have hp1 : 0 < p.1 := by linarith [lt_of_not_ge hp2, lt_of_not_ge hp12]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hf0 _) (hf0 _)))]
        have hexp : Real.exp (-r * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-r * p.1) * (f (p.1 - p.2) * f p.2)
            ≤ 1 * (f (p.1 - p.2) * f p.2) := mul_le_mul_of_nonneg_right hexp (mul_nonneg (hf0 _) (hf0 _))
          _ = f (p.1 - p.2) * f p.2 := one_mul _
  have hrew : (∫ x, Real.exp (-r * x) * conv f x) =
      ∫ x, ∫ y, Real.exp (-r * x) * (f (x - y) * f y) := by
    congr 1; ext x; unfold conv; exact (integral_const_mul _ _).symm
  rw [hrew, integral_integral_swap hprod]
  have hinner : ∀ y : ℝ, (∫ x, Real.exp (-r * x) * (f (x - y) * f y)) =
      laplace f r * (f y * Real.exp (-r * y)) := by
    intro y
    have hpt : (fun x => Real.exp (-r * x) * (f (x - y) * f y)) =
        fun x => (f (x - y) * Real.exp (-r * (x - y))) * (f y * Real.exp (-r * y)) := by
      ext x
      have hexp : Real.exp (-r * x) = Real.exp (-r * (x - y)) * Real.exp (-r * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hpt, integral_mul_const]
    congr 1
    exact integral_sub_right_eq_self (fun u => f u * Real.exp (-r * u)) y
  simp_rw [hinner]
  rw [integral_const_mul]
  unfold laplace; rw [sq]

private lemma laplace_sq_le_inv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf_supp : ∀ x, x ≤ 0 → f x = 0) (hf_int : Integrable f)
    (hfU : ∀ t, conv f t ≤ 1) {r : ℝ} (hr : 0 < r) :
    laplace f r ^ 2 ≤ 1 / r := by
  rw [← integral_exp_mul_conv hf_meas hf0 hf_supp hf_int (le_of_lt hr), ← integral_exp_neg_mul_Ioi hr]
  have hint : IntegrableOn (fun x => Real.exp (-r * x) * conv f x) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_mul_Ioi hr).mono'
      (((by fun_prop : Continuous fun x : ℝ => Real.exp (-r * x)).aestronglyMeasurable).mul
        (conv_integrable hf_meas hf0 hf_int).aestronglyMeasurable.restrict)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg hf0 x))]
    calc Real.exp (-r * x) * conv f x ≤ Real.exp (-r * x) * 1 :=
          mul_le_mul_of_nonneg_left (hfU x) (Real.exp_nonneg _)
      _ = Real.exp (-r * x) := mul_one _
  refine setIntegral_mono_on hint (integrableOn_exp_neg_mul_Ioi hr) measurableSet_Ioi fun x _ => ?_
  calc Real.exp (-r * x) * conv f x ≤ Real.exp (-r * x) * 1 :=
        mul_le_mul_of_nonneg_left (hfU x) (Real.exp_nonneg _)
    _ = Real.exp (-r * x) := mul_one _

private noncomputable def rayI (R : RayPair) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * conv R.P x * conv R.Q x

private lemma rayI_nonneg (R : RayPair) : 0 ≤ rayI R :=
  setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg R.hP_nonneg x)) (conv_nonneg R.hQ_nonneg x)

private lemma rayI_eq_integral (R : RayPair) :
    rayI R = ∫ x, Real.exp (-x) * conv R.P x * conv R.Q x := by
  unfold rayI
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [conv_eq_zero_of_nonpos R.hP_supp (le_of_not_gt hx), mul_zero, zero_mul]

private lemma laplace_sq_add_sq_le (R : RayPair) :
    laplace R.P 1 ^ 2 + laplace R.Q 1 ^ 2 ≤ 1 + rayI R := by
  have he : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_Ioi (r := 1) zero_lt_one
  have he_val : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
    simpa using integral_exp_neg_mul_Ioi (r := 1) zero_lt_one
  have hU_meas : AEStronglyMeasurable (conv R.P) (volume.restrict (Set.Ioi 0)) :=
    (conv_integrable R.hP_meas R.hP_nonneg R.hP_int).aestronglyMeasurable.restrict
  have hV_meas : AEStronglyMeasurable (conv R.Q) (volume.restrict (Set.Ioi 0)) :=
    (conv_integrable R.hQ_meas R.hQ_nonneg R.hQ_int).aestronglyMeasurable.restrict
  have hU_int : IntegrableOn (fun x => Real.exp (-x) * conv R.P x) (Set.Ioi 0) := by
    refine he.mono' ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).aestronglyMeasurable.mul hU_meas)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg R.hP_nonneg x))]
    calc Real.exp (-x) * conv R.P x ≤ Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left (R.hU x) (Real.exp_nonneg _)
      _ = Real.exp (-x) := mul_one _
  have hV_int : IntegrableOn (fun x => Real.exp (-x) * conv R.Q x) (Set.Ioi 0) := by
    refine he.mono' ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).aestronglyMeasurable.mul hV_meas)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg R.hQ_nonneg x))]
    calc Real.exp (-x) * conv R.Q x ≤ Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left (R.hV x) (Real.exp_nonneg _)
      _ = Real.exp (-x) := mul_one _
  have hUV_int : IntegrableOn (fun x => Real.exp (-x) * conv R.P x * conv R.Q x) (Set.Ioi 0) := by
    refine he.mono' (((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).aestronglyMeasurable.mul hU_meas).mul hV_meas)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg R.hP_nonneg x))
      (conv_nonneg R.hQ_nonneg x))]
    have hmul : conv R.P x * conv R.Q x ≤ 1 := by
      calc conv R.P x * conv R.Q x ≤ 1 * 1 := mul_le_mul (R.hU x) (R.hV x) (conv_nonneg R.hQ_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    rw [mul_assoc]
    calc Real.exp (-x) * (conv R.P x * conv R.Q x) ≤ Real.exp (-x) * 1 :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
      _ = Real.exp (-x) := mul_one _
  have hP := integral_exp_mul_conv R.hP_meas R.hP_nonneg R.hP_supp R.hP_int zero_le_one
  have hQ := integral_exp_mul_conv R.hQ_meas R.hQ_nonneg R.hQ_supp R.hQ_int zero_le_one
  simp only [neg_mul, one_mul] at hP hQ
  rw [← hP, ← hQ, ← he_val, rayI, ← integral_add hU_int hV_int, ← integral_add he hUV_int]
  refine setIntegral_mono_on (hU_int.add hV_int) (he.add hUV_int) measurableSet_Ioi fun x _ => ?_
  have hprod : 0 ≤ (1 - conv R.P x) * (1 - conv R.Q x) :=
    mul_nonneg (by linarith [R.hU x]) (by linarith [R.hV x])
  have hpt : conv R.P x + conv R.Q x ≤ 1 + conv R.P x * conv R.Q x := by linarith
  have := mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg (-x))
  linarith

private noncomputable def sechKernel (u v : ℝ) : ℝ :=
  Real.exp (-u - v) / Real.cosh (u - v)

private lemma sechKernel_nonneg (u v : ℝ) : 0 ≤ sechKernel u v :=
  div_nonneg (Real.exp_nonneg _) (le_of_lt (Real.cosh_pos _))

private lemma sechKernel_le_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sechKernel u v ≤ 1 := by
  unfold sechKernel
  rw [div_le_one (Real.cosh_pos _)]
  calc Real.exp (-u - v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    _ ≤ Real.cosh (u - v) := Real.one_le_cosh _

private lemma four_swap_amgm (x a b : ℝ) :
    4 * Real.exp (-x) ≤
      sechKernel a b + sechKernel (x - a) (x - b) +
      sechKernel a (x - b) + sechKernel (x - a) b := by
  let r : ℝ := a - b
  let t : ℝ := a + b - x
  have hcr : 0 < Real.cosh r := Real.cosh_pos r
  have hct : 0 < Real.cosh t := Real.cosh_pos t
  have h1 : sechKernel a b + sechKernel (x - a) (x - b) =
      2 * Real.exp (-x) * Real.cosh t / Real.cosh r := by
    unfold sechKernel
    have hsub : (x - a) - (x - b) = -r := by simp [r]
    rw [hsub, Real.cosh_neg, ← add_div]
    congr 1
    rw [Real.cosh_eq]
    have he1 : Real.exp (-a - b) = Real.exp (-x) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; simp [t]; ring
    have he2 : Real.exp (-(x - a) - (x - b)) = Real.exp (-x) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; simp [t]; ring
    rw [he1, he2]; ring
  have h2 : sechKernel a (x - b) + sechKernel (x - a) b =
      2 * Real.exp (-x) * Real.cosh r / Real.cosh t := by
    unfold sechKernel
    have hs1 : a - (x - b) = t := by simp [t]; ring
    have hs2 : (x - a) - b = -t := by simp [t]; ring
    rw [hs1, hs2, Real.cosh_neg, ← add_div]
    congr 1
    rw [Real.cosh_eq]
    have he1 : Real.exp (-a - (x - b)) = Real.exp (-x) * Real.exp (-r) := by
      rw [← Real.exp_add]; congr 1; simp [r]; ring
    have he2 : Real.exp (-(x - a) - b) = Real.exp (-x) * Real.exp r := by
      rw [← Real.exp_add]; congr 1; simp [r]; ring
    rw [he1, he2]; ring
  have hamgm : 2 ≤ Real.cosh t / Real.cosh r + Real.cosh r / Real.cosh t := by
    have hsq : 0 ≤ (Real.cosh t - Real.cosh r) ^ 2 := sq_nonneg _
    have hden : 0 < Real.cosh r * Real.cosh t := mul_pos hcr hct
    rw [div_add_div _ _ (ne_of_gt hcr) (ne_of_gt hct), le_div_iff₀ hden]
    nlinarith
  have hsum : sechKernel a b + sechKernel (x - a) (x - b) +
      (sechKernel a (x - b) + sechKernel (x - a) b) =
      2 * Real.exp (-x) * (Real.cosh t / Real.cosh r + Real.cosh r / Real.cosh t) := by
    rw [h1, h2]; ring
  have hbound : 4 * Real.exp (-x) ≤
      2 * Real.exp (-x) * (Real.cosh t / Real.cosh r + Real.cosh r / Real.cosh t) := by
    have he0 : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
    nlinarith
  linarith

private noncomputable def rayW (R : RayPair) (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  R.P p.1 * R.P (x - p.1) * R.Q p.2 * R.Q (x - p.2)

private lemma rayW_nonneg (R : RayPair) (x : ℝ) (p : ℝ × ℝ) : 0 ≤ rayW R x p :=
  mul_nonneg (mul_nonneg (mul_nonneg (R.hP_nonneg _) (R.hP_nonneg _)) (R.hQ_nonneg _)) (R.hQ_nonneg _)

private lemma rayW_integrable_slice (R : RayPair) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => rayW R x p) := by
  have hP : Integrable (fun a : ℝ => R.P a * R.P (x - a)) := by
    simpa [mul_comm] using conv_integrable_mul R.hP_l2 x
  have hQ : Integrable (fun b : ℝ => R.Q b * R.Q (x - b)) := by
    simpa [mul_comm] using conv_integrable_mul R.hQ_l2 x
  have hprod := hP.mul_prod hQ
  convert hprod using 1
  ext p; unfold rayW; ring

private lemma rayW_integral_slice (R : RayPair) (x : ℝ) :
    (∫ p : ℝ × ℝ, rayW R x p) = conv R.P x * conv R.Q x := by
  have hpt : (fun p : ℝ × ℝ => rayW R x p) =
      fun p : ℝ × ℝ => (R.P p.1 * R.P (x - p.1)) * (R.Q p.2 * R.Q (x - p.2)) := by
    ext p; unfold rayW; ring
  rw [hpt, Measure.volume_eq_prod,
      integral_prod_mul (fun a => R.P a * R.P (x - a)) (fun b => R.Q b * R.Q (x - b))]
  congr 1
  · unfold conv; congr 1; ext a; ring
  · unfold conv; congr 1; ext b; ring

private lemma rayW_integrable_3d (R : RayPair) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => rayW R q.1 q.2) := by
  change Integrable (fun q : ℝ × (ℝ × ℝ) => rayW R q.1 q.2) (volume.prod (volume.prod volume))
  rw [integrable_prod_iff]
  · refine ⟨Filter.Eventually.of_forall (fun x => rayW_integrable_slice R x), ?_⟩
    have heq : (fun x : ℝ => ∫ y : ℝ × ℝ, ‖rayW R (x, y).1 (x, y).2‖ ∂volume.prod volume) =
        fun x => conv R.P x * conv R.Q x := by
      ext x
      have h1 : (fun p : ℝ × ℝ => ‖rayW R x p‖) = fun p => rayW R x p := by
        ext p; exact Real.norm_of_nonneg (rayW_nonneg R x p)
      change (∫ p : ℝ × ℝ, ‖rayW R x p‖) = conv R.P x * conv R.Q x
      rw [h1, rayW_integral_slice R x]
    rw [heq]
    refine (conv_integrable R.hP_meas R.hP_nonneg R.hP_int).mono'
      ((conv_integrable R.hP_meas R.hP_nonneg R.hP_int).aestronglyMeasurable.mul
        (conv_integrable R.hQ_meas R.hQ_nonneg R.hQ_int).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (conv_nonneg R.hP_nonneg x) (conv_nonneg R.hQ_nonneg x))]
    calc conv R.P x * conv R.Q x ≤ conv R.P x * 1 :=
          mul_le_mul_of_nonneg_left (R.hV x) (conv_nonneg R.hP_nonneg x)
      _ = conv R.P x := mul_one _
  · exact ((((R.hP_meas.comp (measurable_fst.comp measurable_snd)).mul
        (R.hP_meas.comp (measurable_fst.sub (measurable_fst.comp measurable_snd)))).mul
      (R.hQ_meas.comp (measurable_snd.comp measurable_snd))).mul
      (R.hQ_meas.comp (measurable_fst.sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable

private lemma rayI_le_half_double_integral (R : RayPair) :
    rayI R ≤ (1 / 2) * ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) := by
  have hdom_slice : ∀ (x : ℝ) (f : ℝ × ℝ → ℝ), Measurable f →
      (∀ a b, 0 ≤ f (a, b)) →
      (∀ a b, 0 < a → 0 < x - a → 0 < b → 0 < x - b → f (a, b) ≤ 1) →
      Integrable (fun p : ℝ × ℝ => f p * rayW R x p) := by
    intro x f hf_m hf0 hf1
    refine (rayW_integrable_slice R x).mono'
      (hf_m.aestronglyMeasurable.mul (rayW_integrable_slice R x).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨a, b⟩
    by_cases hpos : 0 < a ∧ 0 < x - a ∧ 0 < b ∧ 0 < x - b
    · rw [Real.norm_of_nonneg (mul_nonneg (hf0 a b) (rayW_nonneg R x (a, b)))]
      calc f (a, b) * rayW R x (a, b) ≤ 1 * rayW R x (a, b) :=
            mul_le_mul_of_nonneg_right (hf1 a b hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2) (rayW_nonneg R x (a, b))
        _ = rayW R x (a, b) := one_mul _
    · have hW0 : rayW R x (a, b) = 0 := by
        unfold rayW
        by_cases ha : a ≤ 0
        · simp [R.hP_supp a ha]
        · by_cases hxa : x - a ≤ 0
          · simp [R.hP_supp (x - a) hxa]
          · by_cases hb : b ≤ 0
            · simp [R.hQ_supp b hb]
            · have hxb : x - b ≤ 0 := by
                by_contra h; exact hpos ⟨lt_of_not_ge ha, lt_of_not_ge hxa, lt_of_not_ge hb, lt_of_not_ge h⟩
              simp [R.hQ_supp (x - b) hxb]
      rw [hW0, mul_zero, norm_zero]
  have hsech_meas : Measurable (fun p : ℝ × ℝ => sechKernel p.1 p.2) := by
    unfold sechKernel; fun_prop
  have hpt_x : ∀ x : ℝ,
      Real.exp (-x) * conv R.P x * conv R.Q x ≤
        ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p := by
    intro x
    have hi0 : Integrable (fun p : ℝ × ℝ => Real.exp (-x) * rayW R x p) :=
      (rayW_integrable_slice R x).const_mul (Real.exp (-x))
    have hi1 : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * rayW R x p) :=
      hdom_slice x (fun p => sechKernel p.1 p.2) hsech_meas (fun a b => sechKernel_nonneg a b)
        (fun a b ha _ hb _ => sechKernel_le_one (le_of_lt ha) (le_of_lt hb))
    have hi2 : Integrable (fun p : ℝ × ℝ => sechKernel (x - p.1) (x - p.2) * rayW R x p) :=
      hdom_slice x (fun p => sechKernel (x - p.1) (x - p.2))
        (hsech_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
        (fun a b => sechKernel_nonneg _ _)
        (fun a b _ hxa _ hxb => sechKernel_le_one (le_of_lt hxa) (le_of_lt hxb))
    have hi3 : Integrable (fun p : ℝ × ℝ => sechKernel p.1 (x - p.2) * rayW R x p) :=
      hdom_slice x (fun p => sechKernel p.1 (x - p.2))
        (hsech_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
        (fun a b => sechKernel_nonneg _ _)
        (fun a b ha _ _ hxb => sechKernel_le_one (le_of_lt ha) (le_of_lt hxb))
    have hi4 : Integrable (fun p : ℝ × ℝ => sechKernel (x - p.1) p.2 * rayW R x p) :=
      hdom_slice x (fun p => sechKernel (x - p.1) p.2)
        (hsech_meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
        (fun a b => sechKernel_nonneg _ _)
        (fun a b _ hxa hb _ => sechKernel_le_one (le_of_lt hxa) (le_of_lt hb))
    have heq3 : (∫ p : ℝ × ℝ, sechKernel p.1 (x - p.2) * rayW R x p) =
        ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p := by
      rw [Measure.volume_eq_prod, integral_prod _ hi3, integral_prod _ hi1]
      congr 1; ext a
      have hsub := integral_sub_left_eq_self (fun b => sechKernel a b * rayW R x (a, b)) volume x
      convert hsub using 1
      congr 1; ext b; unfold rayW; rw [sub_sub_cancel]; ring
    have heq4 : (∫ p : ℝ × ℝ, sechKernel (x - p.1) p.2 * rayW R x p) =
        ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p := by
      rw [Measure.volume_eq_prod, integral_prod _ hi4, integral_prod _ hi1]
      have hsub := integral_sub_left_eq_self (fun a => ∫ b, sechKernel a b * rayW R x (a, b)) volume x
      convert hsub using 1
      congr 1; ext a; congr 1; ext b; unfold rayW; rw [sub_sub_cancel]; ring
    have heq2 : (∫ p : ℝ × ℝ, sechKernel (x - p.1) (x - p.2) * rayW R x p) =
        ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p := by
      rw [Measure.volume_eq_prod, integral_prod _ hi2, integral_prod _ hi1]
      have hsub1 := integral_sub_left_eq_self (fun a => ∫ b, sechKernel a b * rayW R x (a, b)) volume x
      rw [← hsub1]
      congr 1; ext a
      have hsub2 := integral_sub_left_eq_self (fun b => sechKernel (x - a) b * rayW R x (x - a, b)) volume x
      convert hsub2 using 1
      congr 1; ext b; unfold rayW; rw [sub_sub_cancel, sub_sub_cancel]; ring
    have h4 : 4 * (Real.exp (-x) * conv R.P x * conv R.Q x) ≤
        (∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p) +
        (∫ p : ℝ × ℝ, sechKernel (x - p.1) (x - p.2) * rayW R x p) +
        (∫ p : ℝ × ℝ, sechKernel p.1 (x - p.2) * rayW R x p) +
        (∫ p : ℝ × ℝ, sechKernel (x - p.1) p.2 * rayW R x p) := by
      have hlhs : 4 * (Real.exp (-x) * conv R.P x * conv R.Q x) =
          ∫ p : ℝ × ℝ, (4 * Real.exp (-x)) * rayW R x p := by
        rw [integral_const_mul, rayW_integral_slice R x]; ring
      rw [hlhs]
      have hi12 : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * rayW R x p +
          sechKernel (x - p.1) (x - p.2) * rayW R x p) := hi1.add hi2
      have hi123 : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * rayW R x p +
          sechKernel (x - p.1) (x - p.2) * rayW R x p +
          sechKernel p.1 (x - p.2) * rayW R x p) := hi12.add hi3
      have hi1234 : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * rayW R x p +
          sechKernel (x - p.1) (x - p.2) * rayW R x p +
          sechKernel p.1 (x - p.2) * rayW R x p +
          sechKernel (x - p.1) p.2 * rayW R x p) := hi123.add hi4
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
      refine integral_mono ((rayW_integrable_slice R x).const_mul (4 * Real.exp (-x))) hi1234 fun p => ?_
      have ham := four_swap_amgm x p.1 p.2
      have hmul := mul_le_mul_of_nonneg_right ham (rayW_nonneg R x p)
      linarith
    rw [heq2, heq3, heq4] at h4
    linarith
  have h3d : Integrable (fun q : ℝ × (ℝ × ℝ) => sechKernel q.2.1 q.2.2 * rayW R q.1 q.2) := by
    refine (rayW_integrable_3d R).mono'
      ((hsech_meas.comp measurable_snd).aestronglyMeasurable.mul (rayW_integrable_3d R).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q => ?_)
    rcases q with ⟨x, a, b⟩
    by_cases hpos : 0 < a ∧ 0 < b
    · rw [Real.norm_of_nonneg (mul_nonneg (sechKernel_nonneg a b) (rayW_nonneg R x (a, b)))]
      calc sechKernel a b * rayW R x (a, b) ≤ 1 * rayW R x (a, b) :=
            mul_le_mul_of_nonneg_right (sechKernel_le_one (le_of_lt hpos.1) (le_of_lt hpos.2)) (rayW_nonneg R x (a, b))
        _ = rayW R x (a, b) := one_mul _
    · have hW0 : rayW R x (a, b) = 0 := by
        unfold rayW
        by_cases ha : a ≤ 0
        · simp [R.hP_supp a ha]
        · have hb : b ≤ 0 := by by_contra h; exact hpos ⟨lt_of_not_ge ha, lt_of_not_ge h⟩
          simp [R.hQ_supp b hb]
      rw [hW0, mul_zero, norm_zero]
  have hI_int : Integrable (fun x : ℝ => Real.exp (-x) * conv R.P x * conv R.Q x) := by
    refine (conv_integrable R.hP_meas R.hP_nonneg R.hP_int).mono'
      ((((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).aestronglyMeasurable).mul
        (conv_integrable R.hP_meas R.hP_nonneg R.hP_int).aestronglyMeasurable).mul
        (conv_integrable R.hQ_meas R.hQ_nonneg R.hQ_int).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ≤ 0
    · rw [conv_eq_zero_of_nonpos R.hP_supp hx, mul_zero, zero_mul, norm_zero]
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (conv_nonneg R.hP_nonneg x))
        (conv_nonneg R.hQ_nonneg x))]
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [lt_of_not_ge hx])
      calc Real.exp (-x) * conv R.P x * conv R.Q x
          ≤ 1 * conv R.P x * 1 := by
            have h1 : Real.exp (-x) * conv R.P x ≤ 1 * conv R.P x :=
              mul_le_mul_of_nonneg_right he (conv_nonneg R.hP_nonneg x)
            exact mul_le_mul h1 (R.hV x) (conv_nonneg R.hQ_nonneg x) (by linarith [conv_nonneg R.hP_nonneg x])
        _ = conv R.P x := by ring
  have hstep1 : rayI R ≤ ∫ x, ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p := by
    rw [rayI_eq_integral]
    exact integral_mono hI_int h3d.integral_prod_left hpt_x
  have hstep2 : (∫ x, ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * rayW R x p) =
      ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) * xcorr R.P R.Q (p.2 - p.1) := by
    rw [integral_integral_swap h3d]
    congr 1; ext p
    rcases p with ⟨a, b⟩
    have hpt : (fun x : ℝ => sechKernel a b * rayW R x (a, b)) =
        fun x => (sechKernel a b * (R.P a * R.Q b)) * (R.P (x - a) * R.Q (x - b)) := by
      ext x; unfold rayW; ring
    rw [hpt, integral_const_mul]
    congr 1
    unfold xcorr
    have hsub := integral_sub_right_eq_self (μ := volume) (fun y => R.P y * R.Q (y - (b - a))) a
    convert hsub using 1
    congr 1; ext x; congr 2; ring
  have hPQ_int : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2)) := by
    refine (R.hP_int.mul_prod R.hQ_int).mono'
      (hsech_meas.aestronglyMeasurable.mul
        ((R.hP_meas.comp measurable_fst).mul (R.hQ_meas.comp measurable_snd)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨a, b⟩
    by_cases hpos : 0 < a ∧ 0 < b
    · rw [Real.norm_of_nonneg (mul_nonneg (sechKernel_nonneg a b) (mul_nonneg (R.hP_nonneg a) (R.hQ_nonneg b)))]
      calc sechKernel a b * (R.P a * R.Q b) ≤ 1 * (R.P a * R.Q b) :=
            mul_le_mul_of_nonneg_right (sechKernel_le_one (le_of_lt hpos.1) (le_of_lt hpos.2))
              (mul_nonneg (R.hP_nonneg a) (R.hQ_nonneg b))
        _ = R.P a * R.Q b := one_mul _
    · have hz : R.P a * R.Q b = 0 := by
        by_cases ha : a ≤ 0
        · simp [R.hP_supp a ha]
        · have hb : b ≤ 0 := by by_contra h; exact hpos ⟨lt_of_not_ge ha, lt_of_not_ge h⟩
          simp [R.hQ_supp b hb]
      rw [hz, mul_zero, norm_zero]
  have hstep3_int : Integrable (fun p : ℝ × ℝ => sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) * xcorr R.P R.Q (p.2 - p.1)) := by
    have h := h3d.integral_prod_right
    convert h using 1
    ext p
    rcases p with ⟨a, b⟩
    have hpt : (fun x : ℝ => sechKernel a b * rayW R x (a, b)) =
        fun x => (sechKernel a b * (R.P a * R.Q b)) * (R.P (x - a) * R.Q (x - b)) := by
      ext x; unfold rayW; ring
    rw [hpt, integral_const_mul]
    congr 1; unfold xcorr
    have hsub := integral_sub_right_eq_self (μ := volume) (fun y => R.P y * R.Q (y - (b - a))) a
    convert hsub.symm using 1
    congr 1; ext x; congr 2; ring
  calc rayI R ≤ ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) * xcorr R.P R.Q (p.2 - p.1) := by
        rw [← hstep2]; exact hstep1
    _ ≤ ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) * (1 / 2) := by
        refine integral_mono hstep3_int (hPQ_int.mul_const (1 / 2)) fun p => ?_
        exact mul_le_mul_of_nonneg_left (R.hH (p.2 - p.1))
          (mul_nonneg (sechKernel_nonneg p.1 p.2) (mul_nonneg (R.hP_nonneg p.1) (R.hQ_nonneg p.2)))
    _ = (1 / 2) * ∫ p : ℝ × ℝ, sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) := by
        rw [integral_mul_const, mul_comm]

private lemma double_sech4_le (R : RayPair) :
    (∫ p : ℝ × ℝ, (1 / Real.cosh (p.1 - p.2)) ^ 4 * (R.P p.1 * R.Q p.2)) ≤ (1 / 2) * (4 / 3) := by
  have hsech_le1 : ∀ t : ℝ, (1 / Real.cosh t) ^ 4 ≤ 1 := fun t => by
    have h1 : 1 / Real.cosh t ≤ 1 := (div_le_one (Real.cosh_pos t)).mpr (Real.one_le_cosh t)
    have h0 : 0 ≤ 1 / Real.cosh t := by positivity
    simpa using pow_le_pow_left₀ h0 h1 4
  have hPQ_shift : Integrable (fun p : ℝ × ℝ => R.P p.1 * R.Q (p.1 - p.2)) := by
    change Integrable (fun p : ℝ × ℝ => R.P p.1 * R.Q (p.1 - p.2)) (volume.prod volume)
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall (fun a => ?_), ?_⟩
      · exact (R.hQ_int.comp_sub_left a).const_mul (R.P a)
      · have heq : (fun a : ℝ => ∫ t : ℝ, ‖R.P a * R.Q (a - t)‖) = fun a => R.P a * ∫ u, R.Q u := by
          ext a
          have h1 : (fun t => ‖R.P a * R.Q (a - t)‖) = fun t => R.P a * R.Q (a - t) := by
            ext t; exact Real.norm_of_nonneg (mul_nonneg (R.hP_nonneg a) (R.hQ_nonneg _))
          rw [h1, integral_const_mul, integral_sub_left_eq_self R.Q volume a]
        rw [heq]; exact R.hP_int.mul_const _
    · exact ((R.hP_meas.comp measurable_fst).mul
        (R.hQ_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  have hshift_int : Integrable (fun p : ℝ × ℝ => (1 / Real.cosh p.2) ^ 4 * (R.P p.1 * R.Q (p.1 - p.2))) := by
    refine hPQ_shift.mono'
      (((by fun_prop : Measurable fun p : ℝ × ℝ => (1 / Real.cosh p.2) ^ 4).mul
        ((R.hP_meas.comp measurable_fst).mul
          (R.hQ_meas.comp (measurable_fst.sub measurable_snd))))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (R.hP_nonneg _) (R.hQ_nonneg _)))]
    calc (1 / Real.cosh p.2) ^ 4 * (R.P p.1 * R.Q (p.1 - p.2))
        ≤ 1 * (R.P p.1 * R.Q (p.1 - p.2)) :=
          mul_le_mul_of_nonneg_right (hsech_le1 p.2) (mul_nonneg (R.hP_nonneg _) (R.hQ_nonneg _))
      _ = R.P p.1 * R.Q (p.1 - p.2) := one_mul _
  have horig_int : Integrable (fun p : ℝ × ℝ => (1 / Real.cosh (p.1 - p.2)) ^ 4 * (R.P p.1 * R.Q p.2)) := by
    refine (R.hP_int.mul_prod R.hQ_int).mono'
      (((by fun_prop : Measurable fun p : ℝ × ℝ => (1 / Real.cosh (p.1 - p.2)) ^ 4).mul
        ((R.hP_meas.comp measurable_fst).mul (R.hQ_meas.comp measurable_snd)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (R.hP_nonneg _) (R.hQ_nonneg _)))]
    calc (1 / Real.cosh (p.1 - p.2)) ^ 4 * (R.P p.1 * R.Q p.2)
        ≤ 1 * (R.P p.1 * R.Q p.2) :=
          mul_le_mul_of_nonneg_right (hsech_le1 (p.1 - p.2)) (mul_nonneg (R.hP_nonneg _) (R.hQ_nonneg _))
      _ = R.P p.1 * R.Q p.2 := one_mul _
  have hchg : (∫ p : ℝ × ℝ, (1 / Real.cosh (p.1 - p.2)) ^ 4 * (R.P p.1 * R.Q p.2)) =
      ∫ t : ℝ, (1 / Real.cosh t) ^ 4 * xcorr R.P R.Q t := by
    rw [Measure.volume_eq_prod, integral_prod _ horig_int]
    have hinner : (∫ a : ℝ, ∫ b : ℝ, (1 / Real.cosh (a - b)) ^ 4 * (R.P a * R.Q b)) =
        ∫ a : ℝ, ∫ t : ℝ, (1 / Real.cosh t) ^ 4 * (R.P a * R.Q (a - t)) := by
      congr 1; ext a
      have hsub := integral_sub_left_eq_self (fun t => (1 / Real.cosh t) ^ 4 * (R.P a * R.Q (a - t))) volume a
      convert hsub using 1
      congr 1; ext b; rw [sub_sub_cancel]
    rw [hinner, integral_integral_swap hshift_int]
    congr 1; ext t; rw [integral_const_mul]; rfl
  have hint_t : Integrable (fun t : ℝ => (1 / Real.cosh t) ^ 4 * xcorr R.P R.Q t) := by
    have h := hshift_int.integral_prod_right
    convert h using 1
    ext t; dsimp only; rw [integral_const_mul]; rfl
  rw [hchg]
  calc (∫ t : ℝ, (1 / Real.cosh t) ^ 4 * xcorr R.P R.Q t)
      ≤ ∫ t : ℝ, (1 / Real.cosh t) ^ 4 * (1 / 2) := by
        refine integral_mono hint_t (integrable_sech_pow_four.mul_const (1 / 2)) fun t => ?_
        exact mul_le_mul_of_nonneg_left (R.hH t) (by positivity)
    _ = (1 / 2) * (4 / 3) := by
        rw [integral_mul_const, integral_sech_pow_four, mul_comm]

private lemma rayI_pow_four_le (R : RayPair) :
    rayI R ^ 4 ≤ (4 / 3) * (1 / 2) ^ 5 * (laplace R.P (4 / 3) * laplace R.Q (4 / 3)) ^ 3 := by
  let u : ℝ × ℝ → ℝ := fun p => Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) * Real.sqrt (R.P p.1 * R.Q p.2)
  let v : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-(1 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) * Real.sqrt (R.P p.1 * R.Q p.2)
  let w : ℝ × ℝ → ℝ := fun p => (1 / Real.cosh (p.1 - p.2)) ^ 2 * Real.sqrt (R.P p.1 * R.Q p.2)
  have hPQ0 : ∀ p : ℝ × ℝ, 0 ≤ R.P p.1 * R.Q p.2 := fun p => mul_nonneg (R.hP_nonneg p.1) (R.hQ_nonneg p.2)
  have hdom : ∀ (f : ℝ × ℝ → ℝ), Measurable f → (∀ p, 0 ≤ f p) →
      (∀ a b, 0 < a → 0 < b → f (a, b) ≤ 1) →
      Integrable (fun p : ℝ × ℝ => f p * (R.P p.1 * R.Q p.2)) := by
    intro f hfm hf0 hf1
    refine (R.hP_int.mul_prod R.hQ_int).mono'
      (hfm.aestronglyMeasurable.mul
        ((R.hP_meas.comp measurable_fst).mul (R.hQ_meas.comp measurable_snd)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨a, b⟩
    by_cases hpos : 0 < a ∧ 0 < b
    · rw [Real.norm_of_nonneg (mul_nonneg (hf0 (a, b)) (hPQ0 (a, b)))]
      calc f (a, b) * (R.P a * R.Q b) ≤ 1 * (R.P a * R.Q b) :=
            mul_le_mul_of_nonneg_right (hf1 a b hpos.1 hpos.2) (hPQ0 (a, b))
        _ = R.P a * R.Q b := one_mul _
    · have hz : R.P a * R.Q b = 0 := by
        by_cases ha : a ≤ 0
        · simp [R.hP_supp a ha]
        · have hb : b ≤ 0 := by by_contra h; exact hpos ⟨lt_of_not_ge ha, lt_of_not_ge h⟩
          simp [R.hQ_supp b hb]
      rw [hz, mul_zero, norm_zero]
  have huv_eq : (fun p : ℝ × ℝ => u p * v p) = fun p => sechKernel p.1 p.2 * (R.P p.1 * R.Q p.2) := by
    ext p; simp only [u, v, sechKernel]
    have hsq : Real.sqrt (R.P p.1 * R.Q p.2) * Real.sqrt (R.P p.1 * R.Q p.2) = R.P p.1 * R.Q p.2 :=
      Real.mul_self_sqrt (hPQ0 p)
    have hexp : Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) * Real.exp (-(1 / 3 : ℝ) * (p.1 + p.2)) =
        Real.exp (-p.1 - p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) * Real.sqrt (R.P p.1 * R.Q p.2) *
          (Real.exp (-(1 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) * Real.sqrt (R.P p.1 * R.Q p.2))
        = (Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) * Real.exp (-(1 / 3 : ℝ) * (p.1 + p.2))) /
            Real.cosh (p.1 - p.2) * (Real.sqrt (R.P p.1 * R.Q p.2) * Real.sqrt (R.P p.1 * R.Q p.2)) := by ring
      _ = Real.exp (-p.1 - p.2) / Real.cosh (p.1 - p.2) * (R.P p.1 * R.Q p.2) := by rw [hexp, hsq]
  have hu2_eq : (fun p : ℝ × ℝ => u p ^ 2) =
      fun p => Real.exp (-(4 / 3 : ℝ) * (p.1 + p.2)) * (R.P p.1 * R.Q p.2) := by
    ext p; simp only [u, mul_pow, Real.sq_sqrt (hPQ0 p)]
    rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hv2_eq : (fun p : ℝ × ℝ => v p ^ 2) =
      fun p => (Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) ^ 2) * (R.P p.1 * R.Q p.2) := by
    ext p; simp only [v, mul_pow, div_pow, Real.sq_sqrt (hPQ0 p)]
    rw [← Real.exp_nat_mul]; congr 3; push_cast; ring
  have hv2_uw : (fun p : ℝ × ℝ => v p ^ 2) = fun p => u p * w p := by
    ext p; rw [show v p ^ 2 = (Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) ^ 2) *
      (R.P p.1 * R.Q p.2) from congrFun hv2_eq p]
    simp only [u, w]
    have hsq := Real.mul_self_sqrt (hPQ0 p)
    calc Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) ^ 2 * (R.P p.1 * R.Q p.2)
        = Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) / Real.cosh (p.1 - p.2) ^ 2 *
            (Real.sqrt (R.P p.1 * R.Q p.2) * Real.sqrt (R.P p.1 * R.Q p.2)) := by rw [hsq]
      _ = Real.exp (-(2 / 3 : ℝ) * (p.1 + p.2)) * Real.sqrt (R.P p.1 * R.Q p.2) *
            ((1 / Real.cosh (p.1 - p.2)) ^ 2 * Real.sqrt (R.P p.1 * R.Q p.2)) := by ring
  have hw2_eq : (fun p : ℝ × ℝ => w p ^ 2) =
      fun p => (1 / Real.cosh (p.1 - p.2)) ^ 4 * (R.P p.1 * R.Q p.2) := by
    ext p; simp only [w, mul_pow, Real.sq_sqrt (hPQ0 p)]; ring
  have hu2_int : Integrable (fun p : ℝ × ℝ => u p ^ 2) := by
    rw [hu2_eq]
    exact hdom _ (by fun_prop) (fun p => Real.exp_nonneg _)
      (fun a b ha hb => Real.exp_le_one_iff.mpr (by linarith))
  have hv2_int : Integrable (fun p : ℝ × ℝ => v p ^ 2) := by
    rw [hv2_eq]
    refine hdom _ (by fun_prop) (fun p => by positivity) (fun a b ha hb => ?_)
    rw [div_le_one (sq_pos_of_pos (Real.cosh_pos _))]
    calc Real.exp (-(2 / 3 : ℝ) * (a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      _ ≤ Real.cosh (a - b) ^ 2 := by nlinarith [Real.one_le_cosh (a - b)]
  have hw2_int : Integrable (fun p : ℝ × ℝ => w p ^ 2) := by
    rw [hw2_eq]
    refine hdom _ (by fun_prop) (fun p => by positivity) (fun a b _ _ => ?_)
    have h1 : 1 / Real.cosh (a - b) ≤ 1 := (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
    simpa using pow_le_pow_left₀ (by positivity) h1 4
  have huv_int : Integrable (fun p : ℝ × ℝ => u p * v p) := by
    rw [huv_eq]
    exact hdom _ (by unfold sechKernel; fun_prop) (fun p => sechKernel_nonneg p.1 p.2)
      (fun a b ha hb => sechKernel_le_one (le_of_lt ha) (le_of_lt hb))
  have huw_int : Integrable (fun p : ℝ × ℝ => u p * w p) := by rw [← hv2_uw]; exact hv2_int
  have hcs1 := cauchy_schwarz_integral hu2_int hv2_int huv_int
  have hcs2 := cauchy_schwarz_integral hu2_int hw2_int huw_int
  rw [hv2_uw] at hcs1
  have hu2_val : (∫ p : ℝ × ℝ, u p ^ 2) = laplace R.P (4 / 3) * laplace R.Q (4 / 3) := by
    rw [hu2_eq]
    have hpt : (fun p : ℝ × ℝ => Real.exp (-(4 / 3 : ℝ) * (p.1 + p.2)) * (R.P p.1 * R.Q p.2)) =
        fun p => (R.P p.1 * Real.exp (-(4 / 3 : ℝ) * p.1)) * (R.Q p.2 * Real.exp (-(4 / 3 : ℝ) * p.2)) := by
      ext p
      have hexp : Real.exp (-(4 / 3 : ℝ) * (p.1 + p.2)) =
          Real.exp (-(4 / 3 : ℝ) * p.1) * Real.exp (-(4 / 3 : ℝ) * p.2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hpt, Measure.volume_eq_prod,
        integral_prod_mul (fun a => R.P a * Real.exp (-(4 / 3 : ℝ) * a))
          (fun b => R.Q b * Real.exp (-(4 / 3 : ℝ) * b))]
    rfl
  have hw2_le : (∫ p : ℝ × ℝ, w p ^ 2) ≤ (1 / 2) * (4 / 3) := by
    rw [hw2_eq]; exact double_sech4_le R
  have hI_le : rayI R ≤ (1 / 2) * ∫ p : ℝ × ℝ, u p * v p := by
    rw [huv_eq]; exact rayI_le_half_double_integral R
  have hU_nn : 0 ≤ ∫ p : ℝ × ℝ, u p ^ 2 := integral_nonneg fun p => sq_nonneg (u p)
  have hW_nn : 0 ≤ ∫ p : ℝ × ℝ, w p ^ 2 := integral_nonneg fun p => sq_nonneg (w p)
  have hUV_pow4 : (∫ p : ℝ × ℝ, u p * v p) ^ 4 ≤
      (∫ p : ℝ × ℝ, u p ^ 2) ^ 3 * (∫ p : ℝ × ℝ, w p ^ 2) := by
    have hsq1 : ((∫ p : ℝ × ℝ, u p * v p) ^ 2) ^ 2 ≤
        ((∫ p : ℝ × ℝ, u p ^ 2) * (∫ p : ℝ × ℝ, u p * w p)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    calc (∫ p : ℝ × ℝ, u p * v p) ^ 4 = ((∫ p : ℝ × ℝ, u p * v p) ^ 2) ^ 2 := by ring
      _ ≤ (∫ p : ℝ × ℝ, u p ^ 2) ^ 2 * (∫ p : ℝ × ℝ, u p * w p) ^ 2 := by
          simpa [mul_pow] using hsq1
      _ ≤ (∫ p : ℝ × ℝ, u p ^ 2) ^ 2 * ((∫ p : ℝ × ℝ, u p ^ 2) * (∫ p : ℝ × ℝ, w p ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (∫ p : ℝ × ℝ, u p ^ 2) ^ 3 * (∫ p : ℝ × ℝ, w p ^ 2) := by ring
  calc rayI R ^ 4 ≤ ((1 / 2) * ∫ p : ℝ × ℝ, u p * v p) ^ 4 :=
        pow_le_pow_left₀ (rayI_nonneg R) hI_le 4
    _ = (1 / 2) ^ 4 * (∫ p : ℝ × ℝ, u p * v p) ^ 4 := by ring
    _ ≤ (1 / 2) ^ 4 * ((∫ p : ℝ × ℝ, u p ^ 2) ^ 3 * (∫ p : ℝ × ℝ, w p ^ 2)) :=
        mul_le_mul_of_nonneg_left hUV_pow4 (by positivity)
    _ ≤ (1 / 2) ^ 4 * ((∫ p : ℝ × ℝ, u p ^ 2) ^ 3 * ((1 / 2) * (4 / 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2_le (pow_nonneg hU_nn 3)) (by positivity)
    _ = (4 / 3) * (1 / 2) ^ 5 * (laplace R.P (4 / 3) * laplace R.Q (4 / 3)) ^ 3 := by
        rw [hu2_val]; ring

private lemma integral_comp_div_pos (f : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, f (x / p)) = p * ∫ u : ℝ, f u := by
  have h1 : (fun x : ℝ => f (x / p)) = fun x => f (p⁻¹ * x) := by
    ext x; rw [div_eq_inv_mul]
  rw [h1, Measure.integral_comp_mul_left f p⁻¹]
  simp [abs_of_pos hp]

private lemma integrable_comp_div_pos {f : ℝ → ℝ} (hf : Integrable f) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ => f (x / p)) := by
  have h1 : (fun x : ℝ => f (x / p)) = fun x => f (p⁻¹ * x) := by
    ext x; rw [div_eq_inv_mul]
  rw [h1]
  exact hf.comp_mul_left' (inv_ne_zero (ne_of_gt hp))

private lemma memLp_two_comp_div_pos {f : ℝ → ℝ} (hf_meas : Measurable f) (hf : MemLp f 2)
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun x : ℝ => f (x / p)) 2 := by
  have hm : Measurable (fun x : ℝ => f (x / p)) := hf_meas.comp (measurable_id.div_const p)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hf2 : Integrable (fun u : ℝ => f u ^ 2) :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mp hf
  exact integrable_comp_div_pos hf2 hp

private noncomputable def rayPairZero : RayPair where
  P := fun _ => 0
  Q := fun _ => 0
  hP_meas := measurable_const
  hQ_meas := measurable_const
  hP_nonneg := fun _ => le_rfl
  hQ_nonneg := fun _ => le_rfl
  hP_supp := fun _ _ => rfl
  hQ_supp := fun _ _ => rfl
  hP_int := integrable_zero _ _ _
  hQ_int := integrable_zero _ _ _
  hP_l2 := MemLp.zero
  hQ_l2 := MemLp.zero
  hU := fun _ => by simp [conv]
  hV := fun _ => by simp [conv]
  hH := fun _ => by simp [xcorr]

private noncomputable def rayPairScale (R : RayPair) {p : ℝ} (hp : 0 < p) : RayPair where
  P := fun x => R.P (x / p) / Real.sqrt p
  Q := fun x => R.Q (x / p) / Real.sqrt p
  hP_meas := (R.hP_meas.comp (measurable_id.div_const p)).div_const _
  hQ_meas := (R.hQ_meas.comp (measurable_id.div_const p)).div_const _
  hP_nonneg := fun x => div_nonneg (R.hP_nonneg _) (Real.sqrt_nonneg _)
  hQ_nonneg := fun x => div_nonneg (R.hQ_nonneg _) (Real.sqrt_nonneg _)
  hP_supp := fun x hx => by
    rw [R.hP_supp (x / p) (div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hp)), zero_div]
  hQ_supp := fun x hx => by
    rw [R.hQ_supp (x / p) (div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hp)), zero_div]
  hP_int := (integrable_comp_div_pos R.hP_int hp).div_const _
  hQ_int := (integrable_comp_div_pos R.hQ_int hp).div_const _
  hP_l2 := by
    convert (memLp_two_comp_div_pos R.hP_meas R.hP_l2 hp).const_mul (Real.sqrt p)⁻¹ using 1
    ext x; rw [div_eq_inv_mul]
  hQ_l2 := by
    convert (memLp_two_comp_div_pos R.hQ_meas R.hQ_l2 hp).const_mul (Real.sqrt p)⁻¹ using 1
    ext x; rw [div_eq_inv_mul]
  hU := fun t => by
    unfold conv
    have hpt : (fun x : ℝ => (R.P ((t - x) / p) / Real.sqrt p) * (R.P (x / p) / Real.sqrt p)) =
        fun x => (1 / p) * (R.P (t / p - x / p) * R.P (x / p)) := by
      ext x
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
      rw [sub_div]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hp), ne_of_gt hp]
      rw [hsq]; ring
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => R.P (t / p - u) * R.P u) hp]
    have hcancel : (1 / p) * (p * ∫ u, R.P (t / p - u) * R.P u) = conv R.P (t / p) := by
      unfold conv; field_simp [ne_of_gt hp]
    rw [hcancel]; exact R.hU (t / p)
  hV := fun t => by
    unfold conv
    have hpt : (fun x : ℝ => (R.Q ((t - x) / p) / Real.sqrt p) * (R.Q (x / p) / Real.sqrt p)) =
        fun x => (1 / p) * (R.Q (t / p - x / p) * R.Q (x / p)) := by
      ext x
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
      rw [sub_div]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hp), ne_of_gt hp]
      rw [hsq]; ring
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => R.Q (t / p - u) * R.Q u) hp]
    have hcancel : (1 / p) * (p * ∫ u, R.Q (t / p - u) * R.Q u) = conv R.Q (t / p) := by
      unfold conv; field_simp [ne_of_gt hp]
    rw [hcancel]; exact R.hV (t / p)
  hH := fun t => by
    unfold xcorr
    have hpt : (fun y : ℝ => (R.P (y / p) / Real.sqrt p) * (R.Q ((y - t) / p) / Real.sqrt p)) =
        fun y => (1 / p) * (R.P (y / p) * R.Q (y / p - t / p)) := by
      ext y
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
      rw [sub_div]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hp), ne_of_gt hp]
      rw [hsq]; ring
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => R.P u * R.Q (u - t / p)) hp]
    have hcancel : (1 / p) * (p * ∫ u, R.P u * R.Q (u - t / p)) = xcorr R.P R.Q (t / p) := by
      unfold xcorr; field_simp [ne_of_gt hp]
    rw [hcancel]; exact R.hH (t / p)

private lemma laplace_scale (f : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    laplace (fun x => f (x / p) / Real.sqrt p) 1 = Real.sqrt p * laplace f p := by
  unfold laplace
  have hpt : (fun x : ℝ => (f (x / p) / Real.sqrt p) * Real.exp (-1 * x)) =
      fun x => (1 / Real.sqrt p) * (f (x / p) * Real.exp (-p * (x / p))) := by
    ext x
    have harg : -p * (x / p) = -1 * x := by field_simp [ne_of_gt hp]
    rw [harg]; ring
  rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => f u * Real.exp (-p * u)) hp]
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
  have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  rw [← mul_assoc]
  congr 1
  field_simp [hsp]
  exact hsq.symm

private lemma rayPair_sum_le_158558 (R : RayPair) :
    laplace R.P 1 + laplace R.Q 1 ≤ 158558 / 100000 := by
  let S : Set ℝ := { y | ∃ R' : RayPair, y = laplace R'.P 1 + laplace R'.Q 1 }
  have hS_ne : S.Nonempty := ⟨0, rayPairZero, by simp [rayPairZero, laplace]⟩
  have hS_bdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro y ⟨R', rfl⟩
    have hP1 : laplace R'.P 1 ≤ 1 := by
      have hsq := laplace_sq_le_inv R'.hP_meas R'.hP_nonneg R'.hP_supp R'.hP_int R'.hU zero_lt_one
      have hnn := laplace_nonneg R'.hP_nonneg 1
      nlinarith
    have hQ1 : laplace R'.Q 1 ≤ 1 := by
      have hsq := laplace_sq_le_inv R'.hQ_meas R'.hQ_nonneg R'.hQ_supp R'.hQ_int R'.hV zero_lt_one
      have hnn := laplace_nonneg R'.hQ_nonneg 1
      nlinarith
    linarith
  let E : ℝ := sSup S
  have hR_le_E : laplace R.P 1 + laplace R.Q 1 ≤ E := le_csSup hS_bdd ⟨R, rfl⟩
  suffices hE : E ≤ 158558 / 100000 from le_trans hR_le_E hE
  by_contra hgt
  push Not at hgt
  let Z : ℝ := E ^ 2 / 4
  let Z0 : ℝ := (158558 / 200000 : ℝ) ^ 2
  have hZ0_pos : 0 < Z0 := by positivity
  have hZ0_gt : 1 / 2 < Z0 := by norm_num [Z0]
  have hZ0_lt_Z : Z0 < Z := by
    have h1 : (158558 / 100000 : ℝ) ^ 2 < E ^ 2 := by nlinarith
    have h2 : Z0 = (158558 / 100000 : ℝ) ^ 2 / 4 := by norm_num [Z0]
    dsimp only [Z]; linarith
  have hZ_pos : 0 < Z := lt_trans hZ0_pos hZ0_lt_Z
  have hnum : (9 / 512 : ℝ) < Z0 * (2 - 1 / Z0) ^ 4 := by norm_num [Z0]
  have hmono : Z0 * (2 - 1 / Z0) ^ 4 ≤ Z * (2 - 1 / Z) ^ 4 := by
    have hinv : 1 / Z ≤ 1 / Z0 := one_div_le_one_div_of_le hZ0_pos (le_of_lt hZ0_lt_Z)
    have hbase0 : 0 ≤ 2 - 1 / Z0 := by norm_num [Z0]
    have hpow : (2 - 1 / Z0) ^ 4 ≤ (2 - 1 / Z) ^ 4 :=
      pow_le_pow_left₀ hbase0 (by linarith) 4
    exact mul_le_mul (le_of_lt hZ0_lt_Z) hpow (pow_nonneg hbase0 4) (le_of_lt hZ_pos)
  have hstrict : (9 / 512 : ℝ) * Z ^ 3 < (E ^ 2 / 2 - 1) ^ 4 := by
    have h1 : (9 / 512 : ℝ) * Z ^ 3 < (Z * (2 - 1 / Z) ^ 4) * Z ^ 3 :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hnum hmono) (pow_pos hZ_pos 3)
    have h2 : (Z * (2 - 1 / Z) ^ 4) * Z ^ 3 = (2 * Z - 1) ^ 4 := by
      have hZne : Z ≠ 0 := ne_of_gt hZ_pos
      field_simp [hZne]
    have h3 : 2 * Z - 1 = E ^ 2 / 2 - 1 := by dsimp only [Z]; ring
    rw [h2, h3] at h1; exact h1
  let g : ℝ → ℝ := fun t => (t ^ 2 / 2 - 1) ^ 4
  have hg_cont : ContinuousAt g E := (by fun_prop : Continuous g).continuousAt
  let ε : ℝ := g E - (9 / 512 : ℝ) * Z ^ 3
  have hε_pos : 0 < ε := by simp only [ε, g]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont ε hε_pos
  have hE_gt1 : Real.sqrt 2 < E := by
    have : (2 : ℝ) < E ^ 2 := by nlinarith
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  let η : ℝ := min (δ / 2) ((E - Real.sqrt 2) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let y : ℝ := E - η
  have hy_lt_E : y < E := by linarith
  have hy_gt_sq2 : Real.sqrt 2 < y := by
    have hle : η ≤ (E - Real.sqrt 2) / 2 := min_le_right _ _
    linarith
  have hy_pos : 0 < y := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hy_gt_sq2
  have hy_sq : 0 < y ^ 2 / 2 - 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hy_dist : dist y E < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hle : η ≤ δ / 2 := min_le_left _ _
    linarith
  have hgy : (9 / 512 : ℝ) * Z ^ 3 < g y := by
    have hdist := hδ hy_dist
    rw [Real.dist_eq] at hdist
    have habs := (abs_lt.mp hdist).1
    simp only [ε] at habs; linarith
  obtain ⟨w, hwS, hy_lt_w⟩ := exists_lt_of_lt_csSup hS_ne hy_lt_E
  rcases hwS with ⟨R', rfl⟩
  have hscale_mem : Real.sqrt (4 / 3) * (laplace R'.P (4 / 3) + laplace R'.Q (4 / 3)) ∈ S := by
    refine ⟨rayPairScale R' (by norm_num : (0 : ℝ) < 4 / 3), ?_⟩
    change _ = laplace (fun x => R'.P (x / (4 / 3)) / Real.sqrt (4 / 3)) 1 +
        laplace (fun x => R'.Q (x / (4 / 3)) / Real.sqrt (4 / 3)) 1
    rw [laplace_scale R'.P (by norm_num), laplace_scale R'.Q (by norm_num)]; ring
  have hscale_le : Real.sqrt (4 / 3) * (laplace R'.P (4 / 3) + laplace R'.Q (4 / 3)) ≤ E :=
    le_csSup hS_bdd hscale_mem
  have hprod_le : laplace R'.P (4 / 3) * laplace R'.Q (4 / 3) ≤ (3 / 4) * Z := by
    have hsum_nn : 0 ≤ laplace R'.P (4 / 3) + laplace R'.Q (4 / 3) :=
      add_nonneg (laplace_nonneg R'.hP_nonneg _) (laplace_nonneg R'.hQ_nonneg _)
    have hsq1 : (4 / 3 : ℝ) * (laplace R'.P (4 / 3) + laplace R'.Q (4 / 3)) ^ 2 ≤ E ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hsum_nn) hscale_le 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    have hamgm : 4 * (laplace R'.P (4 / 3) * laplace R'.Q (4 / 3)) ≤
        (laplace R'.P (4 / 3) + laplace R'.Q (4 / 3)) ^ 2 := by
      nlinarith [sq_nonneg (laplace R'.P (4 / 3) - laplace R'.Q (4 / 3))]
    simp only [Z]; nlinarith
  have hI4 : rayI R' ^ 4 ≤ (9 / 512 : ℝ) * Z ^ 3 := by
    have h1 := rayI_pow_four_le R'
    have hnn : 0 ≤ laplace R'.P (4 / 3) * laplace R'.Q (4 / 3) :=
      mul_nonneg (laplace_nonneg R'.hP_nonneg _) (laplace_nonneg R'.hQ_nonneg _)
    have hpow : (laplace R'.P (4 / 3) * laplace R'.Q (4 / 3)) ^ 3 ≤ ((3 / 4) * Z) ^ 3 :=
      pow_le_pow_left₀ hnn hprod_le 3
    calc rayI R' ^ 4
        ≤ (4 / 3) * (1 / 2) ^ 5 * (laplace R'.P (4 / 3) * laplace R'.Q (4 / 3)) ^ 3 := h1
      _ ≤ (4 / 3) * (1 / 2) ^ 5 * ((3 / 4) * Z) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (9 / 512 : ℝ) * Z ^ 3 := by ring
  have hI_ge : y ^ 2 / 2 - 1 ≤ rayI R' := by
    have hsq := laplace_sq_add_sq_le R'
    have hsum_sq : (laplace R'.P 1 + laplace R'.Q 1) ^ 2 ≤ 2 * (laplace R'.P 1 ^ 2 + laplace R'.Q 1 ^ 2) := by
      nlinarith [sq_nonneg (laplace R'.P 1 - laplace R'.Q 1)]
    have hy2 : y ^ 2 ≤ (laplace R'.P 1 + laplace R'.Q 1) ^ 2 := by nlinarith
    linarith
  have hcontra : g y ≤ rayI R' ^ 4 := pow_le_pow_left₀ (le_of_lt hy_sq) hI_ge 4
  linarith

private lemma density_laplace_sum_le (D : NormDensity) {m : Nat} (hm : 1 ≤ m) :
    laplace (Set.indicator (Set.Ioo 0 ((2 * Real.pi * (m : ℝ)) / 4))
        (fun x => D.h (-1 / 4 + x / (2 * Real.pi * (m : ℝ))) / Real.sqrt (D.Ω * (2 * Real.pi * (m : ℝ))))) 1 +
    laplace (Set.indicator (Set.Ioo 0 ((2 * Real.pi * (m : ℝ)) / 4))
        (fun x => D.h (1 / 4 - x / (2 * Real.pi * (m : ℝ))) / Real.sqrt (D.Ω * (2 * Real.pi * (m : ℝ))))) 1 ≤
      158558 / 100000 := by
  let s : ℝ := 2 * Real.pi * (m : ℝ)
  have hs : 0 < s := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [s]; positivity
  have hOm : 0 < D.Ω := lt_of_lt_of_le zero_lt_one D.Omega_ge_one
  let c : ℝ := Real.sqrt (D.Ω * s)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hOm hs)
  have hc_sq : c ^ 2 = D.Ω * s := Real.sq_sqrt (le_of_lt (mul_pos hOm hs))
  let P : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (-1 / 4 + x / s) / c)
  let Q : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (1 / 4 - x / s) / c)
  have hP_meas : Measurable P :=
    ((D.hh_meas.comp (measurable_const.add (measurable_id.div_const s))).div_const c).indicator measurableSet_Ioo
  have hQ_meas : Measurable Q :=
    ((D.hh_meas.comp (measurable_const.sub (measurable_id.div_const s))).div_const c).indicator measurableSet_Ioo
  have hP_nonneg : ∀ x, 0 ≤ P x := fun x => Set.indicator_nonneg (fun _ _ => div_nonneg (D.hh0 _) (le_of_lt hc)) x
  have hQ_nonneg : ∀ x, 0 ≤ Q x := fun x => Set.indicator_nonneg (fun _ _ => div_nonneg (D.hh0 _) (le_of_lt hc)) x
  have hP_supp : ∀ x, x ≤ 0 → P x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => not_lt_of_ge hx h.1) _
  have hQ_supp : ∀ x, x ≤ 0 → Q x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => not_lt_of_ge hx h.1) _
  have hP_int : Integrable P := by
    have h1 : Integrable (fun u : ℝ => D.h (-1 / 4 + u)) := D.hh_int.comp_add_left (-1 / 4)
    exact ((integrable_comp_div_pos h1 hs).div_const c).indicator measurableSet_Ioo
  have hQ_int : Integrable Q := by
    have h1 : Integrable (fun u : ℝ => D.h (1 / 4 - u)) := D.hh_int.comp_sub_left (1 / 4)
    exact ((integrable_comp_div_pos h1 hs).div_const c).indicator measurableSet_Ioo
  have hP_l2 : MemLp P 2 := by
    have h1 : MemLp (fun u : ℝ => D.h (-1 / 4 + u)) 2 :=
      D.hh_l2.comp_measurePreserving (measurePreserving_add_left volume (-1 / 4))
    have h2 : MemLp (fun x : ℝ => D.h (-1 / 4 + x / s) / c) 2 := by
      convert (memLp_two_comp_div_pos (D.hh_meas.comp (measurable_const.add measurable_id)) h1 hs).const_mul c⁻¹ using 1
      ext x; simp [div_eq_inv_mul]
    exact h2.indicator measurableSet_Ioo
  have hQ_l2 : MemLp Q 2 := by
    have h1 : MemLp (fun u : ℝ => D.h (1 / 4 - u)) 2 :=
      D.hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume (1 / 4))
    have h2 : MemLp (fun x : ℝ => D.h (1 / 4 - x / s) / c) 2 := by
      convert (memLp_two_comp_div_pos (D.hh_meas.comp (measurable_const.sub measurable_id)) h1 hs).const_mul c⁻¹ using 1
      ext x; simp [div_eq_inv_mul]
    exact h2.indicator measurableSet_Ioo
  have hU : ∀ t, conv P t ≤ 1 := by
    intro t
    by_cases ht : 0 < t ∧ t < s / 2
    · let τ : ℝ := -1 / 2 + t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hts0 : 0 < t / s := div_pos ht.1 hs
        have hts1 : t / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        dsimp only [τ]; exact ⟨by linarith, by linarith⟩
      have hdom : Integrable (fun x : ℝ => (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s))) := by
        have h1 : Integrable (fun u : ℝ => D.h (τ - (-1 / 4 + u)) * D.h (-1 / 4 + u)) :=
          (conv_integrable_mul D.hh_l2 τ).comp_add_left (-1 / 4)
        exact (integrable_comp_div_pos h1 hs).const_mul _
      have hle : conv P t ≤ ∫ x, (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s)) := by
        refine integral_mono (conv_integrable_mul hP_l2 t) hdom fun x => ?_
        have harg : τ - (-1 / 4 + x / s) = -1 / 4 + (t - x) / s := by dsimp only [τ]; rw [sub_div]; ring
        rw [harg]
        by_cases hx : x ∈ Set.Ioo 0 (s / 4) ∧ t - x ∈ Set.Ioo 0 (s / 4)
        · simp only [P, Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2]
          have hceq : D.h (-1 / 4 + (t - x) / s) / c * (D.h (-1 / 4 + x / s) / c) =
              (1 / (D.Ω * s)) * (D.h (-1 / 4 + (t - x) / s) * D.h (-1 / 4 + x / s)) := by
            rw [← hc_sq]; field_simp [ne_of_gt hc]
          exact le_of_eq hceq
        · have hz : P (t - x) * P x = 0 := by
            by_cases h1 : x ∈ Set.Ioo 0 (s / 4)
            · have h2 : t - x ∉ Set.Ioo 0 (s / 4) := fun h => hx ⟨h1, h⟩
              simp [P, Set.indicator_of_notMem h2]
            · simp [P, Set.indicator_of_notMem h1]
          rw [hz]; exact mul_nonneg (by positivity) (mul_nonneg (D.hh0 _) (D.hh0 _))
      have hval : (∫ x, (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s))) =
          conv D.h τ / D.Ω := by
        rw [integral_const_mul,
            integral_comp_div_pos (fun u => D.h (τ - (-1 / 4 + u)) * D.h (-1 / 4 + u)) hs,
            integral_add_left_eq_self (fun u => D.h (τ - u) * D.h u) (-1 / 4)]
        unfold conv; field_simp [ne_of_gt hOm, ne_of_gt hs]
      rw [hval] at hle
      exact le_trans hle ((div_le_one hOm).mpr (D.hΩ_bdd τ hτ))
    · have hz : ∀ x, P (t - x) * P x = 0 := by
        intro x
        by_cases hx : x ∈ Set.Ioo 0 (s / 4)
        · have htx : t - x ∉ Set.Ioo 0 (s / 4) := by
            intro htx; exact ht ⟨by linarith [hx.1, htx.1], by linarith [hx.2, htx.2]⟩
          simp [P, Set.indicator_of_notMem htx]
        · simp [P, Set.indicator_of_notMem hx]
      simp [conv, hz]
  have hV : ∀ t, conv Q t ≤ 1 := by
    intro t
    by_cases ht : 0 < t ∧ t < s / 2
    · let τ : ℝ := 1 / 2 - t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hts0 : 0 < t / s := div_pos ht.1 hs
        have hts1 : t / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        dsimp only [τ]; exact ⟨by linarith, by linarith⟩
      have hdom : Integrable (fun x : ℝ => (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s))) := by
        have h1 : Integrable (fun u : ℝ => D.h (τ - (1 / 4 - u)) * D.h (1 / 4 - u)) :=
          (conv_integrable_mul D.hh_l2 τ).comp_sub_left (1 / 4)
        exact (integrable_comp_div_pos h1 hs).const_mul _
      have hle : conv Q t ≤ ∫ x, (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s)) := by
        refine integral_mono (conv_integrable_mul hQ_l2 t) hdom fun x => ?_
        have harg : τ - (1 / 4 - x / s) = 1 / 4 - (t - x) / s := by dsimp only [τ]; rw [sub_div]; ring
        rw [harg]
        by_cases hx : x ∈ Set.Ioo 0 (s / 4) ∧ t - x ∈ Set.Ioo 0 (s / 4)
        · simp only [Q, Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2]
          have hceq : D.h (1 / 4 - (t - x) / s) / c * (D.h (1 / 4 - x / s) / c) =
              (1 / (D.Ω * s)) * (D.h (1 / 4 - (t - x) / s) * D.h (1 / 4 - x / s)) := by
            rw [← hc_sq]; field_simp [ne_of_gt hc]
          exact le_of_eq hceq
        · have hz : Q (t - x) * Q x = 0 := by
            by_cases h1 : x ∈ Set.Ioo 0 (s / 4)
            · have h2 : t - x ∉ Set.Ioo 0 (s / 4) := fun h => hx ⟨h1, h⟩
              simp [Q, Set.indicator_of_notMem h2]
            · simp [Q, Set.indicator_of_notMem h1]
          rw [hz]; exact mul_nonneg (by positivity) (mul_nonneg (D.hh0 _) (D.hh0 _))
      have hval : (∫ x, (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s))) =
          conv D.h τ / D.Ω := by
        rw [integral_const_mul,
            integral_comp_div_pos (fun u => D.h (τ - (1 / 4 - u)) * D.h (1 / 4 - u)) hs,
            integral_sub_left_eq_self (fun u => D.h (τ - u) * D.h u) volume (1 / 4)]
        unfold conv; field_simp [ne_of_gt hOm, ne_of_gt hs]
      rw [hval] at hle
      exact le_trans hle ((div_le_one hOm).mpr (D.hΩ_bdd τ hτ))
    · have hz : ∀ x, Q (t - x) * Q x = 0 := by
        intro x
        by_cases hx : x ∈ Set.Ioo 0 (s / 4)
        · have htx : t - x ∉ Set.Ioo 0 (s / 4) := by
            intro htx; exact ht ⟨by linarith [hx.1, htx.1], by linarith [hx.2, htx.2]⟩
          simp [Q, Set.indicator_of_notMem htx]
        · simp [Q, Set.indicator_of_notMem hx]
      simp [conv, hz]
  have hH : ∀ t, xcorr P Q t ≤ 1 / 2 := by
    intro t
    by_cases ht : -(s / 4) < t ∧ t < s / 4
    · let τ : ℝ := t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have h1 : -(1 / 4 : ℝ) < τ := (lt_div_iff₀ hs).mpr (by linarith [ht.1])
        have h2 : τ < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        exact ⟨by linarith, by linarith⟩
      let S1 : Set ℝ := Set.Ioo (-1 / 4) 0 ∩ (fun u => τ - u) ⁻¹' Set.Ioo 0 (1 / 4)
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_const.sub measurable_id))
      let f1 : ℝ → ℝ := Set.indicator S1 (fun u => D.h (τ - u) * D.h u)
      have hf1_int : Integrable f1 := (conv_integrable_mul D.hh_l2 τ).indicator hS1_meas
      have hf2_int : Integrable (fun u => f1 (τ - u)) := hf1_int.comp_sub_left τ
      have hpt_PQ : (fun y : ℝ => P y * Q (y - t)) =
          fun y => (1 / (D.Ω * s)) * f1 (-1 / 4 + y / s) := by
        ext y
        have harg : 1 / 4 - (y - t) / s = τ - (-1 / 4 + y / s) := by dsimp only [τ]; rw [sub_div]; ring
        have hmem1 : y ∈ Set.Ioo 0 (s / 4) ↔ -1 / 4 + y / s ∈ Set.Ioo (-1 / 4) 0 := by
          constructor
          · rintro ⟨h1, h2⟩
            have hlt : y / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
            exact ⟨by linarith [div_pos h1 hs], by linarith⟩
          · rintro ⟨h1, h2⟩
            have hy0 : 0 < y / s := by linarith
            have hy1 : y / s < 1 / 4 := by linarith
            have hy2 : y < 1 / 4 * s := (div_lt_iff₀ hs).mp hy1
            exact ⟨(div_pos_iff_of_pos_right hs).mp hy0, by linarith⟩
        have hmem2 : y - t ∈ Set.Ioo 0 (s / 4) ↔ τ - (-1 / 4 + y / s) ∈ Set.Ioo 0 (1 / 4) := by
          rw [← harg]
          constructor
          · rintro ⟨h1, h2⟩
            have hlt : (y - t) / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
            exact ⟨by linarith, by linarith [div_pos h1 hs]⟩
          · rintro ⟨h1, h2⟩
            have hyt0 : 0 < (y - t) / s := by linarith
            have hyt1 : (y - t) / s < 1 / 4 := by linarith
            have hyt2 : y - t < 1 / 4 * s := (div_lt_iff₀ hs).mp hyt1
            exact ⟨(div_pos_iff_of_pos_right hs).mp hyt0, by linarith⟩
        by_cases h1 : y ∈ Set.Ioo 0 (s / 4) ∧ y - t ∈ Set.Ioo 0 (s / 4)
        · have hS : -1 / 4 + y / s ∈ S1 := ⟨hmem1.mp h1.1, hmem2.mp h1.2⟩
          simp only [P, Q, f1, Set.indicator_of_mem h1.1, Set.indicator_of_mem h1.2, Set.indicator_of_mem hS]
          rw [harg, ← hc_sq]; field_simp [ne_of_gt hc]
        · have hS : -1 / 4 + y / s ∉ S1 := fun h => h1 ⟨hmem1.mpr h.1, hmem2.mpr h.2⟩
          have hz : P y * Q (y - t) = 0 := by
            by_cases hy : y ∈ Set.Ioo 0 (s / 4)
            · have hyt : y - t ∉ Set.Ioo 0 (s / 4) := fun h => h1 ⟨hy, h⟩
              simp [P, Q, Set.indicator_of_notMem hyt]
            · simp [P, Q, Set.indicator_of_notMem hy]
          simp [hz, f1, Set.indicator_of_notMem hS]
      have hxcorr_eq : xcorr P Q t = (1 / D.Ω) * ∫ u, f1 u := by
        unfold xcorr
        rw [hpt_PQ, integral_const_mul, integral_comp_div_pos (fun u => f1 (-1 / 4 + u)) hs,
            integral_add_left_eq_self f1 (-1 / 4)]
        field_simp [ne_of_gt hOm, ne_of_gt hs]
      have hsum_le : ∀ u : ℝ, f1 u + f1 (τ - u) ≤ D.h (τ - u) * D.h u := by
        intro u
        by_cases hu1 : u ∈ S1
        · have hu2 : τ - u ∉ S1 := by
            intro h2
            have hlt : τ - u < 0 := h2.1.2
            have hgt : 0 < τ - u := hu1.2.1
            linarith
          simp only [f1, Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2, add_zero, le_rfl]
        · by_cases hu2 : τ - u ∈ S1
          · simp only [f1, Set.indicator_of_notMem hu1, Set.indicator_of_mem hu2, zero_add, sub_sub_cancel,
              mul_comm, le_rfl]
          · simp only [f1, Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu2, add_zero]
            exact mul_nonneg (D.hh0 _) (D.hh0 _)
      have h2int : 2 * ∫ u, f1 u ≤ D.Ω := by
        have hswap : (∫ u, f1 (τ - u)) = ∫ u, f1 u := integral_sub_left_eq_self f1 volume τ
        have hsum_int : Integrable (fun u => f1 u + f1 (τ - u)) := hf1_int.add hf2_int
        have hmono := integral_mono hsum_int (conv_integrable_mul D.hh_l2 τ) hsum_le
        rw [integral_add hf1_int hf2_int, hswap] at hmono
        have hconv : (∫ x, D.h (τ - x) * D.h x) = conv D.h τ := rfl
        exact le_trans (by linarith) (D.hΩ_bdd τ hτ)
      rw [hxcorr_eq]
      rw [one_div_mul_eq_div, div_le_iff₀ hOm]
      linarith
    · have hz : ∀ y, P y * Q (y - t) = 0 := by
        intro y
        by_cases hy : y ∈ Set.Ioo 0 (s / 4)
        · have hyt : y - t ∉ Set.Ioo 0 (s / 4) := by
            intro hyt; exact ht ⟨by linarith [hy.1, hyt.2], by linarith [hy.2, hyt.1]⟩
          simp [P, Q, Set.indicator_of_notMem hyt]
        · simp [P, Q, Set.indicator_of_notMem hy]
      simp [xcorr, hz]
  exact rayPair_sum_le_158558 ⟨P, Q, hP_meas, hQ_meas, hP_nonneg, hQ_nonneg, hP_supp, hQ_supp,
    hP_int, hQ_int, hP_l2, hQ_l2, hU, hV, hH⟩

theorem endpoint_integral_sq_le_158558 {D : NormDensity} {m : Nat} (hm : 1 ≤ m) :
    (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ^ 2 ≤
      (158558 / 100000 : ℝ) ^ 2 * D.Ω / (2 * Real.pi * (m : ℝ)) := by
  let s : ℝ := 2 * Real.pi * (m : ℝ)
  have hs : 0 < s := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [s]; positivity
  have hOm : 0 < D.Ω := lt_of_lt_of_le zero_lt_one D.Omega_ge_one
  let c : ℝ := Real.sqrt (D.Ω * s)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hOm hs)
  have hc_sq : c ^ 2 = D.Ω * s := Real.sq_sqrt (le_of_lt (mul_pos hOm hs))
  let P : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (-1 / 4 + x / s) / c)
  let Q : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (1 / 4 - x / s) / c)
  let gL : ℝ → ℝ := Set.indicator (Set.Ioo (-1 / 4) 0) (fun u => Real.exp (-s * (1 / 4 + u)) * D.h u)
  let gR : ℝ → ℝ := Set.indicator (Set.Ioo 0 (1 / 4)) (fun u => Real.exp (-s * (1 / 4 - u)) * D.h u)
  have hlapP : laplace P 1 = (s / c) * ∫ u, gL u := by
    unfold laplace
    have hpt : (fun x : ℝ => P x * Real.exp (-1 * x)) =
        fun x => (1 / c) * gL (-1 / 4 + x / s) := by
      ext x
      have hmem : x ∈ Set.Ioo 0 (s / 4) ↔ -1 / 4 + x / s ∈ Set.Ioo (-1 / 4) 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : x / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
          exact ⟨by linarith [div_pos h1 hs], by linarith⟩
        · rintro ⟨h1, h2⟩
          have hx0 : 0 < x / s := by linarith
          have hx1 : x / s < 1 / 4 := by linarith
          have hx2 : x < 1 / 4 * s := (div_lt_iff₀ hs).mp hx1
          exact ⟨(div_pos_iff_of_pos_right hs).mp hx0, by linarith⟩
      by_cases hx : x ∈ Set.Ioo 0 (s / 4)
      · simp only [P, gL, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
        have harg : -s * (1 / 4 + (-1 / 4 + x / s)) = -1 * x := by field_simp [ne_of_gt hs]; ring
        rw [harg]; ring
      · simp only [P, gL, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx),
          zero_mul, mul_zero]
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => gL (-1 / 4 + u)) hs,
        integral_add_left_eq_self gL (-1 / 4)]
    ring
  have hlapQ : laplace Q 1 = (s / c) * ∫ u, gR u := by
    unfold laplace
    have hpt : (fun x : ℝ => Q x * Real.exp (-1 * x)) =
        fun x => (1 / c) * gR (1 / 4 - x / s) := by
      ext x
      have hmem : x ∈ Set.Ioo 0 (s / 4) ↔ 1 / 4 - x / s ∈ Set.Ioo 0 (1 / 4) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : x / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
          exact ⟨by linarith, by linarith [div_pos h1 hs]⟩
        · rintro ⟨h1, h2⟩
          have hx0 : 0 < x / s := by linarith
          have hx1 : x / s < 1 / 4 := by linarith
          have hx2 : x < 1 / 4 * s := (div_lt_iff₀ hs).mp hx1
          exact ⟨(div_pos_iff_of_pos_right hs).mp hx0, by linarith⟩
      by_cases hx : x ∈ Set.Ioo 0 (s / 4)
      · simp only [Q, gR, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
        have harg : -s * (1 / 4 - (1 / 4 - x / s)) = -1 * x := by field_simp [ne_of_gt hs]; ring
        rw [harg]; ring
      · simp only [Q, gR, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx),
          zero_mul, mul_zero]
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => gR (1 / 4 - u)) hs,
        integral_sub_left_eq_self gR volume (1 / 4)]
    ring
  have hint_lhs : Integrable (fun x => (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) := by
    refine (D.hh_int.const_mul ((2 : ℝ) ^ m)).mono'
      (((by fun_prop : Continuous fun x => (1 - Real.cos (2 * Real.pi * x)) ^ m).measurable).mul
        D.hh_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hc1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x))
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) m) (D.hh0 x))]
    have hpow : (1 - Real.cos (2 * Real.pi * x)) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith) m
    exact mul_le_mul_of_nonneg_right hpow (D.hh0 x)
  have hint_gL : Integrable gL := by
    refine D.hh_int.mono'
      (((by fun_prop : Continuous fun u => Real.exp (-s * (1 / 4 + u))).measurable.mul D.hh_meas).indicator
        measurableSet_Ioo).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioo (-1 / 4) 0
    · simp only [gL, Set.indicator_of_mem hu]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (D.hh0 u))]
      have he : Real.exp (-s * (1 / 4 + u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      calc Real.exp (-s * (1 / 4 + u)) * D.h u ≤ 1 * D.h u := mul_le_mul_of_nonneg_right he (D.hh0 u)
        _ = D.h u := one_mul _
    · simp only [gL, Set.indicator_of_notMem hu, norm_zero, D.hh0 u]
  have hint_gR : Integrable gR := by
    refine D.hh_int.mono'
      (((by fun_prop : Continuous fun u => Real.exp (-s * (1 / 4 - u))).measurable.mul D.hh_meas).indicator
        measurableSet_Ioo).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioo 0 (1 / 4)
    · simp only [gR, Set.indicator_of_mem hu]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (D.hh0 u))]
      have he : Real.exp (-s * (1 / 4 - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
      calc Real.exp (-s * (1 / 4 - u)) * D.h u ≤ 1 * D.h u := mul_le_mul_of_nonneg_right he (D.hh0 u)
        _ = D.h u := one_mul _
    · simp only [gR, Set.indicator_of_notMem hu, norm_zero, D.hh0 u]
  have hae : ∀ᵐ u ∂volume, (1 - Real.cos (2 * Real.pi * u)) ^ m * D.h u ≤ gL u + gR u := by
    have hfin : volume ({(-1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hcomp : ∀ᵐ u ∂volume, u ∉ ({(-1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)} : Set ℝ) := by
      rw [ae_iff]
      convert hfin using 2
      ext u; simp [or_iff_not_imp_left]
    filter_upwards [hcomp] with u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    rcases hu with ⟨hne1, hne2, hne3⟩
    by_cases h1 : 1 / 4 < |u|
    · rw [D.hh_supp u h1, mul_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (D.hh0 _)) u)
        (Set.indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (D.hh0 _)) u)
    · have habs : |u| ≤ 1 / 4 := not_lt.mp h1
      have hlu := (abs_le.mp habs).1
      have hru := (abs_le.mp habs).2
      rcases lt_or_gt_of_ne hne2 with hneg | hpos
      · have hmemL : u ∈ Set.Ioo (-1 / 4) 0 := ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne1), hneg⟩
        have hnotR : u ∉ Set.Ioo 0 (1 / 4) := fun h => not_lt_of_gt hneg h.1
        simp only [gL, gR, Set.indicator_of_mem hmemL, Set.indicator_of_notMem hnotR, add_zero]
        have ht0 : 0 ≤ 2 * Real.pi * (1 / 4 + u) := by nlinarith [Real.pi_pos, hmemL.1]
        have ht1 : 2 * Real.pi * (1 / 4 + u) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hmemL.2]
        have hcs : Real.cos (2 * Real.pi * u) = Real.sin (2 * Real.pi * (1 / 4 + u)) := by
          rw [show 2 * Real.pi * (1 / 4 + u) = Real.pi / 2 - 2 * Real.pi * (-u) by ring,
              Real.sin_pi_div_two_sub, mul_neg, Real.cos_neg]
        have h1e : 1 - Real.cos (2 * Real.pi * u) ≤ Real.exp (-(2 * Real.pi * (1 / 4 + u))) := by
          rw [hcs]; exact one_sub_sin_le_exp_neg ht0 ht1
        have hpow : (1 - Real.cos (2 * Real.pi * u)) ^ m ≤ Real.exp (-s * (1 / 4 + u)) := by
          calc (1 - Real.cos (2 * Real.pi * u)) ^ m
              ≤ (Real.exp (-(2 * Real.pi * (1 / 4 + u)))) ^ m :=
                pow_le_pow_left₀ (by linarith [Real.cos_le_one (2 * Real.pi * u)]) h1e m
            _ = Real.exp ((m : ℝ) * (-(2 * Real.pi * (1 / 4 + u)))) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp (-s * (1 / 4 + u)) := by dsimp only [s]; congr 1; ring
        exact mul_le_mul_of_nonneg_right hpow (D.hh0 u)
      · have hmemR : u ∈ Set.Ioo 0 (1 / 4) := ⟨hpos, lt_of_le_of_ne hru hne3⟩
        have hnotL : u ∉ Set.Ioo (-1 / 4) 0 := fun h => not_lt_of_gt hpos h.2
        simp only [gL, gR, Set.indicator_of_notMem hnotL, Set.indicator_of_mem hmemR, zero_add]
        have ht0 : 0 ≤ 2 * Real.pi * (1 / 4 - u) := by nlinarith [Real.pi_pos, hmemR.2]
        have ht1 : 2 * Real.pi * (1 / 4 - u) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hmemR.1]
        have hcs : Real.cos (2 * Real.pi * u) = Real.sin (2 * Real.pi * (1 / 4 - u)) := by
          rw [show 2 * Real.pi * (1 / 4 - u) = Real.pi / 2 - 2 * Real.pi * u by ring,
              Real.sin_pi_div_two_sub]
        have h1e : 1 - Real.cos (2 * Real.pi * u) ≤ Real.exp (-(2 * Real.pi * (1 / 4 - u))) := by
          rw [hcs]; exact one_sub_sin_le_exp_neg ht0 ht1
        have hpow : (1 - Real.cos (2 * Real.pi * u)) ^ m ≤ Real.exp (-s * (1 / 4 - u)) := by
          calc (1 - Real.cos (2 * Real.pi * u)) ^ m
              ≤ (Real.exp (-(2 * Real.pi * (1 / 4 - u)))) ^ m :=
                pow_le_pow_left₀ (by linarith [Real.cos_le_one (2 * Real.pi * u)]) h1e m
            _ = Real.exp ((m : ℝ) * (-(2 * Real.pi * (1 / 4 - u)))) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp (-s * (1 / 4 - u)) := by dsimp only [s]; congr 1; ring
        exact mul_le_mul_of_nonneg_right hpow (D.hh0 u)
  have hmono : (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ≤
      (c / s) * (laplace P 1 + laplace Q 1) := by
    have hLR_int : Integrable (fun u => gL u + gR u) := hint_gL.add hint_gR
    have h1 := integral_mono_ae hint_lhs hLR_int hae
    rw [integral_add hint_gL hint_gR] at h1
    have h2 : (∫ u, gL u) + (∫ u, gR u) = (c / s) * (laplace P 1 + laplace Q 1) := by
      rw [hlapP, hlapQ]
      field_simp [ne_of_gt hc, ne_of_gt hs]
    linarith
  have hsum_le : laplace P 1 + laplace Q 1 ≤ 158558 / 100000 := density_laplace_sum_le D hm
  have hbound : (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ≤
      (c / s) * (158558 / 100000) :=
    le_trans hmono (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt hc) (le_of_lt hs)))
  have hnn : 0 ≤ ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x)]) m) (D.hh0 x)
  calc (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ^ 2
      ≤ ((c / s) * (158558 / 100000)) ^ 2 := pow_le_pow_left₀ hnn hbound 2
    _ = (158558 / 100000 : ℝ) ^ 2 * (c ^ 2 / s ^ 2) := by ring
    _ = (158558 / 100000 : ℝ) ^ 2 * D.Ω / (2 * Real.pi * (m : ℝ)) := by
        rw [hc_sq]; dsimp only [s]; field_simp [ne_of_gt hs]

end C1aLower.A1.M345
