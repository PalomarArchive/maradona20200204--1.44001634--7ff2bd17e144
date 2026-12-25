/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345VarVal
public import C1aLowerBound.A1.M345EndpointData
public import C1aLowerBound.A1.M345EndpointBound

/-!
# Soundness of Half-Arc Endpoint Minorants & Exact Fejér–Riesz Checker (`M345Endpoint`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open MeasureTheory Set Real C1aLower C1aLower.A1.SineSDPMath

private lemma one_sub_sin_le_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    1 - Real.sin t ≤ Real.exp (-t) := by
  let g : ℝ → ℝ := fun u => Real.exp u * (1 - Real.sin u)
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := by
    exact (Real.continuous_exp.mul (continuous_const.sub Real.continuous_sin)).continuousOn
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

private lemma half_arc_sq_le {D : NormDensity} {m : Nat} (hm : 1 ≤ m) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {hsub : ℝ → ℝ} (hm_sub : Measurable hsub) (h0_sub : ∀ x, 0 ≤ hsub x)
    (hle_sub : ∀ x, hsub x ≤ D.h x) :
    (∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4)) * hsub x) ^ 2 ≤
      D.Ω / (2 * Real.pi * (m : ℝ)) := by
  have hsupp_sub : ∀ x, 1 / 4 < |x| → hsub x = 0 := fun x hx =>
    le_antisymm (le_trans (hle_sub x) (by rw [D.hh_supp x hx])) (h0_sub x)
  have hint_sub : Integrable hsub :=
    D.hh_int.mono' hm_sub.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h0_sub x)]; exact hle_sub x)
  have hl2_sub : MemLp hsub 2 :=
    D.hh_l2.mono' hm_sub.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h0_sub x)]; exact hle_sub x)
  let z : ℂ := ((s * (m : ℝ) : ℝ) : ℂ) * Complex.I
  have hF := integral_conv_exp_eq_F_sq hm_sub h0_sub hsupp_sub hl2_sub hint_sub z
  have harg : ∀ u : ℝ, -2 * Real.pi * Complex.I * z * (u : ℂ) =
      ((2 * Real.pi * (m : ℝ) * (s * u) : ℝ) : ℂ) := by
    intro u; simp only [z]; push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-2 * (Real.pi : ℂ) * (s : ℂ) * (m : ℂ) * (u : ℂ)) * hI
  have hF_re : (F_fun hsub z).re = ∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x := by
    unfold F_fun
    have hpt : (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * (hsub x : ℂ)) =
        fun x : ℝ => (RCLike.ofReal (Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x) : ℂ) := by
      ext x; rw [harg x, ← Complex.ofReal_exp, ← Complex.ofReal_mul]; rfl
    rw [hpt, integral_ofReal]; simp
  have hF_im : (F_fun hsub z).im = 0 := by
    unfold F_fun
    have hpt : (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * (hsub x : ℂ)) =
        fun x : ℝ => (RCLike.ofReal (Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x) : ℂ) := by
      ext x; rw [harg x, ← Complex.ofReal_exp, ← Complex.ofReal_mul]; rfl
    rw [hpt, integral_ofReal]; simp
  have hlhs_re : (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * z * (t : ℂ)) * (conv hsub t : ℂ)).re =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.exp (2 * Real.pi * (m : ℝ) * (s * t)) * conv hsub t := by
    have hpt : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * z * (t : ℂ)) * (conv hsub t : ℂ)) =
        fun t : ℝ => ((Real.exp (2 * Real.pi * (m : ℝ) * (s * t)) * conv hsub t : ℝ) : ℂ) := by
      ext t; rw [harg t, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hpt, intervalIntegral.integral_ofReal]; simp
  have hsq_eq : (∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x) ^ 2 =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.exp (2 * Real.pi * (m : ℝ) * (s * t)) * conv hsub t := by
    have hre := congrArg Complex.re hF
    rw [hlhs_re] at hre
    have hsq : (F_fun hsub z ^ 2).re = (F_fun hsub z).re ^ 2 - (F_fun hsub z).im ^ 2 := by
      simp [sq, Complex.mul_re]
    rw [hsq, hF_re, hF_im] at hre; linarith
  have hconv_le : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv hsub t ≤ D.Ω := by
    intro t ht
    have h1 : conv hsub t ≤ conv D.h t := by
      unfold conv
      apply integral_mono
      · exact (hl2_sub.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hl2_sub
      · exact (D.hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul D.hh_l2
      · intro x; exact mul_le_mul (hle_sub (t - x)) (hle_sub x) (h0_sub x) (D.hh0 (t - x))
    exact le_trans h1 (D.hΩ_bdd t ht)
  have hscale_lhs : (∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4)) * hsub x) ^ 2 =
      Real.exp (-Real.pi * (m : ℝ)) *
        (∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x) ^ 2 := by
    have hpt : (fun x => Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4)) * hsub x) =
        fun x => Real.exp (-(Real.pi * (m : ℝ) / 2)) * (Real.exp (2 * Real.pi * (m : ℝ) * (s * x)) * hsub x) := by
      ext x; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hpt, integral_const_mul, mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
  rw [hscale_lhs, hsq_eq, ← intervalIntegral.integral_const_mul]
  have hmono : (∫ t in (-1 / 2 : ℝ)..(1 / 2),
        Real.exp (-Real.pi * (m : ℝ)) * (Real.exp (2 * Real.pi * (m : ℝ) * (s * t)) * conv hsub t)) ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2)) * D.Ω := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · have hc : IntervalIntegrable (fun t => conv hsub t) volume (-1 / 2 : ℝ) (1 / 2) :=
        (conv_integrable hm_sub h0_sub hint_sub).intervalIntegrable
      have he : Continuous (fun t : ℝ => Real.exp (-Real.pi * (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * (s * t))) := by
        fun_prop
      simpa [mul_assoc, mul_comm, mul_left_comm] using hc.continuousOn_mul he.continuousOn
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2)) * D.Ω).intervalIntegrable _ _
    · intro t ht
      have hexp : Real.exp (-Real.pi * (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * (s * t)) =
          Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, hexp]
      exact mul_le_mul_of_nonneg_left (hconv_le t ht) (Real.exp_nonneg _)
  refine le_trans hmono ?_
  rw [intervalIntegral.integral_mul_const]
  have hm_pos : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
  have hOm0 : 0 ≤ D.Ω := le_trans zero_le_one D.Omega_ge_one
  have hint_exp : (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2))) ≤
      1 / (2 * Real.pi * (m : ℝ)) := by
    let a : ℝ := 2 * Real.pi * (m : ℝ) * s
    have ha : a ≠ 0 := by rcases hs with rfl | rfl <;> positivity
    have hF' : ∀ t, HasDerivAt (fun u => Real.exp (2 * Real.pi * (m : ℝ) * (s * u - 1 / 2)) / a)
        (Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2))) t := by
      intro t
      have h1 : HasDerivAt (fun u => 2 * Real.pi * (m : ℝ) * (s * u - 1 / 2)) a t := by
        simpa [a] using ((hasDerivAt_id t).const_mul s |>.sub_const (1 / 2 : ℝ)).const_mul (2 * Real.pi * (m : ℝ))
      convert (h1.exp).div_const a using 1; field_simp [ha]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF' t)
      ((by fun_prop : Continuous fun t => Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2))).intervalIntegrable _ _)]
    rcases hs with rfl | rfl
    · have htop : 2 * Real.pi * (m : ℝ) * (1 * (1 / 2 : ℝ) - 1 / 2) = 0 := by ring
      have hbot : 2 * Real.pi * (m : ℝ) * (1 * (-1 / 2 : ℝ) - 1 / 2) = -(2 * Real.pi * (m : ℝ)) := by ring
      rw [htop, hbot, Real.exp_zero]
      have he0 : 0 ≤ Real.exp (-(2 * Real.pi * (m : ℝ))) := Real.exp_nonneg _
      have ha_eq : a = 2 * Real.pi * (m : ℝ) := by simp [a]
      rw [ha_eq, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
    · have htop : 2 * Real.pi * (m : ℝ) * ((-1) * (1 / 2 : ℝ) - 1 / 2) = -(2 * Real.pi * (m : ℝ)) := by ring
      have hbot : 2 * Real.pi * (m : ℝ) * ((-1) * (-1 / 2 : ℝ) - 1 / 2) = 0 := by ring
      rw [htop, hbot, Real.exp_zero]
      have he0 : 0 ≤ Real.exp (-(2 * Real.pi * (m : ℝ))) := Real.exp_nonneg _
      have ha_eq : a = -(2 * Real.pi * (m : ℝ)) := by simp [a]
      rw [ha_eq, ← sub_div, div_neg, ← neg_div, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  calc (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.exp (2 * Real.pi * (m : ℝ) * (s * t - 1 / 2))) * D.Ω
      ≤ (1 / (2 * Real.pi * (m : ℝ))) * D.Ω := mul_le_mul_of_nonneg_right hint_exp hOm0
    _ = D.Ω / (2 * Real.pi * (m : ℝ)) := by ring

lemma endpoint_integral_sq_le {D : NormDensity} {m : Nat} (hm : 1 ≤ m) :
    (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) ^ 2 ≤
      2 * D.Ω / (Real.pi * (m : ℝ)) := by
  let hp : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) D.h
  let hn : ℝ → ℝ := Set.indicator (Set.Iio (0 : ℝ)) D.h
  have hm_p : Measurable hp := D.hh_meas.indicator measurableSet_Ici
  have hm_n : Measurable hn := D.hh_meas.indicator measurableSet_Iio
  have h0_p : ∀ x, 0 ≤ hp x := fun x => Set.indicator_nonneg (fun y _ => D.hh0 y) x
  have h0_n : ∀ x, 0 ≤ hn x := fun x => Set.indicator_nonneg (fun y _ => D.hh0 y) x
  have hle_p : ∀ x, hp x ≤ D.h x := fun x => by unfold hp; by_cases hx : 0 ≤ x <;> simp [hx, D.hh0 x]
  have hle_n : ∀ x, hn x ≤ D.h x := fun x => by unfold hn; by_cases hx : x < 0 <;> simp [hx, D.hh0 x]
  have hsum_h : ∀ x, D.h x = hp x + hn x := by
    intro x; by_cases hx : 0 ≤ x
    · simp [hp, hn, hx, not_lt.mpr hx]
    · simp [hp, hn, hx, lt_of_not_ge hx]
  have hint_sub : ∀ (hsub : ℝ → ℝ), Measurable hsub → (∀ x, 0 ≤ hsub x) → (∀ x, hsub x ≤ D.h x) →
      Integrable (fun x => (1 - Real.cos (2 * Real.pi * x)) ^ m * hsub x) := by
    intro hsub hm0 h0 hle
    have hcont : Continuous (fun x => (1 - Real.cos (2 * Real.pi * x)) ^ m) := by fun_prop
    have hbd : ∀ x, |(1 - Real.cos (2 * Real.pi * x)) ^ m| ≤ (2 : ℝ) ^ m := by
      intro x
      have hc := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x))
      rw [abs_of_nonneg (pow_nonneg (by linarith) m)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) m
    refine (D.hh_int.const_mul ((2 : ℝ) ^ m)).mono' (hcont.measurable.mul hm0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_mul (hbd x) (hle x) (h0 x) (by positivity)
  have hint_exp : ∀ (s : ℝ) (hsub : ℝ → ℝ), Measurable hsub → (∀ x, 0 ≤ hsub x) → (∀ x, hsub x ≤ D.h x) →
      Integrable (fun x => Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4)) * hsub x) := by
    intro s hsub hm0 h0 hle
    have hcont : Continuous (fun x => Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4))) := by fun_prop
    let B : ℝ := Real.exp (2 * Real.pi * (m : ℝ) * (|s| * (1 / 4) + 1 / 4))
    refine (D.hh_int.const_mul B).mono' (hcont.measurable.mul hm0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : 1 / 4 < |x|
    · have h0x : hsub x = 0 := le_antisymm (le_trans (hle x) (by rw [D.hh_supp x hx])) (h0 x)
      rw [h0x, mul_zero, norm_zero]; exact mul_nonneg (Real.exp_nonneg _) (D.hh0 x)
    · push Not at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (h0 x)]
      have hexp : Real.exp (2 * Real.pi * (m : ℝ) * (s * x - 1 / 4)) ≤ B := by
        apply Real.exp_le_exp.mpr
        have h1 : s * x ≤ |s| * (1 / 4) := by
          calc s * x ≤ |s * x| := le_abs_self _
            _ = |s| * |x| := abs_mul s x
            _ ≤ |s| * (1 / 4) := mul_le_mul_of_nonneg_left hx (abs_nonneg s)
        have h2 : (0 : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by positivity
        nlinarith
      exact mul_le_mul hexp (hle x) (h0 x) (Real.exp_nonneg _)
  have hbound_pos : (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hp x) ≤
      ∫ x, Real.exp (2 * Real.pi * (m : ℝ) * (1 * x - 1 / 4)) * hp x := by
    apply integral_mono (hint_sub hp hm_p h0_p hle_p) (hint_exp 1 hp hm_p h0_p hle_p)
    intro x
    by_cases hxp : 0 ≤ x ∧ x ≤ 1 / 4
    · have ht0 : 0 ≤ 2 * Real.pi * (1 / 4 - x) := by nlinarith [Real.pi_pos]
      have ht1 : 2 * Real.pi * (1 / 4 - x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hcs : Real.cos (2 * Real.pi * x) = Real.sin (2 * Real.pi * (1 / 4 - x)) := by
        rw [show 2 * Real.pi * (1 / 4 - x) = Real.pi / 2 - 2 * Real.pi * x by ring, Real.sin_pi_div_two_sub]
      have h1 : 1 - Real.cos (2 * Real.pi * x) ≤ Real.exp (-(2 * Real.pi * (1 / 4 - x))) := by
        rw [hcs]; exact one_sub_sin_le_exp_neg ht0 ht1
      have hpow : (1 - Real.cos (2 * Real.pi * x)) ^ m ≤ Real.exp (2 * Real.pi * (m : ℝ) * (1 * x - 1 / 4)) := by
        calc (1 - Real.cos (2 * Real.pi * x)) ^ m
            ≤ (Real.exp (-(2 * Real.pi * (1 / 4 - x)))) ^ m :=
              pow_le_pow_left₀ (by linarith [Real.cos_le_one (2 * Real.pi * x)]) h1 m
          _ = Real.exp ((m : ℝ) * (-(2 * Real.pi * (1 / 4 - x)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (2 * Real.pi * (m : ℝ) * (1 * x - 1 / 4)) := by congr 1; ring
      exact mul_le_mul_of_nonneg_right hpow (h0_p x)
    · have h0x : hp x = 0 := by
        by_cases hx0 : 0 ≤ x
        · have hx1 : 1 / 4 < x := by linarith [not_and.mp hxp hx0]
          have habs : 1 / 4 < |x| := by rw [abs_of_nonneg hx0]; exact hx1
          exact le_antisymm (le_trans (hle_p x) (by rw [D.hh_supp x habs])) (h0_p x)
        · simp [hp, hx0]
      simp [h0x]
  have hbound_neg : (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hn x) ≤
      ∫ x, Real.exp (2 * Real.pi * (m : ℝ) * ((-1) * x - 1 / 4)) * hn x := by
    apply integral_mono (hint_sub hn hm_n h0_n hle_n) (hint_exp (-1) hn hm_n h0_n hle_n)
    intro x
    by_cases hxn : -1 / 4 ≤ x ∧ x < 0
    · have ht0 : 0 ≤ 2 * Real.pi * (1 / 4 + x) := by nlinarith [Real.pi_pos]
      have ht1 : 2 * Real.pi * (1 / 4 + x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hcs : Real.cos (2 * Real.pi * x) = Real.sin (2 * Real.pi * (1 / 4 + x)) := by
        rw [show 2 * Real.pi * (1 / 4 + x) = Real.pi / 2 - 2 * Real.pi * (-x) by ring,
          Real.sin_pi_div_two_sub, mul_neg, Real.cos_neg]
      have h1 : 1 - Real.cos (2 * Real.pi * x) ≤ Real.exp (-(2 * Real.pi * (1 / 4 + x))) := by
        rw [hcs]; exact one_sub_sin_le_exp_neg ht0 ht1
      have hpow : (1 - Real.cos (2 * Real.pi * x)) ^ m ≤ Real.exp (2 * Real.pi * (m : ℝ) * ((-1) * x - 1 / 4)) := by
        calc (1 - Real.cos (2 * Real.pi * x)) ^ m
            ≤ (Real.exp (-(2 * Real.pi * (1 / 4 + x)))) ^ m :=
              pow_le_pow_left₀ (by linarith [Real.cos_le_one (2 * Real.pi * x)]) h1 m
          _ = Real.exp ((m : ℝ) * (-(2 * Real.pi * (1 / 4 + x)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (2 * Real.pi * (m : ℝ) * ((-1) * x - 1 / 4)) := by congr 1; ring
      exact mul_le_mul_of_nonneg_right hpow (h0_n x)
    · have h0x : hn x = 0 := by
        by_cases hx0 : x < 0
        · have hx1 : x < -1 / 4 := by by_contra h; exact hxn ⟨by linarith, hx0⟩
          have habs : 1 / 4 < |x| := by rw [abs_of_neg hx0]; linarith
          exact le_antisymm (le_trans (hle_n x) (by rw [D.hh_supp x habs])) (h0_n x)
        · simp [hn, hx0]
      simp [h0x]
  have hsplit : (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * D.h x) =
      (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hp x) +
      (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hn x) := by
    rw [← integral_add (hint_sub hp hm_p h0_p hle_p) (hint_sub hn hm_n h0_n hle_n)]
    congr 1; ext x; rw [hsum_h x]; ring
  have hnn_p : 0 ≤ ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hp x :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x)]) m) (h0_p x)
  have hnn_n : 0 ≤ ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hn x :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * x)]) m) (h0_n x)
  have hsq_p := le_trans (pow_le_pow_left₀ hnn_p hbound_pos 2) (half_arc_sq_le hm (Or.inl rfl) hm_p h0_p hle_p)
  have hsq_n := le_trans (pow_le_pow_left₀ hnn_n hbound_neg 2) (half_arc_sq_le hm (Or.inr rfl) hm_n h0_n hle_n)
  rw [hsplit]
  have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
  calc ((∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hp x) +
        (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hn x)) ^ 2
      ≤ 2 * ((∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hp x) ^ 2 +
             (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ m * hn x) ^ 2) := hab _ _
    _ ≤ 2 * (D.Ω / (2 * Real.pi * (m : ℝ)) + D.Ω / (2 * Real.pi * (m : ℝ))) := by linarith
    _ = 2 * D.Ω / (Real.pi * (m : ℝ)) := by ring

noncomputable def evalCosPolyGo : Nat → List Int → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: cs, φ => (c : ℝ) * Real.cos ((k : ℝ) * φ) + evalCosPolyGo (k + 1) cs φ

noncomputable def evalCosPoly (cs : List Int) (φ : ℝ) : ℝ :=
  evalCosPolyGo 0 cs φ

private lemma evalCosPolyGo_add (φ : ℝ) : ∀ (k : Nat) (a b : List Int),
    evalCosPolyGo k (polyAdd a b) φ = evalCosPolyGo k a φ + evalCosPolyGo k b φ
  | _, [], [] => by simp [polyAdd, evalCosPolyGo]
  | _, x :: xs, [] => by simp [polyAdd, evalCosPolyGo]
  | _, [], y :: ys => by simp [polyAdd, evalCosPolyGo]
  | k, x :: xs, y :: ys => by
      simp only [polyAdd, evalCosPolyGo, Int.cast_add, evalCosPolyGo_add φ (k + 1) xs ys]; ring

private lemma evalCosPolyGo_sub (φ : ℝ) : ∀ (k : Nat) (a b : List Int),
    evalCosPolyGo k (polySub a b) φ = evalCosPolyGo k a φ - evalCosPolyGo k b φ
  | _, [], [] => by simp [polySub, evalCosPolyGo]
  | _, x :: xs, [] => by simp [polySub, evalCosPolyGo]
  | k, [], y :: ys => by
      simp only [polySub, evalCosPolyGo, Int.cast_neg, evalCosPolyGo_sub φ (k + 1) [] ys]; ring
  | k, x :: xs, y :: ys => by
      simp only [polySub, evalCosPolyGo, Int.cast_sub, evalCosPolyGo_sub φ (k + 1) xs ys]; ring

private lemma evalCosPolyGo_scale (s : Int) (φ : ℝ) : ∀ (k : Nat) (a : List Int),
    evalCosPolyGo k (polyScale s a) φ = (s : ℝ) * evalCosPolyGo k a φ
  | _, [] => by simp [polyScale, evalCosPolyGo]
  | k, x :: xs => by
      simp only [polyScale, evalCosPolyGo, Int.cast_mul, evalCosPolyGo_scale s φ (k + 1) xs]; ring

private lemma cos_mul_cos_two (k : Nat) (φ : ℝ) :
    2 * Real.cos ((k : ℝ) * φ) * Real.cos φ =
      Real.cos (((k + 1 : Nat) : ℝ) * φ) + Real.cos ((((k : Int) - 1).natAbs : ℝ) * φ) := by
  have h1 := Real.cos_add ((k : ℝ) * φ) φ
  have h2 := Real.cos_sub ((k : ℝ) * φ) φ
  cases k with
  | zero => simp; ring
  | succ m =>
      have ha : (((m + 1 + 1 : Nat) : ℝ) * φ) = ((m + 1 : Nat) : ℝ) * φ + φ := by push_cast; ring
      have hb : ((((m + 1 : Nat) : Int) - 1).natAbs : ℝ) * φ = ((m + 1 : Nat) : ℝ) * φ - φ := by
        have : (((m + 1 : Nat) : Int) - 1).natAbs = m := by omega
        rw [this]; push_cast; ring
      rw [ha, hb, h1, h2]; ring

private lemma evalCosPoly_cosMulLinear (sgn : Int) (a : List Int) (φ : ℝ) :
    evalCosPoly (cosMulLinear sgn a) φ = 2 * (1 + (sgn : ℝ) * Real.cos φ) * evalCosPoly a φ := by
  have hgo : ∀ (k : Nat) (prev : Int) (xs : List Int),
      evalCosPolyGo (k + 1) (cosMulLinear.go sgn prev xs) φ +
        (if xs = [] then 0 else (sgn : ℝ) * ((xs.headD 0 : Int) : ℝ) * Real.cos ((k : ℝ) * φ)) =
        (sgn : ℝ) * (prev : ℝ) * Real.cos (((k + 1 : Nat) : ℝ) * φ) +
        2 * (1 + (sgn : ℝ) * Real.cos φ) * evalCosPolyGo (k + 1) xs φ := by
    intro k prev xs
    induction xs generalizing k prev with
    | nil => simp [cosMulLinear.go, evalCosPolyGo]
    | cons x rs ih =>
        cases rs with
        | nil =>
            simp only [cosMulLinear.go, evalCosPolyGo, List.cons_ne_nil, ↓reduceIte, List.headD_cons,
              Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_zero]
            have hc := cos_mul_cos_two (k + 1) φ
            have hnat : (((k + 1 : Nat) : Int) - 1).natAbs = k := by omega
            rw [hnat] at hc
            linear_combination -(sgn : ℝ) * (x : ℝ) * hc
        | cons y zs =>
            simp only [cosMulLinear.go, evalCosPolyGo, List.cons_ne_nil, ↓reduceIte, List.headD_cons,
              Int.cast_add, Int.cast_mul, Int.cast_ofNat]
            have hrec := ih (k + 1) x
            simp only [List.cons_ne_nil, ↓reduceIte, List.headD_cons, evalCosPolyGo] at hrec
            have hc := cos_mul_cos_two (k + 1) φ
            have hnat : (((k + 1 : Nat) : Int) - 1).natAbs = k := by omega
            rw [hnat] at hc
            linear_combination hrec - (sgn : ℝ) * (x : ℝ) * hc
  cases a with
  | nil => simp [cosMulLinear, evalCosPoly, evalCosPolyGo]
  | cons a0 rest =>
      cases rest with
      | nil =>
          simp [cosMulLinear, evalCosPoly, evalCosPolyGo]; ring
      | cons a1 rs =>
          simp only [cosMulLinear, evalCosPoly, evalCosPolyGo, Nat.cast_zero, zero_mul, Real.cos_zero,
            mul_one, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Nat.zero_add, Nat.cast_one, one_mul]
          have hr := hgo 0 (2 * a0) (a1 :: rs)
          simp only [List.cons_ne_nil, ↓reduceIte, List.headD_cons, Nat.cast_zero, zero_mul, Real.cos_zero,
            mul_one, Int.cast_mul, Int.cast_ofNat, Nat.zero_add, Nat.cast_one, one_mul, evalCosPolyGo] at hr
          linear_combination hr

private lemma evalCosPoly_cosPowOneSub (m : Nat) (scale : Int) (φ : ℝ) :
    evalCosPoly (cosPowOneSub m scale) φ = (scale : ℝ) * (2 * (1 - Real.cos φ)) ^ m := by
  have hgo : ∀ k (acc : List Int),
      evalCosPoly (cosPowOneSub.go k acc) φ = evalCosPoly acc φ * (2 * (1 - Real.cos φ)) ^ k := by
    intro k; induction k with
    | zero => intro acc; simp [cosPowOneSub.go]
    | succ k ih =>
        intro acc; simp only [cosPowOneSub.go, ih, evalCosPoly_cosMulLinear, Int.cast_neg, Int.cast_one]
        ring
  unfold cosPowOneSub; rw [hgo m [scale]]
  simp [evalCosPoly, evalCosPolyGo]

private lemma evalCosPoly_subChebPhiLoop (x φ : ℝ) (hφ : Real.cos φ = 2 * Real.cos (2 * Real.pi * x) - 1) :
    ∀ (j : Nat) (sh : Int) (cs v0 v1 acc : List Int),
      (∀ k, k < cs.length → sh % ((1 : Nat) <<< k : Nat) = 0) →
      evalCosPoly v0 φ = (2 : ℝ) ^ j * Real.cos (2 * Real.pi * (j : ℝ) * x) →
      evalCosPoly v1 φ = (2 : ℝ) ^ (j + 1) * Real.cos (2 * Real.pi * ((j + 1 : Nat) : ℝ) * x) →
      evalCosPoly (subChebPhiLoop sh cs v0 v1 acc) φ =
        evalCosPoly acc φ -
        (sh : ℝ) * (2 : ℝ) ^ j *
          ∑ i ∈ Finset.range cs.length, ((cs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * ((j + i : Nat) : ℝ) * x)
  | _, _, [], _, _, acc, _, _, _ => by simp [subChebPhiLoop]
  | j, sh, cj :: cs, v0, v1, acc, hdiv, hv0, hv1 => by
      simp only [subChebPhiLoop, List.length_cons, Finset.sum_range_succ']
      have hdiv' : ∀ k, k < cs.length → (sh / 2) % ((1 : Nat) <<< k : Nat) = 0 := by
        intro k hk
        have h1 := hdiv (k + 1) (by simp; omega)
        have hsh2 : sh % 2 = 0 := by
          have h2 := hdiv 1 (by simp; omega)
          simpa using h2
        have hpow : (((1 : Nat) <<< (k + 1) : Nat) : Int) = 2 * (((1 : Nat) <<< k : Nat) : Int) := by
          simp [Nat.shiftLeft_eq]; ring
        rw [hpow] at h1
        have hmul : (2 : Int) * (sh / 2) = sh := by omega
        have hdvd : (2 * (((1 : Nat) <<< k : Nat) : Int)) ∣ sh := Int.dvd_of_emod_eq_zero h1
        rcases hdvd with ⟨q, hq⟩
        have hq' : sh / 2 = (((1 : Nat) <<< k : Nat) : Int) * q := by linarith
        rw [hq']; exact Int.mul_emod_right _ _
      have hv2 : evalCosPoly (polySub (cosMulLinear 1 v1) (polyScale 4 v0)) φ =
          (2 : ℝ) ^ (j + 2) * Real.cos (2 * Real.pi * ((j + 2 : Nat) : ℝ) * x) := by
        unfold evalCosPoly; rw [evalCosPolyGo_sub, evalCosPolyGo_scale]
        change evalCosPoly (cosMulLinear 1 v1) φ - (4 : ℝ) * evalCosPoly v0 φ = _
        rw [evalCosPoly_cosMulLinear, hv1, hv0, hφ]
        have hadd := Real.cos_add (2 * Real.pi * ((j + 1 : Nat) : ℝ) * x) (2 * Real.pi * x)
        have hsub := Real.cos_sub (2 * Real.pi * ((j + 1 : Nat) : ℝ) * x) (2 * Real.pi * x)
        have ha : 2 * Real.pi * ((j + 1 : Nat) : ℝ) * x + 2 * Real.pi * x =
            2 * Real.pi * ((j + 2 : Nat) : ℝ) * x := by push_cast; ring
        have hb : 2 * Real.pi * ((j + 1 : Nat) : ℝ) * x - 2 * Real.pi * x =
            2 * Real.pi * (j : ℝ) * x := by push_cast; ring
        rw [ha] at hadd; rw [hb] at hsub
        simp only [Int.cast_one]
        linear_combination -(2 : ℝ) ^ (j + 2) * (hadd + hsub)
      have hacc' : evalCosPoly (if cj == 0 then acc else polySub acc (polyScale (cj * sh) v0)) φ =
          evalCosPoly acc φ - (cj : ℝ) * (sh : ℝ) * evalCosPoly v0 φ := by
        by_cases h0 : cj == 0
        · simp only [h0, ↓reduceIte]; simp only [beq_iff_eq] at h0; subst h0; simp
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          unfold evalCosPoly; rw [evalCosPolyGo_sub, evalCosPolyGo_scale]; push_cast; ring
      rw [evalCosPoly_subChebPhiLoop x φ hφ (j + 1) (sh / 2) cs v1 _ _ hdiv' hv1 hv2, hacc', hv0]
      have hsum_eq : ∑ i ∈ Finset.range cs.length,
            ((cs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * ((j + 1 + i : Nat) : ℝ) * x) =
          ∑ i ∈ Finset.range cs.length,
            (((cj :: cs).getD (i + 1) 0 : Int) : ℝ) * Real.cos (2 * Real.pi * ((j + (i + 1) : Nat) : ℝ) * x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [List.getD, show j + 1 + i = j + (i + 1) by omega]
      rw [hsum_eq]
      cases cs with
      | nil => simp [List.getD]; ring
      | cons _ _ =>
          have hsh2 : sh % 2 = 0 := by
            have h2 := hdiv 1 (by simp)
            simpa using h2
          have hsh_cast : ((sh / 2 : Int) : ℝ) * 2 = (sh : ℝ) := by
            have : (2 : Int) * (sh / 2) = sh := by omega
            have h' : ((2 * (sh / 2) : Int) : ℝ) = (sh : ℝ) := by exact_mod_cast this
            push_cast at h'; linarith
          simp only [List.getD_cons_zero, Nat.add_zero]
          have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
          rw [hpow]; linear_combination
            -(2 : ℝ) ^ j * (∑ i ∈ Finset.range (_ + 1),
              (((cj :: _ :: _).getD (i + 1) 0 : Int) : ℝ) * Real.cos (2 * Real.pi * ((j + (i + 1) : Nat) : ℝ) * x)) * hsh_cast

private lemma evalCosPoly_realAutocorrCos_nonneg (p : List Int) (φ : ℝ) :
    0 ≤ evalCosPoly (realAutocorrCos p) φ := by
  let S_re : ℝ := ∑ k ∈ Finset.range p.length, ((p.getD k 0 : Int) : ℝ) * Real.cos ((k : ℝ) * φ)
  let S_im : ℝ := ∑ k ∈ Finset.range p.length, ((p.getD k 0 : Int) : ℝ) * Real.sin ((k : ℝ) * φ)
  suffices h : evalCosPoly (realAutocorrCos p) φ = S_re ^ 2 + S_im ^ 2 by rw [h]; positivity
  have hdot : ∀ (u v : List Int), (dotList u v : ℝ) =
      ∑ k ∈ Finset.range (min u.length v.length), ((u.getD k 0 : Int) : ℝ) * ((v.getD k 0 : Int) : ℝ) := by
    intro u; induction u with
    | nil => intro v; simp [dotList]
    | cons a as ih =>
        intro v; cases v with
        | nil => simp [dotList]
        | cons b bs =>
            have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by simp
            rw [hmin, Finset.sum_range_succ']
            simp only [dotList, Int.cast_add, Int.cast_mul, List.getD_cons_zero, List.getD_cons_succ, ih bs]; ring
  have hloop : ∀ (d : Nat) (xs : List Int), xs = p.drop d →
      evalCosPolyGo d (realAutocorrLoop p xs) φ =
      ∑ t ∈ Finset.range (p.length - d),
        (∑ k ∈ Finset.range (p.length - (d + t)),
          ((p.getD k 0 : Int) : ℝ) * ((p.getD (k + (d + t)) 0 : Int) : ℝ)) * Real.cos (((d + t : Nat) : ℝ) * φ) := by
    intro d xs hxs
    induction xs generalizing d with
    | nil =>
        have hlen : p.length ≤ d := by
          have := congrArg List.length hxs; simp at this; omega
        simp [realAutocorrLoop, evalCosPolyGo, show p.length - d = 0 by omega]
    | cons x rs ih =>
        have hdlt : d < p.length := by
          have := congrArg List.length hxs; simp at this; omega
        have hrs : rs = p.drop (d + 1) := by
          have h1 := congrArg List.tail hxs; simpa [List.tail_drop] using h1
        have hsub_len : p.length - d = (p.length - (d + 1)) + 1 := by omega
        simp only [realAutocorrLoop, evalCosPolyGo, ih (d + 1) hrs]
        rw [hsub_len, Finset.sum_range_succ']
        have hmin : min p.length (x :: rs).length = p.length - d := by
          have hlen_x : (x :: rs).length = p.length - d := by rw [hxs, List.length_drop]
          rw [hlen_x]; omega
        rw [hdot p (x :: rs), hmin]
        simp only [Nat.add_zero]
        have h1 : (∑ k ∈ Finset.range (p.length - d), ((p.getD k 0 : Int) : ℝ) * (((x :: rs).getD k 0 : Int) : ℝ)) =
            ∑ k ∈ Finset.range (p.length - d), ((p.getD k 0 : Int) : ℝ) * ((p.getD (k + d) 0 : Int) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hxs]; simp [List.getD, add_comm]
        have h2 : ∑ t ∈ Finset.range (p.length - (d + 1)),
              (∑ k ∈ Finset.range (p.length - (d + 1 + t)),
                ((p.getD k 0 : Int) : ℝ) * ((p.getD (k + (d + 1 + t)) 0 : Int) : ℝ)) * Real.cos (((d + 1 + t : Nat) : ℝ) * φ) =
            ∑ t ∈ Finset.range (p.length - (d + 1)),
              (∑ k ∈ Finset.range (p.length - (d + (t + 1))),
                ((p.getD k 0 : Int) : ℝ) * ((p.getD (k + (d + (t + 1))) 0 : Int) : ℝ)) * Real.cos (((d + (t + 1) : Nat) : ℝ) * φ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [show d + 1 + t = d + (t + 1) by omega]
        rw [h1, h2, add_comm]
  have hsq : S_re ^ 2 + S_im ^ 2 =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range p.length,
        ((p.getD i 0 : Int) : ℝ) * ((p.getD j 0 : Int) : ℝ) * Real.cos (((j : ℝ) - (i : ℝ)) * φ) := by
    simp only [S_re, S_im, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc := Real.cos_sub ((j : ℝ) * φ) ((i : ℝ) * φ)
    rw [show (j : ℝ) * φ - (i : ℝ) * φ = ((j : ℝ) - (i : ℝ)) * φ by ring] at hc
    rw [hc]; ring
  cases p with
  | nil => simp [realAutocorrCos, realAutocorrLoop, evalCosPoly, evalCosPolyGo, S_re, S_im]
  | cons p0 ps =>
      have hdrop0 : p0 :: ps = (p0 :: ps).drop 0 := rfl
      have hdrop1 : ps = (p0 :: ps).drop 1 := rfl
      unfold realAutocorrCos evalCosPoly
      simp only [realAutocorrLoop, evalCosPolyGo, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
        evalCosPolyGo_scale, Int.cast_ofNat]
      rw [hloop 1 ps hdrop1, hdot (p0 :: ps) (p0 :: ps), min_self, hsq]
      set n := (p0 :: ps).length
      have hdiag_split : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (((p0 :: ps).getD i 0 : Int) : ℝ) * (((p0 :: ps).getD j 0 : Int) : ℝ) * Real.cos (((j : ℝ) - (i : ℝ)) * φ) =
          (∑ k ∈ Finset.range n, (((p0 :: ps).getD k 0 : Int) : ℝ) * (((p0 :: ps).getD k 0 : Int) : ℝ)) +
          2 * ∑ d ∈ Finset.range (n - 1),
            (∑ k ∈ Finset.range (n - (1 + d)),
              (((p0 :: ps).getD k 0 : Int) : ℝ) * (((p0 :: ps).getD (k + (1 + d)) 0 : Int) : ℝ)) * Real.cos (((1 + d : Nat) : ℝ) * φ) := by
        let f : Nat → Nat → ℝ := fun i j =>
          (((p0 :: ps).getD i 0 : Int) : ℝ) * (((p0 :: ps).getD j 0 : Int) : ℝ) * Real.cos (((j : ℝ) - (i : ℝ)) * φ)
        have hsym : ∀ i j, f j i = f i j := fun i j => by
          simp only [f]; rw [show ((i : ℝ) - (j : ℝ)) * φ = -(((j : ℝ) - (i : ℝ)) * φ) by ring, Real.cos_neg]; ring
        have htri : ∀ m : Nat, (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f i j) =
            (∑ k ∈ Finset.range m, f k k) +
            2 * ∑ d ∈ Finset.range (m - 1), ∑ k ∈ Finset.range (m - (1 + d)), f k (k + (1 + d)) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ]
              have hinner : ∀ i ∈ Finset.range m, (∑ j ∈ Finset.range (m + 1), f i j) =
                  (∑ j ∈ Finset.range m, f i j) + f i m := fun i _ => Finset.sum_range_succ _ _
              rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, Finset.sum_range_succ (f m),
                  Finset.sum_range_succ (fun k => f k k)]
              have hswap : (∑ j ∈ Finset.range m, f m j) = ∑ i ∈ Finset.range m, f i m :=
                Finset.sum_congr rfl fun i _ => hsym i m
              rw [hswap]
              cases m with
              | zero => simp
              | succ m' =>
                  have hshift : (∑ d ∈ Finset.range (m' + 1), ∑ k ∈ Finset.range (m' + 2 - (1 + d)), f k (k + (1 + d))) =
                      (∑ d ∈ Finset.range m', ∑ k ∈ Finset.range (m' + 1 - (1 + d)), f k (k + (1 + d))) +
                      ∑ i ∈ Finset.range (m' + 1), f i (m' + 1) := by
                    rw [Finset.sum_range_succ]
                    have hsub1 : ∀ d ∈ Finset.range m',
                        (∑ k ∈ Finset.range (m' + 2 - (1 + d)), f k (k + (1 + d))) =
                        (∑ k ∈ Finset.range (m' + 1 - (1 + d)), f k (k + (1 + d))) + f (m' - d) (m' + 1) := by
                      intro d hd; rw [Finset.mem_range] at hd
                      rw [show m' + 2 - (1 + d) = (m' + 1 - (1 + d)) + 1 by omega, Finset.sum_range_succ]
                      rw [show m' + 1 - (1 + d) = m' - d by omega, show m' - d + (1 + d) = m' + 1 by omega]
                    rw [Finset.sum_congr rfl hsub1, Finset.sum_add_distrib]
                    have hlast : (∑ k ∈ Finset.range (m' + 2 - (1 + m')), f k (k + (1 + m'))) = f 0 (m' + 1) := by
                      rw [show m' + 2 - (1 + m') = 1 by omega]; simp [add_comm]
                    rw [hlast]
                    have hrev : (∑ d ∈ Finset.range m', f (m' - d) (m' + 1)) + f 0 (m' + 1) =
                        ∑ i ∈ Finset.range (m' + 1), f i (m' + 1) := by
                      rw [Finset.sum_range_succ']
                      have hbij : (∑ d ∈ Finset.range m', f (m' - d) (m' + 1)) =
                          ∑ i ∈ Finset.range m', f (i + 1) (m' + 1) := by
                        rw [← Finset.sum_range_reflect (fun i => f (i + 1) (m' + 1)) m']
                        refine Finset.sum_congr rfl fun d hd => ?_
                        rw [Finset.mem_range] at hd
                        rw [show m' - 1 - d + 1 = m' - d by omega]
                      rw [hbij]
                    linarith
                  simp only [Nat.add_sub_cancel] at hshift ⊢
                  linarith
        have h := htri n
        simp only [f, sub_self, zero_mul, Real.cos_zero, mul_one] at h
        rw [h]
        congr 2
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring_nf
      rw [hdiag_split]

private lemma evalCosPolyGo_le_absSum (φ : ℝ) : ∀ (k : Nat) (xs : List Int),
    |evalCosPolyGo k xs φ| ≤ (listAbsSum xs : ℝ)
  | _, [] => by simp [evalCosPolyGo, listAbsSum]
  | k, x :: xs => by
      simp only [evalCosPolyGo, listAbsSum, Int.cast_add]
      have h1 := abs_add_le ((x : ℝ) * Real.cos ((k : ℝ) * φ)) (evalCosPolyGo (k + 1) xs φ)
      have h2 : |(x : ℝ) * Real.cos ((k : ℝ) * φ)| ≤ ((x.natAbs : Int) : ℝ) := by
        rw [abs_mul]
        have habs : |(x : ℝ)| = ((x.natAbs : Int) : ℝ) := by
          cases x with
          | ofNat n => simp
          | negSucc n => simp only [Int.cast_negSucc, Int.natAbs_negSucc, abs_neg]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; simp
        rw [habs]
        have hc := Real.abs_cos_le_one ((k : ℝ) * φ)
        have hnn : (0 : ℝ) ≤ ((x.natAbs : Int) : ℝ) := by positivity
        nlinarith
      linarith [evalCosPolyGo_le_absSum φ (k + 1) xs]

private lemma cosL1Nonneg_sound {xs : List Int} (h : cosL1Nonneg xs = true) (φ : ℝ) :
    0 ≤ evalCosPoly xs φ := by
  cases xs with
  | nil => simp [evalCosPoly, evalCosPolyGo]
  | cons d0 rest =>
      simp only [cosL1Nonneg, decide_eq_true_eq] at h
      have hle : (listAbsSum rest : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast h
      have habs := abs_le.mp (evalCosPolyGo_le_absSum φ 1 rest)
      simp only [evalCosPoly, evalCosPolyGo, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      linarith


private lemma checkEndpointSpec_pointwise {ep : EndpointSpec} (h : checkEndpointSpec ep = true)
    {x : ℝ} (hx : |x| ≤ 1 / 4) :
    ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x) ≤
      (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m := by
  unfold checkEndpointSpec at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hlenm⟩, _⟩, _⟩, _⟩, hl1⟩ := h
  have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * x) := by
    have h1 := abs_le.mp hx
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
  let u : ℝ := 2 * Real.cos (2 * Real.pi * x) - 1
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let φ : ℝ := Real.arccos u
  have hφ : Real.cos φ = 2 * Real.cos (2 * Real.pi * x) - 1 := Real.cos_arccos hu.1 hu.2
  have hdiff_nn := cosL1Nonneg_sound hl1 φ
  unfold evalCosPoly at hdiff_nn
  rw [evalCosPolyGo_sub, evalCosPolyGo_scale, evalCosPolyGo_scale] at hdiff_nn
  have hac_nn := evalCosPoly_realAutocorrCos_nonneg ep.pFR φ
  have hsh4_pos : (0 : ℝ) < ((((1 : Nat) <<< (2 * ep.m) : Nat) : Int) : ℝ) := by
    simp [Nat.shiftLeft_eq]
  have hsc_pos : (0 : ℝ) < (BSCALE2 : ℝ) := by norm_num [BSCALE2]
  have hex_nn : 0 ≤ evalCosPoly (exactPhiCosCoeffs ep.m BSCALE2 ep.coeffs) φ := by
    change 0 ≤ evalCosPolyGo 0 (exactPhiCosCoeffs ep.m BSCALE2 ep.coeffs) φ
    have h1 : (0 : ℝ) ≤ ((((1 : Nat) <<< (2 * ep.m) : Nat) : Int) : ℝ) * evalCosPolyGo 0 (realAutocorrCos ep.pFR) φ :=
      mul_nonneg (le_of_lt hsh4_pos) hac_nn
    nlinarith
  have hdiv : ∀ k, k < ep.coeffs.length → (((1 : Nat) <<< (2 * ep.m) : Nat) : Int) % (((1 : Nat) <<< k : Nat) : Int) = 0 := by
    intro k hk
    have hk2m : k ≤ 2 * ep.m := by omega
    have hmul : ((1 : Nat) <<< (2 * ep.m)) = ((1 : Nat) <<< k) * ((1 : Nat) <<< (2 * ep.m - k)) := by
      simp only [Nat.shiftLeft_eq, one_mul, ← pow_add, show k + (2 * ep.m - k) = 2 * ep.m by omega]
    rw [hmul]; push_cast; exact Int.mul_emod_right _ _
  have hv0 : evalCosPoly [1] φ = (2 : ℝ) ^ 0 * Real.cos (2 * Real.pi * ((0 : Nat) : ℝ) * x) := by
    simp [evalCosPoly, evalCosPolyGo]
  have hv1 : evalCosPoly [1, 1] φ = (2 : ℝ) ^ (0 + 1) * Real.cos (2 * Real.pi * ((0 + 1 : Nat) : ℝ) * x) := by
    simp only [evalCosPoly, evalCosPolyGo, Int.cast_one, Nat.cast_zero, zero_mul, Real.cos_zero,
      mul_one, Nat.cast_one, one_mul, add_zero, zero_add, pow_one, hφ]
    ring
  have hex_eq : evalCosPoly (exactPhiCosCoeffs ep.m BSCALE2 ep.coeffs) φ =
      (4 : ℝ) ^ ep.m * ((BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m -
        ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) := by
    unfold exactPhiCosCoeffs
    rw [evalCosPoly_subChebPhiLoop x φ hφ 0 _ ep.coeffs [1] [1, 1] _ hdiv hv0 hv1,
      evalCosPoly_cosPowOneSub, hφ]
    have hpow4 : ((((1 : Nat) <<< (2 * ep.m) : Nat) : Int) : ℝ) = (4 : ℝ) ^ ep.m := by
      simp only [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
      rw [pow_mul]; norm_num
    have hpow2 : (2 * (1 - (2 * Real.cos (2 * Real.pi * x) - 1))) ^ ep.m =
        (4 : ℝ) ^ ep.m * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow4, hpow2]; simp only [pow_zero, mul_one, zero_add]; ring
  rw [hex_eq] at hex_nn
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ ep.m := by positivity
  nlinarith

lemma checkEndpointSpec_integral_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {ep : EndpointSpec} (h : checkEndpointSpec ep = true) :
    0 ≤ (ep.R : ℝ) - (BSCALE2 : ℝ) *
      ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i := by
  have hchk := h
  unfold checkEndpointSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hm, _⟩, _⟩, hRpos⟩, hRineq⟩, _⟩ := hchk
  have hint_c : Integrable (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
      ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) := by
    have hpt : (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
        ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
        fun x => ∑ i ∈ Finset.range ep.coeffs.length,
          ((ep.coeffs.getD i 0 : Int) : ℝ) * (D.h x * Real.cos (2 * Real.pi * (i : ℝ) * x)) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpt]
    exact integrable_finsetSum _ fun i _ => (D.h_mul_cos_integrable i).const_mul _
  have hint_m : Integrable (fun x => (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) := by
    have hcont : Continuous (fun x => (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m) := by fun_prop
    refine (D.hh_int.const_mul ((BSCALE2 : ℝ) * (2 : ℝ) ^ ep.m)).mono'
      (hcont.measurable.mul D.hh_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hc := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.hh0 x), abs_mul,
      abs_of_nonneg (by norm_num [BSCALE2] : (0 : ℝ) ≤ (BSCALE2 : ℝ)),
      abs_of_nonneg (pow_nonneg (by linarith) ep.m)]
    have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - Real.cos (2 * Real.pi * x))
      (by linarith : 1 - Real.cos (2 * Real.pi * x) ≤ 2) ep.m
    have hsc : (0 : ℝ) ≤ (BSCALE2 : ℝ) := by norm_num [BSCALE2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hsc) (D.hh0 x)
  have hmono : (∫ x, (∑ i ∈ Finset.range ep.coeffs.length,
      ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) ≤
      ∫ x, (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x := by
    apply integral_mono hint_c hint_m
    intro x
    by_cases hx : |x| ≤ 1 / 4
    · exact mul_le_mul_of_nonneg_right (checkEndpointSpec_pointwise h hx) (D.hh0 x)
    · push Not at hx; simp [D.hh_supp x hx]
  have hlhs_eq : (∫ x, (∑ i ∈ Finset.range ep.coeffs.length,
      ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
      ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i := by
    have hpt : (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
        ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
        fun x => ∑ i ∈ Finset.range ep.coeffs.length,
          ((ep.coeffs.getD i 0 : Int) : ℝ) * (D.h x * Real.cos (2 * Real.pi * (i : ℝ) * x)) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpt, integral_finsetSum _ fun i _ => (D.h_mul_cos_integrable i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; rfl
  have hrhs_eq : (∫ x, (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) =
      (BSCALE2 : ℝ) * ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x := by
    have hpt : (fun x => (BSCALE2 : ℝ) * (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) =
        fun x => (BSCALE2 : ℝ) * ((1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) := by ext x; ring
    rw [hpt, integral_const_mul]
  rw [hlhs_eq, hrhs_eq] at hmono
  have hsq := endpoint_integral_sq_le_158558 (D := D) hm
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hm_pos : (0 : ℝ) < (ep.m : ℝ) := by exact_mod_cast (by omega : 0 < ep.m)
  have hR_pos : (0 : ℝ) < (ep.R : ℝ) := by exact_mod_cast hRpos
  have hR_real : (158558 : ℝ) ^ 2 * 144 * (BSCALE2 : ℝ) ^ 4 ≤
      (100000 : ℝ) ^ 2 * 2 * 314 * (ep.m : ℝ) * (ep.R : ℝ) ^ 2 := by
    have h1 : ((158558 * 158558 * 144 * BSCALE2 * BSCALE2 * BSCALE2 * BSCALE2 : Int) : ℝ) ≤
        ((100000 * 100000 * 2 * 314 * (ep.m : Int) * ep.R * ep.R : Int) : ℝ) := by exact_mod_cast hRineq
    push_cast at h1; linarith
  have hbd_sq : ((BSCALE2 : ℝ) ^ 2 * ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) ^ 2 ≤ (ep.R : ℝ) ^ 2 := by
    have h1 : (158558 / 100000 : ℝ) ^ 2 * D.Ω / (2 * Real.pi * (ep.m : ℝ)) ≤
        (158558 / 100000 : ℝ) ^ 2 * (144 / 100 : ℝ) / (2 * (314 / 100 : ℝ) * (ep.m : ℝ)) := by
      have hnum : (158558 / 100000 : ℝ) ^ 2 * D.Ω ≤ (158558 / 100000 : ℝ) ^ 2 * (144 / 100 : ℝ) := by
        nlinarith
      have hden1 : (0 : ℝ) < 2 * (314 / 100 : ℝ) * (ep.m : ℝ) := by positivity
      have hden2 : 2 * (314 / 100 : ℝ) * (ep.m : ℝ) ≤ 2 * Real.pi * (ep.m : ℝ) := by nlinarith
      exact div_le_div₀ (by positivity) hnum hden1 hden2
    have h2 : (BSCALE2 : ℝ) ^ 4 * ((158558 / 100000 : ℝ) ^ 2 * (144 / 100 : ℝ) / (2 * (314 / 100 : ℝ) * (ep.m : ℝ))) ≤ (ep.R : ℝ) ^ 2 := by
      have hden : (0 : ℝ) < 2 * (314 / 100 : ℝ) * (ep.m : ℝ) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]; linarith
    calc ((BSCALE2 : ℝ) ^ 2 * ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) ^ 2
        = (BSCALE2 : ℝ) ^ 4 * (∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x) ^ 2 := by ring
      _ ≤ (BSCALE2 : ℝ) ^ 4 * ((158558 / 100000 : ℝ) ^ 2 * D.Ω / (2 * Real.pi * (ep.m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (BSCALE2 : ℝ) ^ 4 * ((158558 / 100000 : ℝ) ^ 2 * (144 / 100 : ℝ) / (2 * (314 / 100 : ℝ) * (ep.m : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (ep.R : ℝ) ^ 2 := h2
  have hbd : (BSCALE2 : ℝ) ^ 2 * ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x ≤ (ep.R : ℝ) := by
    nlinarith [sq_nonneg ((BSCALE2 : ℝ) ^ 2 * ∫ x, (1 - Real.cos (2 * Real.pi * x)) ^ ep.m * D.h x - (ep.R : ℝ))]
  have hsc : (0 : ℝ) ≤ (BSCALE2 : ℝ) := by norm_num [BSCALE2]
  nlinarith

lemma emitEndpointLoop_wf (mult : Int) : ∀ (j : Nat) (cs : List Int) (st : Acc),
    st.WF → (emitEndpointLoop mult j cs st).WF
  | _, [], _, h => h
  | 0, _ :: cs, st, h => emitEndpointLoop_wf mult 1 cs _ (addConst_wf h _)
  | j + 1, cj :: cs, st, h => by
      unfold emitEndpointLoop; apply emitEndpointLoop_wf
      split_ifs; exact h; exact addMono_wf h _ _ _ _ _

lemma emitEndpointLoop_sound (D : NormDensity) (mult : Int) :
    ∀ (j : Nat) (cs : List Int) (st : Acc), st.WF → j + cs.length ≤ 209 →
      evalAcc (varVal D) (emitEndpointLoop mult j cs st) =
        evalAcc (varVal D) st - (mult : ℝ) * (BSCALE2 : ℝ) *
          ∑ i ∈ Finset.range cs.length, ((cs.getD i 0 : Int) : ℝ) * aMom D.h (j + i)
  | _, [], st, _, _ => by simp [emitEndpointLoop]
  | 0, c0 :: cs, st, hwf, hlen => by
      simp only [emitEndpointLoop, List.length_cons, Finset.sum_range_succ']
      rw [emitEndpointLoop_sound D mult 1 cs _ (addConst_wf hwf _) (by simp at hlen ⊢; omega),
        evalAcc_addConst]
      have hsum : ∑ i ∈ Finset.range cs.length, ((cs.getD i 0 : Int) : ℝ) * aMom D.h (1 + i) =
          ∑ i ∈ Finset.range cs.length, (((c0 :: cs).getD (i + 1) 0 : Int) : ℝ) * aMom D.h (0 + (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => by simp [List.getD, add_comm]
      rw [hsum]; simp only [List.getD_cons_zero, Nat.add_zero, D.aMom_zero, mul_one]; push_cast; ring
  | j + 1, cj :: cs, st, hwf, hlen => by
      simp only [emitEndpointLoop, List.length_cons, Finset.sum_range_succ']
      have hwf' : (if cj == 0 then st else addMono st 0 0 0 (fc false (j + 1)) (-(mult * BSCALE2 * cj))).WF := by
        split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      rw [emitEndpointLoop_sound D mult (j + 2) cs _ hwf' (by simp at hlen ⊢; omega)]
      have hstep : evalAcc (varVal D) (if cj == 0 then st else addMono st 0 0 0 (fc false (j + 1)) (-(mult * BSCALE2 * cj))) =
          evalAcc (varVal D) st - (mult : ℝ) * (BSCALE2 : ℝ) * ((cj : ℝ) * aMom D.h (j + 1)) := by
        by_cases h0 : cj == 0
        · simp only [h0, ↓reduceIte]; simp only [beq_iff_eq] at h0; subst h0; simp
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have hvf : validFac (fc false (j + 1)) = true := by
            simp only [fc, validFac, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            simp at hlen; omega
          have hvm : validMono4 0 0 0 (fc false (j + 1)) := Or.inl ⟨rfl, rfl, by decide, hvf⟩
          rw [evalAcc_addMono D hwf hvm, facVal_zero, facVal_fc_a D (by omega) (by simp at hlen; omega)]
          push_cast; ring
      rw [hstep]
      have hsum : ∑ i ∈ Finset.range cs.length, ((cs.getD i 0 : Int) : ℝ) * aMom D.h (j + 2 + i) =
          ∑ i ∈ Finset.range cs.length, (((cj :: cs).getD (i + 1) 0 : Int) : ℝ) * aMom D.h (j + 1 + (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => by simp [List.getD, show j + 2 + i = j + 1 + (i + 1) by omega]
      rw [hsum]; simp only [List.getD_cons_zero, Nat.add_zero]; ring

lemma emitEndpoint_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100) {ep : EndpointSpec}
    (hchk : checkEndpointSpec ep = true) (w : Nat) {st : Acc} (hwf : st.WF) :
    (emitEndpoint ep w st).WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitEndpoint ep w st) := by
  unfold emitEndpoint
  split_ifs with hw
  · exact ⟨hwf, le_rfl⟩
  · have hlen : ep.coeffs.length ≤ 209 := by
      unfold checkEndpointSpec at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.1.2
    refine ⟨emitEndpointLoop_wf _ 0 ep.coeffs _ (addConst_wf hwf _), ?_⟩
    rw [emitEndpointLoop_sound D _ 0 ep.coeffs _ (addConst_wf hwf _) (by omega), evalAcc_addConst]
    have hnn := checkEndpointSpec_integral_sound hΩ hchk
    have hmult : (0 : ℝ) ≤ (200 * (w : Int) : ℝ) := by positivity
    have hsum : ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h (0 + i) =
        ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i := by
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hsum]; push_cast; nlinarith

lemma runEndpoints_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100) {eps : List (Nat × Nat)} {st : Acc}
    (h : runEndpoints eps = some st) : st.WF ∧ 0 ≤ evalAcc (varVal D) st := by
  have hgo : ∀ (xs : List (Nat × Nat)) (acc out : Acc), acc.WF → 0 ≤ evalAcc (varVal D) acc →
      foldOpt (fun st (epId, w) => do let spec ← getEpSpec epId; some (emitEndpoint spec w st)) xs acc = some out →
      out.WF ∧ 0 ≤ evalAcc (varVal D) out := by
    intro xs; induction xs with
    | nil => intro acc out hwf hge hEq; simp [foldOpt] at hEq; subst hEq; exact ⟨hwf, hge⟩
    | cons x rest ih =>
        intro acc out hwf hge hEq
        rcases x with ⟨epId, w⟩
        simp only [foldOpt] at hEq
        cases hsp : getEpSpec epId with
        | none => simp [hsp] at hEq
        | some spec =>
            simp only [hsp] at hEq
            obtain ⟨hwf', hle'⟩ := emitEndpoint_sound hΩ (getEpSpec_ok hsp) w hwf
            exact ih _ _ hwf' (le_trans hge hle') hEq
  exact hgo eps (.empty, 0) st empty_acc_wf (by simp [evalAcc, evalTrieGo]) h

end C1aLower.A1.M345
