/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Reduction

/-!
# Analytical Soundness Core for Sine-Moment / Complex-Fourier SDP (`SineSDPMath`)

Proves every analytical relaxation inequality used by `SineSDPCoreV2`:
1. Support & reflection normalization (`supp(h) ⊆ [-1/4, 1/4]`, `∫ h = 1`, `Ω ≤ 2`, `b_1 ≥ 0`).
2. Unweighted Parseval (`1 + 2 ∑_{k=1}^K (a_k^2 + b_k^2)^2 ≤ Ω`).
3. Fejér–Riesz Rank-1 integral inequalities for `T_f`, `T_ν`, and `Ω I - T_g`.
4. Elementary cone/quadratic bounds (`SOC3`, `B_k^(3)`, `M_b`, `C_b - M_b`, cell envelopes, McCormick).
-/

@[expose] public section

namespace C1aLower.A1.SineSDPMath

open MeasureTheory Set Real Complex Finset
open C1aLower.A1

noncomputable def aMom (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, h x * Real.cos (2 * Real.pi * (k : ℝ) * x)

noncomputable def bMom (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, h x * Real.sin (2 * Real.pi * (k : ℝ) * x)

noncomputable def pCell (h : ℝ → ℝ) (d j : ℕ) : ℝ :=
  ∫ x in Set.Icc (-1 / 4 + (j : ℝ) / (2 * (d : ℝ)))
                 (-1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * (d : ℝ))), h x

structure NormDensity where
  h : ℝ → ℝ
  Ω : ℝ
  hh_meas : Measurable h
  hh0 : ∀ x, 0 ≤ h x
  hh_supp : ∀ x, 1 / 4 < |x| → h x = 0
  hh_l2 : MemLp h 2
  hh_int : Integrable h
  hh_one : ∫ x, h x = 1
  hΩ_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ Ω
  hΩ_le2 : Ω ≤ 2
  hb1_nonneg : 0 ≤ bMom h 1

private lemma int_comp_neg (f : ℝ → ℝ) : (∫ x, f (-x)) = ∫ x, f x :=
  (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma conv_reflect (h : ℝ → ℝ) (t : ℝ) :
    conv (fun x => h (-x)) t = conv h (-t) := by
  unfold conv
  have heq : (fun x => h (-(t - x)) * h (-x)) = fun x => h (-t - (-x)) * h (-x) := by
    ext x; congr 2; ring
  rw [heq]
  exact int_comp_neg (fun u => h (-t - u) * h u)

lemma bMom_reflect (h : ℝ → ℝ) (k : ℕ) :
    bMom (fun x => h (-x)) k = -bMom h k := by
  unfold bMom
  have heq : (fun x => h (-x) * Real.sin (2 * Real.pi * (k : ℝ) * x)) =
      fun x => -(h (-x) * Real.sin (2 * Real.pi * (k : ℝ) * (-x))) := by
    ext x; rw [mul_neg, Real.sin_neg]; ring
  rw [heq, integral_neg, int_comp_neg (fun u => h u * Real.sin (2 * Real.pi * (k : ℝ) * u))]

/-- Reduces normalized density lower bound (`0 ≤ M ≤ 2`) to `NormDensity` (with `b_1 ≥ 0` and `Ω ≤ 2`). -/
theorem normDensity_of_normalized {M : ℝ} (hM2 : M ≤ 2)
    (hbound : ∀ D : NormDensity, M ≤ D.Ω)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh0 : ∀ x, 0 ≤ h x)
    (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0) (hh_l2 : MemLp h 2)
    (hh_int : Integrable h) (hh_one : ∫ x, h x = 1)
    {Ω : ℝ} (hΩ_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ Ω) :
    M ≤ Ω := by
  by_cases hΩ2 : Ω ≤ 2
  · by_cases hb1 : 0 ≤ bMom h 1
    · exact hbound ⟨h, Ω, hh_meas, hh0, hh_supp, hh_l2, hh_int, hh_one, hΩ_bdd, hΩ2, hb1⟩
    · let hr : ℝ → ℝ := fun x => h (-x)
      have hrm : Measurable hr := hh_meas.comp measurable_neg
      have hr0 : ∀ x, 0 ≤ hr x := fun x => hh0 (-x)
      have hrs : ∀ x, 1 / 4 < |x| → hr x = 0 := fun x hx => hh_supp (-x) (by simpa using hx)
      have hrl2 : MemLp hr 2 := hh_l2.comp_measurePreserving (Measure.measurePreserving_neg volume)
      have hri : Integrable hr := hh_int.comp_neg
      have hr1 : ∫ x, hr x = 1 := by simpa [hr] using (int_comp_neg h).trans hh_one
      have hrΩ : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv hr t ≤ Ω := by
        intro t ht
        rw [conv_reflect]
        exact hΩ_bdd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hrb1 : 0 ≤ bMom hr 1 := by
        have hlt : bMom h 1 < 0 := not_le.mp hb1
        have hneg : bMom hr 1 = -bMom h 1 := bMom_reflect h 1
        linarith
      exact hbound ⟨hr, Ω, hrm, hr0, hrs, hrl2, hri, hr1, hrΩ, hΩ2, hrb1⟩
  · linarith


namespace NormDensity

variable (D : NormDensity)

lemma h_mul_cont_integrable {φ : ℝ → ℝ} (hφ : Continuous φ) (hB : ∃ B, ∀ x, |φ x| ≤ B) :
    Integrable (fun x => D.h x * φ x) := by
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine (D.hh_int.const_mul B).mono
    (D.hh_meas.mul hφ.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.hh0 x), Real.norm_of_nonneg (mul_nonneg hB0 (D.hh0 x))]
  calc D.h x * |φ x| ≤ D.h x * B := mul_le_mul_of_nonneg_left (hB x) (D.hh0 x)
    _ = B * D.h x := mul_comm _ _

lemma h_mul_cos_integrable (k : ℕ) : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * k * x)) :=
  D.h_mul_cont_integrable (by fun_prop) ⟨1, fun x => Real.abs_cos_le_one _⟩

lemma h_mul_sin_integrable (k : ℕ) : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * k * x)) :=
  D.h_mul_cont_integrable (by fun_prop) ⟨1, fun x => Real.abs_sin_le_one _⟩

lemma aMom_zero : aMom D.h 0 = 1 := by
  simp [aMom, D.hh_one]

lemma bMom_zero : bMom D.h 0 = 0 := by
  simp [bMom]

lemma F_fun_int_eq (m : ℤ) :
    F_fun D.h (m : ℂ) =
      ((∫ x, D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) -
      Complex.I * ((∫ x, D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
  unfold F_fun
  have hre : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x)) :=
    D.h_mul_cont_integrable (by fun_prop) ⟨1, fun x => Real.abs_cos_le_one _⟩
  have him : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x)) :=
    D.h_mul_cont_integrable (by fun_prop) ⟨1, fun x => Real.abs_sin_le_one _⟩
  have heq : (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * (D.h x : ℂ)) =
      fun x : ℝ => ((D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
    ext x
    have harg : -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
        ((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hreC : Integrable (fun x : ℝ => ((D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hre
  have himC : Integrable (fun x : ℝ => Complex.I * ((D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp him).const_mul Complex.I
  rw [heq, integral_sub hreC himC, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

lemma F_fun_nat_eq (k : ℕ) :
    F_fun D.h (k : ℂ) = (aMom D.h k : ℂ) - Complex.I * (bMom D.h k : ℂ) := by
  simpa [aMom, bMom] using D.F_fun_int_eq (k : ℤ)

lemma F_fun_neg_int (m : ℤ) :
    F_fun D.h ((-m : ℤ) : ℂ) = starRingEnd ℂ (F_fun D.h (m : ℂ)) := by
  rw [D.F_fun_int_eq (-m), D.F_fun_int_eq m]
  have hc : (fun x : ℝ => D.h x * Real.cos (2 * Real.pi * ((-m : ℤ) : ℝ) * x)) =
      fun x : ℝ => D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x) := by
    ext x; push_cast; rw [show 2 * Real.pi * -(m : ℝ) * x = -(2 * Real.pi * (m : ℝ) * x) by ring, Real.cos_neg]
  have hs : (fun x : ℝ => D.h x * Real.sin (2 * Real.pi * ((-m : ℤ) : ℝ) * x)) =
      fun x : ℝ => -(D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x)) := by
    ext x; push_cast; rw [show 2 * Real.pi * -(m : ℝ) * x = -(2 * Real.pi * (m : ℝ) * x) by ring, Real.sin_neg]; ring
  rw [hc, hs, integral_neg]
  simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]

lemma norm_F_fun_le_one (m : ℤ) : ‖F_fun D.h (m : ℂ)‖ ≤ 1 := by
  unfold F_fun
  calc ‖∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * (D.h x : ℂ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * (D.h x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, D.h x := by
        congr 1; ext x
        have harg : -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
            ((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (D.hh0 x)]
    _ = 1 := D.hh_one

lemma sq_add_sq_le_one (k : ℕ) : aMom D.h k ^ 2 + bMom D.h k ^ 2 ≤ 1 := by
  have h1 := D.norm_F_fun_le_one (k : ℤ)
  simp only [Int.cast_natCast] at h1
  have h2 : ‖F_fun D.h (k : ℂ)‖ ^ 2 = aMom D.h k ^ 2 + bMom D.h k ^ 2 := by
    rw [D.F_fun_nat_eq k, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  nlinarith [norm_nonneg (F_fun D.h (k : ℂ))]

lemma abs_aMom_le_one (k : ℕ) : |aMom D.h k| ≤ 1 := by
  have h := D.sq_add_sq_le_one k
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (bMom D.h k)], by nlinarith [sq_nonneg (bMom D.h k)]⟩

lemma abs_bMom_le_one (k : ℕ) : |bMom D.h k| ≤ 1 := by
  have h := D.sq_add_sq_le_one k
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (aMom D.h k)], by nlinarith [sq_nonneg (aMom D.h k)]⟩

lemma aMom_one_nonneg : 0 ≤ aMom D.h 1 := by
  unfold aMom
  refine integral_nonneg fun x => ?_
  by_cases hx : 1 / 4 < |x|
  · simp [D.hh_supp x hx]
  · have hle : |x| ≤ 1 / 4 := not_lt.mp hx
    have h1 : -(Real.pi / 2) ≤ 2 * Real.pi * (1 : ℕ) * x := by
      have := (abs_le.mp hle).1; simp only [Nat.cast_one]; nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi * (1 : ℕ) * x ≤ Real.pi / 2 := by
      have := (abs_le.mp hle).2; simp only [Nat.cast_one]; nlinarith [Real.pi_pos]
    exact mul_nonneg (D.hh0 x) (Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩)


lemma integral_conv_Icc_eq_one : (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t) = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  have heq : (∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), conv D.h t) = ∫ t, conv D.h t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hlt : 1 / 2 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -1 / 2 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
    exact conv_eq_zero_of_lt D.hh_supp hlt
  rw [heq, integral_conv D.hh_meas D.hh0 D.hh_int D.hh_one]

lemma Omega_ge_one : 1 ≤ D.Ω := by
  have hci : IntervalIntegrable (conv D.h) volume (-1 / 2 : ℝ) (1 / 2) :=
    (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hci intervalIntegrable_const D.hΩ_bdd
  have hc : (∫ _ in (-1 / 2 : ℝ)..(1 / 2), D.Ω) = D.Ω := by simp; norm_num
  linarith [D.integral_conv_Icc_eq_one, hmono, hc]

lemma conv_mul_cont_intervalIntegrable {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun t => conv D.h t * φ t) volume (-1 / 2 : ℝ) (1 / 2) :=
  ((conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable).mul_continuousOn hφ.continuousOn

lemma integral_conv_cos_eq (k : ℕ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t * Real.cos (2 * Real.pi * k * t)) =
      aMom D.h k ^ 2 - bMom D.h k ^ 2 := by
  have hF := integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int (k : ℂ)
  have hre : (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ)).re =
      (F_fun D.h (k : ℂ) ^ 2).re := congrArg Complex.re hF
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ => (conv D.h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      clm_intervalIntegrable Complex.ofRealCLM (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
    simpa [mul_comm] using hc.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))).continuousOn
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  rw [← Complex.reCLM_apply, ← hcomm] at hre
  have hfun : (fun t : ℝ => Complex.reCLM
      (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ))) =
      fun t : ℝ => conv D.h t * Real.cos (2 * Real.pi * k * t) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun, D.F_fun_nat_eq k] at hre
  simpa [sq, Complex.mul_re, Complex.mul_im] using hre

lemma integral_conv_sin_eq (k : ℕ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t * Real.sin (2 * Real.pi * k * t)) =
      2 * aMom D.h k * bMom D.h k := by
  have hF := integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int (k : ℂ)
  have him : (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ)).im =
      (F_fun D.h (k : ℂ) ^ 2).im := congrArg Complex.im hF
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ => (conv D.h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      clm_intervalIntegrable Complex.ofRealCLM (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
    simpa [mul_comm] using hc.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))).continuousOn
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
  rw [← Complex.imCLM_apply, ← hcomm] at him
  have hfun : (fun t : ℝ => Complex.imCLM
      (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (conv D.h t : ℂ))) =
      fun t : ℝ => -(conv D.h t * Real.sin (2 * Real.pi * k * t)) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_neg]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun, intervalIntegral.integral_neg, D.F_fun_nat_eq k] at him
  have hrhs : ((aMom D.h k : ℂ) - Complex.I * (bMom D.h k : ℂ)) ^ 2 =
      ((aMom D.h k ^ 2 - bMom D.h k ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * aMom D.h k * bMom D.h k : ℝ) : ℂ) := by
    push_cast; rw [sq]; ring_nf; rw [Complex.I_sq]; ring
  rw [hrhs] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_sub] at him
  linarith

lemma integral_exp_int (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * t)) =
      if m = 0 then 1 else 0 := by
  rw [← S_fun_eq_integral (m : ℂ)]
  by_cases hm : m = 0
  · subst hm; simp [S_fun]
  · have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    simp only [S_fun, hm, hmC, ↓reduceIte]
    have hsin : Complex.sin (Real.pi * (m : ℂ)) = 0 := by
      rw [mul_comm]; exact Complex.sin_int_mul_pi m
    simp [hsin]


lemma integral_cos_Icc_zero {k : ℕ} (hk : 0 < k) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * k * t)) = 0 := by
  have h := congrArg Complex.re (integral_exp_int (k : ℤ))
  have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk.ne'
  simp only [hk0, ↓reduceIte, Complex.zero_re] at h
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))
      volume (-1 / 2 : ℝ) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Int.cast_natCast] at h
  rw [← Complex.reCLM_apply, ← hcomm] at h
  have hfun : (fun t : ℝ => Complex.reCLM (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))) =
      fun t : ℝ => Real.cos (2 * Real.pi * k * t) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun] at h; exact h

lemma integral_sin_Icc_zero (k : ℕ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.sin (2 * Real.pi * k * t)) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h := congrArg Complex.im (integral_exp_int (k : ℤ))
    have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
    simp only [hk0, ↓reduceIte, Complex.zero_im, Int.cast_natCast] at h
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))
        volume (-1 / 2 : ℝ) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
    rw [← Complex.imCLM_apply, ← hcomm] at h
    have hfun : (fun t : ℝ => Complex.imCLM (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t))) =
        fun t : ℝ => -Real.sin (2 * Real.pi * k * t) := by
      ext t
      have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
          ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_neg]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hfun, intervalIntegral.integral_neg] at h
    linarith

/-- Unweighted Parseval inequality: `1 + 2 ∑_{k=1}^K (a_k^2 + b_k^2)^2 ≤ Ω`! -/
theorem parseval_le_Omega (K : ℕ) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 K, (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 ≤ D.Ω := by
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let c : ℤ → ℂ := fun m => F_fun D.h (m : ℂ) ^ 2
  let E : ℤ → ℝ → ℂ := fun m t => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t)
  let P : ℝ → ℂ := fun t => ∑ m ∈ S, c m * E m t
  have hP_cont : Continuous P := by
    refine continuous_finset_sum S fun m _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg_int : IntervalIntegrable (conv D.h) volume (-1 / 2 : ℝ) (1 / 2) :=
    (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
  have hg2_int : IntervalIntegrable (fun t => conv D.h t ^ 2) volume (-1 / 2 : ℝ) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have h1 : IntegrableOn (conv D.h) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (conv_integrable D.hh_meas D.hh0 D.hh_int).integrableOn
    refine (h1.const_mul D.Ω).mono
      ((conv_measurable D.hh_meas).pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have h0 := conv_nonneg D.hh0 t
    have hle := D.hΩ_bdd t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (by linarith [D.Omega_ge_one]) h0)]
    nlinarith
  have hP2_int : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume (-1 / 2 : ℝ) (1 / 2) :=
    (hP_cont.norm.pow 2).intervalIntegrable _ _
  have hcross_int : IntervalIntegrable (fun t => (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re)
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hC : IntervalIntegrable (fun t => starRingEnd ℂ (P t) * (conv D.h t : ℂ))
        volume (-1 / 2 : ℝ) (1 / 2) := by
      have hgC : IntervalIntegrable (fun t => (conv D.h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
        clm_intervalIntegrable Complex.ofRealCLM hg_int
      exact hgC.continuousOn_mul (Complex.continuous_conj.comp hP_cont).continuousOn
    exact clm_intervalIntegrable Complex.reCLM hC
  have h0_le : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖(conv D.h t : ℂ) - P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  have hexp : (fun t : ℝ => ‖(conv D.h t : ℂ) - P t‖ ^ 2) =
      fun t : ℝ => conv D.h t ^ 2 - 2 * (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re + ‖P t‖ ^ 2 := by
    ext t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]; ring
  rw [hexp, intervalIntegral.integral_add (hg2_int.sub (hcross_int.const_mul 2)) hP2_int,
      intervalIntegral.integral_sub hg2_int (hcross_int.const_mul 2),
      intervalIntegral.integral_const_mul] at h0_le
  -- Compute ∫ ‖P t‖^2 = ∑ m ∈ S, ‖c m‖^2
  have hP2_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖P t‖ ^ 2) = ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have hpt : (fun t : ℝ => ((‖P t‖ ^ 2 : ℝ) : ℂ)) =
        fun t : ℝ => ∑ m ∈ S, ∑ n ∈ S, (starRingEnd ℂ (c m) * c n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [P, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have hconj : starRingEnd ℂ (E m t) = Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
        simp only [E, ← Complex.exp_conj, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, hconj]
      calc (starRingEnd ℂ (c m) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
             (c n * E n t)
          = (starRingEnd ℂ (c m) * c n) * (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * E n t) := by ring
        _ = (starRingEnd ℂ (c m) * c n) * Complex.exp (-2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
            congr 1; simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
    have hC := congrArg Complex.re <| by
      calc ((∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖P t‖ ^ 2 : ℝ) : ℂ)
          = ∫ t in (-1 / 2 : ℝ)..(1 / 2), ((‖P t‖ ^ 2 : ℝ) : ℂ) := by
              exact (Complex.ofRealCLM.intervalIntegral_comp_comm hP2_int).symm
        _ = ∑ m ∈ S, ∑ n ∈ S, (starRingEnd ℂ (c m) * c n) *
              ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
              rw [hpt, intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun m _ => ?_
                rw [intervalIntegral.integral_finsetSum]
                · refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
                · intro n _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
              · intro m _; exact (continuous_finsetSum S fun n _ => by fun_prop).intervalIntegrable _ _
        _ = ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              simp_rw [integral_exp_int, sub_eq_zero]
              rw [Finset.sum_eq_single m]
              · simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
              · intro n _ hnm; simp [Ne.symm hnm]
              · intro hm'; exact absurd hm hm'
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hC
  -- Compute ∫ (conj(P t) * g t).re = ∑ m ∈ S, ‖c m‖^2
  have hcross_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re) =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have hC : IntervalIntegrable (fun t => starRingEnd ℂ (P t) * (conv D.h t : ℂ))
        volume (-1 / 2 : ℝ) (1 / 2) := by
      have hgC := clm_intervalIntegrable Complex.ofRealCLM hg_int
      exact hgC.continuousOn_mul (Complex.continuous_conj.comp hP_cont).continuousOn
    rw [show (∫ t in (-1 / 2 : ℝ)..(1 / 2), (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re) =
        Complex.reCLM (∫ t in (-1 / 2 : ℝ)..(1 / 2), starRingEnd ℂ (P t) * (conv D.h t : ℂ)) from
        (Complex.reCLM.intervalIntegral_comp_comm hC)]
    have hsum : (∫ t in (-1 / 2 : ℝ)..(1 / 2), starRingEnd ℂ (P t) * (conv D.h t : ℂ)) =
        ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      have hpt : (fun t : ℝ => starRingEnd ℂ (P t) * (conv D.h t : ℂ)) =
          fun t : ℝ => ∑ m ∈ S, starRingEnd ℂ (c m) *
            (Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * (conv D.h t : ℂ)) := by
        ext t
        simp only [P, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hconj : starRingEnd ℂ (E m t) = Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
          simp only [E, ← Complex.exp_conj, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        rw [map_mul, hconj]; ring
      rw [hpt, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul,
            integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int (m : ℂ)]
        change starRingEnd ℂ (c m) * c m = _
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · intro m _
        have hgC := clm_intervalIntegrable Complex.ofRealCLM hg_int
        have h1 := hgC.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))).continuousOn
        simpa [mul_comm] using h1.const_mul (starRingEnd ℂ (c m))
    rw [hsum]; simp [Complex.reCLM_apply, ← Complex.ofReal_pow]
  have hg2_le : (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t ^ 2) ≤ D.Ω := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hg2_int (hg_int.const_mul D.Ω)
      (fun t ht => by nlinarith [conv_nonneg D.hh0 t, D.hΩ_bdd t ht])
    rw [intervalIntegral.integral_const_mul, D.integral_conv_Icc_eq_one, mul_one] at hmono
    exact hmono
  -- Relate ∑ m ∈ Icc (-K) K, ‖c m‖^2 to 1 + 2 ∑_{k=1}^K (a_k^2 + b_k^2)^2
  have hS_eq : (∑ m ∈ S, ‖c m‖ ^ 2) = 1 + 2 * ∑ k ∈ Finset.Icc 1 K, (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 := by
    have hnorm : ∀ k : ℕ, ‖c (k : ℤ)‖ ^ 2 = (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 := by
      intro k
      simp only [c, norm_pow, Int.cast_natCast]
      have h2 : ‖F_fun D.h (k : ℂ)‖ ^ 2 = aMom D.h k ^ 2 + bMom D.h k ^ 2 := by
        rw [D.F_fun_nat_eq k, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
      rw [← h2]
    have hneg : ∀ k : ℕ, ‖c (-(k : ℤ))‖ ^ 2 = ‖c (k : ℤ)‖ ^ 2 := by
      intro k; simp only [c, D.F_fun_neg_int (k : ℤ), norm_pow, Complex.norm_conj]
    have h0 : ‖c 0‖ ^ 2 = 1 := by simp [c, F_fun_zero D.hh_one]
    have hsplit : S = insert (0 : ℤ) ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))) := by
      ext m
      simp only [S, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hm1, hm2⟩
        rcases lt_trichotomy m 0 with hlt | rfl | hgt
        · right; right; refine ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; refine ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · simp_rw [hneg, hnorm, h0]; ring
    · intro x _ y _ h; dsimp only at h; omega
    · intro x _ y _ h; dsimp only at h; omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.mp hm1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨y, hy, hxy⟩
      simp only [Finset.mem_Icc] at hx hy; omega
    · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun x hx => by simp only [Finset.mem_Icc] at hx; omega,
             fun x hx => by simp only [Finset.mem_Icc] at hx; omega⟩
  linarith [h0_le, hP2_eq, hcross_eq, hg2_le, hS_eq]


/-- Exact Rank-1 Fejér–Riesz trigonometric polynomial identity:
for any `c : ℕ → ℂ` supported on `0..n-1`,
`0 ≤ qRe 0 + 2 ∑_{k=1}^{n-1} (qRe k * cos(2π k x) - qIm k * sin(2π k x))` for all `x : ℝ`. -/
def qRe (n : ℕ) (cRe cIm : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - k), (cRe j * cRe (j + k) + cIm j * cIm (j + k))

def qIm (n : ℕ) (cRe cIm : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - k), (cRe j * cIm (j + k) - cIm j * cRe (j + k))

lemma fejer_poly_nonneg (n : ℕ) (cRe cIm : ℕ → ℝ) (x : ℝ) :
    0 ≤ qRe n cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 (n - 1),
      (qRe n cRe cIm k * Real.cos (2 * Real.pi * k * x) -
       qIm n cRe cIm k * Real.sin (2 * Real.pi * k * x)) := by
  let c : ℕ → ℂ := fun r => (cRe r : ℂ) + Complex.I * (cIm r : ℂ)
  let E : ℕ → ℂ := fun r => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * x)
  let P : ℂ := ∑ r ∈ Finset.range n, c r * E r
  have h0 : 0 ≤ Complex.normSq P := Complex.normSq_nonneg P
  -- Expand ‖P‖^2 = Re(conj(P) * P) = ∑ r, ∑ s, Re(conj(c r) * c s * exp(2π i (s - r) x))
  have hexp : Complex.normSq P =
      ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
        (starRingEnd ℂ (c r) * c s * Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * x)).re := by
    have hC : ((Complex.normSq P : ℝ) : ℂ) =
        ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
          starRingEnd ℂ (c r) * c s * Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * x) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [P, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hconj : starRingEnd ℂ (E r) = Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (x : ℂ)) := by
        simp only [E, ← Complex.exp_conj, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, hconj]
      calc (starRingEnd ℂ (c r) * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (x : ℂ))) * (c s * E s)
          = (starRingEnd ℂ (c r) * c s) * (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (x : ℂ)) * E s) := by ring
        _ = (starRingEnd ℂ (c r) * c s) * Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
            congr 1; simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
    simpa [Complex.re_sum] using congrArg Complex.re hC
  have hterm : ∀ r s : ℕ,
      (starRingEnd ℂ (c r) * c s * Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * x)).re =
        (cRe r * cRe s + cIm r * cIm s) * Real.cos (2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x) -
        (cRe r * cIm s - cIm r * cRe s) * Real.sin (2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x) := by
    intro r s
    have harg : 2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [c, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  -- Group double sum by lag k = |s - r|: diagonal (r = s), upper (s = r + k), lower (r = s + k)
  have hsplit : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
      (starRingEnd ℂ (c r) * c s * Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * x)).re) =
      qRe n cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 (n - 1),
        (qRe n cRe cIm k * Real.cos (2 * Real.pi * k * x) -
         qIm n cRe cIm k * Real.sin (2 * Real.pi * k * x)) := by
    simp_rw [hterm]
    let f : ℕ → ℕ → ℝ := fun r s =>
      (cRe r * cRe s + cIm r * cIm s) * Real.cos (2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x) -
      (cRe r * cIm s - cIm r * cRe s) * Real.sin (2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x)
    have hsym : ∀ r s, f s r = f r s := by
      intro r s
      simp only [f]
      have harg : 2 * Real.pi * ((r : ℤ) - (s : ℤ) : ℝ) * x = -(2 * Real.pi * ((s : ℤ) - (r : ℤ) : ℝ) * x) := by ring
      rw [harg, Real.cos_neg, Real.sin_neg]; ring
    have hdiag : ∀ r, f r r = cRe r * cRe r + cIm r * cIm r := by intro r; simp [f]
    -- Partition range n × range n into {r=s}, {r<s}, {s<r}
    have hprod : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, f r s) =
        (∑ r ∈ Finset.range n, f r r) +
        2 * ∑ k ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.range (n - k), f j (j + k) := by
      have h1 : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, f r s) =
          (∑ r ∈ Finset.range n, f r r) +
          (∑ r ∈ Finset.range n, ∑ s ∈ (Finset.range n).filter (fun s => r < s), f r s) +
          (∑ r ∈ Finset.range n, ∑ s ∈ (Finset.range n).filter (fun s => s < r), f r s) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r < n := Finset.mem_range.mp hr
        have hpart : (Finset.range n) =
            insert r ((Finset.range n).filter (fun s => r < s) ∪ (Finset.range n).filter (fun s => s < r)) := by
          ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert, Finset.sum_union]
        · ring
        · rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        · simp only [Finset.mem_union, Finset.mem_filter]; omega
      have hswap : (∑ r ∈ Finset.range n, ∑ s ∈ (Finset.range n).filter (fun s => s < r), f r s) =
          ∑ r ∈ Finset.range n, ∑ s ∈ (Finset.range n).filter (fun s => r < s), f r s := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp [hsym]
      have hlag : (∑ r ∈ Finset.range n, ∑ s ∈ (Finset.range n).filter (fun s => r < s), f r s) =
          ∑ k ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.range (n - k), f j (j + k) := by
        rw [← Finset.sum_sigma (Finset.range n) (fun r => (Finset.range n).filter (fun s => r < s)) (fun p => f p.1 p.2),
            ← Finset.sum_sigma (Finset.Icc 1 (n - 1)) (fun k => Finset.range (n - k)) (fun p => f p.2 (p.2 + p.1))]
        refine Finset.sum_nbij (fun p => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp1 hp2
          have h1 : p1.1 = p2.1 := congrArg Sigma.snd h
          have h2 : p1.2 - p1.1 = p2.2 - p2.1 := congrArg Sigma.fst h
          cases p1; cases p2; simp only at h1 h2 hp1 hp2; congr <;> omega
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          refine ⟨⟨q.2, q.2 + q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]; omega
          · cases q; simp only [Nat.add_sub_cancel_left]
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
          dsimp only; congr 1; omega
      linarith
    rw [hprod]
    have h0' : (∑ r ∈ Finset.range n, f r r) = qRe n cRe cIm 0 := by
      simp [qRe, hdiag]
    rw [h0']; congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∀ j : ℕ, f j (j + k) =
        (cRe j * cRe (j + k) + cIm j * cIm (j + k)) * Real.cos (2 * Real.pi * k * x) -
        (cRe j * cIm (j + k) - cIm j * cRe (j + k)) * Real.sin (2 * Real.pi * k * x) := by
      intro j; simp only [f]; push_cast; ring_nf
    simp_rw [hk, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  linarith [h0, hexp, hsplit]


lemma fejer_Tf_nonneg (K : ℕ) (cRe cIm : ℕ → ℝ) :
    0 ≤ qRe (K + 1) cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 K,
      (qRe (K + 1) cRe cIm k * aMom D.h k - qIm (K + 1) cRe cIm k * bMom D.h k) := by
  let P : ℝ → ℝ := fun x => qRe (K + 1) cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 K,
    (qRe (K + 1) cRe cIm k * Real.cos (2 * Real.pi * k * x) -
     qIm (K + 1) cRe cIm k * Real.sin (2 * Real.pi * k * x))
  have h0 : 0 ≤ ∫ x, D.h x * P x :=
    integral_nonneg fun x => mul_nonneg (D.hh0 x) (by simpa [P] using fejer_poly_nonneg (K + 1) cRe cIm x)
  have heq : (∫ x, D.h x * P x) =
      qRe (K + 1) cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 K,
        (qRe (K + 1) cRe cIm k * aMom D.h k - qIm (K + 1) cRe cIm k * bMom D.h k) := by
    have hfun : (fun x => D.h x * P x) = fun x =>
        qRe (K + 1) cRe cIm 0 * D.h x +
        2 * ∑ k ∈ Finset.Icc 1 K,
          (qRe (K + 1) cRe cIm k * (D.h x * Real.cos (2 * Real.pi * k * x)) -
           qIm (K + 1) cRe cIm k * (D.h x * Real.sin (2 * Real.pi * k * x))) := by
      ext x; simp only [P, mul_add, Finset.mul_sum]; ring_nf; simp [Finset.mul_sum, mul_sub]; ring
    have hint1 : Integrable (fun x => qRe (K + 1) cRe cIm 0 * D.h x) := D.hh_int.const_mul _
    have hintK : ∀ k ∈ Finset.Icc 1 K, Integrable (fun x =>
        qRe (K + 1) cRe cIm k * (D.h x * Real.cos (2 * Real.pi * k * x)) -
        qIm (K + 1) cRe cIm k * (D.h x * Real.sin (2 * Real.pi * k * x))) :=
      fun k _ => ((D.h_mul_cos_integrable k).const_mul _).sub ((D.h_mul_sin_integrable k).const_mul _)
    rw [hfun, integral_add hint1 ((integrable_finset_sum _ hintK).const_mul 2),
        integral_const_mul, D.hh_one, mul_one, integral_const_mul, integral_finset_sum _ hintK]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_sub ((D.h_mul_cos_integrable k).const_mul _) ((D.h_mul_sin_integrable k).const_mul _),
        integral_const_mul, integral_const_mul]
    rfl
  linarith

lemma fejer_Tnu_nonneg {K : ℕ} (hK : 1 ≤ K) (cRe cIm : ℕ → ℝ) :
    0 ≤ qRe K cRe cIm 0 * aMom D.h 1 +
      ∑ k ∈ Finset.Icc 1 (K - 1),
        (qRe K cRe cIm k * (aMom D.h (k - 1) + aMom D.h (k + 1)) -
         qIm K cRe cIm k * (bMom D.h (k - 1) + bMom D.h (k + 1))) := by
  let P : ℝ → ℝ := fun x => qRe K cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 (K - 1),
    (qRe K cRe cIm k * Real.cos (2 * Real.pi * k * x) -
     qIm K cRe cIm k * Real.sin (2 * Real.pi * k * x))
  have h0 : 0 ≤ ∫ x, D.h x * Real.cos (2 * Real.pi * x) * P x := by
    refine integral_nonneg fun x => ?_
    by_cases hx : 1 / 4 < |x|
    · simp [D.hh_supp x hx]
    · have hle : |x| ≤ 1 / 4 := not_lt.mp hx
      have hcos : 0 ≤ Real.cos (2 * Real.pi * x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by have := (abs_le.mp hle).1; nlinarith [Real.pi_pos],
                                     by have := (abs_le.mp hle).2; nlinarith [Real.pi_pos]⟩
      exact mul_nonneg (mul_nonneg (D.hh0 x) hcos) (by simpa [P] using fejer_poly_nonneg K cRe cIm x)
  have htrigC : ∀ (k : ℕ) (hk : 1 ≤ k) (x : ℝ),
      2 * Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * k * x) =
        Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) + Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
    intro k hk x
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
    have h1 := Real.cos_add (2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * x)
    have h2 := Real.cos_sub (2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * x)
    rw [hk', Nat.cast_add, Nat.cast_one]
    have ha : 2 * Real.pi * ((k : ℝ) + 1) * x = 2 * Real.pi * (k : ℝ) * x + 2 * Real.pi * x := by ring
    have hs : 2 * Real.pi * ((k : ℝ) - 1) * x = 2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * x := by ring
    rw [ha, hs, h1, h2]; ring
  have htrigS : ∀ (k : ℕ) (hk : 1 ≤ k) (x : ℝ),
      2 * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * k * x) =
        Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) + Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
    intro k hk x
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
    have h1 := Real.sin_add (2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * x)
    have h2 := Real.sin_sub (2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * x)
    rw [hk', Nat.cast_add, Nat.cast_one]
    have ha : 2 * Real.pi * ((k : ℝ) + 1) * x = 2 * Real.pi * (k : ℝ) * x + 2 * Real.pi * x := by ring
    have hs : 2 * Real.pi * ((k : ℝ) - 1) * x = 2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * x := by ring
    rw [ha, hs, h1, h2]; ring
  have hfun : (fun x => D.h x * Real.cos (2 * Real.pi * x) * P x) = fun x =>
      qRe K cRe cIm 0 * (D.h x * Real.cos (2 * Real.pi * (1 : ℕ) * x)) +
      ∑ k ∈ Finset.Icc 1 (K - 1),
        (qRe K cRe cIm k * (D.h x * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                            D.h x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) -
         qIm K cRe cIm k * (D.h x * Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                            D.h x * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))) := by
    ext x
    simp only [P, Nat.cast_one, mul_one, mul_add]
    have h0' : D.h x * Real.cos (2 * Real.pi * x) * qRe K cRe cIm 0 =
        qRe K cRe cIm 0 * (D.h x * Real.cos (2 * Real.pi * x)) := by ring
    rw [h0']; congr 1
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hC := htrigC k hk1 x; have hS := htrigS k hk1 x
    linear_combination (D.h x * qRe K cRe cIm k) * hC - (D.h x * qIm K cRe cIm k) * hS
  have hint0 : Integrable (fun x => qRe K cRe cIm 0 * (D.h x * Real.cos (2 * Real.pi * (1 : ℕ) * x))) :=
    (D.h_mul_cos_integrable 1).const_mul _
  have hintK : ∀ k ∈ Finset.Icc 1 (K - 1), Integrable (fun x =>
      qRe K cRe cIm k * (D.h x * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                         D.h x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) -
      qIm K cRe cIm k * (D.h x * Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                         D.h x * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))) := fun k _ => by
    have ic : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                                   D.h x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) :=
      (D.h_mul_cos_integrable (k - 1)).add (D.h_mul_cos_integrable (k + 1))
    have is_ : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                                    D.h x * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) :=
      (D.h_mul_sin_integrable (k - 1)).add (D.h_mul_sin_integrable (k + 1))
    exact (ic.const_mul _).sub (is_.const_mul _)
  rw [hfun, integral_add hint0 (integrable_finsetSum _ hintK),
      integral_const_mul, integral_finsetSum _ hintK] at h0
  have hsum : (∑ k ∈ Finset.Icc 1 (K - 1), ∫ x,
      (qRe K cRe cIm k * (D.h x * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                          D.h x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) -
       qIm K cRe cIm k * (D.h x * Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                          D.h x * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)))) =
      ∑ k ∈ Finset.Icc 1 (K - 1),
        (qRe K cRe cIm k * (aMom D.h (k - 1) + aMom D.h (k + 1)) -
         qIm K cRe cIm k * (bMom D.h (k - 1) + bMom D.h (k + 1))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have ic : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                                   D.h x * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) :=
      (D.h_mul_cos_integrable (k - 1)).add (D.h_mul_cos_integrable (k + 1))
    have is_ : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * ((k - 1 : ℕ) : ℝ) * x) +
                                    D.h x * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) :=
      (D.h_mul_sin_integrable (k - 1)).add (D.h_mul_sin_integrable (k + 1))
    rw [integral_sub (ic.const_mul _) (is_.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add (D.h_mul_cos_integrable (k - 1)) (D.h_mul_cos_integrable (k + 1)),
        integral_add (D.h_mul_sin_integrable (k - 1)) (D.h_mul_sin_integrable (k + 1))]
    rfl
  rw [hsum] at h0
  exact h0

lemma fejer_OmTg_nonneg (K : ℕ) (cRe cIm : ℕ → ℝ) :
    0 ≤ qRe (K + 1) cRe cIm 0 * (D.Ω - 1) - 2 * ∑ k ∈ Finset.Icc 1 K,
      (qRe (K + 1) cRe cIm k * (aMom D.h k ^ 2 - bMom D.h k ^ 2) -
       qIm (K + 1) cRe cIm k * (2 * aMom D.h k * bMom D.h k)) := by
  let P : ℝ → ℝ := fun t => qRe (K + 1) cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 K,
    (qRe (K + 1) cRe cIm k * Real.cos (2 * Real.pi * k * t) -
     qIm (K + 1) cRe cIm k * Real.sin (2 * Real.pi * k * t))
  have h0 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), (D.Ω - conv D.h t) * P t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    exact mul_nonneg (sub_nonneg.mpr (D.hΩ_bdd t ht)) (by simpa [P] using fejer_poly_nonneg (K + 1) cRe cIm t)
  have hP_cont : Continuous P := by
    refine continuous_const.add (continuous_const.mul (continuous_finset_sum _ fun k _ => ?_))
    fun_prop
  have h1 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), D.Ω * P t) = qRe (K + 1) cRe cIm 0 * D.Ω := by
    rw [intervalIntegral.integral_const_mul]
    have hP_int : (∫ t in (-1 / 2 : ℝ)..(1 / 2), P t) = qRe (K + 1) cRe cIm 0 := by
      have hintK : ∀ k ∈ Finset.Icc 1 K, IntervalIntegrable (fun t =>
          qRe (K + 1) cRe cIm k * Real.cos (2 * Real.pi * k * t) -
          qIm (K + 1) cRe cIm k * Real.sin (2 * Real.pi * k * t)) volume (-1 / 2 : ℝ) (1 / 2) :=
        fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _
      simp only [P]
      have hsumI : IntervalIntegrable (fun t => 2 * ∑ k ∈ Finset.Icc 1 K,
          (qRe (K + 1) cRe cIm k * Real.cos (2 * Real.pi * k * t) -
           qIm (K + 1) cRe cIm k * Real.sin (2 * Real.pi * k * t))) volume (-1 / 2 : ℝ) (1 / 2) := by
        simpa only [Finset.sum_apply] using (IntervalIntegrable.sum _ hintK).const_mul 2
      rw [intervalIntegral.integral_add intervalIntegrable_const hsumI,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hintK]
      have hz : (∑ k ∈ Finset.Icc 1 K, ∫ t in (-1 / 2 : ℝ)..(1 / 2),
          (qRe (K + 1) cRe cIm k * Real.cos (2 * Real.pi * k * t) -
           qIm (K + 1) cRe cIm k * Real.sin (2 * Real.pi * k * t))) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_Icc_zero (Finset.mem_Icc.mp hk).1, integral_sin_Icc_zero k]
        ring
      rw [hz]; simp; norm_num
    rw [hP_int]; ring
  have h2 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t * P t) =
      qRe (K + 1) cRe cIm 0 + 2 * ∑ k ∈ Finset.Icc 1 K,
        (qRe (K + 1) cRe cIm k * (aMom D.h k ^ 2 - bMom D.h k ^ 2) -
         qIm (K + 1) cRe cIm k * (2 * aMom D.h k * bMom D.h k)) := by
    have hfun : (fun t => conv D.h t * P t) = fun t =>
        qRe (K + 1) cRe cIm 0 * conv D.h t + 2 * ∑ k ∈ Finset.Icc 1 K,
          (qRe (K + 1) cRe cIm k * (conv D.h t * Real.cos (2 * Real.pi * k * t)) -
           qIm (K + 1) cRe cIm k * (conv D.h t * Real.sin (2 * Real.pi * k * t))) := by
      ext t; simp only [P, mul_add, Finset.mul_sum]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    have hg_i := (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    have hintK : ∀ k ∈ Finset.Icc 1 K, IntervalIntegrable (fun t =>
        qRe (K + 1) cRe cIm k * (conv D.h t * Real.cos (2 * Real.pi * k * t)) -
        qIm (K + 1) cRe cIm k * (conv D.h t * Real.sin (2 * Real.pi * k * t))) volume (-1 / 2 : ℝ) (1 / 2) :=
      fun k _ => ((D.conv_mul_cont_intervalIntegrable (by fun_prop)).const_mul _).sub
                 ((D.conv_mul_cont_intervalIntegrable (by fun_prop)).const_mul _)
    have hsumI : IntervalIntegrable (fun t => 2 * ∑ k ∈ Finset.Icc 1 K,
        (qRe (K + 1) cRe cIm k * (conv D.h t * Real.cos (2 * Real.pi * k * t)) -
         qIm (K + 1) cRe cIm k * (conv D.h t * Real.sin (2 * Real.pi * k * t)))) volume (-1 / 2 : ℝ) (1 / 2) := by
      simpa only [Finset.sum_apply] using (IntervalIntegrable.sum _ hintK).const_mul 2
    rw [hfun, intervalIntegral.integral_add (hg_i.const_mul _) hsumI,
        intervalIntegral.integral_const_mul, D.integral_conv_Icc_eq_one, mul_one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hintK]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_sub ((D.conv_mul_cont_intervalIntegrable (by fun_prop)).const_mul _)
          ((D.conv_mul_cont_intervalIntegrable (by fun_prop)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        D.integral_conv_cos_eq k, D.integral_conv_sin_eq k]
  have hsub : (fun t => (D.Ω - conv D.h t) * P t) = fun t => D.Ω * P t - conv D.h t * P t := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub ((hP_cont.const_mul D.Ω).intervalIntegrable _ _)
        (D.conv_mul_cont_intervalIntegrable hP_cont), h1, h2] at h0
  linarith


lemma soc3_nonneg {lam mu nu s : ℝ} (hlam : 0 ≤ lam) (hcone : mu ^ 2 + nu ^ 2 ≤ lam ^ 2) :
    0 ≤ lam * (1 + s ^ 2) + mu * (1 - s ^ 2) + nu * (2 * s) := by
  have hcs : (mu * (1 - s ^ 2) + nu * (2 * s)) ^ 2 ≤ (mu ^ 2 + nu ^ 2) * ((1 - s ^ 2) ^ 2 + (2 * s) ^ 2) := by
    nlinarith [sq_nonneg (mu * (2 * s) - nu * (1 - s ^ 2))]
  have hid : (1 - s ^ 2) ^ 2 + (2 * s) ^ 2 = (1 + s ^ 2) ^ 2 := by ring
  have h1 : (mu * (1 - s ^ 2) + nu * (2 * s)) ^ 2 ≤ (lam * (1 + s ^ 2)) ^ 2 := by
    rw [hid] at hcs
    calc (mu * (1 - s ^ 2) + nu * (2 * s)) ^ 2 ≤ (mu ^ 2 + nu ^ 2) * (1 + s ^ 2) ^ 2 := hcs
      _ ≤ lam ^ 2 * (1 + s ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hcone (sq_nonneg _)
      _ = (lam * (1 + s ^ 2)) ^ 2 := by ring
  nlinarith [sq_nonneg s, mul_nonneg hlam (show 0 ≤ 1 + s ^ 2 by positivity)]

lemma bk3_nonneg (al be ga a b : ℝ) :
    0 ≤ al ^ 2 + 2 * al * be * a + 2 * al * ga * b + be ^ 2 * a ^ 2 + ga ^ 2 * b ^ 2 + 2 * be * ga * (a * b) := by
  nlinarith [sq_nonneg (al + be * a + ga * b)]

lemma mb_nonneg (Lb : ℕ) (v0 : ℝ) (v : ℕ → ℝ) (b : ℕ → ℝ) :
    0 ≤ v0 ^ 2 + 2 * v0 * (∑ j ∈ Finset.range Lb, v j * b (j + 1)) +
      (∑ j ∈ Finset.range Lb, v j ^ 2 * b (j + 1) ^ 2) +
      2 * ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k),
        v j * v k * (b (j + 1) * b (k + 1)) := by
  have h0 : 0 ≤ (v0 + ∑ j ∈ Finset.range Lb, v j * b (j + 1)) ^ 2 := sq_nonneg _
  have hsq : (∑ j ∈ Finset.range Lb, v j * b (j + 1)) ^ 2 =
      (∑ j ∈ Finset.range Lb, v j ^ 2 * b (j + 1) ^ 2) +
      2 * ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k),
        v j * v k * (b (j + 1) * b (k + 1)) := by
    let u : ℕ → ℝ := fun j => v j * b (j + 1)
    have h1 : (∑ j ∈ Finset.range Lb, u j) ^ 2 = ∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, u j * u k := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have h2 : (∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, u j * u k) =
        (∑ j ∈ Finset.range Lb, u j * u j) +
        (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), u j * u k) +
        (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => k < j), u j * u k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < Lb := Finset.mem_range.mp hj
      have hp : Finset.range Lb =
          insert j ((Finset.range Lb).filter (fun k => j < k) ∪ (Finset.range Lb).filter (fun k => k < j)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]; omega
      conv_lhs => rw [hp]
      rw [Finset.sum_insert, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      · simp only [Finset.mem_union, Finset.mem_filter]; omega
    have hswap : (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => k < j), u j * u k) =
        ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), u j * u k := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hd : ∀ j, u j * u j = v j ^ 2 * b (j + 1) ^ 2 := fun j => by simp only [u]; ring
    have ho : ∀ j k, u j * u k = v j * v k * (b (j + 1) * b (k + 1)) := fun j k => by simp only [u]; ring
    rw [h1, h2, hswap]; simp_rw [hd, ho]; ring
  linarith

lemma cb_sub_mb_nonneg (Lb : ℕ) (v : ℕ → ℝ) :
    0 ≤ (∑ j ∈ Finset.range Lb, v j ^ 2 * ((1 - aMom D.h (2 * (j + 1))) / 2 - bMom D.h (j + 1) ^ 2)) +
      2 * ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k),
        v j * v k * ((aMom D.h (k - j) - aMom D.h (j + k + 2)) / 2 - bMom D.h (j + 1) * bMom D.h (k + 1)) := by
  let S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range Lb, v j * (Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1))
  have h0 : 0 ≤ ∫ x, D.h x * S x ^ 2 := integral_nonneg fun x => mul_nonneg (D.hh0 x) (sq_nonneg _)
  have htrig : ∀ j k : ℕ, ∀ x : ℝ, j ≤ k →
      Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) * Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) =
        (Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x) - Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x)) / 2 := by
    intro j k x hjk
    have hsub := Real.cos_sub (2 * Real.pi * (k + 1 : ℕ) * x) (2 * Real.pi * (j + 1 : ℕ) * x)
    have hadd := Real.cos_add (2 * Real.pi * (k + 1 : ℕ) * x) (2 * Real.pi * (j + 1 : ℕ) * x)
    have h1 : 2 * Real.pi * ((k - j : ℕ) : ℝ) * x =
        2 * Real.pi * (k + 1 : ℕ) * x - 2 * Real.pi * (j + 1 : ℕ) * x := by
      rw [Nat.cast_sub hjk]; push_cast; ring
    have h2 : 2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x =
        2 * Real.pi * (k + 1 : ℕ) * x + 2 * Real.pi * (j + 1 : ℕ) * x := by push_cast; ring
    rw [h1, h2, hsub, hadd]; ring
  have hcross : ∀ j k : ℕ, j ≤ k →
      (∫ x, D.h x * ((Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1)) *
                     (Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) - bMom D.h (k + 1)))) =
        (aMom D.h (k - j) - aMom D.h (j + k + 2)) / 2 - bMom D.h (j + 1) * bMom D.h (k + 1) := by
    intro j k hjk
    have heq : (fun x => D.h x * ((Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1)) *
                                  (Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) - bMom D.h (k + 1)))) =
        fun x => (1 / 2) * (D.h x * Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x)) -
                 (1 / 2) * (D.h x * Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x)) -
                 bMom D.h (k + 1) * (D.h x * Real.sin (2 * Real.pi * (j + 1 : ℕ) * x)) -
                 bMom D.h (j + 1) * (D.h x * Real.sin (2 * Real.pi * (k + 1 : ℕ) * x)) +
                 (bMom D.h (j + 1) * bMom D.h (k + 1)) * D.h x := by
      ext x
      have ht := htrig j k x hjk
      linear_combination D.h x * ht
    rw [heq]
    have i1 : Integrable (fun x => (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x))) :=
      (D.h_mul_cos_integrable (k - j)).const_mul (1 / 2 : ℝ)
    have i2 : Integrable (fun x => (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x))) :=
      (D.h_mul_cos_integrable (j + k + 2)).const_mul (1 / 2 : ℝ)
    have i3 : Integrable (fun x => bMom D.h (k + 1) * (D.h x * Real.sin (2 * Real.pi * (j + 1 : ℕ) * x))) :=
      (D.h_mul_sin_integrable (j + 1)).const_mul (bMom D.h (k + 1))
    have i4 : Integrable (fun x => bMom D.h (j + 1) * (D.h x * Real.sin (2 * Real.pi * (k + 1 : ℕ) * x))) :=
      (D.h_mul_sin_integrable (k + 1)).const_mul (bMom D.h (j + 1))
    have i5 : Integrable (fun x => (bMom D.h (j + 1) * bMom D.h (k + 1)) * D.h x) :=
      D.hh_int.const_mul (bMom D.h (j + 1) * bMom D.h (k + 1))
    have i12 : Integrable (fun x => (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x)) -
        (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x))) := i1.sub i2
    have i123 : Integrable (fun x => (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x)) -
        (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x)) -
        bMom D.h (k + 1) * (D.h x * Real.sin (2 * Real.pi * (j + 1 : ℕ) * x))) := i12.sub i3
    have i1234 : Integrable (fun x => (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((k - j : ℕ) : ℝ) * x)) -
        (1 / 2 : ℝ) * (D.h x * Real.cos (2 * Real.pi * ((j + k + 2 : ℕ) : ℝ) * x)) -
        bMom D.h (k + 1) * (D.h x * Real.sin (2 * Real.pi * (j + 1 : ℕ) * x)) -
        bMom D.h (j + 1) * (D.h x * Real.sin (2 * Real.pi * (k + 1 : ℕ) * x))) := i123.sub i4
    rw [integral_add i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_sub i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        D.hh_one]
    change (1 / 2) * aMom D.h (k - j) - (1 / 2) * aMom D.h (j + k + 2) -
      bMom D.h (k + 1) * bMom D.h (j + 1) - bMom D.h (j + 1) * bMom D.h (k + 1) +
      bMom D.h (j + 1) * bMom D.h (k + 1) * 1 = _
    ring
  -- Expand ∫ h(x) * S(x)^2 = ∑_j ∑_k v_j v_k ∫ h (sin_j - b_j)(sin_k - b_k)
  let T : ℕ → ℕ → ℝ → ℝ := fun j k x =>
    (v j * v k) * (D.h x * ((Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1)) *
                            (Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) - bMom D.h (k + 1))))
  have hTint : ∀ j k : ℕ, Integrable (T j k) := fun j k => by
    have hcont : Continuous (fun x => (Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1)) *
                                      (Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) - bMom D.h (k + 1))) := by fun_prop
    refine (D.h_mul_cont_integrable hcont ⟨4, fun x => ?_⟩).const_mul (v j * v k)
    have h1 : |Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1)| ≤ 2 := by
      have := Real.abs_sin_le_one (2 * Real.pi * (j + 1 : ℕ) * x)
      have := D.abs_bMom_le_one (j + 1)
      rw [abs_le] at *; constructor <;> linarith
    have h2 : |Real.sin (2 * Real.pi * (k + 1 : ℕ) * x) - bMom D.h (k + 1)| ≤ 2 := by
      have := Real.abs_sin_le_one (2 * Real.pi * (k + 1 : ℕ) * x)
      have := D.abs_bMom_le_one (k + 1)
      rw [abs_le] at *; constructor <;> linarith
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (j + 1 : ℕ) * x) - bMom D.h (j + 1))]
  have hexp : (fun x => D.h x * S x ^ 2) = fun x => ∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, T j k x := by
    ext x
    simp only [S, T, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hTint j k))] at h0
  have hsum : (∑ j ∈ Finset.range Lb, ∫ x, ∑ k ∈ Finset.range Lb, T j k x) =
      ∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, ∫ x, T j k x :=
    Finset.sum_congr rfl fun j _ => integral_finset_sum _ (fun k _ => hTint j k)
  rw [hsum] at h0
  let M : ℕ → ℕ → ℝ := fun j k => ∫ x, T j k x
  have hMsym : ∀ j k, M k j = M j k := fun j k => by
    simp only [M, T]; congr 1; ext x; ring
  have hpart : (∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, M j k) =
      (∑ j ∈ Finset.range Lb, M j j) +
      2 * ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), M j k := by
    have h2 : (∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, M j k) =
        (∑ j ∈ Finset.range Lb, M j j) +
        (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), M j k) +
        (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => k < j), M j k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < Lb := Finset.mem_range.mp hj
      have hp : Finset.range Lb =
          insert j ((Finset.range Lb).filter (fun k => j < k) ∪ (Finset.range Lb).filter (fun k => k < j)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]; omega
      conv_lhs => rw [hp]
      rw [Finset.sum_insert, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      · simp only [Finset.mem_union, Finset.mem_filter]; omega
    have hswap : (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => k < j), M j k) =
        ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), M j k := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [hMsym]
    linarith
  rw [show (∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, ∫ x, T j k x) =
      ∑ j ∈ Finset.range Lb, ∑ k ∈ Finset.range Lb, M j k from rfl, hpart] at h0
  have hd : ∀ j, M j j = v j ^ 2 * ((1 - aMom D.h (2 * (j + 1))) / 2 - bMom D.h (j + 1) ^ 2) := by
    intro j
    simp only [M, T, integral_const_mul, hcross j j (le_refl j), Nat.sub_self, D.aMom_zero]
    rw [show j + j + 2 = 2 * (j + 1) by omega]; ring
  have ho : ∀ j k, j < k → M j k =
      v j * v k * ((aMom D.h (k - j) - aMom D.h (j + k + 2)) / 2 - bMom D.h (j + 1) * bMom D.h (k + 1)) := by
    intro j k hjk
    simp only [M, T, integral_const_mul, hcross j k (le_of_lt hjk)]
  have h1 : (∑ j ∈ Finset.range Lb, M j j) =
      ∑ j ∈ Finset.range Lb, v j ^ 2 * ((1 - aMom D.h (2 * (j + 1))) / 2 - bMom D.h (j + 1) ^ 2) :=
    Finset.sum_congr rfl fun j _ => hd j
  have h2 : (∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k), M j k) =
      ∑ j ∈ Finset.range Lb, ∑ k ∈ (Finset.range Lb).filter (fun k => j < k),
        v j * v k * ((aMom D.h (k - j) - aMom D.h (j + k + 2)) / 2 - bMom D.h (j + 1) * bMom D.h (k + 1)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ho j k (Finset.mem_filter.mp hk).2
  linarith


lemma pCell_nonneg (d j : ℕ) : 0 ≤ pCell D.h d j :=
  setIntegral_nonneg measurableSet_Icc fun x _ => D.hh0 x

lemma sum_pCell_eq_one {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ Finset.range d, pCell D.h d j) = 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : ∀ n : ℕ, n ≤ d →
      (∑ j ∈ Finset.range n, pCell D.h d j) =
        ∫ x in (-1 / 4 : ℝ)..(-1 / 4 + (n : ℝ) / (2 * (d : ℝ))), D.h x := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
      unfold pCell
      have hle : (-1 / 4 : ℝ) + (m : ℝ) / (2 * (d : ℝ)) ≤ -1 / 4 + ((m + 1 : ℕ) : ℝ) / (2 * (d : ℝ)) := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        gcongr
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_add_adjacent_intervals D.hh_int.intervalIntegrable D.hh_int.intervalIntegrable]
  have heq := h1 d (le_refl d)
  have htop : (-1 / 4 : ℝ) + (d : ℝ) / (2 * (d : ℝ)) = 1 / 4 := by field_simp [hdR.ne']; ring
  rw [htop, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at heq
  rw [heq]
  have hall : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), D.h x) = ∫ x, D.h x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hlt : 1 / 4 < |x| := by
      simp only [Set.mem_Icc, not_and, not_le] at hx
      by_cases h1 : -1 / 4 ≤ x
      · exact (hx h1).trans_le (le_abs_self x)
      · push Not at h1; exact (by linarith : 1 / 4 < -x).trans_le (neg_le_abs x)
    exact D.hh_supp x hlt
  rw [hall, D.hh_one]

lemma cell_integral_bounds {d : ℕ} (hd : 0 < d) {φ : ℝ → ℝ} (hφ : Continuous φ) (hB : ∃ B, ∀ x, |φ x| ≤ B)
    (lo hi : ℕ → ℝ)
    (hlo : ∀ j < d, ∀ x ∈ Set.Icc (-1 / 4 + (j : ℝ) / (2 * (d : ℝ))) (-1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * (d : ℝ))), lo j ≤ φ x)
    (hhi : ∀ j < d, ∀ x ∈ Set.Icc (-1 / 4 + (j : ℝ) / (2 * (d : ℝ))) (-1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * (d : ℝ))), φ x ≤ hi j) :
    (∑ j ∈ Finset.range d, lo j * pCell D.h d j) ≤ (∫ x, D.h x * φ x) ∧
    (∫ x, D.h x * φ x) ≤ (∑ j ∈ Finset.range d, hi j * pCell D.h d j) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hint := D.h_mul_cont_integrable hφ hB
  have hsum_int : ∀ n : ℕ, n ≤ d →
      (∑ j ∈ Finset.range n, ∫ x in Set.Icc (-1 / 4 + (j : ℝ) / (2 * (d : ℝ))) (-1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * (d : ℝ))),
          D.h x * φ x) =
        ∫ x in (-1 / 4 : ℝ)..(-1 / 4 + (n : ℝ) / (2 * (d : ℝ))), D.h x * φ x := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
      have hle : (-1 / 4 : ℝ) + (m : ℝ) / (2 * (d : ℝ)) ≤ -1 / 4 + ((m + 1 : ℕ) : ℝ) / (2 * (d : ℝ)) := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        gcongr
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable hint.intervalIntegrable]
  have htot : (∫ x, D.h x * φ x) = ∑ j ∈ Finset.range d,
      ∫ x in Set.Icc (-1 / 4 + (j : ℝ) / (2 * (d : ℝ))) (-1 / 4 + ((j + 1 : ℕ) : ℝ) / (2 * (d : ℝ))), D.h x * φ x := by
    have heq := hsum_int d (le_refl d)
    have htop : (-1 / 4 : ℝ) + (d : ℝ) / (2 * (d : ℝ)) = 1 / 4 := by field_simp [hdR.ne']; ring
    rw [htop, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at heq
    rw [heq]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hlt : 1 / 4 < |x| := by
      simp only [Set.mem_Icc, not_and, not_le] at hx
      by_cases h1 : -1 / 4 ≤ x
      · exact (hx h1).trans_le (le_abs_self x)
      · push Not at h1; exact (by linarith : 1 / 4 < -x).trans_le (neg_le_abs x)
    simp [D.hh_supp x hlt]
  rw [htot]
  constructor
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold pCell
    rw [← integral_const_mul]
    refine setIntegral_mono_on (D.hh_int.integrableOn.const_mul (lo j)) hint.integrableOn measurableSet_Icc ?_
    intro x hx
    calc lo j * D.h x = D.h x * lo j := mul_comm _ _
      _ ≤ D.h x * φ x := mul_le_mul_of_nonneg_left (hlo j hj' x hx) (D.hh0 x)
  · refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold pCell
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint.integrableOn (D.hh_int.integrableOn.const_mul (hi j)) measurableSet_Icc ?_
    intro x hx
    calc D.h x * φ x ≤ D.h x * hi j := mul_le_mul_of_nonneg_left (hhi j hj' x hx) (D.hh0 x)
      _ = hi j * D.h x := mul_comm _ _

lemma secant_nonneg {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    0 ≤ (lo + hi) * x - lo * hi - x ^ 2 := by nlinarith

lemma mccormick_nonneg_ll {x y xl yl : ℝ} (hx : xl ≤ x) (hy : yl ≤ y) :
    0 ≤ x * y - xl * y - yl * x + xl * yl := by nlinarith

lemma mccormick_nonneg_hh {x y xh yh : ℝ} (hx : x ≤ xh) (hy : y ≤ yh) :
    0 ≤ x * y - xh * y - yh * x + xh * yh := by nlinarith

lemma mccormick_nonneg_lh {x y xl yh : ℝ} (hx : xl ≤ x) (hy : y ≤ yh) :
    0 ≤ -(x * y) + xl * y + yh * x - xl * yh := by nlinarith

lemma mccormick_nonneg_hl {x y xh yl : ℝ} (hx : x ≤ xh) (hy : yl ≤ y) :
    0 ≤ -(x * y) + xh * y + yl * x - xh * yl := by nlinarith

end NormDensity

end C1aLower.A1.SineSDPMath
