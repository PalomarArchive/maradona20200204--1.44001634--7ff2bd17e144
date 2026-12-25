/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345Period2Math and M345Period2Sound (484d092).
Exact change of cap, retaining the original rounding errors. -/
module
public import C1aLowerBound.A1.M345Period2Math
import all C1aLowerBound.A1.M345Period2Math
@[expose] public section

namespace C1aLower.A1.M345.Perturbed
open MeasureTheory Set Real Complex Finset
open C1aLower.A1 C1aLower.A1.SineSDPMath
noncomputable section
noncomputable def evalR_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then -SHalf D m else (72000817 / 50000000 : ℝ) * sincExact m - CHalf D m

noncomputable def evalCosine_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  evalR_exact D (m + 1) imag + evalR_exact D (m - 1) imag

noncomputable def evalAuto_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then 0
  else VHalf D m + ((72000817 / 50000000 : ℝ) * sincExact m) ^ 2 - 2 * ((72000817 / 50000000 : ℝ) * sincExact m) * CHalf D m
noncomputable def remDensity (D : NormDensity) (t : ℝ) : ℝ :=
  (72000817 / 50000000 : ℝ) - conv D.h t

lemma remDensity_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : 0 ≤ remDensity D t := by
  unfold remDensity; linarith [D.hΩ_bdd t ht, hΩ]

lemma remDensity_intervalIntegrable (D : NormDensity) :
    IntervalIntegrable (remDensity D) volume (-1 / 2 : ℝ) (1 / 2) :=
  intervalIntegrable_const.sub (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable

lemma integral_remDensity_cos_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), remDensity D t * Real.cos (Real.pi * (m : ℝ) * t)) =
      evalR_exact D m false := by
  have hpt : (fun t => remDensity D t * Real.cos (Real.pi * (m : ℝ) * t)) =
      fun t => (72000817 / 50000000 : ℝ) * Real.cos (Real.pi * (m : ℝ) * t) -
        conv D.h t * Real.cos (Real.pi * (m : ℝ) * t) := by
    ext t; unfold remDensity; ring
  rw [hpt, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable.mul_continuousOn
          (by fun_prop : Continuous _).continuousOn),
      intervalIntegral.integral_const_mul, integral_cos_half_eq_sincExact, integral_conv_cos_half]
  rfl

lemma integral_remDensity_sin_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), remDensity D t * Real.sin (Real.pi * (m : ℝ) * t)) =
      evalR_exact D m true := by
  have hpt : (fun t => remDensity D t * Real.sin (Real.pi * (m : ℝ) * t)) =
      fun t => (72000817 / 50000000 : ℝ) * Real.sin (Real.pi * (m : ℝ) * t) -
        conv D.h t * Real.sin (Real.pi * (m : ℝ) * t) := by
    ext t; unfold remDensity; ring
  rw [hpt, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable.mul_continuousOn
          (by fun_prop : Continuous _).continuousOn),
      intervalIntegral.integral_const_mul, integral_sin_half_eq_zero, integral_conv_sin_half]
  simp [evalR_exact]

def newR (D : NormDensity) (m : ℤ) (im : Bool) :=
  evalR_round D m im + (LSCALE : ℝ) * (evalR_exact D m im - C1aLower.A1.M345.evalR_exact D m im)
lemma errR (D : NormDensity) (m : ℤ) (im : Bool) :
    |newR D m im - (LSCALE : ℝ) * evalR_exact D m im| ≤ 1 := by
  unfold newR
  rw [show evalR_round D m im + (LSCALE : ℝ) * (evalR_exact D m im - C1aLower.A1.M345.evalR_exact D m im) -
      (LSCALE : ℝ) * evalR_exact D m im =
      evalR_round D m im - (LSCALE : ℝ) * C1aLower.A1.M345.evalR_exact D m im by ring]
  exact evalR_round_err D m im
theorem pairedEntry_R_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
      u i * u j * evalPairedEntry (newR D) 20 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 1) (by norm_num) (by norm_num) (errR D) u ?_
  exact pairedRaw_nonneg_of_density (fun _ ht => remDensity_nonneg D hΩ ht)
    (remDensity_intervalIntegrable D) (evalR_exact D)
    (integral_remDensity_cos_half D) (integral_remDensity_sin_half D) 20 u


def newCosine (D : NormDensity) (m : ℤ) (im : Bool) :=
  evalCosine_round D m im + (LSCALE : ℝ) * (evalCosine_exact D m im - C1aLower.A1.M345.evalCosine_exact D m im)
lemma errCosine (D : NormDensity) (m : ℤ) (im : Bool) :
    |newCosine D m im - (LSCALE : ℝ) * evalCosine_exact D m im| ≤ 2 := by
  unfold newCosine
  rw [show evalCosine_round D m im + (LSCALE : ℝ) * (evalCosine_exact D m im - C1aLower.A1.M345.evalCosine_exact D m im) -
      (LSCALE : ℝ) * evalCosine_exact D m im =
      evalCosine_round D m im - (LSCALE : ℝ) * C1aLower.A1.M345.evalCosine_exact D m im by ring]
  exact evalCosine_round_err D m im
theorem pairedEntry_Cos_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
      u i * u j * evalPairedEntry (newCosine D) 19 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 2) (by norm_num) (by norm_num) (errCosine D) u ?_
  let μ : ℝ → ℝ := fun t => remDensity D t * (2 * Real.cos (Real.pi * t))
  have hμ0 : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ μ t := by
    intro t ht
    refine mul_nonneg (remDensity_nonneg D hΩ ht) (mul_nonneg zero_le_two ?_)
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hμ_int : IntervalIntegrable μ volume (-1 / 2 : ℝ) (1 / 2) :=
    (remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn
  have hre : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Real.cos (Real.pi * (m : ℝ) * t)) =
      evalCosine_exact D m false := by
    intro m
    have hpt : (fun t => μ t * Real.cos (Real.pi * (m : ℝ) * t)) =
        fun t => remDensity D t * Real.cos (Real.pi * ((m + 1 : ℤ) : ℝ) * t) +
          remDensity D t * Real.cos (Real.pi * ((m - 1 : ℤ) : ℝ) * t) := by
      ext t; simp only [μ]
      have hc1 : Real.cos (Real.pi * ((m + 1 : ℤ) : ℝ) * t) =
          Real.cos (Real.pi * (m : ℝ) * t + Real.pi * t) := by congr 1; push_cast; ring
      have hc2 : Real.cos (Real.pi * ((m - 1 : ℤ) : ℝ) * t) =
          Real.cos (Real.pi * (m : ℝ) * t - Real.pi * t) := by congr 1; push_cast; ring
      rw [hc1, hc2, Real.cos_add, Real.cos_sub]; ring
    rw [hpt, intervalIntegral.integral_add
          ((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn)
          ((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn),
        integral_remDensity_cos_half, integral_remDensity_cos_half]
    rfl
  have him : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Real.sin (Real.pi * (m : ℝ) * t)) =
      evalCosine_exact D m true := by
    intro m
    have hpt : (fun t => μ t * Real.sin (Real.pi * (m : ℝ) * t)) =
        fun t => remDensity D t * Real.sin (Real.pi * ((m + 1 : ℤ) : ℝ) * t) +
          remDensity D t * Real.sin (Real.pi * ((m - 1 : ℤ) : ℝ) * t) := by
      ext t; simp only [μ]
      have hs1 : Real.sin (Real.pi * ((m + 1 : ℤ) : ℝ) * t) =
          Real.sin (Real.pi * (m : ℝ) * t + Real.pi * t) := by congr 1; push_cast; ring
      have hs2 : Real.sin (Real.pi * ((m - 1 : ℤ) : ℝ) * t) =
          Real.sin (Real.pi * (m : ℝ) * t - Real.pi * t) := by congr 1; push_cast; ring
      rw [hs1, hs2, Real.sin_add, Real.sin_sub]; ring
    rw [hpt, intervalIntegral.integral_add
          ((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn)
          ((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn),
        integral_remDensity_sin_half, integral_remDensity_sin_half]
    rfl
  exact pairedRaw_nonneg_of_density hμ0 hμ_int (evalCosine_exact D) hre him 19 u


def newAuto (D : NormDensity) (m : ℤ) (im : Bool) :=
  evalAuto_round D m im + (LSCALE : ℝ) * (evalAuto_exact D m im - C1aLower.A1.M345.evalAuto_exact D m im)
lemma errAuto (D : NormDensity) (m : ℤ) (im : Bool) :
    |newAuto D m im - (LSCALE : ℝ) * evalAuto_exact D m im| ≤ 2 := by
  unfold newAuto
  rw [show evalAuto_round D m im + (LSCALE : ℝ) * (evalAuto_exact D m im - C1aLower.A1.M345.evalAuto_exact D m im) -
      (LSCALE : ℝ) * evalAuto_exact D m im =
      evalAuto_round D m im - (LSCALE : ℝ) * C1aLower.A1.M345.evalAuto_exact D m im by ring]
  exact evalAuto_round_err D m im
theorem pairedEntry_Auto_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
      u i * u j * evalPairedEntry (newAuto D) 20 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 2) (by norm_num) (by norm_num) (errAuto D) u ?_
  let E : ℝ → ℝ → ℤ → Bool → ℝ := fun x y m im =>
    let e := Complex.exp (Real.pi * Complex.I * (m : ℂ) * ((x - y : ℝ) : ℂ))
    if im then e.im else e.re
  let G : ℝ → ℤ → Bool → ℝ := fun x m im =>
    if im then
      Real.sin (Real.pi * (m : ℝ) * x) * evalR_exact D m false -
      Real.cos (Real.pi * (m : ℝ) * x) * evalR_exact D m true
    else
      Real.cos (Real.pi * (m : ℝ) * x) * evalR_exact D m false +
      Real.sin (Real.pi * (m : ℝ) * x) * evalR_exact D m true
  have hE_eq : ∀ x y (m : ℤ) (im : Bool), E x y m im =
      if im then Real.sin (Real.pi * (m : ℝ) * (x - y))
      else Real.cos (Real.pi * (m : ℝ) * (x - y)) := by
    intro x y m im
    have harg : Real.pi * Complex.I * (m : ℂ) * ((x - y : ℝ) : ℂ) =
        ((Real.pi * (m : ℝ) * (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [E, harg, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    · simp only [↓reduceIte, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hE_cont : ∀ x m im, Continuous (fun y => E x y m im) := by
    intro x m im; simp_rw [hE_eq]; cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hG_cont : ∀ m im, Continuous (fun x => G x m im) := by
    intro m im; cases im <;> simp only [G, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hEy_int : ∀ x m im, (∫ y in (-1 / 2 : ℝ)..(1 / 2), remDensity D y * E x y m im) = G x m im := by
    intro x m im
    simp_rw [hE_eq]
    cases im
    · simp only [G, Bool.false_eq_true, ↓reduceIte]
      have hpt : (fun y => remDensity D y * Real.cos (Real.pi * (m : ℝ) * (x - y))) =
          fun y => Real.cos (Real.pi * (m : ℝ) * x) * (remDensity D y * Real.cos (Real.pi * (m : ℝ) * y)) +
                   Real.sin (Real.pi * (m : ℝ) * x) * (remDensity D y * Real.sin (Real.pi * (m : ℝ) * y)) := by
        ext y
        rw [show Real.pi * (m : ℝ) * (x - y) = Real.pi * (m : ℝ) * x - Real.pi * (m : ℝ) * y by ring,
            Real.cos_sub]
        ring
      rw [hpt, intervalIntegral.integral_add
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _)
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_remDensity_cos_half, integral_remDensity_sin_half]
    · simp only [G, ↓reduceIte]
      have hpt : (fun y => remDensity D y * Real.sin (Real.pi * (m : ℝ) * (x - y))) =
          fun y => Real.sin (Real.pi * (m : ℝ) * x) * (remDensity D y * Real.cos (Real.pi * (m : ℝ) * y)) -
                   Real.cos (Real.pi * (m : ℝ) * x) * (remDensity D y * Real.sin (Real.pi * (m : ℝ) * y)) := by
        ext y
        rw [show Real.pi * (m : ℝ) * (x - y) = Real.pi * (m : ℝ) * x - Real.pi * (m : ℝ) * y by ring,
            Real.sin_sub]
        ring
      rw [hpt, intervalIntegral.integral_sub
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _)
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_remDensity_cos_half, integral_remDensity_sin_half]
  have hGx_int : ∀ m im, (∫ x in (-1 / 2 : ℝ)..(1 / 2), remDensity D x * G x m im) = evalAuto_exact D m im := by
    intro m im
    cases im
    · simp only [G, Bool.false_eq_true, ↓reduceIte]
      have hpt : (fun x => remDensity D x * (Real.cos (Real.pi * (m : ℝ) * x) * evalR_exact D m false +
            Real.sin (Real.pi * (m : ℝ) * x) * evalR_exact D m true)) =
          fun x => evalR_exact D m false * (remDensity D x * Real.cos (Real.pi * (m : ℝ) * x)) +
                   evalR_exact D m true * (remDensity D x * Real.sin (Real.pi * (m : ℝ) * x)) := by
        ext x; ring
      rw [hpt, intervalIntegral.integral_add
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _)
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_remDensity_cos_half, integral_remDensity_sin_half]
      simp only [evalR_exact, evalAuto_exact, Bool.false_eq_true, ↓reduceIte]
      have hV := CHalf_sq_add_SHalf_sq D m
      nlinarith
    · simp only [G, ↓reduceIte]
      have hpt : (fun x => remDensity D x * (Real.sin (Real.pi * (m : ℝ) * x) * evalR_exact D m false -
            Real.cos (Real.pi * (m : ℝ) * x) * evalR_exact D m true)) =
          fun x => evalR_exact D m false * (remDensity D x * Real.sin (Real.pi * (m : ℝ) * x)) -
                   evalR_exact D m true * (remDensity D x * Real.cos (Real.pi * (m : ℝ) * x)) := by
        ext x; ring
      rw [hpt, intervalIntegral.integral_sub
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _)
            (((remDensity_intervalIntegrable D).mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_remDensity_sin_half, integral_remDensity_cos_half]
      simp only [evalAuto_exact, ↓reduceIte]; ring
  have hinner : ∀ x : ℝ,
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), remDensity D y * Complex.normSq (pairPolyC 20 u (x - y))) =
      ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20, u i * u j * evalPairedRaw (G x) 20 i j := by
    intro x
    simp_rw [pairPolyC_normSq, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (fun y => remDensity D y * (u i * u j * evalPairedRaw (E x y) 20 i j)) =
              fun y => (u i * u j) * (remDensity D y * evalPairedRaw (E x y) 20 i j) by ext y; ring,
            intervalIntegral.integral_const_mul]
        congr 1
        exact integral_mul_evalPairedLoop (remDensity_intervalIntegrable D) (E x) (G x)
          (hE_cont x) (hEy_int x) (pair i 19) (pair j 19)
      · intro j _
        exact (remDensity_intervalIntegrable D).mul_continuousOn
          (continuous_const.mul (continuous_evalPairedLoop (E x) (hE_cont x) (pair i 19) (pair j 19))).continuousOn
    · intro i _
      simp_rw [← Finset.mul_sum]
      exact (remDensity_intervalIntegrable D).mul_continuousOn
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_evalPairedLoop (E x) (hE_cont x) (pair i 19) (pair j 19))).continuousOn
  have h0 : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      remDensity D x * ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        remDensity D y * Complex.normSq (pairPolyC 20 u (x - y)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      mul_nonneg (remDensity_nonneg D hΩ hx)
        (intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
          mul_nonneg (remDensity_nonneg D hΩ hy) (Complex.normSq_nonneg _))
  have houter : (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      remDensity D x * ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        remDensity D y * Complex.normSq (pairPolyC 20 u (x - y))) =
      ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20, u i * u j * evalPairedRaw (evalAuto_exact D) 20 i j := by
    simp_rw [hinner, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (fun x => remDensity D x * (u i * u j * evalPairedRaw (G x) 20 i j)) =
              fun x => (u i * u j) * (remDensity D x * evalPairedRaw (G x) 20 i j) by ext x; ring,
            intervalIntegral.integral_const_mul]
        congr 1
        exact integral_mul_evalPairedLoop (remDensity_intervalIntegrable D) G (evalAuto_exact D)
          hG_cont hGx_int (pair i 19) (pair j 19)
      · intro j _
        exact (remDensity_intervalIntegrable D).mul_continuousOn
          (continuous_const.mul (continuous_evalPairedLoop G hG_cont (pair i 19) (pair j 19))).continuousOn
    · intro i _
      simp_rw [← Finset.mul_sum]
      exact (remDensity_intervalIntegrable D).mul_continuousOn
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_evalPairedLoop G hG_cont (pair i 19) (pair j 19))).continuousOn
  linarith


end
end C1aLower.A1.M345.Perturbed
