/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345Period2Math at 484d092 for weighted real kernels. -/
module
public import C1aLowerBound.Extension.P2Loss
import all C1aLowerBound.A1.M345Period2Math
@[expose] public section
namespace C1aLower.A1.M345.Perturbed
open MeasureTheory Real Complex Finset C1aLower.A1.SineSDPMath
noncomputable section
abbrev Kernel := ℤ → Bool → ℝ
def rawF (u : ℕ → ℝ) (f : Kernel) :=
  ∑ i ∈ range 20, ∑ j ∈ range 20, u i * u j * evalPairedRaw f 20 i j
variable (u : ℕ → ℝ)
lemma plusF (f g : Kernel) :
    rawF u (fun m b => f m b + g m b) = rawF u f + rawF u g := by
  simp only [rawF,evalPairedRaw,evalPairedLoop_add,mul_add,sum_add_distrib]
lemma timesF (c : ℝ) (f : Kernel) :
    rawF u (fun m b => c * f m b) = c * rawF u f := by
  simp only [rawF,evalPairedRaw,evalPairedLoop_const_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def realK (f : ℤ → ℝ) : Kernel := fun m b => if b then 0 else f m
def wave (x : ℝ) (m : ℤ) := Real.cos (Real.pi * (m : ℝ) * x)
lemma wave_pos (x : ℝ) : 0 ≤ rawF u (realK (wave x)) := by
  let E : ℝ → ℤ → Bool → ℝ := fun t m im =>
    let e := Complex.exp (Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
    if im then e.im else e.re
  have hE_eq : ∀ t (m : ℤ) (im : Bool), E t m im =
      if im then Real.sin (Real.pi * (m : ℝ) * t) else Real.cos (Real.pi * (m : ℝ) * t) := by
    intro t m im
    have harg : Real.pi * Complex.I * (m : ℂ) * (t : ℂ) =
        ((Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [E, harg, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    · simp only [↓reduceIte, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

  have hp (t : ℝ) : 0 ≤ rawF u (E t) := by
    unfold rawF
    rw [← pairPolyC_normSq]
    exact Complex.normSq_nonneg _
  have he : realK (wave x) = fun m b => (1/2:ℝ) * (E x m b + E (-x) m b) := by
    funext m b
    cases b <;> simp [hE_eq,realK,wave] <;> ring
  rw [he,timesF,plusF]
  exact mul_nonneg (by norm_num) (add_nonneg (hp _) (hp _))

lemma integrateF {μ : ℝ → ℝ}
    (hμ0 : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ μ t)
    (hμ_int : IntervalIntegrable μ volume (-1 / 2 : ℝ) (1 / 2))
    (F : ℝ → ℤ → ℝ) (g : ℤ → ℝ)
    (hc : ∀ m, Continuous (fun t => F t m))
    (hi : ∀ m, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * F t m) = g m)
    (hp : ∀ t, 0 ≤ rawF u (realK (F t))) : 0 ≤ rawF u (realK g) := by
  let n := 20
  let E := fun t => realK (F t)
  let f := realK g
  have hE_cont : ∀ m im, Continuous (fun t => E t m im) := by
    intro m im; cases im <;> simp [E,realK,hc,continuous_const]
  have hE_int : ∀ m im, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * E t m im) = f m im := by
    intro m im; cases im
    · exact hi m
    · simp [E,f,realK]
  have h0 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * rawF u (E t) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (hμ0 t ht) (hp t)
  have heq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * rawF u (E t)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f n i j := by
    simp_rw [rawF, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (fun t => μ t * (u i * u j * evalPairedRaw (E t) n i j)) =
              fun t => (u i * u j) * (μ t * evalPairedRaw (E t) n i j) by ext t; ring,
            intervalIntegral.integral_const_mul]
        congr 1; exact integral_mul_evalPairedLoop hμ_int E f hE_cont hE_int _ _
      · intro j _
        exact hμ_int.mul_continuousOn
          (continuous_const.mul (continuous_evalPairedLoop E hE_cont (pair i (n - 1)) (pair j (n - 1)))).continuousOn
    · intro i _
      simp_rw [← Finset.mul_sum]
      exact hμ_int.mul_continuousOn
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_evalPairedLoop E hE_cont (pair i (n - 1)) (pair j (n - 1)))).continuousOn
  rw [heq] at h0
  exact h0


lemma prod_pos (x y : ℝ) : 0 ≤ rawF u (realK fun m => wave x m * wave y m) := by
  have he : (realK fun m => wave x m * wave y m) =
      fun m b => (1/2:ℝ)*(realK (wave (x+y)) m b + realK (wave (x-y)) m b) := by
    funext m b
    cases b <;> simp [realK,wave,mul_add,mul_sub,Real.cos_add,Real.cos_sub] <;> ring
  rw [he,timesF,plusF]
  exact mul_nonneg (by norm_num) (add_nonneg (wave_pos u _) (wave_pos u _))

lemma sinc_wave (x : ℝ) : 0 ≤ rawF u (realK fun m => wave x m * sincExact m) := by
  refine integrateF u (μ := fun _ => 1) (by intros; norm_num) intervalIntegrable_const
    (fun t m => wave x m * wave t m) _ (by intro m; unfold wave; fun_prop) ?_ (prod_pos u x)
  intro m
  simp only [one_mul,wave,intervalIntegral.integral_const_mul,integral_cos_half_eq_sincExact]
lemma sinc_sq : 0 ≤ rawF u (realK fun m => sincExact m * sincExact m) := by
  refine integrateF u (μ := fun _ => 1) (by intros; norm_num) intervalIntegrable_const
    (fun t m => wave t m * sincExact m) _ (by intro m; unfold wave; fun_prop) ?_ (sinc_wave u)
  intro m
  simp only [one_mul,wave,intervalIntegral.integral_mul_const,integral_cos_half_eq_sincExact]
def spike (m : ℤ) : ℝ := if m = 0 then 1 else 0
lemma complement (m : ℤ) : wave 1 m * sincExact m = 2 * spike m - sincExact m := by
  by_cases h : m = 0
  · norm_num [h,spike,wave,sincExact]
  have ht : Real.sin (Real.pi * (m : ℝ)/2) * Real.cos (Real.pi * (m : ℝ)/2) = 0 := by
    have hf := Real.sin_two_mul (Real.pi * (m : ℝ)/2)
    rw [show 2*(Real.pi * (m : ℝ)/2) = (m : ℝ)*Real.pi by ring,Real.sin_int_mul_pi] at hf
    linarith
  simp only [wave,mul_one,sincExact,spike,ite_eq_right h,mul_zero,zero_sub]
  rw [show Real.cos (Real.pi * (m : ℝ)) = 2*Real.cos (Real.pi * (m : ℝ)/2)^2-1 by
        rw [← Real.cos_two_mul]; congr 1; ring,← mul_div_assoc,← neg_div]
  congr 1
  linear_combination 2 * Real.cos (Real.pi * (m : ℝ)/2) * ht
lemma comp_wave (x : ℝ) :
    0 ≤ rawF u (realK fun m => wave x m * (2 * spike m - sincExact m)) := by
  have he : (realK fun m => wave x m * (2 * spike m - sincExact m)) =
      fun m b => (1/2:ℝ)*(realK (fun k => wave (x+1) k * sincExact k) m b +
        realK (fun k => wave (x-1) k * sincExact k) m b) := by
    funext m b
    simp only [realK,← complement]
    cases b <;> simp [realK,wave,mul_add,mul_sub,Real.cos_add,Real.cos_sub] <;> ring
  rw [he,timesF,plusF]
  exact mul_nonneg (by norm_num) (add_nonneg (sinc_wave u _) (sinc_wave u _))
lemma comp_pos (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) :
    0 ≤ rawF u (realK fun m => evalR_exact D m false * (2 * spike m - sincExact m)) := by
  refine integrateF u (μ := remDensity D) (fun _ ht => remDensity_nonneg D hΩ ht)
    (remDensity_intervalIntegrable D) (fun t m => wave t m * (2 * spike m - sincExact m)) _
    (by intro m; unfold wave; fun_prop) ?_ (comp_wave u)
  intro m
  simp only [wave,← mul_assoc,intervalIntegral.integral_mul_const,integral_remDensity_cos_half]
#print axioms comp_pos
end
end C1aLower.A1.M345.Perturbed
