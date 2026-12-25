/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.SineSDPMath
public import C1aLowerBound.A1.M345Period2Data

/-!
# Period-2 Analytic Soundness (`M345Period2Math`)

Proves every analytical inequality for the period-2 extension (`mtest.py`):
1. Half-integer Fourier moments (`aHalf`, `bHalf`, `AHalf`, `CHalf`, `SHalf`, `VHalf`),
   bounds, parity, and even-index identification with `aMom`/`bMom`.
2. Machin `π` enclosure (`314159265358979323846 / 10^20 < π < 314159265358979323847 / 10^20`).
3. Half-step sampling error bounds (`windowTaps29` via pure-`Int` Bernstein + `samplingTapsNum d`
   via binomial power series) and square/product rounding error bounds.
4. Modulated seam windows (`4 cos^3(πt)` and `16 cos^5(πt)`): exact Fourier series,
   `ℓ^2` Bessel bound, and truncated integer-rounded error bounds.
5. Half-integer orthonormal Bessel inequality and all 13 PSD blocks (10 rank-1 `2×2` blocks +
   3 paired Toeplitz blocks `R`, `2 cos(πt) R`, `R * R̃` with `10^6` diagonal allowance).
-/

@[expose] public section

namespace C1aLower.A1.M345

open MeasureTheory Set Real Complex Finset
open C1aLower.A1 C1aLower.A1.SineSDPMath

/-! ## Section 1: Rounding Helper & Half-Integer Fourier Moments -/

lemma abs_roundDiv_sub_le_half (p : ℤ) {q : ℤ} (hq : 0 < q) :
    |(roundDiv p q : ℝ) - (p : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hdiv : q * (p.ediv q) + p.emod q = p := Int.mul_ediv_add_emod p q
  have hr0 : 0 ≤ p.emod q := Int.emod_nonneg p hq.ne'
  have hrq : p.emod q < q := Int.emod_lt_of_pos p hq
  have hp_eq : (p : ℝ) / (q : ℝ) = (p.ediv q : ℝ) + (p.emod q : ℝ) / (q : ℝ) := by
    have h1 : (p : ℝ) = (q : ℝ) * (p.ediv q : ℝ) + (p.emod q : ℝ) := by exact_mod_cast hdiv.symm
    rw [h1]; field_simp [hqR.ne']
  have hr0R : (0 : ℝ) ≤ (p.emod q : ℝ) := by exact_mod_cast hr0
  have hrqR : (p.emod q : ℝ) < (q : ℝ) := by exact_mod_cast hrq
  unfold roundDiv
  dsimp only
  rw [hp_eq]
  split_ifs with h1 h2 h3
  · have h1R : 2 * (p.emod q : ℝ) < (q : ℝ) := by exact_mod_cast h1
    rw [show (p.ediv q : ℝ) - ((p.ediv q : ℝ) + (p.emod q : ℝ) / (q : ℝ)) =
        -((p.emod q : ℝ) / (q : ℝ)) by ring, abs_neg, abs_of_nonneg (div_nonneg hr0R hqR.le)]
    rw [div_le_iff₀ hqR]; linarith
  · have h2R : (q : ℝ) < 2 * (p.emod q : ℝ) := by exact_mod_cast h2
    rw [show ((p.ediv q + 1 : ℤ) : ℝ) - ((p.ediv q : ℝ) + (p.emod q : ℝ) / (q : ℝ)) =
        1 - (p.emod q : ℝ) / (q : ℝ) by push_cast; ring]
    have hnn : 0 ≤ 1 - (p.emod q : ℝ) / (q : ℝ) := by
      rw [sub_nonneg, div_le_one hqR]; linarith
    rw [abs_of_nonneg hnn]
    have : (1 / 2 : ℝ) ≤ (p.emod q : ℝ) / (q : ℝ) := by rw [le_div_iff₀ hqR]; linarith
    linarith
  · have hEq : 2 * (p.emod q : ℝ) = (q : ℝ) := by exact_mod_cast (by omega : 2 * p.emod q = q)
    have hhalf : (p.emod q : ℝ) / (q : ℝ) = 1 / 2 := by rw [div_eq_iff hqR.ne']; linarith
    rw [hhalf]; norm_num
  · have hEq : 2 * (p.emod q : ℝ) = (q : ℝ) := by exact_mod_cast (by omega : 2 * p.emod q = q)
    have hhalf : (p.emod q : ℝ) / (q : ℝ) = 1 / 2 := by rw [div_eq_iff hqR.ne']; linarith
    push_cast; rw [hhalf]; norm_num

noncomputable def aHalf (D : NormDensity) (m : ℤ) : ℝ :=
  ∫ x, D.h x * Real.cos (Real.pi * (m : ℝ) * x)

noncomputable def bHalf (D : NormDensity) (m : ℤ) : ℝ :=
  ∫ x, D.h x * Real.sin (Real.pi * (m : ℝ) * x)

noncomputable def AHalf (D : NormDensity) (m : ℤ) : ℝ :=
  aHalf D m ^ 2 + bHalf D m ^ 2

noncomputable def CHalf (D : NormDensity) (m : ℤ) : ℝ :=
  aHalf D m ^ 2 - bHalf D m ^ 2

noncomputable def SHalf (D : NormDensity) (m : ℤ) : ℝ :=
  2 * aHalf D m * bHalf D m

noncomputable def VHalf (D : NormDensity) (m : ℤ) : ℝ :=
  AHalf D m ^ 2

lemma h_mul_cos_half_integrable (D : NormDensity) (m : ℤ) :
    Integrable (fun x => D.h x * Real.cos (Real.pi * (m : ℝ) * x)) :=
  D.h_mul_cont_integrable (by fun_prop) ⟨1, fun _ => Real.abs_cos_le_one _⟩

lemma h_mul_sin_half_integrable (D : NormDensity) (m : ℤ) :
    Integrable (fun x => D.h x * Real.sin (Real.pi * (m : ℝ) * x)) :=
  D.h_mul_cont_integrable (by fun_prop) ⟨1, fun _ => Real.abs_sin_le_one _⟩

lemma F_fun_half_eq (D : NormDensity) (m : ℤ) :
    F_fun D.h ((m : ℂ) / 2) = (aHalf D m : ℂ) - Complex.I * (bHalf D m : ℂ) := by
  unfold F_fun aHalf bHalf
  have heq : (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (x : ℂ)) * (D.h x : ℂ)) =
      fun x : ℝ => ((D.h x * Real.cos (Real.pi * (m : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((D.h x * Real.sin (Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
    ext x
    have harg : -2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (x : ℂ) =
        ((-(Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hreC : Integrable (fun x : ℝ => ((D.h x * Real.cos (Real.pi * (m : ℝ) * x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (h_mul_cos_half_integrable D m)
  have himC : Integrable (fun x : ℝ => Complex.I * ((D.h x * Real.sin (Real.pi * (m : ℝ) * x) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp (h_mul_sin_half_integrable D m)).const_mul Complex.I
  rw [heq, integral_sub hreC himC, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

lemma norm_F_fun_half_le_one (D : NormDensity) (m : ℤ) :
    ‖F_fun D.h ((m : ℂ) / 2)‖ ≤ 1 := by
  unfold F_fun
  calc ‖∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (x : ℂ)) * (D.h x : ℂ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (x : ℂ)) * (D.h x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, D.h x := by
        congr 1; ext x
        have harg : -2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (x : ℂ) =
            ((-(Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (D.hh0 x)]
    _ = 1 := D.hh_one

lemma AHalf_nonneg (D : NormDensity) (m : ℤ) : 0 ≤ AHalf D m := by
  unfold AHalf; positivity

lemma AHalf_le_one (D : NormDensity) (m : ℤ) : AHalf D m ≤ 1 := by
  have h1 := norm_F_fun_half_le_one D m
  have h2 : ‖F_fun D.h ((m : ℂ) / 2)‖ ^ 2 = AHalf D m := by
    rw [F_fun_half_eq, ← Complex.normSq_eq_norm_sq]
    simp [AHalf, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg (F_fun D.h ((m : ℂ) / 2))]

lemma abs_aHalf_le_one (D : NormDensity) (m : ℤ) : |aHalf D m| ≤ 1 := by
  have h := AHalf_le_one D m; unfold AHalf at h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (bHalf D m)], by nlinarith [sq_nonneg (bHalf D m)]⟩

lemma abs_bHalf_le_one (D : NormDensity) (m : ℤ) : |bHalf D m| ≤ 1 := by
  have h := AHalf_le_one D m; unfold AHalf at h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (aHalf D m)], by nlinarith [sq_nonneg (aHalf D m)]⟩

lemma abs_AHalf_le_one (D : NormDensity) (m : ℤ) : |AHalf D m| ≤ 1 := by
  rw [abs_of_nonneg (AHalf_nonneg D m)]; exact AHalf_le_one D m

lemma abs_CHalf_le_one (D : NormDensity) (m : ℤ) : |CHalf D m| ≤ 1 := by
  have h := AHalf_le_one D m; unfold AHalf at h; unfold CHalf
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (aHalf D m), sq_nonneg (bHalf D m)],
                    by nlinarith [sq_nonneg (aHalf D m), sq_nonneg (bHalf D m)]⟩

lemma abs_SHalf_le_one (D : NormDensity) (m : ℤ) : |SHalf D m| ≤ 1 := by
  have h := AHalf_le_one D m; unfold AHalf at h; unfold SHalf
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (aHalf D m + bHalf D m)],
                    by nlinarith [sq_nonneg (aHalf D m - bHalf D m)]⟩

lemma VHalf_nonneg (D : NormDensity) (m : ℤ) : 0 ≤ VHalf D m := by
  unfold VHalf; positivity

lemma VHalf_le_one (D : NormDensity) (m : ℤ) : VHalf D m ≤ 1 := by
  unfold VHalf; nlinarith [AHalf_nonneg D m, AHalf_le_one D m]

lemma abs_VHalf_le_one (D : NormDensity) (m : ℤ) : |VHalf D m| ≤ 1 := by
  rw [abs_of_nonneg (VHalf_nonneg D m)]; exact VHalf_le_one D m

lemma CHalf_sq_add_SHalf_sq (D : NormDensity) (m : ℤ) :
    CHalf D m ^ 2 + SHalf D m ^ 2 = VHalf D m := by
  unfold CHalf SHalf VHalf AHalf; ring

lemma aHalf_neg (D : NormDensity) (m : ℤ) : aHalf D (-m) = aHalf D m := by
  unfold aHalf; congr 1; ext x; push_cast
  rw [show Real.pi * -(m : ℝ) * x = -(Real.pi * (m : ℝ) * x) by ring, Real.cos_neg]

lemma bHalf_neg (D : NormDensity) (m : ℤ) : bHalf D (-m) = -bHalf D m := by
  unfold bHalf; rw [← integral_neg]; congr 1; ext x; push_cast
  rw [show Real.pi * -(m : ℝ) * x = -(Real.pi * (m : ℝ) * x) by ring, Real.sin_neg]; ring

lemma AHalf_neg (D : NormDensity) (m : ℤ) : AHalf D (-m) = AHalf D m := by
  unfold AHalf; rw [aHalf_neg, bHalf_neg]; ring

lemma CHalf_neg (D : NormDensity) (m : ℤ) : CHalf D (-m) = CHalf D m := by
  unfold CHalf; rw [aHalf_neg, bHalf_neg]; ring

lemma SHalf_neg (D : NormDensity) (m : ℤ) : SHalf D (-m) = -SHalf D m := by
  unfold SHalf; rw [aHalf_neg, bHalf_neg]; ring

lemma VHalf_neg (D : NormDensity) (m : ℤ) : VHalf D (-m) = VHalf D m := by
  unfold VHalf; rw [AHalf_neg]

lemma aHalf_zero (D : NormDensity) : aHalf D 0 = 1 := by simp [aHalf, D.hh_one]
lemma bHalf_zero (D : NormDensity) : bHalf D 0 = 0 := by simp [bHalf]
lemma AHalf_zero (D : NormDensity) : AHalf D 0 = 1 := by simp [AHalf, aHalf_zero, bHalf_zero]
lemma CHalf_zero (D : NormDensity) : CHalf D 0 = 1 := by simp [CHalf, aHalf_zero, bHalf_zero]
lemma SHalf_zero (D : NormDensity) : SHalf D 0 = 0 := by simp [SHalf, bHalf_zero]
lemma VHalf_zero (D : NormDensity) : VHalf D 0 = 1 := by simp [VHalf, AHalf_zero]

lemma aHalf_two_mul (D : NormDensity) (k : ℕ) : aHalf D (2 * (k : ℤ)) = aMom D.h k := by
  unfold aHalf aMom; congr 1; ext x; push_cast; ring_nf

lemma bHalf_two_mul (D : NormDensity) (k : ℕ) : bHalf D (2 * (k : ℤ)) = bMom D.h k := by
  unfold bHalf bMom; congr 1; ext x; push_cast; ring_nf

lemma AHalf_two_mul (D : NormDensity) (k : ℕ) :
    AHalf D (2 * (k : ℤ)) = aMom D.h k ^ 2 + bMom D.h k ^ 2 := by
  unfold AHalf; rw [aHalf_two_mul, bHalf_two_mul]

lemma CHalf_two_mul (D : NormDensity) (k : ℕ) :
    CHalf D (2 * (k : ℤ)) = aMom D.h k ^ 2 - bMom D.h k ^ 2 := by
  unfold CHalf; rw [aHalf_two_mul, bHalf_two_mul]

lemma SHalf_two_mul (D : NormDensity) (k : ℕ) :
    SHalf D (2 * (k : ℤ)) = 2 * aMom D.h k * bMom D.h k := by
  unfold SHalf; rw [aHalf_two_mul, bHalf_two_mul]

lemma VHalf_two_mul (D : NormDensity) (k : ℕ) :
    VHalf D (2 * (k : ℤ)) = (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 := by
  unfold VHalf; rw [AHalf_two_mul]

private lemma clm_ii {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma integral_conv_cos_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t * Real.cos (Real.pi * (m : ℝ) * t)) = CHalf D m := by
  have hF := integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int ((m : ℂ) / 2)
  have hre := congrArg Complex.re hF
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t) * (conv D.h t : ℂ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ => (conv D.h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      clm_ii Complex.ofRealCLM (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
    simpa [mul_comm] using hc.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t))).continuousOn
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  rw [← Complex.reCLM_apply, ← hcomm] at hre
  have hfun : (fun t : ℝ => Complex.reCLM
      (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t) * (conv D.h t : ℂ))) =
      fun t : ℝ => conv D.h t * Real.cos (Real.pi * (m : ℝ) * t) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
        ((-(Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun, F_fun_half_eq] at hre
  simpa [CHalf, sq, Complex.mul_re, Complex.mul_im] using hre

lemma integral_conv_sin_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t * Real.sin (Real.pi * (m : ℝ) * t)) = SHalf D m := by
  have hF := integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int ((m : ℂ) / 2)
  have him := congrArg Complex.im hF
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t) * (conv D.h t : ℂ))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hc : IntervalIntegrable (fun t : ℝ => (conv D.h t : ℂ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      clm_ii Complex.ofRealCLM (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
    simpa [mul_comm] using hc.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t))).continuousOn
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
  rw [← Complex.imCLM_apply, ← hcomm] at him
  have hfun : (fun t : ℝ => Complex.imCLM
      (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t) * (conv D.h t : ℂ))) =
      fun t : ℝ => -(conv D.h t * Real.sin (Real.pi * (m : ℝ) * t)) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
        ((-(Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.sin_neg]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun, intervalIntegral.integral_neg, F_fun_half_eq] at him
  have hrhs : ((aHalf D m : ℂ) - Complex.I * (bHalf D m : ℂ)) ^ 2 =
      ((CHalf D m : ℝ) : ℂ) - Complex.I * ((SHalf D m : ℝ) : ℂ) := by
    unfold CHalf SHalf; push_cast; rw [sq]; ring_nf; rw [Complex.I_sq]; ring
  rw [hrhs] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_sub] at him
  linarith

/-- Difference (autocorrelation) density `(h * h̃)(t) = ∫ h(t + x) h(x) dx`. -/
noncomputable def diffConv (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, h (t + x) * h x

lemma diffConv_nonneg (D : NormDensity) (t : ℝ) : 0 ≤ diffConv D.h t :=
  integral_nonneg fun _ => mul_nonneg (D.hh0 _) (D.hh0 _)

lemma diffConv_eq_zero_of_lt (D : NormDensity) {t : ℝ} (ht : 1 / 2 < |t|) : diffConv D.h t = 0 := by
  unfold diffConv
  have hz : ∀ x, D.h (t + x) * D.h x = 0 := by
    intro x
    by_cases hx : 1 / 4 < |x|
    · rw [D.hh_supp x hx, mul_zero]
    · have htx : 1 / 4 < |t + x| := by
        have htri : |t| ≤ |t + x| + |-x| := by simpa [add_neg_cancel_right] using abs_add_le (t + x) (-x)
        rw [abs_neg] at htri; linarith [not_lt.mp hx]
      rw [D.hh_supp (t + x) htx, zero_mul]
  simp [hz]

lemma diffConv_integrable_prod (D : NormDensity) :
    Integrable (fun p : ℝ × ℝ => D.h (p.1 + p.2) * D.h p.2) (volume.prod volume) := by
  rw [integrable_prod_iff']
  · refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · simpa [mul_comm] using (D.hh_int.comp_add_right x).const_mul (D.h x)
    · have heq : (fun x => ∫ t, ‖D.h (t + x) * D.h x‖) = fun x => (∫ u, D.h u) * D.h x := by
        ext x
        have h1 : (fun t => ‖D.h (t + x) * D.h x‖) = fun t => D.h x * D.h (t + x) := by
          ext t; rw [Real.norm_of_nonneg (mul_nonneg (D.hh0 _) (D.hh0 _)), mul_comm]
        rw [h1, integral_const_mul, integral_add_right_eq_self D.h x, mul_comm]
      rw [heq]; exact D.hh_int.const_mul _
  · exact ((D.hh_meas.comp (measurable_fst.add measurable_snd)).mul
      (D.hh_meas.comp measurable_snd)).aestronglyMeasurable

lemma diffConv_integrable (D : NormDensity) : Integrable (diffConv D.h) :=
  (diffConv_integrable_prod D).integral_prod_left

lemma integral_diffConv_cos_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), diffConv D.h t * Real.cos (Real.pi * (m : ℝ) * t)) = AHalf D m := by
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.cos (Real.pi * (m : ℝ) * p.1) * (D.h (p.1 + p.2) * D.h p.2)) (volume.prod volume) := by
    refine (diffConv_integrable_prod D).mono ?_ ?_
    · exact ((by fun_prop : Continuous (fun p : ℝ × ℝ => Real.cos (Real.pi * (m : ℝ) * p.1))).measurable.mul
        ((D.hh_meas.comp (measurable_fst.add measurable_snd)).mul
          (D.hh_meas.comp measurable_snd))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg (D.hh0 _) (D.hh0 _)),
          abs_of_nonneg (mul_nonneg (D.hh0 _) (D.hh0 _))]
      exact mul_le_of_le_one_left (mul_nonneg (D.hh0 _) (D.hh0 _)) (Real.abs_cos_le_one _)
  have hIcc : (∫ t in (-1 / 2 : ℝ)..(1 / 2), diffConv D.h t * Real.cos (Real.pi * (m : ℝ) * t)) =
      ∫ t, Real.cos (Real.pi * (m : ℝ) * t) * diffConv D.h t := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    have hsw : (∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), diffConv D.h t * Real.cos (Real.pi * (m : ℝ) * t)) =
        ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), Real.cos (Real.pi * (m : ℝ) * t) * diffConv D.h t := by
      congr 1; ext t; ring
    rw [hsw]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hlt : 1 / 2 < |t| := by
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : -1 / 2 ≤ t
      · exact (ht h1).trans_le (le_abs_self t)
      · push Not at h1; exact (by linarith : 1 / 2 < -t).trans_le (neg_le_abs t)
    simp [diffConv_eq_zero_of_lt D hlt]
  rw [hIcc]
  have hpull : (fun t => Real.cos (Real.pi * (m : ℝ) * t) * diffConv D.h t) =
      fun t => ∫ x, Real.cos (Real.pi * (m : ℝ) * t) * (D.h (t + x) * D.h x) := by
    ext t; unfold diffConv; rw [← integral_const_mul]
  rw [hpull, integral_integral_swap hprod]
  have hinner : ∀ x, (∫ t, Real.cos (Real.pi * (m : ℝ) * t) * (D.h (t + x) * D.h x)) =
      aHalf D m * (D.h x * Real.cos (Real.pi * (m : ℝ) * x)) +
      bHalf D m * (D.h x * Real.sin (Real.pi * (m : ℝ) * x)) := by
    intro x
    have hshift : (∫ t : ℝ, Real.cos (Real.pi * (m : ℝ) * t) * (D.h (t + x) * D.h x)) =
        ∫ u : ℝ, Real.cos (Real.pi * (m : ℝ) * (u - x)) * (D.h u * D.h x) := by
      have hsub := integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Real.cos (Real.pi * (m : ℝ) * (u - x)) * (D.h u * D.h x)) x
      simpa [add_sub_cancel_right] using hsub
    rw [hshift]
    have htrig : (fun u => Real.cos (Real.pi * (m : ℝ) * (u - x)) * (D.h u * D.h x)) =
        fun u => (D.h x * Real.cos (Real.pi * (m : ℝ) * x)) * (D.h u * Real.cos (Real.pi * (m : ℝ) * u)) +
                 (D.h x * Real.sin (Real.pi * (m : ℝ) * x)) * (D.h u * Real.sin (Real.pi * (m : ℝ) * u)) := by
      ext u
      rw [show Real.pi * (m : ℝ) * (u - x) = Real.pi * (m : ℝ) * u - Real.pi * (m : ℝ) * x by ring,
          Real.cos_sub]
      ring
    rw [htrig, integral_add ((h_mul_cos_half_integrable D m).const_mul _)
          ((h_mul_sin_half_integrable D m).const_mul _),
        integral_const_mul, integral_const_mul]
    change _ = _
    unfold aHalf bHalf; ring
  simp_rw [hinner]
  rw [integral_add ((h_mul_cos_half_integrable D m).const_mul _)
        ((h_mul_sin_half_integrable D m).const_mul _),
      integral_const_mul, integral_const_mul]
  unfold AHalf aHalf bHalf; ring

/-! ## Section 2: Machin `π` Enclosure -/

lemma machin_pi_eq :
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h3 : Real.arctan (120 / 119) + Real.arctan (-1 / 239) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h4 : Real.arctan (-1 / 239) = -Real.arctan (1 / 239) := by
    rw [show (-1 / 239 : ℝ) = -(1 / 239) by ring, Real.arctan_neg]
  rw [Real.arctan_one] at h3
  linarith

noncomputable def atanSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

private lemma hasDerivAt_arctan_sub_atanSum (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => Real.arctan u - atanSum u n)
      ((-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t := by
  have hd1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := by
    simpa [one_div] using Real.hasDerivAt_arctan t
  have hd2 : HasDerivAt (fun u => atanSum u n) (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)) t := by
    unfold atanSum
    have hsum : HasDerivAt (fun u => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j) / (2 * (j : ℝ) + 1)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp : HasDerivAt (fun u : ℝ => u ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
        simpa using hasDerivAt_pow (2 * j + 1) t
      have hm := hp.const_mul ((-1 : ℝ) ^ j)
      have hd := hm.div_const (2 * (j : ℝ) + 1)
      convert hd using 1; ring
    convert hsum using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  convert hd1.sub hd2 using 1
  have hgeom : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)) * (1 + t ^ 2) =
      1 - (-1 : ℝ) ^ n * t ^ (2 * n) := by
    have hpt : ∀ j, (-1 : ℝ) ^ j * t ^ (2 * j) = (-(t ^ 2)) ^ j := fun j => by
      rw [pow_mul, ← mul_pow]; ring_nf
    simp_rw [hpt]
    have h := geom_sum_mul (-(t ^ 2)) n
    have h1 : (-(t ^ 2) - 1) = -(1 + t ^ 2) := by ring
    have h2 : (-(t ^ 2)) ^ n = (-1 : ℝ) ^ n * t ^ (2 * n) := (hpt n).symm
    rw [h1, h2] at h
    linarith
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hden]; linarith

lemma atanSum_lt_arctan_of_even {x : ℝ} (hx : 0 < x) (k : ℕ) :
    atanSum x (2 * k) < Real.arctan x := by
  let f : ℝ → ℝ := fun u => Real.arctan u - atanSum u (2 * k)
  have hf0 : f 0 = 0 := by simp [f, atanSum]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (t ^ (4 * k) / (1 + t ^ 2)) t := fun t _ => by
    have h := hasDerivAt_arctan_sub_atanSum (2 * k) t
    have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have h2 : 2 * (2 * k) = 4 * k := by ring
    simpa [f, h1, h2] using h
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact div_pos (pow_pos ht.1 (4 * k)) (by positivity)
  have hlt := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  simp only [f, hf0, sub_pos] at hlt
  exact hlt

lemma arctan_lt_atanSum_of_odd {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.arctan x < atanSum x (2 * k + 1) := by
  let f : ℝ → ℝ := fun u => atanSum u (2 * k + 1) - Real.arctan u
  have hf0 : f 0 = 0 := by simp [f, atanSum]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (t ^ (4 * k + 2) / (1 + t ^ 2)) t := fun t _ => by
    have h := (hasDerivAt_arctan_sub_atanSum (2 * k + 1) t).neg
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : 2 * (2 * k + 1) = 4 * k + 2 := by ring
    convert h using 1
    · ext u; simp [f]
    · rw [h1, h2]; ring
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact div_pos (pow_pos ht.1 (4 * k + 2)) (by positivity)
  have hlt := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  simp only [f, hf0, sub_pos] at hlt
  exact hlt

private lemma atanRatAux_spec {q : ℤ} (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) :
    (0 < (atanRatAux q n).2.1) ∧ (0 < (atanRatAux q n).2.2) ∧
    ((atanRatAux q n).2.1 : ℝ) = ((atanRatAux q n).2.2 : ℝ) * (q : ℝ) ^ (2 * n - 1) ∧
    ((atanRatAux q n).1 : ℝ) / ((atanRatAux q n).2.1 : ℝ) = atanSum (1 / (q : ℝ)) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
      simp only [Nat.zero_add, atanRatAux, atanSum, Finset.range_one, Finset.sum_singleton]
      refine ⟨hq, by norm_num, by simp, ?_⟩
      simp
  | succ m ih =>
      obtain ⟨hd, hop, hd_eq, hval⟩ := ih
      simp only [show m + 1 + 1 = m + 2 from rfl, atanRatAux]
      have hodd_pos : (0 : ℤ) < 2 * ((m + 1 : ℕ) : ℤ) + 1 := by omega
      have hf_pos : (0 : ℤ) < (2 * ((m + 1 : ℕ) : ℤ) + 1) * q * q := by positivity
      have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
      have hopR : (0 : ℝ) < ((atanRatAux q (m + 1)).2.2 : ℝ) := Int.cast_pos.mpr hop
      have hoddR : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      refine ⟨mul_pos hd hf_pos, mul_pos hop hodd_pos, ?_, ?_⟩
      · push_cast [hd_eq]
        have hexp : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [hexp, pow_add, sq]; ring
      · rw [atanSum, Finset.sum_range_succ, ← atanSum, ← hval]
        have hsgn : (if ((m + 1) % 2 == 0) = true then (1 : ℝ) else -1) = (-1 : ℝ) ^ (m + 1) := by
          split_ifs with he
          · have h2 : (m + 1) % 2 = 0 := beq_iff_eq.mp he
            rw [show m + 1 = 2 * ((m + 1) / 2) by omega, pow_mul]; norm_num
          · have h2 : (m + 1) % 2 = 1 := by have := beq_iff_eq.not.mp he; omega
            rw [show m + 1 = 2 * ((m + 1) / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        push_cast
        rw [hsgn, hd_eq]
        have hexp : 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [hexp, one_div, inv_pow, pow_add (q : ℝ), sq]
        field_simp [hqR.ne', hopR.ne', hoddR.ne']

theorem pi_gt_machin : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
  have hchk := checkMachinBounds_eq_true
  unfold checkMachinBounds atanRat at hchk
  have h5 := atanRatAux_spec (q := 5) (by norm_num) 20 (by norm_num)
  have h239 := atanRatAux_spec (q := 239) (by norm_num) 21 (by norm_num)
  rcases h5 with ⟨hd5, _, _, hv5⟩
  rcases h239 with ⟨hd239, _, _, hv239⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hv5' : ((atanRatAux 5 20).1 : ℝ) / ((atanRatAux 5 20).2.1 : ℝ) = atanSum (1 / 5) 20 := by
    simpa using hv5
  have hv239' : ((atanRatAux 239 21).1 : ℝ) / ((atanRatAux 239 21).2.1 : ℝ) = atanSum (1 / 239) 21 := by
    simpa using hv239
  have hlo : (PI_NUM : ℝ) / (PI_DEN : ℝ) <
      16 * atanSum (1 / 5) 20 - 4 * atanSum (1 / 239) 21 := by
    have hlt := hchk.1
    have hltR : ((PI_NUM * ((atanRatAux 5 20).2.1 * (atanRatAux 239 21).2.1) : ℤ) : ℝ) <
        (((16 * (atanRatAux 5 20).1 * (atanRatAux 239 21).2.1 -
           4 * (atanRatAux 239 21).1 * (atanRatAux 5 20).2.1) * PI_DEN : ℤ) : ℝ) := by
      exact_mod_cast hlt
    have hd5R : (0 : ℝ) < ((atanRatAux 5 20).2.1 : ℝ) := Int.cast_pos.mpr hd5
    have hd239R : (0 : ℝ) < ((atanRatAux 239 21).2.1 : ℝ) := Int.cast_pos.mpr hd239
    have hpiD : (0 : ℝ) < (PI_DEN : ℝ) := by norm_num [PI_DEN]
    rw [← hv5', ← hv239']
    push_cast at hltR
    rw [div_lt_iff₀ hpiD]
    have hden_pos : (0 : ℝ) < ((atanRatAux 5 20).2.1 : ℝ) * ((atanRatAux 239 21).2.1 : ℝ) :=
      mul_pos hd5R hd239R
    have hdiv := (lt_div_iff₀ hden_pos).mpr hltR
    convert hdiv using 1
    field_simp [hd5R.ne', hd239R.ne']
  have ha5 : atanSum (1 / 5) 20 < Real.arctan (1 / 5) :=
    atanSum_lt_arctan_of_even (by norm_num) 10
  have ha239 : Real.arctan (1 / 239) < atanSum (1 / 239) 21 :=
    arctan_lt_atanSum_of_odd (by norm_num) 10
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    linarith [machin_pi_eq]
  have hcast : (314159265358979323846 : ℝ) / 10 ^ 20 = (PI_NUM : ℝ) / (PI_DEN : ℝ) := by
    norm_num [PI_NUM, PI_DEN]
  linarith

theorem pi_lt_machin : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
  have hchk := checkMachinBounds_eq_true
  unfold checkMachinBounds atanRat at hchk
  have h5 := atanRatAux_spec (q := 5) (by norm_num) 21 (by norm_num)
  have h239 := atanRatAux_spec (q := 239) (by norm_num) 20 (by norm_num)
  rcases h5 with ⟨hd5, _, _, hv5⟩
  rcases h239 with ⟨hd239, _, _, hv239⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hv5' : ((atanRatAux 5 21).1 : ℝ) / ((atanRatAux 5 21).2.1 : ℝ) = atanSum (1 / 5) 21 := by
    simpa using hv5
  have hv239' : ((atanRatAux 239 20).1 : ℝ) / ((atanRatAux 239 20).2.1 : ℝ) = atanSum (1 / 239) 20 := by
    simpa using hv239
  have hhi : 16 * atanSum (1 / 5) 21 - 4 * atanSum (1 / 239) 20 <
      ((PI_NUM + 1 : ℤ) : ℝ) / (PI_DEN : ℝ) := by
    have hlt := hchk.2
    have hltR : (((16 * (atanRatAux 5 21).1 * (atanRatAux 239 20).2.1 -
           4 * (atanRatAux 239 20).1 * (atanRatAux 5 21).2.1) * PI_DEN : ℤ) : ℝ) <
        (((PI_NUM + 1) * ((atanRatAux 5 21).2.1 * (atanRatAux 239 20).2.1) : ℤ) : ℝ) := by
      exact_mod_cast hlt
    have hd5R : (0 : ℝ) < ((atanRatAux 5 21).2.1 : ℝ) := Int.cast_pos.mpr hd5
    have hd239R : (0 : ℝ) < ((atanRatAux 239 20).2.1 : ℝ) := Int.cast_pos.mpr hd239
    have hpiD : (0 : ℝ) < (PI_DEN : ℝ) := by norm_num [PI_DEN]
    rw [← hv5', ← hv239']
    push_cast at hltR ⊢
    rw [lt_div_iff₀ hpiD]
    have hden_pos : (0 : ℝ) < ((atanRatAux 5 21).2.1 : ℝ) * ((atanRatAux 239 20).2.1 : ℝ) :=
      mul_pos hd5R hd239R
    have hdiv := (div_lt_iff₀ hden_pos).mpr hltR
    convert hdiv using 1
    field_simp [hd5R.ne', hd239R.ne']
  have ha5 : Real.arctan (1 / 5) < atanSum (1 / 5) 21 :=
    arctan_lt_atanSum_of_odd (by norm_num) 10
  have ha239 : atanSum (1 / 239) 20 < Real.arctan (1 / 239) :=
    atanSum_lt_arctan_of_even (by norm_num) 10
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    linarith [machin_pi_eq]
  have hcast : ((PI_NUM + 1 : ℤ) : ℝ) / (PI_DEN : ℝ) = (314159265358979323847 : ℝ) / 10 ^ 20 := by
    norm_num [PI_NUM, PI_DEN]
  linarith

/-! ## Section 3: Half-Step Sampling Error Bounds -/

private lemma pascalNext_go_length : ∀ (xs ys : List ℕ), xs.length = ys.length →
    (pascalNext.go xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [pascalNext.go, List.length_cons] at h ⊢
      exact congrArg (· + 1) (pascalNext_go_length xs ys (Nat.succ.inj h))

private lemma pascalNext_go_get : ∀ (xs ys : List ℕ) (k : ℕ), xs.length = ys.length →
    listGetNat (pascalNext.go xs ys) k = listGetNat xs k + listGetNat ys k
  | [], [], _, _ => by simp [pascalNext.go, listGetNat]
  | x :: xs, y :: ys, 0, _ => by simp [pascalNext.go, listGetNat]
  | _ :: xs, _ :: ys, k + 1, h => by
      simp only [pascalNext.go, listGetNat]
      exact pascalNext_go_get xs ys k (Nat.succ.inj (by simpa using h))

private lemma listGetNat_append_zero : ∀ (r : List ℕ) (k : ℕ),
    listGetNat (r ++ [0]) k = listGetNat r k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, k + 1 => listGetNat_append_zero rs k

lemma natChoose_eq (n k : ℕ) : natChoose n k = Nat.choose n k := by
  unfold natChoose
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [pascalRow, listGetNat]
  | succ n ih =>
      simp only [pascalRow, pascalNext]
      have hlen : (0 :: pascalRow n).length = (pascalRow n ++ [0]).length := by simp
      rw [pascalNext_go_get _ _ k hlen, listGetNat_append_zero]
      cases k with
      | zero => simp [listGetNat, ih 0]
      | succ k' => simp [listGetNat, ih k', ih (k' + 1), Nat.choose_succ_succ]

def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => (c : ℝ) + y * evalPoly cs y

lemma evalPoly_p2PolyAdd (y : ℝ) : ∀ (p q : List ℤ),
    evalPoly (p2PolyAdd p q) y = evalPoly p y + evalPoly q y
  | [], q => by cases q <;> simp [p2PolyAdd, evalPoly]
  | p, [] => by cases p <;> simp [p2PolyAdd, evalPoly]
  | a :: as, b :: bs => by
      simp only [p2PolyAdd, evalPoly, evalPoly_p2PolyAdd y as bs]; push_cast; ring

lemma evalPoly_p2PolySub (y : ℝ) : ∀ (p q : List ℤ),
    evalPoly (p2PolySub p q) y = evalPoly p y - evalPoly q y
  | [], [] => by simp [p2PolySub, evalPoly]
  | [], b :: bs => by
      simp only [p2PolySub, evalPoly, evalPoly_p2PolySub y [] bs]; push_cast; ring
  | a :: as, [] => by simp [p2PolySub, evalPoly]
  | a :: as, b :: bs => by
      simp only [p2PolySub, evalPoly, evalPoly_p2PolySub y as bs]; push_cast; ring

lemma evalPoly_p2PolyScale (s : ℤ) (y : ℝ) : ∀ (p : List ℤ),
    evalPoly (p2PolyScale s p) y = (s : ℝ) * evalPoly p y
  | [] => by simp [p2PolyScale, evalPoly]
  | a :: as => by
      simp only [p2PolyScale, evalPoly, evalPoly_p2PolyScale s y as]; push_cast; ring

lemma evalPoly_p2PolyMul (y : ℝ) : ∀ (p q : List ℤ),
    evalPoly (p2PolyMul p q) y = evalPoly p y * evalPoly q y
  | [], q => by simp [p2PolyMul, evalPoly]
  | a :: as, q => by
      simp only [p2PolyMul, evalPoly_p2PolyAdd, evalPoly_p2PolyScale, evalPoly,
                 evalPoly_p2PolyMul y as q]
      ring

private lemma evalPoly_eq_sum (p : List ℤ) (y : ℝ) :
    evalPoly p y = ∑ j ∈ Finset.range p.length, (listGetInt p j : ℝ) * y ^ j := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
      simp only [evalPoly, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
                 listGetInt, ih, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']; ring

private lemma bernsteinCoeffLoop_eq (n i : ℕ) : ∀ (j₀ : ℕ) (p : List ℤ),
    (bernsteinCoeffLoop n i j₀ p : ℝ) =
      ∑ r ∈ Finset.range p.length,
        if j₀ + r ≤ i then ((Nat.choose (n - (j₀ + r)) (i - (j₀ + r)) : ℕ) : ℝ) * (listGetInt p r : ℝ) else 0
  | _, [] => by simp [bernsteinCoeffLoop]
  | j₀, c :: cs => by
      simp only [bernsteinCoeffLoop, List.length_cons, Finset.sum_range_succ', add_zero, listGetInt]
      split_ifs with h
      · push_cast
        rw [natChoose_eq, bernsteinCoeffLoop_eq n i (j₀ + 1) cs]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by
          have : j₀ + (r + 1) = j₀ + 1 + r := by omega
          rw [this]
      · simp only [Int.cast_zero, add_zero]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hgt : ¬ j₀ + (r + 1) ≤ i := by omega
        simp [hgt]

lemma evalPoly_eq_bernstein (p : List ℤ) (hp : 1 ≤ p.length) (y : ℝ) :
    evalPoly p y = ∑ i ∈ Finset.range (p.length),
      (bernsteinCoeff p (p.length - 1) i : ℝ) * (1 - y) ^ (p.length - 1 - i) * y ^ i := by
  set n := p.length - 1
  have hlen : p.length = n + 1 := by omega
  rw [evalPoly_eq_sum]
  have h1 : ∀ j ∈ Finset.range p.length,
      (listGetInt p j : ℝ) * y ^ j =
        ∑ r ∈ Finset.range (n - j + 1),
          ((Nat.choose (n - j) r : ℕ) : ℝ) * (listGetInt p j : ℝ) *
            (1 - y) ^ (n - j - r) * y ^ (j + r) := by
    intro j _
    have hbin := add_pow y (1 - y) (n - j)
    have hsum1 : y + (1 - y) = 1 := by ring
    rw [hsum1, one_pow] at hbin
    calc (listGetInt p j : ℝ) * y ^ j
        = (listGetInt p j : ℝ) * y ^ j * (∑ r ∈ Finset.range (n - j + 1),
            y ^ r * (1 - y) ^ (n - j - r) * (Nat.choose (n - j) r : ℝ)) := by rw [← hbin, mul_one]
      _ = ∑ r ∈ Finset.range (n - j + 1),
            ((Nat.choose (n - j) r : ℕ) : ℝ) * (listGetInt p j : ℝ) *
              (1 - y) ^ (n - j - r) * y ^ (j + r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; rw [pow_add]; ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ j ∈ Finset.range p.length,
      (∑ r ∈ Finset.range (n - j + 1),
        ((Nat.choose (n - j) r : ℕ) : ℝ) * (listGetInt p j : ℝ) *
          (1 - y) ^ (n - j - r) * y ^ (j + r)) =
      ∑ i ∈ Finset.range p.length,
        if j ≤ i then ((Nat.choose (n - j) (i - j) : ℕ) : ℝ) * (listGetInt p j : ℝ) *
          (1 - y) ^ (n - i) * y ^ i else 0 := by
    intro j hj
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun r => j + r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    · intro r1 _ r2 _ h; dsimp only at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub1 : j + r - j = r := by omega
      have hsub2 : n - (j + r) = n - j - r := by omega
      rw [hsub1, hsub2]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bernsteinCoeff
  rw [bernsteinCoeffLoop_eq n i 0 p]
  simp only [zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma bernstein_bounds_sound {p : List ℤ} {loNum hiNum den : ℤ}
    (hp : 1 ≤ p.length) (hden : 0 < den)
    (hchk : checkBernsteinBounds p loNum hiNum den = true)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (loNum : ℝ) / (den : ℝ) ≤ evalPoly p y ∧ evalPoly p y ≤ (hiNum : ℝ) / (den : ℝ) := by
  set n := p.length - 1
  have hlen : p.length = n + 1 := by omega
  have hgo : ∀ m, checkBernsteinBounds.go p loNum hiNum den n m = true →
      ∀ i < m, loNum * (Nat.choose n i : ℤ) ≤ den * bernsteinCoeff p n i ∧
               den * bernsteinCoeff p n i ≤ hiNum * (Nat.choose n i : ℤ) := by
    intro m hm
    induction m with
    | zero => intro i hi; omega
    | succ k ih =>
        unfold checkBernsteinBounds.go at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        intro i hi
        by_cases hik : i = k
        · subst hik; rw [natChoose_eq] at hm; exact hm.1
        · exact ih hm.2 i (by omega)
  have hall := hgo (n + 1) (by simpa [checkBernsteinBounds, n] using hchk)
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hbin : (∑ i ∈ Finset.range (n + 1),
      ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i) = 1 := by
    calc ∑ i ∈ Finset.range (n + 1), ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i
        = ∑ m ∈ Finset.range (n + 1), y ^ m * (1 - y) ^ (n - m) * ((Nat.choose n m : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (y + (1 - y)) ^ n := (add_pow y (1 - y) n).symm
      _ = 1 := by ring
  rw [evalPoly_eq_bernstein p hp y, hlen]
  constructor
  · rw [div_le_iff₀ hdenR, mul_comm, Finset.mul_sum]
    calc (loNum : ℝ) = (loNum : ℝ) * 1 := (mul_one _).symm
      _ = (loNum : ℝ) * ∑ i ∈ Finset.range (n + 1),
            ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i := by rw [hbin]
      _ = ∑ i ∈ Finset.range (n + 1),
            (loNum : ℝ) * ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            (den : ℝ) * ((bernsteinCoeff p n i : ℝ) * (1 - y) ^ (n - i) * y ^ i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hci := (hall i (Finset.mem_range.mp hi)).1
          have hciR : (loNum : ℝ) * ((Nat.choose n i : ℕ) : ℝ) ≤ (den : ℝ) * (bernsteinCoeff p n i : ℝ) := by
            exact_mod_cast hci
          have hw : 0 ≤ (1 - y) ^ (n - i) * y ^ i := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hy0 _)
          nlinarith
  · rw [le_div_iff₀ hdenR, mul_comm, Finset.mul_sum]
    calc ∑ i ∈ Finset.range (n + 1),
            (den : ℝ) * ((bernsteinCoeff p n i : ℝ) * (1 - y) ^ (n - i) * y ^ i)
        ≤ ∑ i ∈ Finset.range (n + 1),
            (hiNum : ℝ) * ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hci := (hall i (Finset.mem_range.mp hi)).2
          have hciR : (den : ℝ) * (bernsteinCoeff p n i : ℝ) ≤ (hiNum : ℝ) * ((Nat.choose n i : ℕ) : ℝ) := by
            exact_mod_cast hci
          have hw : 0 ≤ (1 - y) ^ (n - i) * y ^ i := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hy0 _)
          nlinarith
      _ = (hiNum : ℝ) * ∑ i ∈ Finset.range (n + 1),
            ((Nat.choose n i : ℕ) : ℝ) * (1 - y) ^ (n - i) * y ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (hiNum : ℝ) := by rw [hbin, mul_one]

noncomputable def windowPolyC (x : ℝ) : ℂ :=
  ∑ idx ∈ Finset.range 29,
    (((listGetInt windowTaps29 idx : ℝ) / (WSCALE : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - 14 : ℤ) : ℂ) * (x : ℂ))

private lemma evalPoly_chebNext (θ : ℝ) (p q : List ℤ) :
    evalPoly (chebNext p q) (Real.cos θ) =
      2 * Real.cos θ * evalPoly q (Real.cos θ) - evalPoly p (Real.cos θ) := by
  simp [chebNext, evalPoly_p2PolySub, evalPoly, evalPoly_p2PolyScale]; ring

private lemma windowChebLoop_false_eval (θ : ℝ) : ∀ (k : ℕ) (_hk : k ≤ 15) (x y acc : List ℤ),
    evalPoly x (Real.cos θ) = Real.cos (((15 - k : ℕ) : ℝ) * θ) →
    evalPoly y (Real.cos θ) = Real.cos (((16 - k : ℕ) : ℝ) * θ) →
    evalPoly (windowChebLoop false k x y acc) (Real.cos θ) =
      evalPoly acc (Real.cos θ) +
        ∑ r ∈ Finset.range k,
          let j := 15 - k + r
          ((listGetInt windowTaps29 (14 + j) + (if j == 0 then 0 else listGetInt windowTaps29 (14 - j)) : ℤ) : ℝ) *
            Real.cos ((j : ℝ) * θ)
  | 0, _, _, _, acc, _, _ => by simp [windowChebLoop]
  | k + 1, hk, x, y, acc, hx, hy => by
      have hj : 14 - k = 15 - (k + 1) := by omega
      simp only [windowChebLoop, Bool.false_eq_true, ↓reduceIte, hj]
      have hx' : evalPoly y (Real.cos θ) = Real.cos (((15 - k : ℕ) : ℝ) * θ) := by
        rw [hy]; congr 2; exact_mod_cast (by omega : 16 - (k + 1) = 15 - k)
      have hy' : evalPoly (chebNext x y) (Real.cos θ) = Real.cos (((16 - k : ℕ) : ℝ) * θ) := by
        rw [evalPoly_chebNext, hx, hy]
        have h1 : (((16 - k : ℕ) : ℝ) * θ) = (((16 - (k + 1) : ℕ) : ℝ) * θ) + θ := by
          have : (16 - k : ℕ) = (16 - (k + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        have h2 : (((15 - (k + 1) : ℕ) : ℝ) * θ) = (((16 - (k + 1) : ℕ) : ℝ) * θ) - θ := by
          have : (16 - (k + 1) : ℕ) = (15 - (k + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      rw [windowChebLoop_false_eval θ k (by omega) y (chebNext x y) _ hx' hy']
      rw [evalPoly_p2PolyAdd, evalPoly_p2PolyScale, hx, Finset.sum_range_succ']
      simp only [add_zero]
      have hshift : (∑ r ∈ Finset.range k,
          ((listGetInt windowTaps29 (14 + (15 - k + r)) +
              (if (15 - k + r == 0) = true then 0 else listGetInt windowTaps29 (14 - (15 - k + r))) : ℤ) : ℝ) *
            Real.cos (((15 - k + r : ℕ) : ℝ) * θ)) =
          ∑ r ∈ Finset.range k,
          ((listGetInt windowTaps29 (14 + (15 - (k + 1) + (r + 1))) +
              (if (15 - (k + 1) + (r + 1) == 0) = true then 0 else listGetInt windowTaps29 (14 - (15 - (k + 1) + (r + 1)))) : ℤ) : ℝ) *
            Real.cos (((15 - (k + 1) + (r + 1) : ℕ) : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have heq : 15 - k + r = 15 - (k + 1) + (r + 1) := by omega
        rw [heq]
      rw [hshift]; ring

private lemma windowChebLoop_true_eval (θ : ℝ) : ∀ (k : ℕ) (_hk : k ≤ 14) (x y acc : List ℤ),
    Real.sin θ * evalPoly x (Real.cos θ) = Real.sin (((14 - k : ℕ) : ℝ) * θ) →
    Real.sin θ * evalPoly y (Real.cos θ) = Real.sin (((15 - k : ℕ) : ℝ) * θ) →
    Real.sin θ * evalPoly (windowChebLoop true k x y acc) (Real.cos θ) =
      Real.sin θ * evalPoly acc (Real.cos θ) +
        ∑ r ∈ Finset.range k,
          let j := 15 - k + r
          ((listGetInt windowTaps29 (14 + j) - listGetInt windowTaps29 (14 - j) : ℤ) : ℝ) *
            Real.sin ((j : ℝ) * θ)
  | 0, _, _, _, acc, _, _ => by simp [windowChebLoop]
  | k + 1, hk, x, y, acc, hx, hy => by
      have hj0 : (14 - k == 0) = false := by
        have : 14 - k ≠ 0 := by omega
        simp [this]
      simp only [windowChebLoop, ↓reduceIte, hj0, Bool.false_eq_true]
      have hx' : Real.sin θ * evalPoly y (Real.cos θ) = Real.sin (((14 - k : ℕ) : ℝ) * θ) := by
        rw [hy]; congr 2; exact_mod_cast (by omega : 15 - (k + 1) = 14 - k)
      have hy' : Real.sin θ * evalPoly (chebNext x y) (Real.cos θ) = Real.sin (((15 - k : ℕ) : ℝ) * θ) := by
        rw [evalPoly_chebNext]
        have hstep : Real.sin θ * (2 * Real.cos θ * evalPoly y (Real.cos θ) - evalPoly x (Real.cos θ)) =
            2 * Real.cos θ * (Real.sin θ * evalPoly y (Real.cos θ)) - (Real.sin θ * evalPoly x (Real.cos θ)) := by ring
        rw [hstep, hx, hy]
        have h1 : (((15 - k : ℕ) : ℝ) * θ) = (((15 - (k + 1) : ℕ) : ℝ) * θ) + θ := by
          have : (15 - k : ℕ) = (15 - (k + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        have h2 : (((14 - (k + 1) : ℕ) : ℝ) * θ) = (((15 - (k + 1) : ℕ) : ℝ) * θ) - θ := by
          have : (15 - (k + 1) : ℕ) = (14 - (k + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      rw [windowChebLoop_true_eval θ k (by omega) y (chebNext x y) _ hx' hy']
      rw [evalPoly_p2PolyAdd, evalPoly_p2PolyScale, mul_add,
          show Real.sin θ * (((listGetInt windowTaps29 (14 + (14 - k)) - listGetInt windowTaps29 (14 - (14 - k)) : ℤ) : ℝ) *
            evalPoly y (Real.cos θ)) =
            ((listGetInt windowTaps29 (14 + (14 - k)) - listGetInt windowTaps29 (14 - (14 - k)) : ℤ) : ℝ) *
            (Real.sin θ * evalPoly y (Real.cos θ)) by ring, hy]
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      have h14 : 14 - k = 15 - (k + 1) := by omega
      have hshift : (∑ r ∈ Finset.range k,
          ((listGetInt windowTaps29 (14 + (15 - k + r)) - listGetInt windowTaps29 (14 - (15 - k + r)) : ℤ) : ℝ) *
            Real.sin (((15 - k + r : ℕ) : ℝ) * θ)) =
          ∑ r ∈ Finset.range k,
          ((listGetInt windowTaps29 (14 + (15 - (k + 1) + (r + 1))) -
              listGetInt windowTaps29 (14 - (15 - (k + 1) + (r + 1))) : ℤ) : ℝ) *
            Real.sin (((15 - (k + 1) + (r + 1) : ℕ) : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have heq : 15 - k + r = 15 - (k + 1) + (r + 1) := by omega
        rw [heq]
      rw [hshift, h14]; ring

private lemma windowPolyC_re_im (x : ℝ) :
    (windowPolyC x).re = evalPoly windowChebEven (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ) ∧
    (windowPolyC x).im = Real.sin (2 * Real.pi * x) * evalPoly windowChebOdd (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ) := by
  set θ := 2 * Real.pi * x
  have hre_sum : (windowPolyC x).re =
      (∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 idx : ℝ) * Real.cos (((idx : ℤ) - 14 : ℝ) * θ)) / (WSCALE : ℝ) := by
    unfold windowPolyC
    rw [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have harg : 2 * Real.pi * Complex.I * (((idx : ℤ) - 14 : ℤ) : ℂ) * (x : ℂ) =
        ((((idx : ℤ) - 14 : ℝ) * θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]; ring
  have him_sum : (windowPolyC x).im =
      (∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 idx : ℝ) * Real.sin (((idx : ℤ) - 14 : ℝ) * θ)) / (WSCALE : ℝ) := by
    unfold windowPolyC
    rw [Complex.im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have harg : 2 * Real.pi * Complex.I * (((idx : ℤ) - 14 : ℤ) : ℂ) * (x : ℂ) =
        ((((idx : ℤ) - 14 : ℝ) * θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]; ring
  have heven := windowChebLoop_false_eval θ 15 (le_refl 15) [1] [0, 1] []
    (by simp [evalPoly]) (by simp [evalPoly])
  have hodd := windowChebLoop_true_eval θ 14 (le_refl 14) [0] [1] []
    (by simp [evalPoly]) (by simp [evalPoly])
  simp only [Nat.sub_self, zero_add, evalPoly] at heven hodd
  have hsplit : ∀ (f : ℤ → ℝ),
      (∑ idx ∈ Finset.range 29, f ((idx : ℤ) - 14)) =
        f 0 + ∑ j ∈ Finset.Icc (1 : ℕ) 14, (f (j : ℤ) + f (-(j : ℤ))) := by
    intro f
    have h1 : Finset.range 29 = insert 14 ((Finset.Icc (1 : ℕ) 14).image (fun j => 14 + j) ∪
        (Finset.Icc (1 : ℕ) 14).image (fun j => 14 - j)) := by
      ext idx; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro h
        by_cases h14 : idx = 14
        · left; exact h14
        · by_cases hlt : idx < 14
          · right; right; exact ⟨14 - idx, ⟨by omega, by omega⟩, by omega⟩
          · right; left; exact ⟨idx - 14, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega
    rw [h1, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
    · simp only [show ((14 : ℕ) : ℤ) - 14 = 0 by omega]
      refine congrArg (f 0 + ·) (Finset.sum_congr rfl fun j hj => ?_)
      have hj2 : j ≤ 14 := (Finset.mem_Icc.mp hj).2
      have hpos : (((14 + j : ℕ) : ℤ) - 14) = (j : ℤ) := by omega
      have hneg : (((14 - j : ℕ) : ℤ) - 14) = -(j : ℤ) := by omega
      rw [hpos, hneg]
    · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
    · intro a _ b _ h; dsimp only at h; omega
    · rw [Finset.disjoint_left]; intro idx h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, hb, h⟩
      simp only [Finset.mem_Icc] at ha hb; omega
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
  constructor
  · rw [hre_sum]; congr 1
    change _ = evalPoly (windowChebLoop false 15 [1] [0, 1] []) (Real.cos θ)
    rw [heven]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [beq_self_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hsp := hsplit (fun k => (listGetInt windowTaps29 (k + 14).toNat : ℝ) * Real.cos ((k : ℝ) * θ))
    have hidx : (∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 idx : ℝ) * Real.cos (((idx : ℤ) - 14 : ℝ) * θ)) =
        ∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 (((idx : ℤ) - 14) + 14).toNat : ℝ) *
          Real.cos ((((idx : ℤ) - 14 : ℤ) : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun idx _ => ?_; push_cast; simp
    rw [hidx, hsp]; simp only [Int.zero_add, Int.cast_zero, zero_mul, Real.cos_zero, mul_one,
      show (14 : ℤ).toNat = 14 by rfl]
    rw [add_comm]; congr 1
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨r + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hne : (j - 1 + 1 == 0) = false := by simp
      have h1 : j - 1 + 1 = j := by omega
      have h2 : ((j : ℤ) + 14).toNat = 14 + j := by omega
      have h3 : (-(j : ℤ) + 14).toNat = 14 - j := by omega
      rw [hne, h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, neg_mul, Real.cos_neg]
      push_cast; ring
  · rw [him_sum]; congr 1
    change _ = Real.sin θ * evalPoly (windowChebLoop true 14 [0] [1] []) (Real.cos θ)
    rw [hodd, mul_zero, zero_add]
    have hsp := hsplit (fun k => (listGetInt windowTaps29 (k + 14).toNat : ℝ) * Real.sin ((k : ℝ) * θ))
    have hidx : (∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 idx : ℝ) * Real.sin (((idx : ℤ) - 14 : ℝ) * θ)) =
        ∑ idx ∈ Finset.range 29, (listGetInt windowTaps29 (((idx : ℤ) - 14) + 14).toNat : ℝ) *
          Real.sin ((((idx : ℤ) - 14 : ℤ) : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun idx _ => ?_; push_cast; simp
    rw [hidx, hsp]; simp only [Int.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add]
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨r + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have h1 : 1 + (j - 1) = j := by omega
      have h2 : ((j : ℤ) + 14).toNat = 14 + j := by omega
      have h3 : (-(j : ℤ) + 14).toNat = 14 - j := by omega
      rw [h1, h2, h3]; simp only [Int.cast_neg, neg_mul, Real.sin_neg]
      push_cast; ring

private lemma window_complex_err_of_bounds {x Cval Sval : ℝ} {z : ℂ}
    (hx : |x| ≤ 1 / 4)
    (hzre : z.re = Cval)
    (hzim : z.im = Real.sin (2 * Real.pi * x) * Sval)
    (hC_lo : 1 / 3 ≤ Cval) (hS_lo : 1 / 3 ≤ Sval)
    (hEE : |2 * Cval ^ 2 - 1 - Real.cos (2 * Real.pi * x)| ≤ 1 / 10 ^ 9)
    (hEO : |2 * (1 + Real.cos (2 * Real.pi * x)) * Sval ^ 2 - 1| ≤ 1 / 10 ^ 9) :
    ‖z - Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ ≤ 2 / 10 ^ 9 := by
  set θ := 2 * Real.pi * x
  set y := Real.cos θ
  have hx1 : -1 / 4 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  have hy0 : 0 ≤ y := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_half_nn : 0 ≤ Real.cos (Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_half_sq : 2 * Real.cos (Real.pi * x) ^ 2 = 1 + y := by
    have h := Real.cos_two_mul (Real.pi * x)
    have h2 : 2 * (Real.pi * x) = θ := by simp [θ]; ring
    rw [h2] at h; linarith
  have hcos_half_lo : 7 / 10 ≤ Real.cos (Real.pi * x) := by nlinarith
  have hsin_theta : Real.sin θ = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    have h := Real.sin_two_mul (Real.pi * x)
    rw [show 2 * (Real.pi * x) = θ by simp [θ]; ring] at h; exact h
  have hre_err : |Cval - Real.cos (Real.pi * x)| ≤ 1 / 10 ^ 9 := by
    have hfac : 2 * Cval ^ 2 - 1 - y = 2 * (Cval - Real.cos (Real.pi * x)) * (Cval + Real.cos (Real.pi * x)) := by
      linarith [hcos_half_sq]
    have hden : (1 : ℝ) ≤ 2 * (Cval + Real.cos (Real.pi * x)) := by linarith
    have hEE' : |2 * Cval ^ 2 - 1 - y| ≤ 1 / 10 ^ 9 := hEE
    rw [hfac, show 2 * (Cval - Real.cos (Real.pi * x)) * (Cval + Real.cos (Real.pi * x)) =
        (2 * (Cval + Real.cos (Real.pi * x))) * (Cval - Real.cos (Real.pi * x)) by ring,
        abs_mul, abs_of_nonneg (by linarith)] at hEE'
    nlinarith [abs_nonneg (Cval - Real.cos (Real.pi * x))]
  have him_err : |Real.sin θ * Sval - Real.sin (Real.pi * x)| ≤ 1 / 10 ^ 9 := by
    have hpos : 0 < 2 * Real.cos (Real.pi * x) := by linarith
    have hsin_eq : Real.sin θ * Sval - Real.sin (Real.pi * x) =
        Real.sin θ * (Sval - 1 / (2 * Real.cos (Real.pi * x))) := by
      rw [hsin_theta]; field_simp [hpos.ne']
    have hfac : 2 * (1 + y) * Sval ^ 2 - 1 =
        (2 * (1 + y) * (Sval + 1 / (2 * Real.cos (Real.pi * x)))) *
        (Sval - 1 / (2 * Real.cos (Real.pi * x))) := by
      have h1y : 2 * (1 + y) = (2 * Real.cos (Real.pi * x)) ^ 2 := by linarith [hcos_half_sq]
      rw [h1y]; field_simp [hpos.ne']; ring
    have hden : (1 : ℝ) ≤ 2 * (1 + y) * (Sval + 1 / (2 * Real.cos (Real.pi * x))) := by
      have hinv : (1 / 2 : ℝ) ≤ 1 / (2 * Real.cos (Real.pi * x)) := by
        rw [le_div_iff₀ hpos]; linarith [Real.cos_le_one (Real.pi * x)]
      nlinarith
    have hEO' : |2 * (1 + y) * Sval ^ 2 - 1| ≤ 1 / 10 ^ 9 := hEO
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)] at hEO'
    have hSerr : |Sval - 1 / (2 * Real.cos (Real.pi * x))| ≤ 1 / 10 ^ 9 := by
      nlinarith [abs_nonneg (Sval - 1 / (2 * Real.cos (Real.pi * x)))]
    rw [hsin_eq, abs_mul]
    calc |Real.sin θ| * |Sval - 1 / (2 * Real.cos (Real.pi * x))|
        ≤ 1 * (1 / 10 ^ 9) := mul_le_mul (Real.abs_sin_le_one θ) hSerr (abs_nonneg _) zero_le_one
      _ = 1 / 10 ^ 9 := one_mul _
  have hexp : Complex.exp (Real.pi * Complex.I * (x : ℂ)) =
      (Real.cos (Real.pi * x) : ℂ) + Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im (z - Complex.exp (Real.pi * Complex.I * (x : ℂ)))
  have hre_diff : (z - Complex.exp (Real.pi * Complex.I * (x : ℂ))).re =
      Cval - Real.cos (Real.pi * x) := by
    rw [Complex.sub_re, hzre, hexp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him_diff : (z - Complex.exp (Real.pi * Complex.I * (x : ℂ))).im =
      Real.sin θ * Sval - Real.sin (Real.pi * x) := by
    rw [Complex.sub_im, hzim, hexp]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, θ]; ring
  rw [hre_diff, him_diff] at hnorm_le
  linarith

theorem windowTaps29_approx {x : ℝ} (hx : |x| ≤ 1 / 4) :
    ‖windowPolyC x - Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ ≤ 2 / 10 ^ 9 := by
  have hchk := checkWindowTaps_eq_true
  unfold checkWindowTaps at hchk
  simp only [Bool.and_eq_true] at hchk
  have hx1 : -1 / 4 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  have hy0 : 0 ≤ Real.cos (2 * Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hy1 : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hlenE : 1 ≤ windowChebEven.length := by decide +kernel
  have hlenO : 1 ≤ windowChebOdd.length := by decide +kernel
  have hlenEE : 1 ≤ windowErrEven.length := by decide +kernel
  have hlenEO : 1 ≤ windowErrOdd.length := by decide +kernel
  have hC := bernstein_bounds_sound hlenE (by norm_num : (0 : ℤ) < 3) hchk.1.1.1.2 hy0 hy1
  have hS := bernstein_bounds_sound hlenO (by norm_num : (0 : ℤ) < 3) hchk.1.1.2 hy0 hy1
  have hEE := bernstein_bounds_sound hlenEE (by norm_num : (0 : ℤ) < 1) hchk.1.2 hy0 hy1
  have hEO := bernstein_bounds_sound hlenEO (by norm_num : (0 : ℤ) < 1) hchk.2 hy0 hy1
  have hW : (0 : ℝ) < (WSCALE : ℝ) := by norm_num [WSCALE]
  have hW2 : (0 : ℝ) < (WSCALE : ℝ) ^ 2 := sq_pos_of_pos hW
  have hlim : ((WSCALE * WSCALE / 1000000000 : ℤ) : ℝ) = (WSCALE : ℝ) ^ 2 / 10 ^ 9 := by
    norm_num [WSCALE]
  have hEE_val : evalPoly windowErrEven (Real.cos (2 * Real.pi * x)) =
      (WSCALE : ℝ) ^ 2 * (2 * (evalPoly windowChebEven (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ)) ^ 2 -
        1 - Real.cos (2 * Real.pi * x)) := by
    unfold windowErrEven
    rw [evalPoly_p2PolySub, evalPoly_p2PolyScale, evalPoly_p2PolyMul]
    simp only [evalPoly]; push_cast; field_simp [hW.ne']; ring
  have hEO_val : evalPoly windowErrOdd (Real.cos (2 * Real.pi * x)) =
      (WSCALE : ℝ) ^ 2 * (2 * (1 + Real.cos (2 * Real.pi * x)) *
        (evalPoly windowChebOdd (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ)) ^ 2 - 1) := by
    unfold windowErrOdd
    rw [evalPoly_p2PolySub, evalPoly_p2PolyMul, evalPoly_p2PolyMul]
    simp only [evalPoly]; push_cast; field_simp [hW.ne']; ring
  have hreim := windowPolyC_re_im x
  refine window_complex_err_of_bounds
    (Cval := evalPoly windowChebEven (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ))
    (Sval := evalPoly windowChebOdd (Real.cos (2 * Real.pi * x)) / (WSCALE : ℝ))
    hx hreim.1 (by rw [hreim.2]; ring) ?_ ?_ ?_ ?_
  · rw [le_div_iff₀ hW]; linarith [hC.1]
  · rw [le_div_iff₀ hW]; linarith [hS.1]
  · rw [hEE_val] at hEE
    rw [abs_le]
    have h1 := hEE.1; have h2 := hEE.2
    simp only [Int.cast_neg, Int.cast_one, div_one, hlim] at h1 h2
    exact ⟨le_of_mul_le_mul_left (by linarith) hW2, le_of_mul_le_mul_left (by linarith) hW2⟩
  · rw [hEO_val] at hEO
    rw [abs_le]
    have h1 := hEO.1; have h2 := hEO.2
    simp only [Int.cast_neg, Int.cast_one, div_one, hlim] at h1 h2
    exact ⟨le_of_mul_le_mul_left (by linarith) hW2, le_of_mul_le_mul_left (by linarith) hW2⟩

/-! ### `sampling.taps(d)` error bound (`2 / 3^d + 3 / 10^12`) -/

noncomputable def samplingPolyC (d : ℕ) (x : ℝ) : ℂ :=
  ∑ idx ∈ Finset.range (2 * d + 1),
    (((listGetInt (samplingTapsNum d) idx : ℝ) / (samplingDen d : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))

private def evalPolyC : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalPolyC cs z

private lemma evalPolyC_p2PolyAdd (z : ℂ) : ∀ (p q : List ℤ),
    evalPolyC (p2PolyAdd p q) z = evalPolyC p z + evalPolyC q z
  | [], q => by cases q <;> simp [p2PolyAdd, evalPolyC]
  | p, [] => by cases p <;> simp [p2PolyAdd, evalPolyC]
  | a :: as, b :: bs => by
      simp only [p2PolyAdd, evalPolyC, evalPolyC_p2PolyAdd z as bs]; push_cast; ring

private lemma evalPolyC_p2PolySub (z : ℂ) : ∀ (p q : List ℤ),
    evalPolyC (p2PolySub p q) z = evalPolyC p z - evalPolyC q z
  | [], [] => by simp [p2PolySub, evalPolyC]
  | [], b :: bs => by
      simp only [p2PolySub, evalPolyC, evalPolyC_p2PolySub z [] bs]; push_cast; ring
  | a :: as, [] => by simp [p2PolySub, evalPolyC]
  | a :: as, b :: bs => by
      simp only [p2PolySub, evalPolyC, evalPolyC_p2PolySub z as bs]; push_cast; ring

private lemma evalPolyC_p2PolyScale (s : ℤ) (z : ℂ) : ∀ (p : List ℤ),
    evalPolyC (p2PolyScale s p) z = (s : ℂ) * evalPolyC p z
  | [] => by simp [p2PolyScale, evalPolyC]
  | a :: as => by
      simp only [p2PolyScale, evalPolyC, evalPolyC_p2PolyScale s z as]; push_cast; ring

private lemma evalPolyC_prependZeros (z : ℂ) : ∀ (n : ℕ) (p : List ℤ),
    evalPolyC (prependZeros n p) z = z ^ n * evalPolyC p z
  | 0, p => by simp [prependZeros]
  | n + 1, p => by
      simp only [prependZeros, evalPolyC, evalPolyC_prependZeros z n p, Int.cast_zero, zero_add, pow_succ']
      ring

private lemma evalPolyC_laurentStep (z : ℂ) (u : List ℤ) :
    evalPolyC (laurentStep u) z = (1 - z + z ^ 2) * evalPolyC u z := by
  simp only [laurentStep, evalPolyC_p2PolyAdd, evalPolyC_p2PolySub, evalPolyC, Int.cast_zero, zero_add]
  ring

private lemma evalPolyC_eq_sum (p : List ℤ) (z : ℂ) :
    evalPolyC p z = ∑ idx ∈ Finset.range p.length, (listGetInt p idx : ℂ) * z ^ idx := by
  induction p with
  | nil => simp [evalPolyC]
  | cons c cs ih =>
      simp only [evalPolyC, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
                 listGetInt, ih, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

private lemma p2PolyAdd_length_le : ∀ (p q : List ℤ),
    (p2PolyAdd p q).length ≤ max p.length q.length
  | [], q => by cases q <;> simp [p2PolyAdd]
  | p, [] => by cases p <;> simp [p2PolyAdd]
  | _ :: as, _ :: bs => by
      simp only [p2PolyAdd, List.length_cons]
      have := p2PolyAdd_length_le as bs; omega

private lemma p2PolySub_length_le : ∀ (p q : List ℤ),
    (p2PolySub p q).length ≤ max p.length q.length
  | [], [] => by simp [p2PolySub]
  | [], _ :: bs => by
      simp only [p2PolySub, List.length_cons]
      have := p2PolySub_length_le [] bs; simp at this; omega
  | _ :: as, [] => by simp [p2PolySub]
  | _ :: as, _ :: bs => by
      simp only [p2PolySub, List.length_cons]
      have := p2PolySub_length_le as bs; omega

private lemma p2PolyScale_length (s : ℤ) : ∀ (p : List ℤ), (p2PolyScale s p).length = p.length
  | [] => rfl
  | _ :: as => by simp [p2PolyScale, p2PolyScale_length s as]

private lemma prependZeros_length : ∀ (n : ℕ) (p : List ℤ), (prependZeros n p).length = n + p.length
  | 0, _ => by simp [prependZeros]
  | n + 1, p => by simp [prependZeros, prependZeros_length n p]; omega

private lemma laurentStep_length_le (u : List ℤ) : (laurentStep u).length ≤ u.length + 2 := by
  unfold laurentStep
  have h1 := p2PolyAdd_length_le (p2PolySub u (0 :: u)) (0 :: 0 :: u)
  have h2 := p2PolySub_length_le u (0 :: u)
  simp only [List.length_cons] at h1 h2; omega

private lemma samplingTapsLoop_length_le (d : ℕ) : ∀ (rem : ℕ) (u acc : List ℤ),
    rem ≤ d + 1 → u.length ≤ 2 * (d + 1 - rem) + 1 → acc.length ≤ 2 * d + 1 →
    (samplingTapsLoop d rem u acc).length ≤ 2 * d + 1
  | 0, _, acc, _, _, hacc => hacc
  | rem + 1, u, acc, hrem, hu, hacc => by
      unfold samplingTapsLoop
      refine samplingTapsLoop_length_le d rem (laurentStep u) _ (by omega) ?_ ?_
      · have := laurentStep_length_le u; omega
      · have h1 : (p2PolyAdd acc (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u))).length ≤ 2 * d + 1 := by
          have := p2PolyAdd_length_le acc (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u))
          rw [prependZeros_length, p2PolyScale_length] at this; omega
        split_ifs with h0
        · exact h1
        · have h0' : rem ≠ 0 := by simpa using h0
          have h2 := p2PolyAdd_length_le
            (p2PolyAdd acc (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u)))
            (prependZeros (rem + 1) (p2PolyScale (SQRT3_DEN * SQRT3_DEN * binomNegHalfNum (d - rem) * 12 ^ rem) u))
          rw [prependZeros_length, p2PolyScale_length] at h2
          have h3 := p2PolySub_length_le
            (p2PolyAdd (p2PolyAdd acc (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u)))
              (prependZeros (rem + 1) (p2PolyScale (SQRT3_DEN * SQRT3_DEN * binomNegHalfNum (d - rem) * 12 ^ rem) u)))
            (prependZeros (rem - 1) (p2PolyScale (SQRT3_DEN * SQRT3_DEN * binomNegHalfNum (d - rem) * 12 ^ rem) u))
          rw [prependZeros_length, p2PolyScale_length] at h3
          dsimp only; omega

private lemma samplingTapsNum_length_le (d : ℕ) : (samplingTapsNum d).length ≤ 2 * d + 1 := by
  unfold samplingTapsNum
  refine samplingTapsLoop_length_le d (d + 1) [1] (prependZeros (2 * d + 1) []) (le_refl _) (by simp) ?_
  rw [prependZeros_length]; simp

private lemma listGetInt_eq_zero_of_ge : ∀ (p : List ℤ) (k : ℕ), p.length ≤ k → listGetInt p k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, k + 1, h => listGetInt_eq_zero_of_ge xs k (by simp at h; omega)

private lemma ring_choose_succ_right (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose r (n := k + 1) (k := k) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at h
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hk]
  push_cast at h; linarith

private lemma choose_two_mul_succ (i : ℕ) :
    (i + 1) * Nat.choose (2 * (i + 1)) (i + 1) = 2 * (2 * i + 1) * Nat.choose (2 * i) i := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ 2 * (i + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
  rw [show 2 * (i + 1) - (i + 1) = i + 1 by omega] at h1
  rw [show 2 * i - i = i by omega] at h2
  have hfac : (2 * (i + 1)).factorial = 2 * (i + 1) * (2 * i + 1) * (2 * i).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hfi : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
  have hpos : 0 < (i + 1) * i.factorial * i.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (i + 1) * Nat.choose (2 * (i + 1)) (i + 1) * ((i + 1) * i.factorial * i.factorial)
      = Nat.choose (2 * (i + 1)) (i + 1) * (i + 1).factorial * (i + 1).factorial := by rw [hfi]; ring
    _ = (2 * (i + 1)).factorial := h1
    _ = 2 * (i + 1) * (2 * i + 1) * (Nat.choose (2 * i) i * i.factorial * i.factorial) := by rw [hfac, h2]
    _ = 2 * (2 * i + 1) * Nat.choose (2 * i) i * ((i + 1) * i.factorial * i.factorial) := by ring

private lemma binomNegHalfNum_eq (i : ℕ) :
    (binomNegHalfNum i : ℝ) / (4 : ℝ) ^ i = Ring.choose (-1 / 2 : ℝ) i := by
  induction i with
  | zero => simp [binomNegHalfNum, natChoose_eq]
  | succ i ih =>
      rw [ring_choose_succ_right, ← ih]
      unfold binomNegHalfNum
      rw [natChoose_eq, natChoose_eq]
      have hch := choose_two_mul_succ i
      have hchR : ((i + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) =
          2 * (2 * (i : ℝ) + 1) * ((Nat.choose (2 * i) i : ℕ) : ℝ) := by exact_mod_cast hch
      have hsgn : (if ((i + 1) % 2 == 0) = true then (1 : ℝ) else -1) =
          -(if (i % 2 == 0) = true then (1 : ℝ) else -1) := by
        by_cases h : i % 2 = 0
        · have h1 : (i + 1) % 2 = 1 := by omega
          simp [h, h1]
        · have h1 : (i + 1) % 2 = 0 := by omega
          simp [h, h1]
      have hsplit : ∀ (m : ℕ) (c : ℕ),
          ((if (m % 2 == 0) = true then (c : ℤ) else -(c : ℤ) : ℤ) : ℝ) =
          (if (m % 2 == 0) = true then (1 : ℝ) else -1) * (c : ℝ) := by
        intro m c; split_ifs <;> simp
      rw [hsplit (i + 1), hsplit i, hsgn, pow_succ]
      have h4 : (4 : ℝ) ^ i ≠ 0 := by positivity
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast at hchR
      field_simp [h4, hi1]
      linarith [hchR]

private lemma binomHalfNum_eq (i : ℕ) :
    (binomHalfNum i : ℝ) / (4 : ℝ) ^ i = Ring.choose (1 / 2 : ℝ) i := by
  cases i with
  | zero => simp [binomHalfNum]
  | succ i =>
      have hrel : (2 * (i : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (i + 1) = -Ring.choose (-1 / 2 : ℝ) (i + 1) := by
        induction i with
        | zero => simp; norm_num
        | succ j ih =>
            rw [ring_choose_succ_right (1 / 2 : ℝ) (j + 1), ring_choose_succ_right (-1 / 2 : ℝ) (j + 1)]
            have hj2 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
            have hj1 : ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            push_cast at ih ⊢
            have h1 : Ring.choose (1 / 2 : ℝ) (j + 1) = -Ring.choose (-1 / 2 : ℝ) (j + 1) / (2 * (j : ℝ) + 1) := by
              rw [eq_div_iff hj2]; linarith
            rw [h1]; field_simp [hj2, hj1]; ring
      have hdvd : (2 * i + 1) ∣ Nat.choose (2 * (i + 1)) (i + 1) := by
        have hch := choose_two_mul_succ i
        have hcop : Nat.Coprime (2 * i + 1) (i + 1) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hd : (2 * i + 1).gcd (i + 1) ∣ 2 * (i + 1) - (2 * i + 1) :=
            Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2) (Nat.gcd_dvd_left _ _)
          rw [show 2 * (i + 1) - (2 * i + 1) = 1 by omega] at hd
          exact Nat.dvd_one.mp hd
        refine hcop.dvd_of_dvd_mul_left ?_
        rw [hch]; exact ⟨2 * Nat.choose (2 * i) i, by ring⟩
      have hdiv_eq : ((Nat.choose (2 * (i + 1)) (i + 1) / (2 * i + 1) : ℕ) : ℝ) * (2 * (i : ℝ) + 1) =
          ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) := by
        have := Nat.div_mul_cancel hdvd
        exact_mod_cast this
      have hneg := binomNegHalfNum_eq (i + 1)
      have h2i : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      have hsgn : (if ((i + 1) % 2 == 0) = true then (1 : ℝ) else -1) =
          -(if (i % 2 == 0) = true then (1 : ℝ) else -1) := by
        by_cases h : i % 2 = 0
        · have h1 : (i + 1) % 2 = 1 := by omega
          simp [h, h1]
        · have h1 : (i + 1) % 2 = 0 := by omega
          simp [h, h1]
      have hsplit : ∀ (m : ℕ) (c : ℕ),
          ((if (m % 2 == 0) = true then (c : ℤ) else -(c : ℤ) : ℤ) : ℝ) =
          (if (m % 2 == 0) = true then (1 : ℝ) else -1) * (c : ℝ) := by
        intro m c; split_ifs <;> simp
      have hbn : (binomHalfNum (i + 1) : ℝ) * (2 * (i : ℝ) + 1) = -(binomNegHalfNum (i + 1) : ℝ) := by
        dsimp only [binomHalfNum, binomNegHalfNum]
        rw [natChoose_eq]
        have hcast_div : ((Nat.choose (2 * (i + 1)) (i + 1) : ℤ) / (2 * (i : ℤ) + 1)) =
            ((Nat.choose (2 * (i + 1)) (i + 1) / (2 * i + 1) : ℕ) : ℤ) := by
          have : (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) := by push_cast; rfl
          rw [this, ← Int.natCast_div]
        rw [hcast_div, hsplit i, hsplit (i + 1), hsgn]
        calc (if (i % 2 == 0) = true then (1 : ℝ) else -1) *
              ((Nat.choose (2 * (i + 1)) (i + 1) / (2 * i + 1) : ℕ) : ℝ) * (2 * (i : ℝ) + 1)
            = (if (i % 2 == 0) = true then (1 : ℝ) else -1) *
              (((Nat.choose (2 * (i + 1)) (i + 1) / (2 * i + 1) : ℕ) : ℝ) * (2 * (i : ℝ) + 1)) := by ring
          _ = (if (i % 2 == 0) = true then (1 : ℝ) else -1) * ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ) := by
              rw [hdiv_eq]
          _ = -(-(if (i % 2 == 0) = true then (1 : ℝ) else -1) * ((Nat.choose (2 * (i + 1)) (i + 1) : ℕ) : ℝ)) := by ring
      have h4 : (4 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      rw [show Ring.choose (1 / 2 : ℝ) (i + 1) = -Ring.choose (-1 / 2 : ℝ) (i + 1) / (2 * (i : ℝ) + 1) by
            rw [eq_div_iff h2i]; linarith, ← hneg]
      field_simp [h4, h2i]; linarith

private lemma abs_ring_choose_half_le_one (i : ℕ) : |Ring.choose (1 / 2 : ℝ) i| ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [ring_choose_succ_right, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
      have h1 : |1 / 2 - (i : ℝ)| ≤ (i : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (Ring.choose (1 / 2 : ℝ) i), abs_nonneg (1 / 2 - (i : ℝ))]

private lemma abs_ring_choose_neg_half_le_one (i : ℕ) : |Ring.choose (-1 / 2 : ℝ) i| ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [ring_choose_succ_right, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
      have h1 : |-1 / 2 - (i : ℝ)| ≤ (i : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (Ring.choose (-1 / 2 : ℝ) i), abs_nonneg (-1 / 2 - (i : ℝ))]

private lemma samplingTapsLoop_eval (d : ℕ) (x : ℝ) :
    let θ := 2 * Real.pi * x
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let t := (2 * Real.cos θ - 1) / 3
    ∀ (rem : ℕ) (_hrem : rem ≤ d + 1) (u acc : List ℤ),
      evalPolyC u z = z ^ (d + 1 - rem) * ((3 * t : ℝ) : ℂ) ^ (d + 1 - rem) →
      evalPolyC (samplingTapsLoop d rem u acc) z =
        evalPolyC acc z +
        z ^ d * (samplingDen d : ℂ) * (
          (((SQRT3_NUM : ℝ) / (2 * (SQRT3_DEN : ℝ)) : ℝ) : ℂ) *
            ∑ r ∈ Finset.range rem, Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d + 1 - rem + r)) * (t : ℂ) ^ (d + 1 - rem + r) +
          Complex.I * (Real.sin θ : ℂ) * (((SQRT3_DEN : ℝ) / (SQRT3_NUM : ℝ) : ℝ) : ℂ) *
            ∑ r ∈ Finset.range (rem - 1), Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d + 1 - rem + r)) * (t : ℂ) ^ (d + 1 - rem + r)) := by
  intro θ z t rem
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; simp
  have h1zz : 1 - z + z ^ 2 = z * ((3 * t : ℝ) : ℂ) := by
    have hcos : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hz_inv]; simp only [z]
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have h3t : ((3 * t : ℝ) : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) - 1 := by
      simp only [t]; push_cast; ring
    rw [h3t, ← hcos, mul_sub, mul_add, mul_inv_cancel₀ hz_ne]; ring
  have hzsub : z - z⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [hz_inv]; simp only [z]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hSN : (SQRT3_NUM : ℂ) ≠ 0 := by norm_num [SQRT3_NUM]
  have hSD : (SQRT3_DEN : ℂ) ≠ 0 := by norm_num [SQRT3_DEN]
  induction rem with
  | zero =>
      intro _ u acc _
      simp [samplingTapsLoop]
  | succ rem ih =>
      intro hrem u acc hu
      have hi_eq : d - rem = d + 1 - (rem + 1) := by omega
      have hu' : evalPolyC (laurentStep u) z = z ^ (d + 1 - rem) * ((3 * t : ℝ) : ℂ) ^ (d + 1 - rem) := by
        rw [evalPolyC_laurentStep, hu, h1zz]
        have hexp : d + 1 - rem = (d + 1 - (rem + 1)) + 1 := by omega
        rw [hexp, pow_succ, pow_succ]; ring
      unfold samplingTapsLoop
      rw [ih (by omega) (laurentStep u) _ hu']
      have htermA : evalPolyC (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u)) z =
          z ^ d * (samplingDen d : ℂ) * ((((SQRT3_NUM : ℝ) / (2 * (SQRT3_DEN : ℝ)) : ℝ) : ℂ) *
            (Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d - rem)) * (t : ℂ) ^ (d - rem))) := by
        rw [evalPolyC_prependZeros, evalPolyC_p2PolyScale, hu]
        have hchA : (binomHalfNum (d - rem) : ℂ) = Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d - rem)) * (4 : ℂ) ^ (d - rem) := by
          have h := binomHalfNum_eq (d - rem)
          have h4 : (4 : ℝ) ^ (d - rem) ≠ 0 := by positivity
          have hR : (binomHalfNum (d - rem) : ℝ) = Ring.choose (1 / 2 : ℝ) (d - rem) * (4 : ℝ) ^ (d - rem) := by
            rw [← h]; field_simp [h4]
          have hC : ((binomHalfNum (d - rem) : ℝ) : ℂ) =
              ((Ring.choose (1 / 2 : ℝ) (d - rem) * (4 : ℝ) ^ (d - rem) : ℝ) : ℂ) := congrArg Complex.ofReal hR
          simpa only [Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using hC
        unfold samplingDen
        rw [← hi_eq]
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.ofReal_intCast]
        rw [hchA]
        have hpow_z : z ^ rem * z ^ (d - rem) = z ^ d := by rw [← pow_add]; congr 1; omega
        have hpow_12 : (12 : ℂ) ^ d = (12 : ℂ) ^ rem * (4 : ℂ) ^ (d - rem) * (3 : ℂ) ^ (d - rem) := by
          conv_lhs => rw [show d = rem + (d - rem) by omega, pow_add]
          rw [show (12 : ℂ) ^ (d - rem) = (4 : ℂ) ^ (d - rem) * (3 : ℂ) ^ (d - rem) by
            rw [← mul_pow]; norm_num]
          ring
        have hpow_3t : ((3 : ℂ) * (t : ℂ)) ^ (d - rem) = (3 : ℂ) ^ (d - rem) * (t : ℂ) ^ (d - rem) := mul_pow _ _ _
        rw [hpow_12, hpow_3t]
        calc _
            = (z ^ rem * z ^ (d - rem)) * ((SQRT3_NUM : ℂ) * (SQRT3_NUM : ℂ) *
                ((12 : ℂ) ^ rem * (4 : ℂ) ^ (d - rem) * (3 : ℂ) ^ (d - rem))) *
                (Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d - rem)) * (t : ℂ) ^ (d - rem)) := by ring
          _ = z ^ d * (2 * (SQRT3_NUM : ℂ) * (SQRT3_DEN : ℂ) *
                ((12 : ℂ) ^ rem * (4 : ℂ) ^ (d - rem) * (3 : ℂ) ^ (d - rem))) *
                ((SQRT3_NUM : ℂ) / (2 * (SQRT3_DEN : ℂ)) *
                  (Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d - rem)) * (t : ℂ) ^ (d - rem))) := by
              rw [hpow_z]; field_simp [hSN, hSD]
      have hshiftA : (∑ r ∈ Finset.range (rem + 1), Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d + 1 - (rem + 1) + r)) * (t : ℂ) ^ (d + 1 - (rem + 1) + r)) =
          Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d - rem)) * (t : ℂ) ^ (d - rem) +
          ∑ r ∈ Finset.range rem, Complex.ofReal (Ring.choose (1 / 2 : ℝ) (d + 1 - rem + r)) * (t : ℂ) ^ (d + 1 - rem + r) := by
        rw [Finset.sum_range_succ', add_zero, ← hi_eq, add_comm]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        have : d - rem + (r + 1) = d + 1 - rem + r := by omega
        rw [this]
      cases rem with
      | zero =>
          simp only [beq_self_eq_true, ↓reduceIte, evalPolyC_p2PolyAdd]
          rw [htermA, hshiftA]
          simp only [Nat.sub_zero, Nat.zero_sub, Nat.add_sub_cancel, Nat.sub_self,
            Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, zero_add]
      | succ rem' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
          have htermB :
              evalPolyC (prependZeros (rem' + 1 + 1) (p2PolyScale (SQRT3_DEN * SQRT3_DEN * binomNegHalfNum (d - (rem' + 1)) * 12 ^ (rem' + 1)) u)) z -
              evalPolyC (prependZeros (rem' + 1 - 1) (p2PolyScale (SQRT3_DEN * SQRT3_DEN * binomNegHalfNum (d - (rem' + 1)) * 12 ^ (rem' + 1)) u)) z =
              z ^ d * (samplingDen d : ℂ) * (Complex.I * (Real.sin θ : ℂ) * (((SQRT3_DEN : ℝ) / (SQRT3_NUM : ℝ) : ℝ) : ℂ) *
                (Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (t : ℂ) ^ (d - (rem' + 1)))) := by
            rw [evalPolyC_prependZeros, evalPolyC_prependZeros, evalPolyC_p2PolyScale, hu]
            have hchB : (binomNegHalfNum (d - (rem' + 1)) : ℂ) =
                Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (4 : ℂ) ^ (d - (rem' + 1)) := by
              have h := binomNegHalfNum_eq (d - (rem' + 1))
              have h4 : (4 : ℝ) ^ (d - (rem' + 1)) ≠ 0 := by positivity
              have hR : (binomNegHalfNum (d - (rem' + 1)) : ℝ) =
                  Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1)) * (4 : ℝ) ^ (d - (rem' + 1)) := by
                rw [← h]; field_simp [h4]
              have hC : ((binomNegHalfNum (d - (rem' + 1)) : ℝ) : ℂ) =
                  ((Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1)) * (4 : ℝ) ^ (d - (rem' + 1)) : ℝ) : ℂ) :=
                congrArg Complex.ofReal hR
              simpa only [Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using hC
            unfold samplingDen
            rw [← hi_eq]
            simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_div,
              Complex.ofReal_ofNat, Complex.ofReal_intCast]
            rw [hchB]
            have hpow_z1 : z ^ (rem' + 1 + 1) - z ^ (rem' + 1 - 1) = z ^ (rem' + 1) * (z - z⁻¹) := by
              simp only [Nat.add_sub_cancel]
              rw [pow_succ, pow_succ]; field_simp [hz_ne]
            have hpow_z2 : z ^ (rem' + 1) * z ^ (d - (rem' + 1)) = z ^ d := by
              rw [← pow_add]; congr 1; omega
            have hpow_12 : (12 : ℂ) ^ d = (12 : ℂ) ^ (rem' + 1) * (4 : ℂ) ^ (d - (rem' + 1)) * (3 : ℂ) ^ (d - (rem' + 1)) := by
              conv_lhs => rw [show d = (rem' + 1) + (d - (rem' + 1)) by omega, pow_add]
              rw [show (12 : ℂ) ^ (d - (rem' + 1)) = (4 : ℂ) ^ (d - (rem' + 1)) * (3 : ℂ) ^ (d - (rem' + 1)) by
                rw [← mul_pow]; norm_num]
              ring
            have hpow_3t : ((3 : ℂ) * (t : ℂ)) ^ (d - (rem' + 1)) =
                (3 : ℂ) ^ (d - (rem' + 1)) * (t : ℂ) ^ (d - (rem' + 1)) := mul_pow _ _ _
            rw [hpow_12, hpow_3t]
            calc _
                = (z ^ (rem' + 1 + 1) - z ^ (rem' + 1 - 1)) * z ^ (d - (rem' + 1)) *
                    ((SQRT3_DEN : ℂ) * (SQRT3_DEN : ℂ) *
                      ((12 : ℂ) ^ (rem' + 1) * (4 : ℂ) ^ (d - (rem' + 1)) * (3 : ℂ) ^ (d - (rem' + 1)))) *
                    (Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (t : ℂ) ^ (d - (rem' + 1))) := by ring
              _ = (z ^ (rem' + 1) * z ^ (d - (rem' + 1))) * (z - z⁻¹) *
                    ((SQRT3_DEN : ℂ) * (SQRT3_DEN : ℂ) *
                      ((12 : ℂ) ^ (rem' + 1) * (4 : ℂ) ^ (d - (rem' + 1)) * (3 : ℂ) ^ (d - (rem' + 1)))) *
                    (Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (t : ℂ) ^ (d - (rem' + 1))) := by
                  rw [hpow_z1]; ring
              _ = z ^ d * (2 * (SQRT3_NUM : ℂ) * (SQRT3_DEN : ℂ) *
                    ((12 : ℂ) ^ (rem' + 1) * (4 : ℂ) ^ (d - (rem' + 1)) * (3 : ℂ) ^ (d - (rem' + 1)))) *
                    (Complex.I * (Real.sin θ : ℂ) * ((SQRT3_DEN : ℂ) / (SQRT3_NUM : ℂ)) *
                      (Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (t : ℂ) ^ (d - (rem' + 1)))) := by
                  rw [hpow_z2, hzsub]; field_simp [hSN, hSD]
          have hshiftB : (∑ r ∈ Finset.range (rem' + 1 + 1 - 1),
              Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d + 1 - (rem' + 1 + 1) + r)) * (t : ℂ) ^ (d + 1 - (rem' + 1 + 1) + r)) =
              Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d - (rem' + 1))) * (t : ℂ) ^ (d - (rem' + 1)) +
              ∑ r ∈ Finset.range (rem' + 1 - 1),
                Complex.ofReal (Ring.choose (-1 / 2 : ℝ) (d + 1 - (rem' + 1) + r)) * (t : ℂ) ^ (d + 1 - (rem' + 1) + r) := by
            simp only [Nat.add_sub_cancel]
            rw [Finset.sum_range_succ', add_zero, ← hi_eq, add_comm]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            have : d - (rem' + 1) + (r + 1) = d + 1 - (rem' + 1) + r := by omega
            rw [this]
          rw [evalPolyC_p2PolySub, evalPolyC_p2PolyAdd, evalPolyC_p2PolyAdd]
          rw [hshiftA, hshiftB]
          linear_combination htermA + htermB

private lemma samplingPolyC_eq (d : ℕ) (x : ℝ) :
    let θ := 2 * Real.pi * x
    let t := (2 * Real.cos θ - 1) / 3
    samplingPolyC d x =
      ((((SQRT3_NUM : ℝ) / (2 * (SQRT3_DEN : ℝ))) *
          ∑ i ∈ Finset.range (d + 1), Ring.choose (1 / 2 : ℝ) i * t ^ i : ℝ) : ℂ) +
      Complex.I * (((Real.sin θ * ((SQRT3_DEN : ℝ) / (SQRT3_NUM : ℝ)) *
          ∑ i ∈ Finset.range d, Ring.choose (-1 / 2 : ℝ) i * t ^ i : ℝ) : ℂ)) := by
  intro θ t
  set z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hden_ne : (samplingDen d : ℂ) ≠ 0 := by
    unfold samplingDen; push_cast; norm_num [SQRT3_NUM, SQRT3_DEN]
  have hpoly : samplingPolyC d x = (z ^ d * (samplingDen d : ℂ))⁻¹ * evalPolyC (samplingTapsNum d) z := by
    unfold samplingPolyC
    rw [evalPolyC_eq_sum]
    have hlen := samplingTapsNum_length_le d
    have hsum_eq : (∑ idx ∈ Finset.range (samplingTapsNum d).length, (listGetInt (samplingTapsNum d) idx : ℂ) * z ^ idx) =
        ∑ idx ∈ Finset.range (2 * d + 1), (listGetInt (samplingTapsNum d) idx : ℂ) * z ^ idx := by
      refine Finset.sum_subset (Finset.range_mono hlen) fun idx _ hnot => ?_
      have hge : (samplingTapsNum d).length ≤ idx := by simpa [Finset.mem_range] using hnot
      simp [listGetInt_eq_zero_of_ge _ _ hge]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ)) =
        (z ^ d)⁻¹ * z ^ idx := by
      simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; simp only [θ]; push_cast; ring
    rw [hexp, mul_inv]; push_cast; ring
  have hloop := samplingTapsLoop_eval d x (d + 1) (le_refl _) [1] (prependZeros (2 * d + 1) [])
    (by simp [evalPolyC])
  rw [hpoly]
  unfold samplingTapsNum
  rw [hloop]
  have hzero : evalPolyC (prependZeros (2 * d + 1) []) z = 0 := by
    rw [evalPolyC_prependZeros]; simp [evalPolyC]
  rw [hzero, zero_add, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero d hz_ne) hden_ne), one_mul]
  simp only [Nat.sub_self, zero_add, Nat.add_sub_cancel,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, θ, t]
  ring

private lemma binomial_tail_bound {a t : ℝ} (ha : ∀ n, |Ring.choose a n| ≤ 1)
    (ht : |t| ≤ 1 / 3) (m : ℕ) :
    |(∑ i ∈ Finset.range m, Ring.choose a i * t ^ i) - (1 + t) ^ a| ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ m := by
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast (by rw [Real.norm_eq_abs]; linarith : ‖t‖ < 1)
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball
  have hsum' : HasSum (fun n : ℕ => Ring.choose a n * t ^ n) ((1 + t) ^ a) := by
    simpa [binomialSeries, mul_comm] using hsum
  have htail := (hasSum_nat_add_iff' m).mpr hsum'
  have hnorm_sum : Summable (fun k : ℕ => (1 / 3 : ℝ) ^ (k + m)) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    simpa [pow_add] using hg.mul_right ((1 / 3 : ℝ) ^ m)
  have htsum_geom : (∑' k : ℕ, (1 / 3 : ℝ) ^ (k + m)) = (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ m := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hle : ‖(1 + t) ^ a - ∑ i ∈ Finset.range m, Ring.choose a i * t ^ i‖ ≤
      ∑' k : ℕ, (1 / 3 : ℝ) ^ (k + m) := by
    rw [← htail.tsum_eq]
    have h1 : Summable (fun k : ℕ => ‖Ring.choose a (k + m) * t ^ (k + m)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_sum
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |Ring.choose a (k + m)| * |t| ^ (k + m)
          ≤ 1 * (1 / 3 : ℝ) ^ (k + m) := mul_le_mul (ha _) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) zero_le_one
        _ = (1 / 3 : ℝ) ^ (k + m) := one_mul _
    calc ‖∑' k : ℕ, Ring.choose a (k + m) * t ^ (k + m)‖
        ≤ ∑' k : ℕ, ‖Ring.choose a (k + m) * t ^ (k + m)‖ := norm_tsum_le_tsum_norm h1
      _ ≤ ∑' k : ℕ, (1 / 3 : ℝ) ^ (k + m) := by
          refine Summable.tsum_le_tsum (fun k => ?_) h1 hnorm_sum
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          calc |Ring.choose a (k + m)| * |t| ^ (k + m)
              ≤ 1 * (1 / 3 : ℝ) ^ (k + m) := mul_le_mul (ha _) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) zero_le_one
            _ = (1 / 3 : ℝ) ^ (k + m) := one_mul _
  rw [Real.norm_eq_abs, abs_sub_comm] at hle
  linarith [htsum_geom]

theorem samplingTaps_approx {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    ‖samplingPolyC d x - Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ ≤
      2 / (3 : ℝ) ^ d + 3 / 10 ^ 12 := by
  set θ := 2 * Real.pi * x
  set t := (2 * Real.cos θ - 1) / 3
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = (SQRT3_NUM : ℝ) / (SQRT3_DEN : ℝ) := ⟨_, rfl⟩
  have hx1 : -1 / 4 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  have hy0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hy1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have ht_abs : |t| ≤ 1 / 3 := by
    rw [abs_le]; simp only [t]; constructor <;> linarith
  have h1t_pos : 0 < 1 + t := by have := (abs_le.mp ht_abs).1; linarith
  -- √3 enclosure: h < √3 < h + 10^-12
  have hh_lo : (17 / 10 : ℝ) < h := by rw [hh_def]; norm_num [SQRT3_NUM, SQRT3_DEN]
  have hh_hi : h < 2 := by rw [hh_def]; norm_num [SQRT3_NUM, SQRT3_DEN]
  have hh_sq_lt : h ^ 2 < 3 := by rw [hh_def]; norm_num [SQRT3_NUM, SQRT3_DEN]
  have hh_sq_gt : 3 < (h + 1 / 10 ^ 12) ^ 2 := by rw [hh_def]; norm_num [SQRT3_NUM, SQRT3_DEN]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt : h < Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hh_lo, hh_sq_lt, hsqrt3_pos, hsq]
  have hsqrt3_lt : Real.sqrt 3 < h + 1 / 10 ^ 12 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hh_lo, hh_sq_gt, hsqrt3_pos, hsq]
  have hh_err : |h - Real.sqrt 3| ≤ 1 / 10 ^ 12 := by
    rw [abs_le]; constructor <;> linarith only [hsqrt3_gt, hsqrt3_lt]
  -- Identify cos(π x) and sin(π x) with (1 + t)^(±1/2)
  have hcos_half_nn : 0 ≤ Real.cos (Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [hx1, Real.pi_pos], by nlinarith only [hx2, Real.pi_pos]⟩
  have hcos_half_sq : 2 * Real.cos (Real.pi * x) ^ 2 = 1 + Real.cos θ := by
    have h2 := Real.cos_two_mul (Real.pi * x)
    rw [show 2 * (Real.pi * x) = θ by simp [θ]; ring] at h2; linarith only [h2]
  have h1t_eq : 3 * (1 + t) = 4 * Real.cos (Real.pi * x) ^ 2 := by
    simp only [t]; linarith only [hcos_half_sq]
  have hrpow_pos : (1 + t) ^ (1 / 2 : ℝ) = Real.sqrt (1 + t) := (Real.sqrt_eq_rpow (1 + t)).symm
  have hrpow_neg : (1 + t) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + t))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg h1t_pos.le, ← Real.sqrt_eq_rpow]
  have hcos_eq : Real.cos (Real.pi * x) = (Real.sqrt 3 / 2) * Real.sqrt (1 + t) := by
    have hsq : ((Real.sqrt 3 / 2) * Real.sqrt (1 + t)) ^ 2 = Real.cos (Real.pi * x) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1t_pos.le]
      linarith only [h1t_eq]
    have hnn : 0 ≤ (Real.sqrt 3 / 2) * Real.sqrt (1 + t) := by positivity
    nlinarith only [hsq, hcos_half_nn, hnn]
  have hsin_eq : Real.sin (Real.pi * x) = Real.sin θ * (1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹ := by
    have h2s := Real.sin_two_mul (Real.pi * x)
    rw [show 2 * (Real.pi * x) = θ by simp [θ]; ring] at h2s
    have hsq1t_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr h1t_pos
    rw [h2s, hcos_eq]; field_simp [hsqrt3_pos.ne', hsq1t_pos.ne']
  -- Bound √(1+t) ≤ 2 and (√(1+t))⁻¹ ≤ 3/2
  have hsq1t_le : Real.sqrt (1 + t) ≤ 2 := by
    have h1 : 1 + t ≤ 4 := by have := (abs_le.mp ht_abs).2; linarith only [this]
    have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1t_pos.le
    nlinarith only [h1, hsq, Real.sqrt_nonneg (1 + t)]
  have hsq1t_ge : 2 / 3 ≤ Real.sqrt (1 + t) := by
    have h1 : 2 / 3 ≤ 1 + t := by have := (abs_le.mp ht_abs).1; linarith only [this]
    have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1t_pos.le
    nlinarith only [h1, hsq, Real.sqrt_nonneg (1 + t)]
  have hsq1t_inv_le : (Real.sqrt (1 + t))⁻¹ ≤ 3 / 2 := by
    have hpos : 0 < Real.sqrt (1 + t) := by linarith only [hsq1t_ge]
    rw [inv_le_iff_one_le_mul₀ hpos]; linarith only [hsq1t_ge]
  -- Apply binomial tail bounds
  have htailA := binomial_tail_bound abs_ring_choose_half_le_one ht_abs (d + 1)
  have htailB := binomial_tail_bound abs_ring_choose_neg_half_le_one ht_abs d
  rw [hrpow_pos] at htailA
  rw [hrpow_neg] at htailB
  set SA := ∑ i ∈ Finset.range (d + 1), Ring.choose (1 / 2 : ℝ) i * t ^ i
  set SB := ∑ i ∈ Finset.range d, Ring.choose (-1 / 2 : ℝ) i * t ^ i
  -- Real part error ≤ (1/2) * (1/3)^d + 1 / 10^12
  have hre_err : |(h / 2) * SA - Real.cos (Real.pi * x)| ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ d + 1 / 10 ^ 12 := by
    rw [hcos_eq]
    have hsplit : (h / 2) * SA - (Real.sqrt 3 / 2) * Real.sqrt (1 + t) =
        (h / 2) * (SA - Real.sqrt (1 + t)) + ((h - Real.sqrt 3) / 2) * Real.sqrt (1 + t) := by ring
    rw [hsplit]
    calc |(h / 2) * (SA - Real.sqrt (1 + t)) + ((h - Real.sqrt 3) / 2) * Real.sqrt (1 + t)|
        ≤ |(h / 2) * (SA - Real.sqrt (1 + t))| + |((h - Real.sqrt 3) / 2) * Real.sqrt (1 + t)| := abs_add_le _ _
      _ = (h / 2) * |SA - Real.sqrt (1 + t)| + (|h - Real.sqrt 3| / 2) * Real.sqrt (1 + t) := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hh_lo] : 0 < h / 2),
                abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (d + 1)) + ((1 / 10 ^ 12) / 2) * 2 := by
            gcongr; linarith only [hh_hi]
      _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ d + 1 / 10 ^ 12 := by rw [pow_succ]; ring
  -- Imag part error ≤ (1/3)^d + 1 / 10^12
  have him_err : |Real.sin θ * (1 / h) * SB - Real.sin (Real.pi * x)| ≤ (1 / 3 : ℝ) ^ d + 1 / 10 ^ 12 := by
    rw [hsin_eq]
    have hsplit : Real.sin θ * (1 / h) * SB - Real.sin θ * (1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹ =
        Real.sin θ * ((1 / h) * (SB - (Real.sqrt (1 + t))⁻¹) + (1 / h - 1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹) := by ring
    have hinv_err : |1 / h - 1 / Real.sqrt 3| ≤ 1 / (2 * 10 ^ 12) := by
      have hsub : 1 / h - 1 / Real.sqrt 3 = (Real.sqrt 3 - h) / (h * Real.sqrt 3) := by
        field_simp [hsqrt3_pos.ne', (by linarith only [hh_lo] : h ≠ 0)]
      rw [hsub, abs_div, abs_of_pos (mul_pos (by linarith only [hh_lo]) hsqrt3_pos), abs_sub_comm]
      have hden : (2 : ℝ) ≤ h * Real.sqrt 3 := by nlinarith only [hh_lo, hsqrt3_gt]
      rw [div_le_iff₀ (mul_pos (by linarith only [hh_lo]) hsqrt3_pos)]
      nlinarith only [hh_err, hden]
    have h1h : 1 / h ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith only [hh_lo])]; linarith only [hh_lo]
    rw [hsplit, abs_mul]
    calc |Real.sin θ| * |(1 / h) * (SB - (Real.sqrt (1 + t))⁻¹) + (1 / h - 1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹|
        ≤ 1 * |(1 / h) * (SB - (Real.sqrt (1 + t))⁻¹) + (1 / h - 1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = |(1 / h) * (SB - (Real.sqrt (1 + t))⁻¹) + (1 / h - 1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹| := one_mul _
      _ ≤ |(1 / h) * (SB - (Real.sqrt (1 + t))⁻¹)| + |(1 / h - 1 / Real.sqrt 3) * (Real.sqrt (1 + t))⁻¹| := abs_add_le _ _
      _ = (1 / h) * |SB - (Real.sqrt (1 + t))⁻¹| + |1 / h - 1 / Real.sqrt 3| * (Real.sqrt (1 + t))⁻¹ := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / h),
                abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      _ ≤ (2 / 3) * ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ d) + (1 / (2 * 10 ^ 12)) * (3 / 2) := by
            gcongr
      _ ≤ (1 / 3 : ℝ) ^ d + 1 / 10 ^ 12 := by linarith only []
  -- Combine Re and Im errors into complex norm bound
  have hpoly := samplingPolyC_eq d x
  have hexp : Complex.exp (Real.pi * Complex.I * (x : ℂ)) =
      (Real.cos (Real.pi * x) : ℂ) + Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im (samplingPolyC d x - Complex.exp (Real.pi * Complex.I * (x : ℂ)))
  have hre_diff : (samplingPolyC d x - Complex.exp (Real.pi * Complex.I * (x : ℂ))).re =
      (h / 2) * SA - Real.cos (Real.pi * x) := by
    rw [Complex.sub_re, hpoly, hexp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hh_def, SA, θ, t]; ring
  have him_diff : (samplingPolyC d x - Complex.exp (Real.pi * Complex.I * (x : ℂ))).im =
      Real.sin θ * (1 / h) * SB - Real.sin (Real.pi * x) := by
    rw [Complex.sub_im, hpoly, hexp]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hh_def, SB, θ, t]; field_simp; ring
  rw [hre_diff, him_diff] at hnorm_le
  have hpow3 : (1 / 3 : ℝ) ^ d = 1 / (3 : ℝ) ^ d := by rw [one_div, inv_pow, one_div]
  have h23 : (2 : ℝ) / (3 : ℝ) ^ d = 2 * (1 / (3 : ℝ) ^ d) := by ring
  have hpos3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ d := by positivity
  have _ := hd
  linarith only [hnorm_le, hre_err, him_err, hpow3, h23, hpos3]

/-! ### Square Error Propagation & Rounded Sampling Relations (`mtest.py` lines 37-52) -/

lemma sq_approx_err_ACS {z zHat : ℂ} {ε : ℝ} (hz : ‖z‖ ≤ 1) (herr : ‖zHat - z‖ ≤ ε) :
    |‖zHat‖ ^ 2 - ‖z‖ ^ 2| ≤ ε * (2 + ε) ∧
    |(zHat ^ 2).re - (z ^ 2).re| ≤ ε * (2 + ε) ∧
    |(zHat ^ 2).im - (z ^ 2).im| ≤ ε * (2 + ε) := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) herr
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hzh_le : ‖zHat‖ ≤ ‖z‖ + ε := by
    calc ‖zHat‖ = ‖(zHat - z) + z‖ := by ring_nf
      _ ≤ ‖zHat - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ε + ‖z‖ := by linarith
      _ = ‖z‖ + ε := add_comm _ _
  have hA : |‖zHat‖ ^ 2 - ‖z‖ ^ 2| ≤ ε * (2 + ε) := by
    have h1 : |‖zHat‖ - ‖z‖| ≤ ε := le_trans (abs_norm_sub_norm_le zHat z) herr
    have h2 : ‖zHat‖ + ‖z‖ ≤ 2 + ε := by linarith
    have hfac : ‖zHat‖ ^ 2 - ‖z‖ ^ 2 = (‖zHat‖ - ‖z‖) * (‖zHat‖ + ‖z‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖zHat‖ + ‖z‖)]
    exact mul_le_mul h1 h2 (by positivity) hε
  have hsq : ‖zHat ^ 2 - z ^ 2‖ ≤ ε * (2 + ε) := by
    have hfac : zHat ^ 2 - z ^ 2 = (zHat - z) * (zHat + z) := by ring
    have hsum : ‖zHat + z‖ ≤ 2 + ε := by
      calc ‖zHat + z‖ ≤ ‖zHat‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 2 + ε := by linarith
    rw [hfac, norm_mul]
    exact mul_le_mul herr hsum (norm_nonneg _) hε
  refine ⟨hA, ?_, ?_⟩
  · calc |(zHat ^ 2).re - (z ^ 2).re| = |(zHat ^ 2 - z ^ 2).re| := by simp
      _ ≤ ‖zHat ^ 2 - z ^ 2‖ := Complex.abs_re_le_norm _
      _ ≤ ε * (2 + ε) := hsq
  · calc |(zHat ^ 2).im - (z ^ 2).im| = |(zHat ^ 2 - z ^ 2).im| := by simp
      _ ≤ ‖zHat ^ 2 - z ^ 2‖ := Complex.abs_im_le_norm _
      _ ≤ ε * (2 + ε) := hsq

noncomputable def evalAssocMom (D : NormDensity) (isB : Bool) : List (ℕ × ℤ) → ℝ
  | [] => 0
  | (k, v) :: rest =>
      (v : ℝ) * (if isB then bMom D.h k else aMom D.h k) + evalAssocMom D isB rest

noncomputable def evalProdRound (D : NormDensity) (isB1 isB2 : Bool) : List (ℕ × ℕ × ℤ) → ℝ
  | [] => 0
  | (k1, k2, c) :: rest =>
      (c : ℝ) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
        (if isB2 then bMom D.h k2 else aMom D.h k2) + evalProdRound D isB1 isB2 rest

private lemma evalAssocMom_addAssoc (D : NormDensity) (isB : Bool) (k : ℕ) (v : ℤ) :
    ∀ xs : List (ℕ × ℤ),
      evalAssocMom D isB (addAssoc k v xs) =
        (v : ℝ) * (if isB then bMom D.h k else aMom D.h k) + evalAssocMom D isB xs
  | [] => by simp [addAssoc, evalAssocMom]
  | (k', v') :: rest => by
      unfold addAssoc
      by_cases h : (k == k') = true
      · simp only [h, ↓reduceIte, evalAssocMom, Int.cast_add]
        have hkk : k = k' := beq_iff_eq.mp h
        subst hkk; ring
      · simp only [h, Bool.false_eq_true, ↓reduceIte, evalAssocMom, evalAssocMom_addAssoc D isB k v rest]; ring

private lemma addAssoc_length_le (k : ℕ) (v : ℤ) : ∀ xs : List (ℕ × ℤ),
    (addAssoc k v xs).length ≤ xs.length + 1
  | [] => by simp [addAssoc]
  | (k', v') :: rest => by
      unfold addAssoc; split_ifs
      · simp
      · simp only [List.length_cons]; have := addAssoc_length_le k v rest; omega

private lemma evalProdRound_append (D : NormDensity) (isB1 isB2 : Bool) :
    ∀ (xs ys : List (ℕ × ℕ × ℤ)),
      evalProdRound D isB1 isB2 (xs ++ ys) =
        evalProdRound D isB1 isB2 xs + evalProdRound D isB1 isB2 ys
  | [], _ => by simp [evalProdRound]
  | (k1, k2, c) :: xs, ys => by
      simp only [List.cons_append, evalProdRound, evalProdRound_append D isB1 isB2 xs ys]; ring

private lemma evalProdRound_map_err (D : NormDensity) (isB1 isB2 : Bool)
    {den : ℤ} (hden : 0 < den) (k1 : ℕ) (v : ℤ) :
    ∀ ys : List (ℕ × ℤ),
      |evalProdRound D isB1 isB2 (ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) -
       (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
         (evalAssocMom D isB2 ys / (den : ℝ))| ≤ (ys.length : ℝ) / 2
  | [] => by simp [evalProdRound, evalAssocMom]
  | (k2, w) :: rest => by
      simp only [List.map_cons, evalProdRound, evalAssocMom, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hden2 : 0 < den * den := mul_pos hden hden
      have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
      have hrm := abs_roundDiv_sub_le_half (LSCALE * v * w) hden2
      have hm1 : |if isB1 then bMom D.h k1 else aMom D.h k1| ≤ 1 := by
        split_ifs; exact D.abs_bMom_le_one k1; exact D.abs_aMom_le_one k1
      have hm2 : |if isB2 then bMom D.h k2 else aMom D.h k2| ≤ 1 := by
        split_ifs; exact D.abs_bMom_le_one k2; exact D.abs_aMom_le_one k2
      have hhead : |(roundDiv (LSCALE * v * w) (den * den) : ℝ) *
            (if isB1 then bMom D.h k1 else aMom D.h k1) * (if isB2 then bMom D.h k2 else aMom D.h k2) -
          (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
            (((w : ℝ) * (if isB2 then bMom D.h k2 else aMom D.h k2)) / (den : ℝ))| ≤ 1 / 2 := by
        have hfac : (roundDiv (LSCALE * v * w) (den * den) : ℝ) *
              (if isB1 then bMom D.h k1 else aMom D.h k1) * (if isB2 then bMom D.h k2 else aMom D.h k2) -
            (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
              (((w : ℝ) * (if isB2 then bMom D.h k2 else aMom D.h k2)) / (den : ℝ)) =
            ((roundDiv (LSCALE * v * w) (den * den) : ℝ) - ((LSCALE * v * w : ℤ) : ℝ) / ((den * den : ℤ) : ℝ)) *
              ((if isB1 then bMom D.h k1 else aMom D.h k1) * (if isB2 then bMom D.h k2 else aMom D.h k2)) := by
          push_cast; field_simp [hdenR.ne']
        rw [hfac, abs_mul, abs_mul]
        have hprod1 : |if isB1 then bMom D.h k1 else aMom D.h k1| * |if isB2 then bMom D.h k2 else aMom D.h k2| ≤ 1 := by
          nlinarith [abs_nonneg (if isB1 then bMom D.h k1 else aMom D.h k1),
                     abs_nonneg (if isB2 then bMom D.h k2 else aMom D.h k2)]
        calc |(roundDiv (LSCALE * v * w) (den * den) : ℝ) - ((LSCALE * v * w : ℤ) : ℝ) / ((den * den : ℤ) : ℝ)| *
              (|if isB1 then bMom D.h k1 else aMom D.h k1| * |if isB2 then bMom D.h k2 else aMom D.h k2|)
            ≤ (1 / 2) * 1 := mul_le_mul hrm hprod1 (by positivity) (by norm_num)
          _ = 1 / 2 := mul_one _
      have ih := evalProdRound_map_err D isB1 isB2 hden k1 v rest
      have hsplit : (roundDiv (LSCALE * v * w) (den * den) : ℝ) *
            (if isB1 then bMom D.h k1 else aMom D.h k1) * (if isB2 then bMom D.h k2 else aMom D.h k2) +
            evalProdRound D isB1 isB2 (rest.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) -
          (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
            (((w : ℝ) * (if isB2 then bMom D.h k2 else aMom D.h k2) + evalAssocMom D isB2 rest) / (den : ℝ)) =
          ((roundDiv (LSCALE * v * w) (den * den) : ℝ) *
            (if isB1 then bMom D.h k1 else aMom D.h k1) * (if isB2 then bMom D.h k2 else aMom D.h k2) -
            (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
              (((w : ℝ) * (if isB2 then bMom D.h k2 else aMom D.h k2)) / (den : ℝ))) +
          (evalProdRound D isB1 isB2 (rest.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) -
            (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
              (evalAssocMom D isB2 rest / (den : ℝ))) := by ring
      rw [hsplit]
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ 1 / 2 + (rest.length : ℝ) / 2 := add_le_add hhead ih
        _ = ((rest.length : ℝ) + 1) / 2 := by ring

lemma evalProdRound_err (D : NormDensity) (isB1 isB2 : Bool)
    {den : ℤ} (hden : 0 < den) (ys : List (ℕ × ℤ)) :
    ∀ xs : List (ℕ × ℤ),
      |evalProdRound D isB1 isB2 (prodRoundTerms den xs ys) -
       (LSCALE : ℝ) * (evalAssocMom D isB1 xs / (den : ℝ)) * (evalAssocMom D isB2 ys / (den : ℝ))| ≤
        ((xs.length * ys.length : ℕ) : ℝ) / 2
  | [] => by simp [prodRoundTerms, evalProdRound, evalAssocMom]
  | (k1, v) :: rest => by
      simp only [prodRoundTerms, List.flatMap_cons, evalProdRound_append, evalAssocMom, List.length_cons]
      have hhead := evalProdRound_map_err D isB1 isB2 hden k1 v ys
      have ih := evalProdRound_err D isB1 isB2 hden ys rest
      have hsplit : evalProdRound D isB1 isB2 (ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) +
            evalProdRound D isB1 isB2 (prodRoundTerms den rest ys) -
          (LSCALE : ℝ) * (((v : ℝ) * (if isB1 then bMom D.h k1 else aMom D.h k1) + evalAssocMom D isB1 rest) / (den : ℝ)) *
            (evalAssocMom D isB2 ys / (den : ℝ)) =
          (evalProdRound D isB1 isB2 (ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) -
            (LSCALE : ℝ) * ((v : ℝ) / (den : ℝ)) * (if isB1 then bMom D.h k1 else aMom D.h k1) *
              (evalAssocMom D isB2 ys / (den : ℝ))) +
          (evalProdRound D isB1 isB2 (prodRoundTerms den rest ys) -
            (LSCALE : ℝ) * (evalAssocMom D isB1 rest / (den : ℝ)) * (evalAssocMom D isB2 ys / (den : ℝ))) := by ring
      change |evalProdRound D isB1 isB2 (ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) (den * den))) +
            evalProdRound D isB1 isB2 (prodRoundTerms den rest ys) - _| ≤ _
      rw [hsplit]
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ (ys.length : ℝ) / 2 + ((rest.length * ys.length : ℕ) : ℝ) / 2 := add_le_add hhead ih
        _ = (((rest.length + 1) * ys.length : ℕ) : ℝ) / 2 := by push_cast; ring

private lemma groupSamplingABLoop_spec (D : NormDensity) (j d : ℕ) :
    ∀ (idx₀ : ℕ) (vs : List ℤ) (aAcc bAcc : List (ℕ × ℤ)),
      let res := groupSamplingABLoop j d idx₀ vs (aAcc, bAcc)
      res.1.length ≤ aAcc.length + vs.length ∧
      res.2.length ≤ bAcc.length + vs.length ∧
      evalAssocMom D false res.1 =
        evalAssocMom D false aAcc +
          ∑ r ∈ Finset.range vs.length,
            (listGetInt vs r : ℝ) * aHalf D (2 * ((j : ℤ) + ((idx₀ + r : ℕ) : ℤ) - (d : ℤ))) ∧
      evalAssocMom D true res.2 =
        evalAssocMom D true bAcc +
          ∑ r ∈ Finset.range vs.length,
            (listGetInt vs r : ℝ) * bHalf D (2 * ((j : ℤ) + ((idx₀ + r : ℕ) : ℤ) - (d : ℤ)))
  | _, [], aAcc, bAcc => by simp [groupSamplingABLoop]
  | idx₀, v :: vs, aAcc, bAcc => by
      dsimp only [groupSamplingABLoop]
      set m : ℤ := (j : ℤ) + (idx₀ : ℤ) - (d : ℤ)
      have ih := groupSamplingABLoop_spec D j d (idx₀ + 1) vs
        (addAssoc m.natAbs v aAcc)
        (if (m == 0) = true then bAcc else addAssoc m.natAbs (if 0 < m then v else -v) bAcc)
      rcases ih with ⟨hL1, hL2, hE1, hE2⟩
      have hlenA := addAssoc_length_le m.natAbs v aAcc
      have hlenB : (if (m == 0) = true then bAcc else addAssoc m.natAbs (if 0 < m then v else -v) bAcc).length ≤
          bAcc.length + 1 := by
        by_cases hm0 : (m == 0) = true
        · simp [hm0]
        · simp [hm0]; exact addAssoc_length_le m.natAbs _ bAcc
      have ha_eq : aMom D.h m.natAbs = aHalf D (2 * m) := by
        rcases Int.natAbs_eq m with hm | hm
        · conv_rhs => rw [hm]
          exact (aHalf_two_mul D m.natAbs).symm
        · conv_rhs => rw [hm, mul_neg, aHalf_neg]
          exact (aHalf_two_mul D m.natAbs).symm
      have hb_eq : (if (m == 0) = true then 0 else ((if 0 < m then v else -v : ℤ) : ℝ) * bMom D.h m.natAbs) =
          (v : ℝ) * bHalf D (2 * m) := by
        by_cases hm0 : (m == 0) = true
        · have hm0' : m = 0 := beq_iff_eq.mp hm0
          simp [hm0', bHalf_zero]
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
          have hm0' : m ≠ 0 := beq_iff_eq.not.mp hm0
          by_cases hpos : 0 < m
          · simp only [hpos, ↓reduceIte]
            have hm : m = (m.natAbs : ℤ) := by omega
            conv_rhs => rw [hm]
            rw [bHalf_two_mul]
          · simp only [hpos, ↓reduceIte]
            have hm : m = -(m.natAbs : ℤ) := by omega
            conv_rhs => rw [hm, mul_neg, bHalf_neg]
            rw [bHalf_two_mul]; push_cast; ring
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [hE1, evalAssocMom_addAssoc]
        simp only [Bool.false_eq_true, ↓reduceIte, ha_eq, List.length_cons, Finset.sum_range_succ',
          Nat.add_zero, listGetInt]
        have hsh : (∑ r ∈ Finset.range vs.length, (listGetInt vs r : ℝ) * aHalf D (2 * ((j : ℤ) + ((idx₀ + 1 + r : ℕ) : ℤ) - (d : ℤ)))) =
            ∑ r ∈ Finset.range vs.length, (listGetInt vs r : ℝ) * aHalf D (2 * ((j : ℤ) + ((idx₀ + (r + 1) : ℕ) : ℤ) - (d : ℤ))) := by
          refine Finset.sum_congr rfl fun r _ => ?_; congr 3; omega
        rw [hsh]; ring
      · rw [hE2]
        have hBstep : evalAssocMom D true (if (m == 0) = true then bAcc else addAssoc m.natAbs (if 0 < m then v else -v) bAcc) =
            evalAssocMom D true bAcc + (v : ℝ) * bHalf D (2 * m) := by
          rw [← hb_eq]
          by_cases hm0 : (m == 0) = true
          · simp [hm0]
          · simp only [hm0, Bool.false_eq_true, ↓reduceIte, evalAssocMom_addAssoc]; ring
        rw [hBstep]
        simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, listGetInt]
        have hsh : (∑ r ∈ Finset.range vs.length, (listGetInt vs r : ℝ) * bHalf D (2 * ((j : ℤ) + ((idx₀ + 1 + r : ℕ) : ℤ) - (d : ℤ)))) =
            ∑ r ∈ Finset.range vs.length, (listGetInt vs r : ℝ) * bHalf D (2 * ((j : ℤ) + ((idx₀ + (r + 1) : ℕ) : ℤ) - (d : ℤ))) := by
          refine Finset.sum_congr rfl fun r _ => ?_; congr 3; omega
        rw [hsh]; ring

private lemma sampling_ACS_of_poly_approx (D : NormDensity) (j d : ℕ) (hd14 : d ≤ 14)
    (tapsNum : List ℤ) (hlen : tapsNum.length = 2 * d + 1)
    {den : ℤ} (hden : 0 < den) {ε : ℝ}
    (hpoly : ∀ x : ℝ, |x| ≤ 1 / 4 →
      ‖(∑ idx ∈ Finset.range (2 * d + 1),
          (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) -
        Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ ≤ ε) :
    let (aL, bL) := groupSamplingAB j d tapsNum
    let aa := evalProdRound D false false (prodRoundTerms den aL aL)
    let bb := evalProdRound D true true (prodRoundTerms den bL bL)
    let ab := evalProdRound D false true (prodRoundTerms den aL bL)
    |aa + bb - (LSCALE : ℝ) * AHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * ε * (2 + ε) + 841 ∧
    |aa - bb - (LSCALE : ℝ) * CHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * ε * (2 + ε) + 841 ∧
    |2 * ab - (LSCALE : ℝ) * SHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * ε * (2 + ε) + 841 := by
  dsimp only
  set abPair := groupSamplingAB j d tapsNum
  set aL := abPair.1
  set bL := abPair.2
  have hspec := groupSamplingABLoop_spec D j d 0 tapsNum [] []
  rcases hspec with ⟨hLa, hLb, hEa, hEb⟩
  change aL.length ≤ [].length + tapsNum.length at hLa
  change bL.length ≤ [].length + tapsNum.length at hLb
  change evalAssocMom D false aL = evalAssocMom D false [] + _ at hEa
  change evalAssocMom D true bL = evalAssocMom D true [] + _ at hEb
  simp only [List.length_nil, zero_add, evalAssocMom, hlen] at hLa hLb hEa hEb
  set aHat : ℝ := evalAssocMom D false aL / (den : ℝ)
  set bHat : ℝ := evalAssocMom D true bL / (den : ℝ)
  set z : ℂ := (aHalf D (2 * (j : ℤ) + 1) : ℂ) + Complex.I * (bHalf D (2 * (j : ℤ) + 1) : ℂ)
  set zHat : ℂ := (aHat : ℂ) + Complex.I * (bHat : ℂ)
  have hz_eq : z = ∫ x : ℝ, (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (x : ℂ)) := by
    have hreC : Integrable (fun x : ℝ => ((D.h x * Real.cos (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (h_mul_cos_half_integrable D (2 * (j : ℤ) + 1))
    have himC : Integrable (fun x : ℝ => Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp (h_mul_sin_half_integrable D (2 * (j : ℤ) + 1))).const_mul Complex.I
    have hpt : (fun x : ℝ => (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ))) =
        fun x : ℝ => ((D.h x * Real.cos (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ) +
          Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ) := by
      ext x
      rw [mul_assoc, ← Complex.exp_add,
          show 2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) + Real.pi * Complex.I * (x : ℂ) =
            ((Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hpt, integral_add hreC himC, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    rfl
  let P : ℝ → ℂ := fun x => ∑ idx ∈ Finset.range (2 * d + 1),
    (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))
  have hzHat_eq : zHat = ∫ x : ℝ, (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * P x := by
    have hterm : ∀ idx : ℕ,
        (∫ x : ℝ, (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) =
        (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
          ((aHalf D (2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ))) : ℂ) +
           Complex.I * (bHalf D (2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ))) : ℂ)) := by
      intro idx
      set m : ℤ := (j : ℤ) + (idx : ℤ) - (d : ℤ)
      have hreC : Integrable (fun x : ℝ => ((D.h x * Real.cos (Real.pi * ((2 * m : ℤ) : ℝ) * x) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.integrable_comp (h_mul_cos_half_integrable D (2 * m))
      have himC : Integrable (fun x : ℝ => Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * m : ℤ) : ℝ) * x) : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.integrable_comp (h_mul_sin_half_integrable D (2 * m))).const_mul Complex.I
      have hpt : (fun x : ℝ => (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
          fun x : ℝ => (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
            (((D.h x * Real.cos (Real.pi * ((2 * m : ℤ) : ℝ) * x) : ℝ) : ℂ) +
             Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * m : ℤ) : ℝ) * x) : ℝ) : ℂ)) := by
        ext x
        rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
              ((Real.pi * ((2 * m : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hpt, integral_const_mul, integral_add hreC himC, integral_const_mul,
          integral_complex_ofReal, integral_complex_ofReal]
      rfl
    have hptP : (fun x : ℝ => (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * P x) =
        fun x : ℝ => ∑ idx ∈ Finset.range (2 * d + 1),
          (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      ext x; simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [show (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
            ((((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) =
            (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
               Complex.exp (2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) by ring,
          ← Complex.exp_add]
      congr 2; push_cast; ring
    have hint_idx : ∀ idx ∈ Finset.range (2 * d + 1), Integrable (fun x : ℝ =>
        (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) := by
      intro idx _
      have hreC := Complex.ofRealCLM.integrable_comp (h_mul_cos_half_integrable D (2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ))))
      have himC := (Complex.ofRealCLM.integrable_comp (h_mul_sin_half_integrable D (2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ))))).const_mul Complex.I
      have hpt : (fun x : ℝ => (D.h x : ℂ) * (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ))) =
          fun x : ℝ => (((listGetInt tapsNum idx : ℝ) / (den : ℝ) : ℝ) : ℂ) *
            (((D.h x * Real.cos (Real.pi * ((2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ)) : ℤ) : ℝ) * x) : ℝ) : ℂ) +
             Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ)) : ℤ) : ℝ) * x) : ℝ) : ℂ)) := by
        ext x
        rw [show 2 * Real.pi * Complex.I * (((j : ℤ) + (idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ) =
              ((Real.pi * ((2 * ((j : ℤ) + (idx : ℤ) - (d : ℤ)) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hpt]; exact (hreC.add himC).const_mul _
    rw [hptP, integral_finsetSum _ hint_idx]
    simp_rw [hterm]
    simp only [zHat, aHat, bHat, hEa, hEb, Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => by ring
  have herr_z : ‖zHat - z‖ ≤ ε := by
    have hiz : Integrable (fun x : ℝ => (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ))) := by
      have hreC := Complex.ofRealCLM.integrable_comp (h_mul_cos_half_integrable D (2 * (j : ℤ) + 1))
      have himC := (Complex.ofRealCLM.integrable_comp (h_mul_sin_half_integrable D (2 * (j : ℤ) + 1))).const_mul Complex.I
      have hpt : (fun x : ℝ => (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ))) =
          fun x : ℝ => ((D.h x * Real.cos (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ) +
            Complex.I * ((D.h x * Real.sin (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x) : ℝ) : ℂ) := by
        ext x
        rw [mul_assoc, ← Complex.exp_add,
            show 2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) + Real.pi * Complex.I * (x : ℂ) =
              ((Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hpt]; exact hreC.add himC
    have hiP : Integrable (fun x : ℝ => (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * P x) := by
      have hPcont : Continuous P := continuous_finsetSum _ fun _ _ => by fun_prop
      have hsub : Integrable (fun x : ℝ => D.h x * ‖P x‖) := by
        obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : ℝ, ‖P x‖ ≤ B := by
          refine ⟨∑ idx ∈ Finset.range (2 * d + 1), |(listGetInt tapsNum idx : ℝ) / (den : ℝ)|, fun x => ?_⟩
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun idx _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show 2 * Real.pi * Complex.I * (((idx : ℤ) - (d : ℤ) : ℤ) : ℂ) * (x : ℂ) =
                ((2 * Real.pi * (((idx : ℤ) - (d : ℤ) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        exact D.h_mul_cont_integrable hPcont.norm ⟨B, fun x => by rw [abs_of_nonneg (norm_nonneg _)]; exact hB x⟩
      refine hsub.mono ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (((Complex.continuous_ofReal.measurable.comp D.hh_meas).mul
          (by fun_prop : Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)))).measurable).mul
          hPcont.measurable).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.hh0 x),
            show 2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) =
              ((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (mul_nonneg (D.hh0 x) (norm_nonneg _))]
    rw [hzHat_eq, hz_eq, ← integral_sub hiP hiz]
    calc ‖∫ x : ℝ, ((D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * P x -
            (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * Complex.exp (Real.pi * Complex.I * (x : ℂ)))‖
        ≤ ∫ x : ℝ, ‖(D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * P x -
            (D.h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) * Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ε * D.h x := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (D.hh_int.const_mul ε) (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : 1 / 4 < |x|
          · simp [D.hh_supp x hx]
          · have hle : |x| ≤ 1 / 4 := not_lt.mp hx
            dsimp only
            rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.hh0 x),
                show 2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) =
                  ((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
            exact mul_le_mul_of_nonneg_right (hpoly x hle) (D.hh0 x)
      _ = ε := by rw [integral_const_mul, D.hh_one, mul_one]
  have hz_le1 : ‖z‖ ≤ 1 := by
    have hsq : ‖z‖ ^ 2 = AHalf D (2 * (j : ℤ) + 1) := by
      rw [← Complex.normSq_eq_norm_sq]; simp [z, AHalf, Complex.normSq_apply]; ring
    nlinarith [AHalf_le_one D (2 * (j : ℤ) + 1), norm_nonneg z]
  have hACS := sq_approx_err_ACS hz_le1 herr_z
  have hnorm_z : ‖z‖ ^ 2 = AHalf D (2 * (j : ℤ) + 1) := by
    rw [← Complex.normSq_eq_norm_sq]; simp [z, AHalf, Complex.normSq_apply]; ring
  have hnorm_zh : ‖zHat‖ ^ 2 = aHat ^ 2 + bHat ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [zHat, Complex.normSq_apply]; ring
  have hre_z : (z ^ 2).re = CHalf D (2 * (j : ℤ) + 1) := by
    simp [z, CHalf, sq, Complex.mul_re, Complex.mul_im]
  have hre_zh : (zHat ^ 2).re = aHat ^ 2 - bHat ^ 2 := by
    simp [zHat, sq, Complex.mul_re, Complex.mul_im]
  have him_z : (z ^ 2).im = SHalf D (2 * (j : ℤ) + 1) := by
    simp [z, SHalf, sq, Complex.mul_re, Complex.mul_im]; ring
  have him_zh : (zHat ^ 2).im = 2 * aHat * bHat := by
    simp [zHat, sq, Complex.mul_re, Complex.mul_im]; ring
  rw [hnorm_zh, hnorm_z, hre_zh, hre_z, him_zh, him_z] at hACS
  have haa := evalProdRound_err D false false hden aL aL
  have hbb := evalProdRound_err D true true hden bL bL
  have hab := evalProdRound_err D false true hden bL aL
  have hLpos : (0 : ℝ) < (LSCALE : ℝ) := by norm_num [LSCALE]
  have hLa29 : (aL.length : ℝ) ≤ 29 := by exact_mod_cast (by omega : aL.length ≤ 29)
  have hLb29 : (bL.length : ℝ) ≤ 29 := by exact_mod_cast (by omega : bL.length ≤ 29)
  have haa' : |evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2| ≤ 841 / 2 := by
    have hsq : (LSCALE : ℝ) * aHat ^ 2 = (LSCALE : ℝ) * (evalAssocMom D false aL / (den : ℝ)) * (evalAssocMom D false aL / (den : ℝ)) := by
      simp [aHat]; ring
    rw [hsq]
    calc _ ≤ ((aL.length * aL.length : ℕ) : ℝ) / 2 := haa
      _ ≤ 841 / 2 := by push_cast; nlinarith only [hLa29, Nat.cast_nonneg (α := ℝ) aL.length]
  have hbb' : |evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2| ≤ 841 / 2 := by
    have hsq : (LSCALE : ℝ) * bHat ^ 2 = (LSCALE : ℝ) * (evalAssocMom D true bL / (den : ℝ)) * (evalAssocMom D true bL / (den : ℝ)) := by
      simp [bHat]; ring
    rw [hsq]
    calc _ ≤ ((bL.length * bL.length : ℕ) : ℝ) / 2 := hbb
      _ ≤ 841 / 2 := by push_cast; nlinarith only [hLb29, Nat.cast_nonneg (α := ℝ) bL.length]
  have hab' : |evalProdRound D false true (prodRoundTerms den aL bL) - (LSCALE : ℝ) * aHat * bHat| ≤ 841 / 2 := by
    have hsq : (LSCALE : ℝ) * aHat * bHat = (LSCALE : ℝ) * (evalAssocMom D false aL / (den : ℝ)) * (evalAssocMom D true bL / (den : ℝ)) := by
      simp [aHat, bHat]
    rw [hsq]
    calc _ ≤ ((aL.length * bL.length : ℕ) : ℝ) / 2 := hab
      _ ≤ 841 / 2 := by push_cast; nlinarith only [hLa29, hLb29, Nat.cast_nonneg (α := ℝ) aL.length, Nat.cast_nonneg (α := ℝ) bL.length]
  refine ⟨?_, ?_, ?_⟩
  · have hs : evalProdRound D false false (prodRoundTerms den aL aL) +
        evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * AHalf D (2 * (j : ℤ) + 1) =
        (evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2) +
        (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2) +
        (LSCALE : ℝ) * ((aHat ^ 2 + bHat ^ 2) - AHalf D (2 * (j : ℤ) + 1)) := by ring
    rw [hs]
    have h1 := abs_add_le ((evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2) +
        (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2))
      ((LSCALE : ℝ) * ((aHat ^ 2 + bHat ^ 2) - AHalf D (2 * (j : ℤ) + 1)))
    have h2 := abs_add_le (evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2)
      (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2)
    rw [abs_mul, abs_of_pos hLpos] at h1
    have h3 : (LSCALE : ℝ) * |aHat ^ 2 + bHat ^ 2 - AHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * (ε * (2 + ε)) :=
      mul_le_mul_of_nonneg_left hACS.1 hLpos.le
    linarith only [h1, h2, haa', hbb', h3]
  · have hs : evalProdRound D false false (prodRoundTerms den aL aL) -
        evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * CHalf D (2 * (j : ℤ) + 1) =
        (evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2) -
        (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2) +
        (LSCALE : ℝ) * ((aHat ^ 2 - bHat ^ 2) - CHalf D (2 * (j : ℤ) + 1)) := by ring
    rw [hs]
    have h1 := abs_add_le ((evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2) -
        (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2))
      ((LSCALE : ℝ) * ((aHat ^ 2 - bHat ^ 2) - CHalf D (2 * (j : ℤ) + 1)))
    have h2 := abs_sub (evalProdRound D false false (prodRoundTerms den aL aL) - (LSCALE : ℝ) * aHat ^ 2)
      (evalProdRound D true true (prodRoundTerms den bL bL) - (LSCALE : ℝ) * bHat ^ 2)
    rw [abs_mul, abs_of_pos hLpos] at h1
    have h3 : (LSCALE : ℝ) * |aHat ^ 2 - bHat ^ 2 - CHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * (ε * (2 + ε)) :=
      mul_le_mul_of_nonneg_left hACS.2.1 hLpos.le
    linarith only [h1, h2, haa', hbb', h3]
  · have hs : 2 * evalProdRound D false true (prodRoundTerms den aL bL) - (LSCALE : ℝ) * SHalf D (2 * (j : ℤ) + 1) =
        2 * (evalProdRound D false true (prodRoundTerms den aL bL) - (LSCALE : ℝ) * aHat * bHat) +
        (LSCALE : ℝ) * (2 * aHat * bHat - SHalf D (2 * (j : ℤ) + 1)) := by ring
    rw [hs]
    have h1 := abs_add_le (2 * (evalProdRound D false true (prodRoundTerms den aL bL) - (LSCALE : ℝ) * aHat * bHat))
      ((LSCALE : ℝ) * (2 * aHat * bHat - SHalf D (2 * (j : ℤ) + 1)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hLpos] at h1
    have h3 : (LSCALE : ℝ) * |2 * aHat * bHat - SHalf D (2 * (j : ℤ) + 1)| ≤ (LSCALE : ℝ) * (ε * (2 + ε)) :=
      mul_le_mul_of_nonneg_left hACS.2.2 hLpos.le
    linarith only [h1, hab', h3]

private lemma p2PolyAdd_length_ge_left : ∀ (p q : List ℤ), p.length ≤ (p2PolyAdd p q).length
  | [], _ => by simp
  | a :: as, [] => by simp [p2PolyAdd]
  | _ :: as, _ :: bs => by simp [p2PolyAdd]; exact p2PolyAdd_length_ge_left as bs

private lemma p2PolySub_length_ge_left : ∀ (p q : List ℤ), p.length ≤ (p2PolySub p q).length
  | [], _ => by simp
  | a :: as, [] => by simp [p2PolySub]
  | _ :: as, _ :: bs => by simp [p2PolySub]; exact p2PolySub_length_ge_left as bs

private lemma samplingTapsLoop_length_ge (d : ℕ) : ∀ (rem : ℕ) (u acc : List ℤ),
    acc.length ≤ (samplingTapsLoop d rem u acc).length
  | 0, _, _ => le_refl _
  | rem + 1, u, acc => by
      unfold samplingTapsLoop
      refine le_trans ?_ (samplingTapsLoop_length_ge d rem (laurentStep u) _)
      have h1 := p2PolyAdd_length_ge_left acc (prependZeros rem (p2PolyScale (SQRT3_NUM * SQRT3_NUM * binomHalfNum (d - rem) * 12 ^ rem) u))
      split_ifs
      · exact h1
      · exact le_trans h1 (le_trans (p2PolyAdd_length_ge_left _ _) (p2PolySub_length_ge_left _ _))

private lemma samplingTapsNum_length (d : ℕ) : (samplingTapsNum d).length = 2 * d + 1 := by
  have hle := samplingTapsNum_length_le d
  have hge : 2 * d + 1 ≤ (samplingTapsNum d).length := by
    unfold samplingTapsNum
    have h0 := samplingTapsLoop_length_ge d (d + 1) [1] (prependZeros (2 * d + 1) [])
    rw [prependZeros_length] at h0; simpa using h0
  omega

theorem windowTaps29_sampling_ACS (D : NormDensity) (j : ℕ) :
    let (aL, bL) := groupSamplingAB j 14 windowTaps29
    let aa := evalProdRound D false false (prodRoundTerms WSCALE aL aL)
    let bb := evalProdRound D true true (prodRoundTerms WSCALE bL bL)
    let ab := evalProdRound D false true (prodRoundTerms WSCALE aL bL)
    |aa + bb - (LSCALE : ℝ) * AHalf D (2 * (j : ℤ) + 1)| ≤ (windowAllowance : ℝ) ∧
    |aa - bb - (LSCALE : ℝ) * CHalf D (2 * (j : ℤ) + 1)| ≤ (windowAllowance : ℝ) ∧
    |2 * ab - (LSCALE : ℝ) * SHalf D (2 * (j : ℤ) + 1)| ≤ (windowAllowance : ℝ) := by
  have hbase := sampling_ACS_of_poly_approx D j 14 (le_refl 14) windowTaps29 (by decide +kernel)
    (by norm_num [WSCALE]) (fun x hx => windowTaps29_approx hx)
  have hallow : (LSCALE : ℝ) * (2 / 10 ^ 9) * (2 + 2 / 10 ^ 9) + 841 ≤ (windowAllowance : ℝ) := by
    have hval : windowAllowance = 40002000 := by decide +kernel
    rw [hval]; norm_num [LSCALE]
  exact ⟨le_trans hbase.1 hallow, le_trans hbase.2.1 hallow, le_trans hbase.2.2 hallow⟩

theorem samplingTaps_sampling_ACS (D : NormDensity) (j : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hd14 : d ≤ 14) :
    let (aL, bL) := groupSamplingAB j d (samplingTapsNum d)
    let aa := evalProdRound D false false (prodRoundTerms (samplingDen d) aL aL)
    let bb := evalProdRound D true true (prodRoundTerms (samplingDen d) bL bL)
    let ab := evalProdRound D false true (prodRoundTerms (samplingDen d) aL bL)
    |aa + bb - (LSCALE : ℝ) * AHalf D (2 * (j : ℤ) + 1)| ≤ (samplingAllowance d : ℝ) ∧
    |aa - bb - (LSCALE : ℝ) * CHalf D (2 * (j : ℤ) + 1)| ≤ (samplingAllowance d : ℝ) ∧
    |2 * ab - (LSCALE : ℝ) * SHalf D (2 * (j : ℤ) + 1)| ≤ (samplingAllowance d : ℝ) := by
  have hden : 0 < samplingDen d := by
    unfold samplingDen
    have h1 : (0 : ℤ) < SQRT3_NUM := by decide
    have h2 : (0 : ℤ) < SQRT3_DEN := by decide
    positivity
  have hbase := sampling_ACS_of_poly_approx D j d hd14 (samplingTapsNum d) (samplingTapsNum_length d)
    hden (fun x hx => samplingTaps_approx hd1 hx)
  have hallow : (LSCALE : ℝ) * (2 / (3 : ℝ) ^ d + 3 / 10 ^ 12) * (2 + (2 / (3 : ℝ) ^ d + 3 / 10 ^ 12)) + 841 ≤
      (samplingAllowance d : ℝ) := by
    unfold samplingAllowance
    have heD : 0 < samplingEpsDen d := by
      unfold samplingEpsDen
      have h2 : (0 : ℤ) < SQRT3_DEN := by decide
      positivity
    have hrm := abs_roundDiv_sub_le_half (LSCALE * samplingEpsNum d * (2 * samplingEpsDen d + samplingEpsNum d))
      (mul_pos heD heD)
    have heps_eq : (2 / (3 : ℝ) ^ d + 3 / 10 ^ 12 : ℝ) = (samplingEpsNum d : ℝ) / (samplingEpsDen d : ℝ) := by
      unfold samplingEpsNum samplingEpsDen
      have h3 : (3 : ℝ) ^ d ≠ 0 := by positivity
      push_cast; norm_num [SQRT3_DEN]; field_simp [h3]; ring
    have hfrac : ((LSCALE * samplingEpsNum d * (2 * samplingEpsDen d + samplingEpsNum d) : ℤ) : ℝ) /
        ((samplingEpsDen d * samplingEpsDen d : ℤ) : ℝ) =
        (LSCALE : ℝ) * (2 / (3 : ℝ) ^ d + 3 / 10 ^ 12) * (2 + (2 / (3 : ℝ) ^ d + 3 / 10 ^ 12)) := by
      rw [heps_eq]
      have heDR : (samplingEpsDen d : ℝ) ≠ 0 := (Int.cast_pos.mpr heD).ne'
      push_cast; field_simp [heDR]
    rw [hfrac] at hrm
    have hlo := (abs_le.mp hrm).1
    push_cast; linarith
  exact ⟨le_trans hbase.1 hallow, le_trans hbase.2.1 hallow, le_trans hbase.2.2 hallow⟩

/-! ## Section 4: Modulated Seam Windows (`4 cos^3(πt)` and `16 cos^5(πt)`) -/

noncomputable def sincExact (m : ℤ) : ℝ :=
  if m = 0 then 1 else Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ) / 2)

noncomputable def seamD3 (m : ℤ) : ℝ :=
  48 * (-1 : ℝ) ^ m.natAbs / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))

noncomputable def seamD5 (m : ℤ) : ℝ :=
  3840 * (-1 : ℝ) ^ m.natAbs /
    (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))

lemma seamD3_neg (m : ℤ) : seamD3 (-m) = seamD3 m := by
  unfold seamD3; simp

lemma seamD5_neg (m : ℤ) : seamD5 (-m) = seamD5 m := by
  unfold seamD5; simp

lemma integral_cos_half_eq_sincExact (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (Real.pi * (m : ℝ) * t)) = sincExact m := by
  have hS := S_fun_eq_integral ((m : ℂ) / 2)
  have hre := congrArg Complex.re hS
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t))
      volume (-1 / 2 : ℝ) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  rw [show (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t)).re =
      Complex.reCLM (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t)) from rfl,
      ← hcomm] at hre
  have hfun : (fun t : ℝ => Complex.reCLM (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * t))) =
      fun t : ℝ => Real.cos (Real.pi * (m : ℝ) * t) := by
    ext t
    have harg : -2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ) =
        ((-(Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hfun] at hre
  rw [← hre]
  unfold S_fun sincExact
  by_cases hm : m = 0
  · subst hm; simp
  · have hmC : ((m : ℂ) / 2) ≠ 0 := by
      simp [hm]
    simp only [hm, hmC, ↓reduceIte]
    have harg : (Real.pi : ℂ) * ((m : ℂ) / 2) = ((Real.pi * (m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma sin_odd_pi_div_two (k : ℤ) :
    Real.sin (Real.pi * ((2 * k + 1 : ℤ) : ℝ) / 2) = (-1 : ℝ) ^ k.natAbs ∧
    Real.sin (Real.pi * ((2 * k - 1 : ℤ) : ℝ) / 2) = -(-1 : ℝ) ^ k.natAbs ∧
    Real.sin (Real.pi * ((2 * k + 3 : ℤ) : ℝ) / 2) = -(-1 : ℝ) ^ k.natAbs ∧
    Real.sin (Real.pi * ((2 * k - 3 : ℤ) : ℝ) / 2) = (-1 : ℝ) ^ k.natAbs ∧
    Real.sin (Real.pi * ((2 * k + 5 : ℤ) : ℝ) / 2) = (-1 : ℝ) ^ k.natAbs ∧
    Real.sin (Real.pi * ((2 * k - 5 : ℤ) : ℝ) / 2) = -(-1 : ℝ) ^ k.natAbs := by
  have hcos : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k.natAbs := by
    rcases Int.natAbs_eq k with hk | hk
    · conv_lhs => rw [hk]
      simp only [Int.cast_natCast]; exact Real.cos_nat_mul_pi k.natAbs
    · conv_lhs => rw [hk]
      simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      exact Real.cos_nat_mul_pi k.natAbs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Real.pi * ((2 * k + 1 : ℤ) : ℝ) / 2 = (k : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.sin_add_pi_div_two, hcos]
  · rw [show Real.pi * ((2 * k - 1 : ℤ) : ℝ) / 2 = (k : ℝ) * Real.pi - Real.pi / 2 by push_cast; ring,
        Real.sin_sub_pi_div_two, hcos]
  · rw [show Real.pi * ((2 * k + 3 : ℤ) : ℝ) / 2 = ((k : ℝ) * Real.pi + Real.pi / 2) + Real.pi by push_cast; ring,
        Real.sin_add_pi, Real.sin_add_pi_div_two, hcos]
  · rw [show Real.pi * ((2 * k - 3 : ℤ) : ℝ) / 2 = ((k : ℝ) * Real.pi - Real.pi / 2) - Real.pi by push_cast; ring,
        Real.sin_sub_pi, Real.sin_sub_pi_div_two, hcos]; ring
  · rw [show Real.pi * ((2 * k + 5 : ℤ) : ℝ) / 2 = ((k : ℝ) * Real.pi + Real.pi / 2) + 2 * Real.pi by push_cast; ring,
        Real.sin_add_two_pi, Real.sin_add_pi_div_two, hcos]
  · rw [show Real.pi * ((2 * k - 5 : ℤ) : ℝ) / 2 = ((k : ℝ) * Real.pi - Real.pi / 2) - 2 * Real.pi by push_cast; ring,
        Real.sin_sub_two_pi, Real.sin_sub_pi_div_two, hcos]

lemma four_cos_cube (u : ℝ) : 4 * Real.cos u ^ 3 = 3 * Real.cos u + Real.cos (3 * u) := by
  linarith [Real.cos_three_mul u]

lemma sixteen_cos_pow_five (u : ℝ) :
    16 * Real.cos u ^ 5 = 10 * Real.cos u + 5 * Real.cos (3 * u) + Real.cos (5 * u) := by
  have h2 := Real.cos_two_mul u
  have h3 := Real.cos_three_mul u
  have h4 : Real.cos (4 * u) = 8 * Real.cos u ^ 4 - 8 * Real.cos u ^ 2 + 1 := by
    rw [show 4 * u = 2 * (2 * u) by ring, Real.cos_two_mul, h2]; ring
  have h5 : Real.cos (5 * u) + Real.cos (3 * u) = 2 * Real.cos (4 * u) * Real.cos u := by
    have ha := Real.cos_add (4 * u) u
    have hs := Real.cos_sub (4 * u) u
    rw [show 4 * u + u = 5 * u by ring] at ha
    rw [show 4 * u - u = 3 * u by ring] at hs
    linarith
  rw [h4] at h5; linarith

private lemma integral_cos_odd_mul_cos_even (i : ℤ) (k : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (Real.pi * (i : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      (sincExact (2 * k - i) + sincExact (2 * k + i)) / 2 := by
  have hpt : (fun t : ℝ => Real.cos (Real.pi * (i : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ => (Real.cos (Real.pi * ((2 * k - i : ℤ) : ℝ) * t) +
                    Real.cos (Real.pi * ((2 * k + i : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have ha := Real.cos_add (2 * Real.pi * (k : ℝ) * t) (Real.pi * (i : ℝ) * t)
    have hs := Real.cos_sub (2 * Real.pi * (k : ℝ) * t) (Real.pi * (i : ℝ) * t)
    rw [show 2 * Real.pi * (k : ℝ) * t + Real.pi * (i : ℝ) * t = Real.pi * ((2 * k + i : ℤ) : ℝ) * t by push_cast; ring] at ha
    rw [show 2 * Real.pi * (k : ℝ) * t - Real.pi * (i : ℝ) * t = Real.pi * ((2 * k - i : ℤ) : ℝ) * t by push_cast; ring] at hs
    linarith
  rw [hpt, intervalIntegral.integral_div,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_half_eq_sincExact, integral_cos_half_eq_sincExact]

private lemma integral_cos_even_sin_zero (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_even : ∀ t, φ (-t) = φ t) (k : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), φ t * Real.sin (2 * Real.pi * (k : ℝ) * t)) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ => φ t * Real.sin (2 * Real.pi * (k : ℝ) * t))
    (a := (-1 / 2 : ℝ)) (b := 1 / 2)
  have h1 : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have h2 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1, h2] at hneg
  have hodd : (fun t : ℝ => φ (-t) * Real.sin (2 * Real.pi * (k : ℝ) * (-t))) =
      fun t : ℝ => -(φ t * Real.sin (2 * Real.pi * (k : ℝ) * t)) := by
    ext t; rw [hφ_even t, mul_neg, Real.sin_neg]; ring
  rw [hodd, intervalIntegral.integral_neg] at hneg
  have _ := hφ_cont
  linarith

lemma integral_seamWindow3_fourier (k : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
      ((4 * Real.cos (Real.pi * t) ^ 3 : ℝ) : ℂ)) = (seamD3 k : ℂ) := by
  have hre : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (4 * Real.cos (Real.pi * t) ^ 3) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      seamD3 k := by
    have hpt : (fun t : ℝ => (4 * Real.cos (Real.pi * t) ^ 3) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        fun t : ℝ => 3 * (Real.cos (Real.pi * ((1 : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
                     1 * (Real.cos (Real.pi * ((3 : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) := by
      ext t; rw [four_cos_cube]; push_cast; ring_nf
    rw [hpt, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_odd_mul_cos_even 1 k, integral_cos_odd_mul_cos_even 3 k]
    have hs := sin_odd_pi_div_two k
    have hne1 : (2 * k - 1 : ℤ) ≠ 0 := by omega
    have hne2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
    have hne3 : (2 * k - 3 : ℤ) ≠ 0 := by omega
    have hne4 : (2 * k + 3 : ℤ) ≠ 0 := by omega
    unfold sincExact seamD3
    simp only [hne1, hne2, hne3, hne4, ↓reduceIte, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd1 : (2 * (k : ℝ) - 1) ≠ 0 := by exact_mod_cast hne1
    have hd2 : (2 * (k : ℝ) + 1) ≠ 0 := by exact_mod_cast hne2
    have hd3 : (2 * (k : ℝ) - 3) ≠ 0 := by exact_mod_cast hne3
    have hd4 : (2 * (k : ℝ) + 3) ≠ 0 := by exact_mod_cast hne4
    have hfac12 : 1 - 4 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) := by ring
    have hfac34 : 9 - 4 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) - 3) * (2 * (k : ℝ) + 3) := by ring
    push_cast; rw [hfac12, hfac34]; field_simp [hpi, hd1, hd2, hd3, hd4]; ring
  have him : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (4 * Real.cos (Real.pi * t) ^ 3) * Real.sin (2 * Real.pi * (k : ℝ) * t)) = 0 :=
    integral_cos_even_sin_zero _ (by fun_prop) (fun t => by rw [mul_neg, Real.cos_neg]) k
  have hpt : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * ((4 * Real.cos (Real.pi * t) ^ 3 : ℝ) : ℂ)) =
      fun t : ℝ => (((4 * Real.cos (Real.pi * t) ^ 3) * Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) -
        Complex.I * (((4 * Real.cos (Real.pi * t) ^ 3) * Real.sin (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) := by
    ext t
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) = ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hpt, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre, him]
  simp

lemma integral_seamWindow5_fourier (k : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
      ((16 * Real.cos (Real.pi * t) ^ 5 : ℝ) : ℂ)) = (seamD5 k : ℂ) := by
  have hre : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (16 * Real.cos (Real.pi * t) ^ 5) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      seamD5 k := by
    have hpt : (fun t : ℝ => (16 * Real.cos (Real.pi * t) ^ 5) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        fun t : ℝ => 10 * (Real.cos (Real.pi * ((1 : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
                     5 * (Real.cos (Real.pi * ((3 : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
                     1 * (Real.cos (Real.pi * ((5 : ℤ) : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) := by
      ext t; rw [sixteen_cos_pow_five]; push_cast; ring_nf
    rw [hpt, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_odd_mul_cos_even 1 k, integral_cos_odd_mul_cos_even 3 k, integral_cos_odd_mul_cos_even 5 k]
    have hs := sin_odd_pi_div_two k
    have hne1 : (2 * k - 1 : ℤ) ≠ 0 := by omega
    have hne2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
    have hne3 : (2 * k - 3 : ℤ) ≠ 0 := by omega
    have hne4 : (2 * k + 3 : ℤ) ≠ 0 := by omega
    have hne5 : (2 * k - 5 : ℤ) ≠ 0 := by omega
    have hne6 : (2 * k + 5 : ℤ) ≠ 0 := by omega
    unfold sincExact seamD5
    simp only [hne1, hne2, hne3, hne4, hne5, hne6, ↓reduceIte,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd1 : (2 * (k : ℝ) - 1) ≠ 0 := by exact_mod_cast hne1
    have hd2 : (2 * (k : ℝ) + 1) ≠ 0 := by exact_mod_cast hne2
    have hd3 : (2 * (k : ℝ) - 3) ≠ 0 := by exact_mod_cast hne3
    have hd4 : (2 * (k : ℝ) + 3) ≠ 0 := by exact_mod_cast hne4
    have hd5 : (2 * (k : ℝ) - 5) ≠ 0 := by exact_mod_cast hne5
    have hd6 : (2 * (k : ℝ) + 5) ≠ 0 := by exact_mod_cast hne6
    have hfac12 : 1 - 4 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) := by ring
    have hfac34 : 9 - 4 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) - 3) * (2 * (k : ℝ) + 3) := by ring
    have hfac56 : 25 - 4 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) - 5) * (2 * (k : ℝ) + 5) := by ring
    push_cast; rw [hfac12, hfac34, hfac56]; field_simp [hpi, hd1, hd2, hd3, hd4, hd5, hd6]; ring
  have him : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (16 * Real.cos (Real.pi * t) ^ 5) * Real.sin (2 * Real.pi * (k : ℝ) * t)) = 0 :=
    integral_cos_even_sin_zero _ (by fun_prop) (fun t => by rw [mul_neg, Real.cos_neg]) k
  have hpt : (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * ((16 * Real.cos (Real.pi * t) ^ 5 : ℝ) : ℂ)) =
      fun t : ℝ => (((16 * Real.cos (Real.pi * t) ^ 5) * Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) -
        Complex.I * (((16 * Real.cos (Real.pi * t) ^ 5) * Real.sin (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) := by
    ext t
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) = ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hpt, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre, him]
  simp

private lemma abs_seamD3_le_six (k : ℤ) : |seamD3 k| ≤ 6 := by
  unfold seamD3
  have hpi : (3 : ℝ) < Real.pi := by linarith [pi_gt_machin]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  have hprod : (3 : ℝ) ≤ |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| := by
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · by_cases hk1 : k.natAbs = 1
      · have hk2 : (k : ℝ) ^ 2 = 1 := by
          rcases Int.natAbs_eq k with h | h <;> rw [h, hk1] <;> norm_num
        rw [hk2]; norm_num
      · have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (2 : ℤ) ≤ (k.natAbs : ℤ) := by omega
          have hR : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast this
          have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
            rcases Int.natAbs_eq k with h | h <;> rw [h] <;> simp
          nlinarith
        have h1 : (15 : ℝ) ≤ |1 - 4 * (k : ℝ) ^ 2| := by
          rw [abs_of_neg (by linarith)]; linarith
        have h2 : (7 : ℝ) ≤ |9 - 4 * (k : ℝ) ^ 2| := by
          rw [abs_of_neg (by linarith)]; linarith
        nlinarith
  have hden_pos : 0 < Real.pi * |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| := by
    have : 0 < |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| := by linarith
    rw [mul_assoc]; exact mul_pos Real.pi_pos this
  rw [div_le_iff₀ hden_pos]
  nlinarith only [hpi, hprod, Real.pi_pos]

private lemma abs_seamD5_le_six (k : ℤ) : |seamD5 k| ≤ 6 := by
  unfold seamD5
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [pi_gt_machin]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840), abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  have hprod : (225 : ℝ) ≤ |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| * |25 - 4 * (k : ℝ) ^ 2| := by
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · by_cases hk1 : k.natAbs = 1
      · have hk2 : (k : ℝ) ^ 2 = 1 := by
          rcases Int.natAbs_eq k with h | h <;> rw [h, hk1] <;> norm_num
        rw [hk2]; norm_num
      · by_cases hk2' : k.natAbs = 2
        · have hk2 : (k : ℝ) ^ 2 = 4 := by
            rcases Int.natAbs_eq k with h | h <;> rw [h, hk2'] <;> norm_num
          rw [hk2]; norm_num
        · have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have : (3 : ℤ) ≤ (k.natAbs : ℤ) := by omega
            have hR : (3 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast this
            have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
              rcases Int.natAbs_eq k with h | h <;> rw [h] <;> simp
            nlinarith
          have h1 : (35 : ℝ) ≤ |1 - 4 * (k : ℝ) ^ 2| := by rw [abs_of_neg (by linarith)]; linarith
          have h2 : (27 : ℝ) ≤ |9 - 4 * (k : ℝ) ^ 2| := by rw [abs_of_neg (by linarith)]; linarith
          have h3 : (11 : ℝ) ≤ |25 - 4 * (k : ℝ) ^ 2| := by rw [abs_of_neg (by linarith)]; linarith
          have h12 : (35 * 27 : ℝ) ≤ |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| := by nlinarith only [h1, h2]
          nlinarith only [h12, h3]
  have hden_pos : 0 < Real.pi * |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| * |25 - 4 * (k : ℝ) ^ 2| := by
    have : 0 < |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| * |25 - 4 * (k : ℝ) ^ 2| := by linarith
    have : Real.pi * |1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| * |25 - 4 * (k : ℝ) ^ 2| =
        Real.pi * (|1 - 4 * (k : ℝ) ^ 2| * |9 - 4 * (k : ℝ) ^ 2| * |25 - 4 * (k : ℝ) ^ 2|) := by ring
    rw [this]; exact mul_pos Real.pi_pos (by linarith)
  rw [div_le_iff₀ hden_pos]
  nlinarith only [hpi, hprod, Real.pi_pos]

private lemma abs_seamD3_tail {k : ℤ} (hk : 10 ≤ k.natAbs) :
    |seamD3 k| ≤ 1 / ((k.natAbs : ℝ) ^ 4) := by
  unfold seamD3
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [pi_gt_machin]
  have hkR : (10 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
    rcases Int.natAbs_eq k with h | h <;> rw [h] <;> simp
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_mul, abs_mul, abs_of_pos Real.pi_pos, hsq]
  have h1 : (4 * (k.natAbs : ℝ) ^ 2 - 1) = |1 - 4 * (k.natAbs : ℝ) ^ 2| := by
    rw [abs_of_neg (by nlinarith only [hkR])]; ring
  have h2 : (4 * (k.natAbs : ℝ) ^ 2 - 9) = |9 - 4 * (k.natAbs : ℝ) ^ 2| := by
    rw [abs_of_neg (by nlinarith only [hkR])]; ring
  rw [← h1, ← h2]
  have hd1 : (0 : ℝ) < 4 * (k.natAbs : ℝ) ^ 2 - 1 := by nlinarith only [hkR]
  have hd2 : (0 : ℝ) < 4 * (k.natAbs : ℝ) ^ 2 - 9 := by nlinarith only [hkR]
  have hk4 : (0 : ℝ) < (k.natAbs : ℝ) ^ 4 := by positivity
  rw [div_le_div_iff₀ (mul_pos (mul_pos Real.pi_pos hd1) hd2) hk4]
  have hm : (100 : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith only [hkR]
  have hmul : (391 / 100 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 4 * (k.natAbs : ℝ) ^ 2 - 9 := by nlinarith only [hm]
  have hmul1 : (399 / 100 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 4 * (k.natAbs : ℝ) ^ 2 - 1 := by nlinarith only [hm]
  have hprod : ((399 / 100 : ℝ) * (391 / 100 : ℝ)) * (k.natAbs : ℝ) ^ 4 ≤
      (4 * (k.natAbs : ℝ) ^ 2 - 1) * (4 * (k.natAbs : ℝ) ^ 2 - 9) := by
    have hk4sq : (k.natAbs : ℝ) ^ 4 = ((k.natAbs : ℝ) ^ 2) ^ 2 := by ring
    rw [hk4sq]; nlinarith only [hmul, hmul1]
  have h48 : (48 : ℝ) ≤ (314 / 100 : ℝ) * ((399 / 100 : ℝ) * (391 / 100 : ℝ)) := by norm_num
  have hstep : (48 : ℝ) * (k.natAbs : ℝ) ^ 4 ≤ Real.pi * ((4 * (k.natAbs : ℝ) ^ 2 - 1) * (4 * (k.natAbs : ℝ) ^ 2 - 9)) := by
    nlinarith only [hpi, hprod, h48, hk4]
  linarith only [hstep]

private lemma abs_seamD5_tail {k : ℤ} (hk : 10 ≤ k.natAbs) :
    |seamD5 k| ≤ 1 / ((k.natAbs : ℝ) ^ 4) := by
  unfold seamD5
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [pi_gt_machin]
  have hkR : (10 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
    rcases Int.natAbs_eq k with h | h <;> rw [h] <;> simp
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840), abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, hsq]
  have h1 : (4 * (k.natAbs : ℝ) ^ 2 - 1) = |1 - 4 * (k.natAbs : ℝ) ^ 2| := by
    rw [abs_of_neg (by nlinarith only [hkR])]; ring
  have h2 : (4 * (k.natAbs : ℝ) ^ 2 - 9) = |9 - 4 * (k.natAbs : ℝ) ^ 2| := by
    rw [abs_of_neg (by nlinarith only [hkR])]; ring
  have h3 : (4 * (k.natAbs : ℝ) ^ 2 - 25) = |25 - 4 * (k.natAbs : ℝ) ^ 2| := by
    rw [abs_of_neg (by nlinarith only [hkR])]; ring
  rw [← h1, ← h2, ← h3]
  have hd1 : (0 : ℝ) < 4 * (k.natAbs : ℝ) ^ 2 - 1 := by nlinarith only [hkR]
  have hd2 : (0 : ℝ) < 4 * (k.natAbs : ℝ) ^ 2 - 9 := by nlinarith only [hkR]
  have hd3 : (0 : ℝ) < 4 * (k.natAbs : ℝ) ^ 2 - 25 := by nlinarith only [hkR]
  have hk4 : (0 : ℝ) < (k.natAbs : ℝ) ^ 4 := by positivity
  have hm : (100 : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith only [hkR]
  rw [div_le_div_iff₀ (mul_pos (mul_pos (mul_pos Real.pi_pos hd1) hd2) hd3) hk4]
  have hm1 : (37 / 10 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 4 * (k.natAbs : ℝ) ^ 2 - 1 := by nlinarith only [hm]
  have hm2 : (37 / 10 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 4 * (k.natAbs : ℝ) ^ 2 - 9 := by nlinarith only [hm]
  have hm3 : (37 / 10 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 4 * (k.natAbs : ℝ) ^ 2 - 25 := by nlinarith only [hm]
  have hp12 : (37 / 10 : ℝ) ^ 2 * (k.natAbs : ℝ) ^ 4 ≤ (4 * (k.natAbs : ℝ) ^ 2 - 1) * (4 * (k.natAbs : ℝ) ^ 2 - 9) := by
    have hk4sq : (k.natAbs : ℝ) ^ 4 = ((k.natAbs : ℝ) ^ 2) ^ 2 := by ring
    rw [hk4sq]; nlinarith only [hm1, hm2]
  have hp123 : (37 / 10 : ℝ) ^ 2 * (37 / 10 * 100) * (k.natAbs : ℝ) ^ 4 ≤
      (4 * (k.natAbs : ℝ) ^ 2 - 1) * (4 * (k.natAbs : ℝ) ^ 2 - 9) * (4 * (k.natAbs : ℝ) ^ 2 - 25) := by
    have hm3' : (37 / 10 * 100 : ℝ) ≤ 4 * (k.natAbs : ℝ) ^ 2 - 25 := by nlinarith only [hm, hm3]
    nlinarith only [hp12, hm3', hk4]
  have h3840 : (3840 : ℝ) ≤ (314 / 100 : ℝ) * ((37 / 10 : ℝ) ^ 2 * (37 / 10 * 100)) := by norm_num
  have hstep : (3840 : ℝ) * (k.natAbs : ℝ) ^ 4 ≤
      Real.pi * ((4 * (k.natAbs : ℝ) ^ 2 - 1) * (4 * (k.natAbs : ℝ) ^ 2 - 9) * (4 * (k.natAbs : ℝ) ^ 2 - 25)) := by
    nlinarith only [hpi, hp123, h3840, hk4]
  linarith only [hstep]

private lemma summable_of_tail_inv_pow4 {f : ℤ → ℝ}
    (hf : ∀ k : ℤ, 10 ≤ k.natAbs → |f k| ≤ 1 / ((k.natAbs : ℝ) ^ 4)) :
    Summable (fun k : ℤ => |f k|) := by
  have hnat : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 4)) := by
    simp [one_div]
  have hint : Summable (fun k : ℤ => 1 / ((k.natAbs : ℝ) ^ 4)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using hnat, by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
  have hfin : Set.Finite {k : ℤ | ¬ (10 ≤ k.natAbs)} := by
    refine (Set.finite_Icc (-10 : ℤ) 10).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hk
    simp only [Set.mem_Icc]; omega
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    (hint.add (summable_of_ne_finset_zero (s := hfin.toFinset) (f := fun k => if 10 ≤ k.natAbs then (0 : ℝ) else |f k|)
      fun k hk => by
        have hle : 10 ≤ k.natAbs := by
          by_contra hlt; exact hk (hfin.mem_toFinset.mpr hlt)
        simp [hle]))
  by_cases h : 10 ≤ k.natAbs
  · simp only [h, ↓reduceIte, add_zero]; exact hf k h
  · simp only [h, ↓reduceIte, le_add_iff_nonneg_left]; positivity

lemma summable_abs_seamD3 : Summable (fun k : ℤ => |seamD3 k|) :=
  summable_of_tail_inv_pow4 fun _ hk => abs_seamD3_tail hk

lemma summable_abs_seamD5 : Summable (fun k : ℤ => |seamD5 k|) :=
  summable_of_tail_inv_pow4 fun _ hk => abs_seamD5_tail hk

private lemma hasSum_even_window_fourier {w : ℝ → ℝ} {d : ℤ → ℝ}
    (hw_cont : Continuous w) (hw_end : w (-1 / 2) = w (1 / 2))
    (hd_sum : Summable (fun k : ℤ => |d k|))
    (hd_eq : ∀ k : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (w t : ℂ)) = (d k : ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasSum (fun k : ℤ => d k * Real.cos (2 * Real.pi * (k : ℝ) * t)) (w t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let fC : ℝ → ℂ := fun u => (w u : ℂ)
  have hf_end : fC (-1 / 2) = fC (-1 / 2 + 1) := by
    simp only [fC, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hw_end]
  have hf_cont : Continuous (AddCircle.liftIco (1 : ℝ) (-1 / 2) fC) :=
    AddCircle.liftIco_continuous hf_end (Complex.continuous_ofReal.comp hw_cont).continuousOn
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIco (1 : ℝ) (-1 / 2) fC, hf_cont⟩
  have hfc : ∀ k : ℤ, fourierCoeff F k = (d k : ℂ) := by
    intro k
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) (-1 / 2) fC) k = (d k : ℂ)
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h1]
    have hsub : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
    rw [hsub, div_one, one_smul]
    convert hd_eq k using 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [fourier_coe_apply, fC, smul_eq_mul]
    congr 1; push_cast; ring
  have hF_sum : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = fun k : ℤ => (d k : ℂ) from funext hfc]
    exact Complex.ofRealCLM.summable (Summable.of_abs hd_sum)
  have hpt_Ico : ∀ u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2),
      HasSum (fun k : ℤ => d k * Real.cos (2 * Real.pi * (k : ℝ) * u)) (w u) := by
    intro u hu
    have hu' : u ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hu
    have hsumC := has_pointwise_sum_fourier_series_of_summable hF_sum (u : AddCircle (1 : ℝ))
    have hval : F (u : AddCircle (1 : ℝ)) = (w u : ℂ) := by
      change AddCircle.liftIco (1 : ℝ) (-1 / 2) fC (u : AddCircle (1 : ℝ)) = (w u : ℂ)
      rw [AddCircle.liftIco_coe_apply hu']
    rw [hval] at hsumC
    have hre := Complex.reCLM.hasSum hsumC
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun k => ?_
    rw [hfc k, smul_eq_mul, fourier_coe_apply]
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hneg := hpt_Ico (-1 / 2) ⟨le_refl _, by norm_num⟩
    rw [hw_end] at hneg
    refine hneg.congr_fun fun k => ?_
    congr 1
    rw [show 2 * Real.pi * (k : ℝ) * (-1 / 2) = -(2 * Real.pi * (k : ℝ) * (1 / 2)) by ring, Real.cos_neg]
  · exact hpt_Ico t ⟨ht.1, hlt⟩

lemma hasSum_seamWindow3 {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasSum (fun k : ℤ => seamD3 k * Real.cos (2 * Real.pi * (k : ℝ) * t)) (4 * Real.cos (Real.pi * t) ^ 3) :=
  hasSum_even_window_fourier (by fun_prop)
    (by rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
            show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring])
    summable_abs_seamD3 integral_seamWindow3_fourier ht

lemma hasSum_seamWindow5 {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasSum (fun k : ℤ => seamD5 k * Real.cos (2 * Real.pi * (k : ℝ) * t)) (16 * Real.cos (Real.pi * t) ^ 5) :=
  hasSum_even_window_fourier (by fun_prop)
    (by rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
            show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring])
    summable_abs_seamD5 integral_seamWindow5_fourier ht

lemma sum_VHalf_even_le_Omega (D : NormDensity) (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), VHalf D (2 * k) ≤ D.Ω := by
  have hp := D.parseval_le_Omega K
  have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
      insert (0 : ℤ) ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)) ∪
                      (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · right; right; exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨_, _⟩, rfl⟩ | ⟨k, ⟨_, _⟩, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · simp_rw [mul_neg, VHalf_neg, VHalf_two_mul]
    rw [mul_zero, VHalf_zero]; linarith
  · intro a _ b _ h; dsimp only at h; omega
  · intro a _ b _ h; dsimp only at h; omega
  · rw [Finset.disjoint_left]; intro m h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, h⟩
    simp only [Finset.mem_Icc] at ha hb; omega
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega

lemma sum_YHalf_even_sq_le_two (D : NormDensity) (Y : ℤ → ℝ)
    (hY : ∀ k : ℤ, Y (2 * k) ^ 2 ≤ VHalf D (2 * k)) (s : Finset ℤ) :
    ∑ k ∈ s, Y (2 * k) ^ 2 ≤ 2 := by
  let K : ℕ := s.sup Int.natAbs
  have hsub : s ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hk
    simp only [Finset.mem_Icc]; omega
  calc ∑ k ∈ s, Y (2 * k) ^ 2
      ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Y (2 * k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), VHalf D (2 * k) :=
        Finset.sum_le_sum fun k _ => hY k
    _ ≤ D.Ω := sum_VHalf_even_le_Omega D K
    _ ≤ 2 := D.hΩ_le2

lemma summable_YHalf_even_sq (D : NormDensity) (Y : ℤ → ℝ)
    (hY : ∀ k : ℤ, Y (2 * k) ^ 2 ≤ VHalf D (2 * k)) :
    Summable (fun k : ℤ => Y (2 * k) ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (sum_YHalf_even_sq_le_two D Y hY)

lemma tsum_YHalf_even_sq_le_two (D : NormDensity) (Y : ℤ → ℝ)
    (hY : ∀ k : ℤ, Y (2 * k) ^ 2 ≤ VHalf D (2 * k)) :
    ∑' k : ℤ, Y (2 * k) ^ 2 ≤ 2 :=
  (summable_YHalf_even_sq D Y hY).tsum_le_of_sum_le (sum_YHalf_even_sq_le_two D Y hY)

private lemma integral_window_mul_eq_tsum {w : ℝ → ℝ} {d : ℤ → ℝ} {ρ φ : ℝ → ℝ}
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρ_int : IntegrableOn ρ (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ t, |φ t| ≤ 2)
    (hd_sum : Summable (fun k : ℤ => |d k|))
    (hhas : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasSum (fun k : ℤ => d k * Real.cos (2 * Real.pi * (k : ℝ) * t)) (w t)) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (w t * φ t)) =
      ∑' k : ℤ, d k * ∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (Real.cos (2 * Real.pi * (k : ℝ) * t) * φ t) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  let μ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))
  let F : ℤ → ℝ → ℝ := fun k t => d k * (ρ t * (Real.cos (2 * Real.pi * (k : ℝ) * t) * φ t))
  have hF_int : ∀ k : ℤ, Integrable (F k) μ := by
    intro k
    refine (hρ_int.const_mul (|d k| * 2)).mono ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact aestronglyMeasurable_const.mul (hρ_int.aestronglyMeasurable.mul
        ((by fun_prop : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * t) * φ t)).aestronglyMeasurable))
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 t), abs_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Real.cos (2 * Real.pi * (k : ℝ) * t)| * |φ t| ≤ 1 * 2 :=
        mul_le_mul (Real.abs_cos_le_one _) (hφ_bdd t) (abs_nonneg _) zero_le_one
      have h2 : |d k| * (ρ t * (|Real.cos (2 * Real.pi * (k : ℝ) * t)| * |φ t|)) ≤
          |d k| * (ρ t * (1 * 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hρ0 t)) (abs_nonneg _)
      linarith
  have hnorm_sum : Summable (fun k : ℤ => ∫ t, ‖F k t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hd_sum.mul_right (2 * ∫ t, ρ t ∂μ))
    calc ∫ t, ‖F k t‖ ∂μ
        ≤ ∫ t, (|d k| * 2) * ρ t ∂μ := by
          refine integral_mono (hF_int k).norm (hρ_int.const_mul (|d k| * 2)) fun t => ?_
          simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 t)]
          have h1 : |Real.cos (2 * Real.pi * (k : ℝ) * t)| * |φ t| ≤ 1 * 2 :=
            mul_le_mul (Real.abs_cos_le_one _) (hφ_bdd t) (abs_nonneg _) zero_le_one
          have h2 : |d k| * (ρ t * (|Real.cos (2 * Real.pi * (k : ℝ) * t)| * |φ t|)) ≤
              |d k| * (ρ t * (1 * 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hρ0 t)) (abs_nonneg _)
          linarith
      _ = |d k| * (2 * ∫ t, ρ t ∂μ) := by rw [integral_const_mul]; ring
  have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm_sum
  have hpt : ∀ᵐ t ∂μ, ∑' k : ℤ, F k t = ρ t * (w t * φ t) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have hIcc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
    have hs := (hhas t hIcc).mul_right (φ t) |>.mul_left (ρ t)
    have hEq : (fun k : ℤ => ρ t * (d k * Real.cos (2 * Real.pi * (k : ℝ) * t) * φ t)) = fun k => F k t := by
      ext k; simp only [F]; ring
    rw [hEq] at hs
    exact hs.tsum_eq
  rw [← integral_congr_ae hpt, ← htsum.tsum_eq]
  congr 1; ext k
  simp only [F, integral_const_mul, μ]

/-- Unified infinite seam relation for `4 cos^3(πt)` (`isW5 = false`) and `16 cos^5(πt)` (`isW5 = true`),
and for all three transform families `Y ∈ {AHalf D, CHalf D, SHalf D}`. -/
private lemma seamWindow_tsum_generic (D : NormDensity)
    {w : ℝ → ℝ} {d : ℤ → ℝ}
    (hd_neg : ∀ k, d (-k) = d k) (hd_sum : Summable (fun k : ℤ => |d k|))
    (hhas : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasSum (fun k : ℤ => d k * Real.cos (2 * Real.pi * (k : ℝ) * t)) (w t))
    (ρ : ℝ → ℝ) (hρ0 : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ)
    (trig : ℝ → ℝ) (htrig_cont : Continuous trig) (htrig_bdd : ∀ t, |trig t| ≤ 1)
    (Y : ℤ → ℝ)
    (hY_int : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * trig (Real.pi * (m : ℝ) * t)) = Y m)
    (hprod_id : ∀ a b : ℝ, 2 * Real.cos a * trig b = trig (b - a) + trig (b + a))
    (j : ℕ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (2 * w t * trig (2 * Real.pi * (j : ℝ) * t))) =
      2 * ∑' k : ℤ, d (k - (j : ℤ)) * Y (2 * k) := by
  have h1 := integral_window_mul_eq_tsum hρ0 hρ_int.integrableOn
    (by fun_prop : Continuous (fun t => 2 * trig (2 * Real.pi * (j : ℝ) * t)))
    (fun t => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [htrig_bdd (2 * Real.pi * (j : ℝ) * t)])
    hd_sum hhas
  have hLHS : (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (2 * w t * trig (2 * Real.pi * (j : ℝ) * t))) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (w t * (2 * trig (2 * Real.pi * (j : ℝ) * t))) := by
    congr 1; ext t; ring
  rw [hLHS, h1]
  have hterm : ∀ r : ℤ,
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (Real.cos (2 * Real.pi * (r : ℝ) * t) * (2 * trig (2 * Real.pi * (j : ℝ) * t)))) =
        Y (2 * ((j : ℤ) - r)) + Y (2 * ((j : ℤ) + r)) := by
    intro r
    have hpt : (fun t : ℝ => ρ t * (Real.cos (2 * Real.pi * (r : ℝ) * t) * (2 * trig (2 * Real.pi * (j : ℝ) * t)))) =
        fun t : ℝ => ρ t * trig (Real.pi * ((2 * ((j : ℤ) - r) : ℤ) : ℝ) * t) +
                     ρ t * trig (Real.pi * ((2 * ((j : ℤ) + r) : ℤ) : ℝ) * t) := by
      ext t
      have hp := hprod_id (2 * Real.pi * (r : ℝ) * t) (2 * Real.pi * (j : ℝ) * t)
      have ha : 2 * Real.pi * (j : ℝ) * t - 2 * Real.pi * (r : ℝ) * t =
          Real.pi * ((2 * ((j : ℤ) - r) : ℤ) : ℝ) * t := by push_cast; ring
      have hb : 2 * Real.pi * (j : ℝ) * t + 2 * Real.pi * (r : ℝ) * t =
          Real.pi * ((2 * ((j : ℤ) + r) : ℤ) : ℝ) * t := by push_cast; ring
      rw [ha, hb] at hp
      linear_combination ρ t * hp
    have hi1 : IntervalIntegrable (fun t => ρ t * trig (Real.pi * ((2 * ((j : ℤ) - r) : ℤ) : ℝ) * t))
        volume (-1 / 2 : ℝ) (1 / 2) :=
      (hρ_int.intervalIntegrable).mul_continuousOn (htrig_cont.comp (by fun_prop)).continuousOn
    have hi2 : IntervalIntegrable (fun t => ρ t * trig (Real.pi * ((2 * ((j : ℤ) + r) : ℤ) : ℝ) * t))
        volume (-1 / 2 : ℝ) (1 / 2) :=
      (hρ_int.intervalIntegrable).mul_continuousOn (htrig_cont.comp (by fun_prop)).continuousOn
    rw [hpt, intervalIntegral.integral_add hi1 hi2, hY_int, hY_int]
  simp_rw [hterm]
  have hYbdd : ∀ m : ℤ, |Y m| ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t := by
    intro m; rw [← hY_int m]
    have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    calc |∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ρ t * trig (Real.pi * (m : ℝ) * t)|
        ≤ ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), |ρ t * trig (Real.pi * (m : ℝ) * t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ρ t := by
          refine setIntegral_mono_on ?_ hρ_int.integrableOn measurableSet_Ioc fun t _ => ?_
          · exact ((hρ_int.intervalIntegrable.mul_continuousOn (htrig_cont.comp (by fun_prop)).continuousOn).1).abs
          · rw [abs_mul, abs_of_nonneg (hρ0 t)]
            exact mul_le_of_le_one_right (hρ0 t) (htrig_bdd _)
  set B := ∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t
  have hsum_pos : Summable (fun r : ℤ => d r * Y (2 * ((j : ℤ) + r))) := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) (hd_sum.mul_right B)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYbdd _) (abs_nonneg _)
  have hsum_neg : Summable (fun r : ℤ => d r * Y (2 * ((j : ℤ) - r))) := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) (hd_sum.mul_right B)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYbdd _) (abs_nonneg _)
  have hEq1 : (∑' r : ℤ, d r * (Y (2 * ((j : ℤ) - r)) + Y (2 * ((j : ℤ) + r)))) =
      (∑' r : ℤ, d r * Y (2 * ((j : ℤ) - r))) + (∑' r : ℤ, d r * Y (2 * ((j : ℤ) + r))) := by
    have hpt' : (fun r : ℤ => d r * (Y (2 * ((j : ℤ) - r)) + Y (2 * ((j : ℤ) + r)))) =
        fun r : ℤ => d r * Y (2 * ((j : ℤ) - r)) + d r * Y (2 * ((j : ℤ) + r)) := funext fun r => mul_add _ _ _
    rw [hpt']; exact hsum_neg.tsum_add hsum_pos
  have hflip : (∑' r : ℤ, d r * Y (2 * ((j : ℤ) - r))) = ∑' r : ℤ, d r * Y (2 * ((j : ℤ) + r)) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    congr 1; ext r; simp [hd_neg, sub_neg_eq_add]
  have hshift : (∑' r : ℤ, d r * Y (2 * ((j : ℤ) + r))) = ∑' k : ℤ, d (k - (j : ℤ)) * Y (2 * k) := by
    rw [← Equiv.tsum_eq (Equiv.addRight (-(j : ℤ)))]
    congr 1; ext k
    change d (k + -(j : ℤ)) * Y (2 * ((j : ℤ) + (k + -(j : ℤ)))) = d (k - (j : ℤ)) * Y (2 * k)
    rw [show k + -(j : ℤ) = k - (j : ℤ) by ring, show (j : ℤ) + (k - (j : ℤ)) = k by ring]
  have _ := D
  rw [hEq1, hflip, hshift]; ring

lemma seamWindow3_tsum_eq (D : NormDensity) (j : ℕ) :
    (3 * (AHalf D (2 * (j : ℤ) - 1) + AHalf D (2 * (j : ℤ) + 1)) +
      (AHalf D (2 * (j : ℤ) - 3) + AHalf D (2 * (j : ℤ) + 3)) =
      2 * ∑' k : ℤ, seamD3 (k - (j : ℤ)) * AHalf D (2 * k)) ∧
    (3 * (CHalf D (2 * (j : ℤ) - 1) + CHalf D (2 * (j : ℤ) + 1)) +
      (CHalf D (2 * (j : ℤ) - 3) + CHalf D (2 * (j : ℤ) + 3)) =
      2 * ∑' k : ℤ, seamD3 (k - (j : ℤ)) * CHalf D (2 * k)) ∧
    (3 * (SHalf D (2 * (j : ℤ) - 1) + SHalf D (2 * (j : ℤ) + 1)) +
      (SHalf D (2 * (j : ℤ) - 3) + SHalf D (2 * (j : ℤ) + 3)) =
      2 * ∑' k : ℤ, seamD3 (k - (j : ℤ)) * SHalf D (2 * k)) := by
  have hcos_prod : ∀ a b : ℝ, 2 * Real.cos a * Real.cos b = Real.cos (b - a) + Real.cos (b + a) := by
    intro a b; linarith [Real.cos_sub b a, Real.cos_add b a]
  have hsin_prod : ∀ a b : ℝ, 2 * Real.cos a * Real.sin b = Real.sin (b - a) + Real.sin (b + a) := by
    intro a b; linarith [Real.sin_sub b a, Real.sin_add b a]
  have hLHS : ∀ (ρ : ℝ → ℝ) (_hρ : Integrable ρ) (trig : ℝ → ℝ) (htrig : Continuous trig)
      (Y : ℤ → ℝ) (hY : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * trig (Real.pi * (m : ℝ) * t)) = Y m)
      (hp : ∀ a b : ℝ, 2 * Real.cos a * trig b = trig (b - a) + trig (b + a)),
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (2 * (4 * Real.cos (Real.pi * t) ^ 3) * trig (2 * Real.pi * (j : ℝ) * t))) =
        3 * (Y (2 * (j : ℤ) - 1) + Y (2 * (j : ℤ) + 1)) + (Y (2 * (j : ℤ) - 3) + Y (2 * (j : ℤ) + 3)) := by
    intro ρ hρ trig htrig Y hY hp
    have hpt : (fun t : ℝ => ρ t * (2 * (4 * Real.cos (Real.pi * t) ^ 3) * trig (2 * Real.pi * (j : ℝ) * t))) =
        fun t : ℝ =>
          3 * (ρ t * trig (Real.pi * ((2 * (j : ℤ) - 1 : ℤ) : ℝ) * t) +
               ρ t * trig (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * t)) +
          (ρ t * trig (Real.pi * ((2 * (j : ℤ) - 3 : ℤ) : ℝ) * t) +
           ρ t * trig (Real.pi * ((2 * (j : ℤ) + 3 : ℤ) : ℝ) * t)) := by
      ext t
      have hc := four_cos_cube (Real.pi * t)
      have hp1 := hp (Real.pi * t) (2 * Real.pi * (j : ℝ) * t)
      have hp3 := hp (3 * (Real.pi * t)) (2 * Real.pi * (j : ℝ) * t)
      rw [show 2 * Real.pi * (j : ℝ) * t - Real.pi * t = Real.pi * ((2 * (j : ℤ) - 1 : ℤ) : ℝ) * t by push_cast; ring,
          show 2 * Real.pi * (j : ℝ) * t + Real.pi * t = Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * t by push_cast; ring] at hp1
      rw [show 2 * Real.pi * (j : ℝ) * t - 3 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) - 3 : ℤ) : ℝ) * t by push_cast; ring,
          show 2 * Real.pi * (j : ℝ) * t + 3 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) + 3 : ℤ) : ℝ) * t by push_cast; ring] at hp3
      linear_combination 2 * ρ t * trig (2 * Real.pi * (j : ℝ) * t) * hc + 3 * ρ t * hp1 + ρ t * hp3
    have hii : ∀ m : ℤ, IntervalIntegrable (fun t => ρ t * trig (Real.pi * (m : ℝ) * t)) volume (-1 / 2 : ℝ) (1 / 2) :=
      fun m => hρ.intervalIntegrable.mul_continuousOn (htrig.comp (by fun_prop)).continuousOn
    rw [hpt, intervalIntegral.integral_add ((hii _).add (hii _) |>.const_mul 3) ((hii _).add (hii _)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hii _) (hii _),
        intervalIntegral.integral_add (hii _) (hii _), hY, hY, hY, hY]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hLHS (diffConv D.h) (diffConv_integrable D) Real.cos Real.continuous_cos (AHalf D)
          (integral_diffConv_cos_half D) hcos_prod]
    exact seamWindow_tsum_generic D seamD3_neg summable_abs_seamD3 (fun _ ht => hasSum_seamWindow3 ht)
      (diffConv D.h) (diffConv_nonneg D) (diffConv_integrable D) Real.cos Real.continuous_cos Real.abs_cos_le_one
      (AHalf D) (integral_diffConv_cos_half D) hcos_prod j
  · rw [← hLHS (conv D.h) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.cos Real.continuous_cos (CHalf D)
          (integral_conv_cos_half D) hcos_prod]
    exact seamWindow_tsum_generic D seamD3_neg summable_abs_seamD3 (fun _ ht => hasSum_seamWindow3 ht)
      (conv D.h) (conv_nonneg D.hh0) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.cos Real.continuous_cos
      Real.abs_cos_le_one (CHalf D) (integral_conv_cos_half D) hcos_prod j
  · rw [← hLHS (conv D.h) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.sin Real.continuous_sin (SHalf D)
          (integral_conv_sin_half D) hsin_prod]
    exact seamWindow_tsum_generic D seamD3_neg summable_abs_seamD3 (fun _ ht => hasSum_seamWindow3 ht)
      (conv D.h) (conv_nonneg D.hh0) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.sin Real.continuous_sin
      Real.abs_sin_le_one (SHalf D) (integral_conv_sin_half D) hsin_prod j

lemma seamWindow5_tsum_eq (D : NormDensity) (j : ℕ) :
    (10 * (AHalf D (2 * (j : ℤ) - 1) + AHalf D (2 * (j : ℤ) + 1)) +
      5 * (AHalf D (2 * (j : ℤ) - 3) + AHalf D (2 * (j : ℤ) + 3)) +
      (AHalf D (2 * (j : ℤ) - 5) + AHalf D (2 * (j : ℤ) + 5)) =
      2 * ∑' k : ℤ, seamD5 (k - (j : ℤ)) * AHalf D (2 * k)) ∧
    (10 * (CHalf D (2 * (j : ℤ) - 1) + CHalf D (2 * (j : ℤ) + 1)) +
      5 * (CHalf D (2 * (j : ℤ) - 3) + CHalf D (2 * (j : ℤ) + 3)) +
      (CHalf D (2 * (j : ℤ) - 5) + CHalf D (2 * (j : ℤ) + 5)) =
      2 * ∑' k : ℤ, seamD5 (k - (j : ℤ)) * CHalf D (2 * k)) ∧
    (10 * (SHalf D (2 * (j : ℤ) - 1) + SHalf D (2 * (j : ℤ) + 1)) +
      5 * (SHalf D (2 * (j : ℤ) - 3) + SHalf D (2 * (j : ℤ) + 3)) +
      (SHalf D (2 * (j : ℤ) - 5) + SHalf D (2 * (j : ℤ) + 5)) =
      2 * ∑' k : ℤ, seamD5 (k - (j : ℤ)) * SHalf D (2 * k)) := by
  have hcos_prod : ∀ a b : ℝ, 2 * Real.cos a * Real.cos b = Real.cos (b - a) + Real.cos (b + a) := by
    intro a b; linarith [Real.cos_sub b a, Real.cos_add b a]
  have hsin_prod : ∀ a b : ℝ, 2 * Real.cos a * Real.sin b = Real.sin (b - a) + Real.sin (b + a) := by
    intro a b; linarith [Real.sin_sub b a, Real.sin_add b a]
  have hLHS : ∀ (ρ : ℝ → ℝ) (_hρ : Integrable ρ) (trig : ℝ → ℝ) (htrig : Continuous trig)
      (Y : ℤ → ℝ) (hY : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * trig (Real.pi * (m : ℝ) * t)) = Y m)
      (hp : ∀ a b : ℝ, 2 * Real.cos a * trig b = trig (b - a) + trig (b + a)),
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), ρ t * (2 * (16 * Real.cos (Real.pi * t) ^ 5) * trig (2 * Real.pi * (j : ℝ) * t))) =
        10 * (Y (2 * (j : ℤ) - 1) + Y (2 * (j : ℤ) + 1)) +
        5 * (Y (2 * (j : ℤ) - 3) + Y (2 * (j : ℤ) + 3)) +
        (Y (2 * (j : ℤ) - 5) + Y (2 * (j : ℤ) + 5)) := by
    intro ρ hρ trig htrig Y hY hp
    have hpt : (fun t : ℝ => ρ t * (2 * (16 * Real.cos (Real.pi * t) ^ 5) * trig (2 * Real.pi * (j : ℝ) * t))) =
        fun t : ℝ =>
          10 * (ρ t * trig (Real.pi * ((2 * (j : ℤ) - 1 : ℤ) : ℝ) * t) +
                ρ t * trig (Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * t)) +
          5 * (ρ t * trig (Real.pi * ((2 * (j : ℤ) - 3 : ℤ) : ℝ) * t) +
               ρ t * trig (Real.pi * ((2 * (j : ℤ) + 3 : ℤ) : ℝ) * t)) +
          (ρ t * trig (Real.pi * ((2 * (j : ℤ) - 5 : ℤ) : ℝ) * t) +
           ρ t * trig (Real.pi * ((2 * (j : ℤ) + 5 : ℤ) : ℝ) * t)) := by
      ext t
      have hc := sixteen_cos_pow_five (Real.pi * t)
      have hp1 := hp (Real.pi * t) (2 * Real.pi * (j : ℝ) * t)
      have hp3 := hp (3 * (Real.pi * t)) (2 * Real.pi * (j : ℝ) * t)
      have hp5 := hp (5 * (Real.pi * t)) (2 * Real.pi * (j : ℝ) * t)
      rw [show 2 * Real.pi * (j : ℝ) * t - Real.pi * t = Real.pi * ((2 * (j : ℤ) - 1 : ℤ) : ℝ) * t by push_cast; ring,
          show 2 * Real.pi * (j : ℝ) * t + Real.pi * t = Real.pi * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) * t by push_cast; ring] at hp1
      rw [show 2 * Real.pi * (j : ℝ) * t - 3 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) - 3 : ℤ) : ℝ) * t by push_cast; ring,
          show 2 * Real.pi * (j : ℝ) * t + 3 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) + 3 : ℤ) : ℝ) * t by push_cast; ring] at hp3
      rw [show 2 * Real.pi * (j : ℝ) * t - 5 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) - 5 : ℤ) : ℝ) * t by push_cast; ring,
          show 2 * Real.pi * (j : ℝ) * t + 5 * (Real.pi * t) = Real.pi * ((2 * (j : ℤ) + 5 : ℤ) : ℝ) * t by push_cast; ring] at hp5
      linear_combination 2 * ρ t * trig (2 * Real.pi * (j : ℝ) * t) * hc + 10 * ρ t * hp1 + 5 * ρ t * hp3 + ρ t * hp5
    have hii : ∀ m : ℤ, IntervalIntegrable (fun t => ρ t * trig (Real.pi * (m : ℝ) * t)) volume (-1 / 2 : ℝ) (1 / 2) :=
      fun m => hρ.intervalIntegrable.mul_continuousOn (htrig.comp (by fun_prop)).continuousOn
    rw [hpt,
        intervalIntegral.integral_add
          (((hii _).add (hii _) |>.const_mul 10).add ((hii _).add (hii _) |>.const_mul 5))
          ((hii _).add (hii _)),
        intervalIntegral.integral_add ((hii _).add (hii _) |>.const_mul 10) ((hii _).add (hii _) |>.const_mul 5),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hii _) (hii _),
        intervalIntegral.integral_add (hii _) (hii _),
        intervalIntegral.integral_add (hii _) (hii _), hY, hY, hY, hY, hY, hY]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hLHS (diffConv D.h) (diffConv_integrable D) Real.cos Real.continuous_cos (AHalf D)
          (integral_diffConv_cos_half D) hcos_prod]
    exact seamWindow_tsum_generic D seamD5_neg summable_abs_seamD5 (fun _ ht => hasSum_seamWindow5 ht)
      (diffConv D.h) (diffConv_nonneg D) (diffConv_integrable D) Real.cos Real.continuous_cos Real.abs_cos_le_one
      (AHalf D) (integral_diffConv_cos_half D) hcos_prod j
  · rw [← hLHS (conv D.h) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.cos Real.continuous_cos (CHalf D)
          (integral_conv_cos_half D) hcos_prod]
    exact seamWindow_tsum_generic D seamD5_neg summable_abs_seamD5 (fun _ ht => hasSum_seamWindow5 ht)
      (conv D.h) (conv_nonneg D.hh0) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.cos Real.continuous_cos
      Real.abs_cos_le_one (CHalf D) (integral_conv_cos_half D) hcos_prod j
  · rw [← hLHS (conv D.h) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.sin Real.continuous_sin (SHalf D)
          (integral_conv_sin_half D) hsin_prod]
    exact seamWindow_tsum_generic D seamD5_neg summable_abs_seamD5 (fun _ ht => hasSum_seamWindow5 ht)
      (conv D.h) (conv_nonneg D.hh0) (conv_integrable D.hh_meas D.hh0 D.hh_int) Real.sin Real.continuous_sin
      Real.abs_sin_le_one (SHalf D) (integral_conv_sin_half D) hsin_prod j

private lemma inv_pow8_le_diff_pow7 {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) ^ 8) ≤ (1 / (((m - 1 : ℕ) : ℝ) ^ 7) - 1 / ((m : ℝ) ^ 7)) / 7 := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have hmR : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = (m - 1) + 1)
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  have ha : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  rw [hmR]
  have hpoly : 7 * a ^ 7 ≤ (a + 1) * ((a + 1) ^ 7 - a ^ 7) := by
    have h1 : (a + 1) ^ 7 - a ^ 7 = 7 * a ^ 6 + 21 * a ^ 5 + 35 * a ^ 4 + 35 * a ^ 3 + 21 * a ^ 2 + 7 * a + 1 := by ring
    rw [h1]; nlinarith [pow_nonneg ha.le 2, pow_nonneg ha.le 3, pow_nonneg ha.le 4, pow_nonneg ha.le 5, pow_nonneg ha.le 6]
  have hden : 0 < 7 * a ^ 7 * (a + 1) ^ 8 := by positivity
  rw [div_sub_div _ _ (pow_ne_zero 7 ha.ne') (pow_ne_zero 7 ha1.ne'), div_div,
      div_le_div_iff₀ (pow_pos ha1 8) (by positivity)]
  have h8 : (a + 1) ^ 8 = (a + 1) * (a + 1) ^ 7 := by rw [pow_succ']
  nlinarith [hpoly, h8, pow_pos ha 7, pow_pos ha1 7]

private lemma tsum_inv_pow8_tail {N : ℕ} (hN : 2 ≤ N) :
    ∑' r : ℕ, 1 / (((N + r : ℕ) : ℝ) ^ 8) ≤ 1 / (7 * (((N - 1 : ℕ) : ℝ) ^ 7)) := by
  have hsum : Summable (fun r : ℕ => 1 / (((N + r : ℕ) : ℝ) ^ 8)) := by
    have h := (summable_nat_add_iff N).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 8))
    simpa [one_div, add_comm] using h
  refine hsum.tsum_le_of_sum_le fun s => ?_
  let M : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range M := fun r hr =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))
  calc ∑ r ∈ s, 1 / (((N + r : ℕ) : ℝ) ^ 8)
      ≤ ∑ r ∈ Finset.range M, 1 / (((N + r : ℕ) : ℝ) ^ 8) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.range M, (1 / (((N + r - 1 : ℕ) : ℝ) ^ 7) - 1 / (((N + r : ℕ) : ℝ) ^ 7)) / 7 :=
        Finset.sum_le_sum fun r _ => inv_pow8_le_diff_pow7 (by omega)
    _ = (1 / (((N - 1 : ℕ) : ℝ) ^ 7) - 1 / (((N + M - 1 : ℕ) : ℝ) ^ 7)) / 7 := by
        rw [← Finset.sum_div]
        congr 1
        induction M with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have h1 : N + k - 1 = N + k - 1 := rfl
            have h2 : N + (k + 1) - 1 = N + k := by omega
            rw [h2]; ring
    _ ≤ 1 / (7 * (((N - 1 : ℕ) : ℝ) ^ 7)) := by
        have hnn : 0 ≤ 1 / (((N + M - 1 : ℕ) : ℝ) ^ 7) := by positivity
        calc (1 / (((N - 1 : ℕ) : ℝ) ^ 7) - 1 / (((N + M - 1 : ℕ) : ℝ) ^ 7)) / 7
            ≤ (1 / (((N - 1 : ℕ) : ℝ) ^ 7)) / 7 := by linarith
          _ = 1 / (7 * (((N - 1 : ℕ) : ℝ) ^ 7)) := by ring

private lemma seamKernel_round_err_generic {d : ℤ → ℝ} {kInt : ℕ → ℤ}
    (hd_neg : ∀ m, d (-m) = d m) (hd_bdd : ∀ m, |d m| ≤ 6)
    (hk_err : ∀ m : ℕ, |(kInt m : ℝ) - (LSCALE : ℝ) * d (m : ℤ)| ≤ 1)
    (D : NormDensity) (Y : ℤ → ℝ)
    (hY_abs : ∀ m : ℤ, |Y m| ≤ 1)
    (hY_sq : ∀ k : ℤ, Y (2 * k) ^ 2 ≤ VHalf D (2 * k))
    (hd_tail : ∀ m : ℤ, 10 ≤ m.natAbs → |d m| ≤ 1 / ((m.natAbs : ℝ) ^ 4))
    (hd_sum : Summable (fun m : ℤ => |d m|))
    {F j : ℕ} (hF : F ∈ ({112, 120, 144, 176, 208} : Finset ℕ)) (hj : j ≤ 8) :
    |(LSCALE : ℝ) * (2 * ∑' k : ℤ, d (k - (j : ℤ)) * Y (2 * k)) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (kInt (k - (j : ℤ)).natAbs : ℝ) * Y (2 * k)| ≤
      (seamAllowance F : ℝ) := by
  have hF_ge : 112 ≤ F := by fin_cases hF <;> decide
  have hF_le : F ≤ 208 := by fin_cases hF <;> decide
  have hLpos : (0 : ℝ) < (LSCALE : ℝ) := by norm_num [LSCALE]
  -- Split tsum into |k| ≤ F and |k| > F
  let S : Finset ℤ := Finset.Icc (-(F : ℤ)) (F : ℤ)
  have hsh : Summable (fun k : ℤ => |d (k - (j : ℤ))|) := by
    have h := (Equiv.summable_iff (Equiv.addRight (-(j : ℤ)))).mpr hd_sum
    exact h.congr fun k => by change |d (k + -(j : ℤ))| = |d (k - (j : ℤ))|; rw [sub_eq_add_neg]
  have hdY_sum : Summable (fun k : ℤ => d (k - (j : ℤ)) * Y (2 * k)) := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsh
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hY_abs _)
  have htsum_split : (∑' k : ℤ, d (k - (j : ℤ)) * Y (2 * k)) =
      (∑ k ∈ S, d (k - (j : ℤ)) * Y (2 * k)) +
      (∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) := by
    have h1 : Summable (fun k : ℤ => if k ∈ S then d (k - (j : ℤ)) * Y (2 * k) else 0) :=
      summable_of_ne_finset_zero (s := S) fun k hk => by simp [hk]
    have h2 : Summable (fun k : ℤ => if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdY_sum.abs
      split_ifs
      · simp; positivity
      · exact le_refl _
    have hpt : (fun k : ℤ => d (k - (j : ℤ)) * Y (2 * k)) =
        fun k : ℤ => (if k ∈ S then d (k - (j : ℤ)) * Y (2 * k) else 0) +
                     (if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) := by
      ext k; split_ifs <;> ring
    have hfin_eq : (∑' k : ℤ, if k ∈ S then d (k - (j : ℤ)) * Y (2 * k) else 0) =
        ∑ k ∈ S, d (k - (j : ℤ)) * Y (2 * k) := by
      rw [tsum_eq_sum (s := S) (fun k hk => by simp [hk])]
      refine Finset.sum_congr rfl fun k hk => by simp [hk]
    conv_lhs => rw [hpt]
    rw [h1.tsum_add h2, hfin_eq]
  -- Rounding error on |k| ≤ F: ≤ 2 * (2F + 1) ≤ 834 ≤ 2000
  have hround_err : |2 * ∑ k ∈ S, ((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k)| ≤ 2000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑ k ∈ S, ((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k)|
        ≤ 2 * ∑ k ∈ S, |((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ _k ∈ S, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
          rw [abs_mul]
          have hd_abs : d (k - (j : ℤ)) = d (((k - (j : ℤ)).natAbs : ℤ)) := by
            rcases Int.natAbs_eq (k - (j : ℤ)) with hm | hm
            · conv_lhs => rw [hm]
            · conv_lhs => rw [hm, hd_neg]
          rw [hd_abs, abs_sub_comm]
          exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (hY_abs _)) (hk_err _)
      _ = 2 * (S.card : ℝ) := by simp
      _ ≤ 2000 := by
          have hcard : S.card = 2 * F + 1 := by
            simp only [S, Int.card_Icc]; omega
          rw [hcard]; push_cast
          have hFR : (F : ℝ) ≤ 208 := by exact_mod_cast hF_le
          linarith only [hFR]
  -- Tail error on |k| > F via Cauchy-Schwarz + ∑ Y^2 ≤ 2 + telescoping 1/m^8
  have htail_sq : (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) ^ 2 ≤
      16 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by
    let f : ℤ → ℝ := fun k => if k ∈ S then 0 else d (k - (j : ℤ))
    let g : ℤ → ℝ := fun k => if k ∈ S then 0 else Y (2 * k)
    have hfg : (fun k : ℤ => if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) = fun k => f k * g k := by
      ext k; simp only [f, g]; split_ifs <;> ring
    rw [hfg]
    -- Bound ∑ f^2 ≤ 2 / (7 * (F - 9)^7)
    have hf2_sum : Summable (fun k : ℤ => f k ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hsh.mul_left 6)
      simp only [f]; split_ifs
      · simp
      · rw [sq, ← abs_mul_abs_self]
        exact mul_le_mul_of_nonneg_right (hd_bdd _) (abs_nonneg _)
    have hg2_sum : Summable (fun k : ℤ => g k ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (summable_YHalf_even_sq D Y hY_sq)
      simp only [g]; split_ifs <;> [simpa using sq_nonneg (Y (2 * k)); exact le_refl _]
    have hg2_le : ∑' k : ℤ, g k ^ 2 ≤ 2 := by
      calc ∑' k : ℤ, g k ^ 2 ≤ ∑' k : ℤ, Y (2 * k) ^ 2 :=
            Summable.tsum_le_tsum (fun k => by simp only [g]; split_ifs <;> [simpa using sq_nonneg (Y (2 * k)); exact le_refl _])
              hg2_sum (summable_YHalf_even_sq D Y hY_sq)
        _ ≤ 2 := tsum_YHalf_even_sq_le_two D Y hY_sq
    have hf2_le : ∑' k : ℤ, f k ^ 2 ≤ 2 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by
      refine hf2_sum.tsum_le_of_sum_le fun T => ?_
      have hT_pos : ∀ k ∈ T, k ∉ S → F + 1 - 8 ≤ (k - (j : ℤ)).natAbs := by
        intro k _ hkS
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hkS
        omega
      let Tpos := T.filter (fun k => (F : ℤ) < k)
      let Tneg := T.filter (fun k => k < -(F : ℤ))
      have hT_eq : ∑ k ∈ T, f k ^ 2 = (∑ k ∈ Tpos, d (k - (j : ℤ)) ^ 2) + (∑ k ∈ Tneg, d (k - (j : ℤ)) ^ 2) := by
        have hdisj : Disjoint Tpos Tneg := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Tpos, Tneg, Finset.mem_filter] at h1 h2; omega
        rw [← Finset.sum_union hdisj]
        have h1 : ∑ k ∈ T, f k ^ 2 = ∑ k ∈ Tpos ∪ Tneg, f k ^ 2 := by
          refine (Finset.sum_subset (by intro k hk; simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter] at hk; rcases hk with h | h <;> exact h.1) ?_).symm
          intro k hk hnot
          have hkS : k ∈ S := by
            simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt] at hnot
            simp only [S, Finset.mem_Icc]; exact ⟨hnot.2 hk, hnot.1 hk⟩
          simp [f, hkS]
        rw [h1, Finset.sum_union hdisj, Finset.sum_union hdisj]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hnot : k ∉ S := by simp only [Tpos, Finset.mem_filter] at hk; simp only [S, Finset.mem_Icc]; omega
          simp [f, hnot]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hnot : k ∉ S := by simp only [Tneg, Finset.mem_filter] at hk; simp only [S, Finset.mem_Icc]; omega
          simp [f, hnot]
      rw [hT_eq]
      have htail_bound_side : ∀ (U : Finset ℤ) (hU : ∀ k ∈ U, F - 8 ≤ (k - (j : ℤ)).natAbs)
          (hinj : Set.InjOn (fun k : ℤ => (k - (j : ℤ)).natAbs) (U : Set ℤ)),
          ∑ k ∈ U, d (k - (j : ℤ)) ^ 2 ≤ 1 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by
        intro U hU hinj
        have hle1 : ∑ k ∈ U, d (k - (j : ℤ)) ^ 2 ≤
            ∑ k ∈ U, 1 / (((k - (j : ℤ)).natAbs : ℝ) ^ 8) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h10 : 10 ≤ (k - (j : ℤ)).natAbs := by have := hU k hk; omega
          have hdt := hd_tail (k - (j : ℤ)) h10
          have hsq := mul_self_le_mul_self (abs_nonneg _) hdt
          rw [sq, ← abs_mul_abs_self]
          convert hsq using 1
          ring
        have hsum8 : Summable (fun r : ℕ => 1 / ((((F - 8) + r : ℕ) : ℝ) ^ 8)) := by
          have h := (summable_nat_add_iff (F - 8)).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 8))
          simpa [one_div, add_comm] using h
        let U' : Finset ℕ := U.image (fun k : ℤ => (k - (j : ℤ)).natAbs - (F - 8))
        have hEqU : ∑ k ∈ U, 1 / (((k - (j : ℤ)).natAbs : ℝ) ^ 8) =
            ∑ r ∈ U', 1 / ((((F - 8) + r : ℕ) : ℝ) ^ 8) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hge := hU k hk
            congr 2; exact_mod_cast (by omega : (k - (j : ℤ)).natAbs = F - 8 + ((k - (j : ℤ)).natAbs - (F - 8)))
          · intro a ha b hb hab
            dsimp only at hab
            have ha' := hU a ha; have hb' := hU b hb
            exact hinj ha hb (show (a - (j : ℤ)).natAbs = (b - (j : ℤ)).natAbs by omega)
        calc ∑ k ∈ U, d (k - (j : ℤ)) ^ 2
            ≤ ∑ k ∈ U, 1 / (((k - (j : ℤ)).natAbs : ℝ) ^ 8) := hle1
          _ = ∑ r ∈ U', 1 / ((((F - 8) + r : ℕ) : ℝ) ^ 8) := hEqU
          _ ≤ ∑' r : ℕ, 1 / ((((F - 8) + r : ℕ) : ℝ) ^ 8) :=
              hsum8.sum_le_tsum U' fun _ _ => by positivity
          _ ≤ 1 / (7 * (((F - 8 - 1 : ℕ) : ℝ) ^ 7)) := tsum_inv_pow8_tail (by omega)
          _ = 1 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by congr 3
      have hp1 := htail_bound_side Tpos (fun k hk => by simp only [Tpos, Finset.mem_filter] at hk; omega)
        (fun a ha b hb hab => by dsimp only at hab; simp only [Finset.mem_coe, Tpos, Finset.mem_filter] at ha hb; omega)
      have hp2 := htail_bound_side Tneg (fun k hk => by simp only [Tneg, Finset.mem_filter] at hk; omega)
        (fun a ha b hb hab => by dsimp only at hab; simp only [Finset.mem_coe, Tneg, Finset.mem_filter] at ha hb; omega)
      calc (∑ k ∈ Tpos, d (k - (j : ℤ)) ^ 2) + (∑ k ∈ Tneg, d (k - (j : ℤ)) ^ 2)
          ≤ 1 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) + 1 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := add_le_add hp1 hp2
        _ = 2 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by ring
    -- Cauchy-Schwarz on tsum: (∑' f k * g k)^2 ≤ (∑' f k^2) * (∑' g k^2)
    have hfg_sum : Summable (fun k : ℤ => f k * g k) := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        ((hf2_sum.add hg2_sum).mul_left (1 / 2))
      have h1 : |f k * g k| = |f k| * |g k| := abs_mul _ _
      rw [h1]; nlinarith [sq_nonneg (|f k| - |g k|), sq_abs (f k), sq_abs (g k)]
    have hcs : (∑' k : ℤ, f k * g k) ^ 2 ≤ (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := by
      have hfin : ∀ T : Finset ℤ, (∑ k ∈ T, |f k * g k|) ^ 2 ≤ (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := by
        intro T
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq T (fun k => |f k|) (fun k => |g k|)
        simp_rw [← abs_mul, sq_abs] at h1
        have h2 : ∑ k ∈ T, f k ^ 2 ≤ ∑' k : ℤ, f k ^ 2 := hf2_sum.sum_le_tsum T fun _ _ => sq_nonneg _
        have h3 : ∑ k ∈ T, g k ^ 2 ≤ ∑' k : ℤ, g k ^ 2 := hg2_sum.sum_le_tsum T fun _ _ => sq_nonneg _
        exact le_trans h1 (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (tsum_nonneg fun _ => sq_nonneg _))
      have htsum_abs : (∑' k : ℤ, |f k * g k|) ^ 2 ≤ (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := by
        have hsq_le : ∑' k : ℤ, |f k * g k| ≤ Real.sqrt ((∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2)) := by
          refine hfg_sum.abs.tsum_le_of_sum_le fun T => ?_
          exact Real.le_sqrt_of_sq_le (hfin T)
        have hnn : 0 ≤ ∑' k : ℤ, |f k * g k| := tsum_nonneg fun _ => abs_nonneg _
        calc (∑' k : ℤ, |f k * g k|) ^ 2
            ≤ (Real.sqrt ((∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2))) ^ 2 := by
              rw [sq, sq]; exact mul_self_le_mul_self hnn hsq_le
          _ = (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) :=
              Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
      have habs : |∑' k : ℤ, f k * g k| ≤ ∑' k : ℤ, |f k * g k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfg_sum.norm
      calc (∑' k : ℤ, f k * g k) ^ 2 = |∑' k : ℤ, f k * g k| ^ 2 := (sq_abs _).symm
        _ ≤ (∑' k : ℤ, |f k * g k|) ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) habs
        _ ≤ (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) := htsum_abs
    have hprod : (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2) ≤ 4 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by
      calc (∑' k : ℤ, f k ^ 2) * (∑' k : ℤ, g k ^ 2)
          ≤ (2 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7)) * 2 :=
            mul_le_mul hf2_le hg2_le (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = 4 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by ring
    calc (2 * ∑' k : ℤ, f k * g k) ^ 2 = 4 * (∑' k : ℤ, f k * g k) ^ 2 := by ring
      _ ≤ 4 * (4 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7)) := by linarith only [hcs, hprod]
      _ = 16 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by ring
  -- Check exact integer tail comparison from checkSeamTailBounds_eq_true
  have hchkF : checkSeamTailOne F = true := by
    have h := checkSeamTailBounds_eq_true
    unfold checkSeamTailBounds at h
    simp only [Bool.and_eq_true] at h
    fin_cases hF
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  unfold checkSeamTailOne at hchkF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkF
  have he_pos : (0 : ℝ) < (seamAllowance F : ℝ) - 2000 := by
    have : (0 : ℤ) < seamAllowance F - 2000 := hchkF.1
    exact_mod_cast this
  have htail_lt : (LSCALE : ℝ) * |2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)| ≤
      (seamAllowance F : ℝ) - 2000 := by
    have hZ : 16 * LSCALE * LSCALE < 7 * ((F - 9 : ℤ) ^ 7) * (seamAllowance F - 2000) * (seamAllowance F - 2000) := hchkF.2
    have hR : (16 : ℝ) * (LSCALE : ℝ) ^ 2 < 7 * (((F - 9 : ℕ) : ℝ) ^ 7) * ((seamAllowance F : ℝ) - 2000) ^ 2 := by
      have hF9 : ((F - 9 : ℕ) : ℤ) = (F : ℤ) - 9 := by omega
      have hR' : ((16 * LSCALE * LSCALE : ℤ) : ℝ) <
          ((7 * (((F - 9 : ℕ) : ℤ) ^ 7) * (seamAllowance F - 2000) * (seamAllowance F - 2000) : ℤ) : ℝ) := by
        rw [hF9]; exact_mod_cast hZ
      push_cast at hR'; linarith only [hR']
    have hden_pos : 0 < 7 * ((F - 9 : ℕ) : ℝ) ^ 7 := by
      have : (0 : ℝ) < ((F - 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < F - 9)
      positivity
    have hsq_le : ((LSCALE : ℝ) * |2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)|) ^ 2 ≤
        ((seamAllowance F : ℝ) - 2000) ^ 2 := by
      rw [mul_pow, sq_abs]
      calc (LSCALE : ℝ) ^ 2 * (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) ^ 2
          ≤ (LSCALE : ℝ) ^ 2 * (16 / (7 * ((F - 9 : ℕ) : ℝ) ^ 7)) :=
            mul_le_mul_of_nonneg_left htail_sq (sq_nonneg _)
        _ = (16 * (LSCALE : ℝ) ^ 2) / (7 * ((F - 9 : ℕ) : ℝ) ^ 7) := by ring
        _ ≤ ((seamAllowance F : ℝ) - 2000) ^ 2 := by
            rw [div_le_iff₀ hden_pos]; linarith only [hR]
    nlinarith only [hsq_le, he_pos, mul_nonneg hLpos.le (abs_nonneg (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)))]
  -- Combine rounding + tail
  rw [htsum_split]
  have hcomb : (LSCALE : ℝ) * (2 * ((∑ k ∈ S, d (k - (j : ℤ)) * Y (2 * k)) +
        (∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)))) -
      2 * ∑ k ∈ S, (kInt (k - (j : ℤ)).natAbs : ℝ) * Y (2 * k) =
      (2 * ∑ k ∈ S, ((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k)) +
      (LSCALE : ℝ) * (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)) := by
    rw [Finset.sum_congr rfl (fun k _ => by ring : ∀ k ∈ S,
        ((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k) =
        (LSCALE : ℝ) * (d (k - (j : ℤ)) * Y (2 * k)) - (kInt (k - (j : ℤ)).natAbs : ℝ) * Y (2 * k)),
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hcomb]
  have htri := abs_add_le
    (2 * ∑ k ∈ S, ((LSCALE : ℝ) * d (k - (j : ℤ)) - (kInt (k - (j : ℤ)).natAbs : ℝ)) * Y (2 * k))
    ((LSCALE : ℝ) * (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)))
  have hL_abs : |(LSCALE : ℝ) * (2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k))| =
      (LSCALE : ℝ) * |2 * ∑' k : ℤ, if k ∈ S then 0 else d (k - (j : ℤ)) * Y (2 * k)| := by
    rw [abs_mul, abs_of_pos hLpos]
  rw [hL_abs] at htri
  linarith only [htri, hround_err, htail_lt]

private lemma pi_ratio_err : |Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1| ≤ 1 / (3 * 10 ^ 20) := by
  have hlo : (PI_NUM : ℝ) / (PI_DEN : ℝ) < Real.pi := by
    have h := pi_gt_machin
    have heq : (PI_NUM : ℝ) / (PI_DEN : ℝ) = (314159265358979323846 : ℝ) / 10 ^ 20 := by
      norm_num [PI_NUM, PI_DEN]
    linarith only [h, heq]
  have hhi : Real.pi < (PI_NUM : ℝ) / (PI_DEN : ℝ) + 1 / 10 ^ 20 := by
    have h := pi_lt_machin
    have heq : (314159265358979323847 : ℝ) / 10 ^ 20 = (PI_NUM : ℝ) / (PI_DEN : ℝ) + 1 / 10 ^ 20 := by
      norm_num [PI_NUM, PI_DEN]
    linarith only [h, heq]
  have h3 : (3 : ℝ) < (PI_NUM : ℝ) / (PI_DEN : ℝ) := by norm_num [PI_NUM, PI_DEN]
  have hpos : (0 : ℝ) < (PI_NUM : ℝ) / (PI_DEN : ℝ) := by linarith only [h3]
  have hnn : 0 ≤ Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1 := by
    rw [sub_nonneg, one_le_div hpos]; linarith only [hlo]
  rw [abs_of_nonneg hnn]
  have hsub : Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1 =
      (Real.pi - (PI_NUM : ℝ) / (PI_DEN : ℝ)) / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) := by
    rw [sub_div, div_self hpos.ne']
  rw [hsub, div_le_iff₀ hpos]
  nlinarith only [hlo, hhi, h3]

private lemma seamKernel3_err (m : ℕ) :
    |(seamKernel3 m : ℝ) - (LSCALE : ℝ) * seamD3 (m : ℤ)| ≤ 1 := by
  unfold seamKernel3 seamD3
  set m2 : ℤ := 4 * (m : ℤ) * (m : ℤ)
  set prod : ℤ := (1 - m2) * (9 - m2)
  set sgn : ℤ := if m % 2 == 0 then 1 else -1
  have hprod_ne : prod ≠ 0 := by
    simp only [prod, m2]; intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · have : 4 * (m : ℤ) * (m : ℤ) = 1 := by omega
      have hdiv : (4 : ℤ) ∣ 1 := ⟨(m : ℤ) * (m : ℤ), by linarith⟩
      omega
    · have : 4 * (m : ℤ) * (m : ℤ) = 9 := by omega
      have hdiv : (4 : ℤ) ∣ 9 := ⟨(m : ℤ) * (m : ℤ), by linarith⟩
      omega
  have hsgn_eq : (sgn : ℝ) = (-1 : ℝ) ^ m := by
    simp only [sgn]; by_cases h : m % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, Int.cast_one]
      rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
    · have h1 : m % 2 = 1 := by omega
      simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, Int.cast_neg, Int.cast_one]
      rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hpiN : (0 : ℤ) < PI_NUM := by decide
  have hpiN_R : (0 : ℝ) < (PI_NUM : ℝ) := Int.cast_pos.mpr hpiN
  have hpiD_R : (0 : ℝ) < (PI_DEN : ℝ) := by norm_num [PI_DEN]
  have hprodR : (prod : ℝ) = (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) := by
    simp only [prod, m2]; push_cast; ring
  have hprodR_ne : (prod : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hprod_ne
  have hrat_eq : ((LSCALE * 48 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ) =
      (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))) := by
    push_cast; rw [hsgn_eq, hprodR]; field_simp [hpiN_R.ne', hpiD_R.ne', hprodR_ne]
  have hrm : |(if 0 < prod then roundDiv (LSCALE * 48 * sgn * PI_DEN) (PI_NUM * prod)
              else roundDiv (-(LSCALE * 48 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ) -
              ((LSCALE * 48 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ)| ≤ 1 / 2 := by
    split_ifs with hp
    · exact abs_roundDiv_sub_le_half _ (mul_pos hpiN hp)
    · have hneg : 0 < -prod := by omega
      have h := abs_roundDiv_sub_le_half (-(LSCALE * 48 * sgn * PI_DEN)) (mul_pos hpiN hneg)
      have heq : ((-(LSCALE * 48 * sgn * PI_DEN) : ℤ) : ℝ) / ((PI_NUM * -prod : ℤ) : ℝ) =
          ((LSCALE * 48 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ) := by
        push_cast; field_simp [hpiN_R.ne', hprodR_ne]
      rwa [heq] at h
  have hpi_diff : |(LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))) -
      (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2)))| ≤ 1 / 2 := by
    have hfac : (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))) -
        (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))) =
        (LSCALE : ℝ) * seamD3 (m : ℤ) * (Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1) := by
      unfold seamD3
      have hpiR : Real.pi ≠ 0 := Real.pi_ne_zero
      have hpd : (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) ≠ 0 := by rwa [← hprodR]
      simp only [Int.natAbs_natCast, Int.cast_natCast]
      field_simp [hpiR, hpiN_R.ne', hpiD_R.ne', hpd]
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num [LSCALE] : (0 : ℝ) < (LSCALE : ℝ))]
    have h1 := abs_seamD3_le_six (m : ℤ)
    have h2 := pi_ratio_err
    have hL : (LSCALE : ℝ) = 10 ^ 16 := by norm_num [LSCALE]
    rw [hL]
    have hp : |seamD3 (m : ℤ)| * |Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1| ≤ 6 * (1 / (3 * 10 ^ 20)) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    nlinarith only [hp]
  have hcast_if : ((if 0 < prod then roundDiv (LSCALE * 48 * sgn * PI_DEN) (PI_NUM * prod)
      else roundDiv (-(LSCALE * 48 * sgn * PI_DEN)) (PI_NUM * -prod) : ℤ) : ℝ) =
      (if 0 < prod then (roundDiv (LSCALE * 48 * sgn * PI_DEN) (PI_NUM * prod) : ℝ)
       else (roundDiv (-(LSCALE * 48 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ)) := by split_ifs <;> rfl
  simp only [Int.natAbs_natCast, Int.cast_natCast]
  rw [hcast_if]
  rw [hrat_eq] at hrm
  have htri := abs_add_le
    ((if 0 < prod then (roundDiv (LSCALE * 48 * sgn * PI_DEN) (PI_NUM * prod) : ℝ)
      else (roundDiv (-(LSCALE * 48 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ)) -
      (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))))
    ((LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))) -
      (LSCALE : ℝ) * (48 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2))))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hrm, hpi_diff]

private lemma seamKernel5_err (m : ℕ) :
    |(seamKernel5 m : ℝ) - (LSCALE : ℝ) * seamD5 (m : ℤ)| ≤ 1 := by
  unfold seamKernel5 seamD5
  set m2 : ℤ := 4 * (m : ℤ) * (m : ℤ)
  set prod : ℤ := (1 - m2) * (9 - m2) * (25 - m2)
  set sgn : ℤ := if m % 2 == 0 then 1 else -1
  have hprod_ne : prod ≠ 0 := by
    simp only [prod, m2]; intro h
    rcases mul_eq_zero.mp h with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have : 4 * (m : ℤ) * (m : ℤ) = 1 := by omega
        have hdiv : (4 : ℤ) ∣ 1 := ⟨(m : ℤ) * (m : ℤ), by linarith⟩
        omega
      · have : 4 * (m : ℤ) * (m : ℤ) = 9 := by omega
        have hdiv : (4 : ℤ) ∣ 9 := ⟨(m : ℤ) * (m : ℤ), by linarith⟩
        omega
    · have : 4 * (m : ℤ) * (m : ℤ) = 25 := by omega
      have hdiv : (4 : ℤ) ∣ 25 := ⟨(m : ℤ) * (m : ℤ), by linarith⟩
      omega
  have hsgn_eq : (sgn : ℝ) = (-1 : ℝ) ^ m := by
    simp only [sgn]; by_cases h : m % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, Int.cast_one]
      rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
    · have h1 : m % 2 = 1 := by omega
      simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, Int.cast_neg, Int.cast_one]
      rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hpiN : (0 : ℤ) < PI_NUM := by decide
  have hpiN_R : (0 : ℝ) < (PI_NUM : ℝ) := Int.cast_pos.mpr hpiN
  have hpiD_R : (0 : ℝ) < (PI_DEN : ℝ) := by norm_num [PI_DEN]
  have hprodR : (prod : ℝ) = (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2) := by
    simp only [prod, m2]; push_cast; ring
  have hprodR_ne : (prod : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hprod_ne
  have hrat_eq : ((LSCALE * 3840 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ) =
      (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))) := by
    push_cast; rw [hsgn_eq, hprodR]; field_simp [hpiN_R.ne', hpiD_R.ne', hprodR_ne]
  have hrm : |(if 0 < prod then roundDiv (LSCALE * 3840 * sgn * PI_DEN) (PI_NUM * prod)
              else roundDiv (-(LSCALE * 3840 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ) -
              ((LSCALE * 3840 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ)| ≤ 1 / 2 := by
    split_ifs with hp
    · exact abs_roundDiv_sub_le_half _ (mul_pos hpiN hp)
    · have hneg : 0 < -prod := by omega
      have h := abs_roundDiv_sub_le_half (-(LSCALE * 3840 * sgn * PI_DEN)) (mul_pos hpiN hneg)
      have heq : ((-(LSCALE * 3840 * sgn * PI_DEN) : ℤ) : ℝ) / ((PI_NUM * -prod : ℤ) : ℝ) =
          ((LSCALE * 3840 * sgn * PI_DEN : ℤ) : ℝ) / ((PI_NUM * prod : ℤ) : ℝ) := by
        push_cast; field_simp [hpiN_R.ne', hprodR_ne]
      rwa [heq] at h
  have hpi_diff : |(LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))) -
      (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2)))| ≤ 1 / 2 := by
    have hfac : (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))) -
        (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))) =
        (LSCALE : ℝ) * seamD5 (m : ℤ) * (Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1) := by
      unfold seamD5
      have hpiR : Real.pi ≠ 0 := Real.pi_ne_zero
      have hpd : (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2) ≠ 0 := by rwa [← hprodR]
      simp only [Int.natAbs_natCast, Int.cast_natCast]
      field_simp [hpiR, hpiN_R.ne', hpiD_R.ne', hpd]
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num [LSCALE] : (0 : ℝ) < (LSCALE : ℝ))]
    have h1 := abs_seamD5_le_six (m : ℤ)
    have h2 := pi_ratio_err
    have hL : (LSCALE : ℝ) = 10 ^ 16 := by norm_num [LSCALE]
    rw [hL]
    have hp : |seamD5 (m : ℤ)| * |Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1| ≤ 6 * (1 / (3 * 10 ^ 20)) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    nlinarith only [hp]
  have hcast_if : ((if 0 < prod then roundDiv (LSCALE * 3840 * sgn * PI_DEN) (PI_NUM * prod)
      else roundDiv (-(LSCALE * 3840 * sgn * PI_DEN)) (PI_NUM * -prod) : ℤ) : ℝ) =
      (if 0 < prod then (roundDiv (LSCALE * 3840 * sgn * PI_DEN) (PI_NUM * prod) : ℝ)
       else (roundDiv (-(LSCALE * 3840 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ)) := by split_ifs <;> rfl
  simp only [Int.natAbs_natCast, Int.cast_natCast]
  rw [hcast_if]
  rw [hrat_eq] at hrm
  have htri := abs_add_le
    ((if 0 < prod then (roundDiv (LSCALE * 3840 * sgn * PI_DEN) (PI_NUM * prod) : ℝ)
      else (roundDiv (-(LSCALE * 3840 * sgn * PI_DEN)) (PI_NUM * -prod) : ℝ)) -
      (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))))
    ((LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (((PI_NUM : ℝ) / (PI_DEN : ℝ)) * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))) -
      (LSCALE : ℝ) * (3840 * (-1 : ℝ) ^ m / (Real.pi * (1 - 4 * (m : ℝ) ^ 2) * (9 - 4 * (m : ℝ) ^ 2) * (25 - 4 * (m : ℝ) ^ 2))))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hrm, hpi_diff]

theorem seamWindow3_trunc_bound (D : NormDensity) {F j : ℕ}
    (hF : F ∈ ({112, 120, 144, 176, 208} : Finset ℕ)) (hj : j ≤ 8) :
    |(LSCALE : ℝ) * (3 * (AHalf D (2 * (j : ℤ) - 1) + AHalf D (2 * (j : ℤ) + 1)) +
        (AHalf D (2 * (j : ℤ) - 3) + AHalf D (2 * (j : ℤ) + 3))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel3 (k - (j : ℤ)).natAbs : ℝ) * AHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) ∧
    |(LSCALE : ℝ) * (3 * (CHalf D (2 * (j : ℤ) - 1) + CHalf D (2 * (j : ℤ) + 1)) +
        (CHalf D (2 * (j : ℤ) - 3) + CHalf D (2 * (j : ℤ) + 3))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel3 (k - (j : ℤ)).natAbs : ℝ) * CHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) ∧
    |(LSCALE : ℝ) * (3 * (SHalf D (2 * (j : ℤ) - 1) + SHalf D (2 * (j : ℤ) + 1)) +
        (SHalf D (2 * (j : ℤ) - 3) + SHalf D (2 * (j : ℤ) + 3))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel3 (k - (j : ℤ)).natAbs : ℝ) * SHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) := by
  have heq := seamWindow3_tsum_eq D j
  refine ⟨?_, ?_, ?_⟩
  · rw [heq.1]
    exact seamKernel_round_err_generic seamD3_neg abs_seamD3_le_six seamKernel3_err D (AHalf D)
      (abs_AHalf_le_one D) (fun k => le_refl _) (fun _ hk => abs_seamD3_tail hk) summable_abs_seamD3 hF hj
  · rw [heq.2.1]
    exact seamKernel_round_err_generic seamD3_neg abs_seamD3_le_six seamKernel3_err D (CHalf D)
      (abs_CHalf_le_one D) (fun k => by linarith [CHalf_sq_add_SHalf_sq D (2 * k), sq_nonneg (SHalf D (2 * k))])
      (fun _ hk => abs_seamD3_tail hk) summable_abs_seamD3 hF hj
  · rw [heq.2.2]
    exact seamKernel_round_err_generic seamD3_neg abs_seamD3_le_six seamKernel3_err D (SHalf D)
      (abs_SHalf_le_one D) (fun k => by linarith [CHalf_sq_add_SHalf_sq D (2 * k), sq_nonneg (CHalf D (2 * k))])
      (fun _ hk => abs_seamD3_tail hk) summable_abs_seamD3 hF hj

theorem seamWindow5_trunc_bound (D : NormDensity) {F j : ℕ}
    (hF : F ∈ ({112, 120, 144, 176, 208} : Finset ℕ)) (hj : j ≤ 7) :
    |(LSCALE : ℝ) * (10 * (AHalf D (2 * (j : ℤ) - 1) + AHalf D (2 * (j : ℤ) + 1)) +
        5 * (AHalf D (2 * (j : ℤ) - 3) + AHalf D (2 * (j : ℤ) + 3)) +
        (AHalf D (2 * (j : ℤ) - 5) + AHalf D (2 * (j : ℤ) + 5))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel5 (k - (j : ℤ)).natAbs : ℝ) * AHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) ∧
    |(LSCALE : ℝ) * (10 * (CHalf D (2 * (j : ℤ) - 1) + CHalf D (2 * (j : ℤ) + 1)) +
        5 * (CHalf D (2 * (j : ℤ) - 3) + CHalf D (2 * (j : ℤ) + 3)) +
        (CHalf D (2 * (j : ℤ) - 5) + CHalf D (2 * (j : ℤ) + 5))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel5 (k - (j : ℤ)).natAbs : ℝ) * CHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) ∧
    |(LSCALE : ℝ) * (10 * (SHalf D (2 * (j : ℤ) - 1) + SHalf D (2 * (j : ℤ) + 1)) +
        5 * (SHalf D (2 * (j : ℤ) - 3) + SHalf D (2 * (j : ℤ) + 3)) +
        (SHalf D (2 * (j : ℤ) - 5) + SHalf D (2 * (j : ℤ) + 5))) -
      2 * ∑ k ∈ Finset.Icc (-(F : ℤ)) (F : ℤ), (seamKernel5 (k - (j : ℤ)).natAbs : ℝ) * SHalf D (2 * k)| ≤
      (seamAllowance F : ℝ) := by
  have heq := seamWindow5_tsum_eq D j
  refine ⟨?_, ?_, ?_⟩
  · rw [heq.1]
    exact seamKernel_round_err_generic seamD5_neg abs_seamD5_le_six seamKernel5_err D (AHalf D)
      (abs_AHalf_le_one D) (fun k => le_refl _) (fun _ hk => abs_seamD5_tail hk) summable_abs_seamD5 hF (by omega)
  · rw [heq.2.1]
    exact seamKernel_round_err_generic seamD5_neg abs_seamD5_le_six seamKernel5_err D (CHalf D)
      (abs_CHalf_le_one D) (fun k => by linarith [CHalf_sq_add_SHalf_sq D (2 * k), sq_nonneg (SHalf D (2 * k))])
      (fun _ hk => abs_seamD5_tail hk) summable_abs_seamD5 hF (by omega)
  · rw [heq.2.2]
    exact seamKernel_round_err_generic seamD5_neg abs_seamD5_le_six seamKernel5_err D (SHalf D)
      (abs_SHalf_le_one D) (fun k => by linarith [CHalf_sq_add_SHalf_sq D (2 * k), sq_nonneg (CHalf D (2 * k))])
      (fun _ hk => abs_seamD5_tail hk) summable_abs_seamD5 hF (by omega)

/-! ## Section 5: Half-Integer Orthonormal Bessel & 13 PSD Blocks (`mtest.py` lines 67-90) -/

theorem half_bessel_le_Omega (D : NormDensity) (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, VHalf D (2 * (j : ℤ) + 1) ≤ D.Ω := by
  let S : Finset ℤ :=
    (Finset.range N).image (fun j : ℕ => 2 * (j : ℤ) + 1) ∪
    (Finset.range N).image (fun j : ℕ => -(2 * (j : ℤ) + 1))
  let c : ℤ → ℂ := fun m => F_fun D.h ((m : ℂ) / 2) ^ 2
  let E : ℤ → ℝ → ℂ := fun m t => Complex.exp (Real.pi * Complex.I * (m : ℂ) * t)
  let P : ℝ → ℂ := fun t => ∑ m ∈ S, c m * E m t
  have hP_cont : Continuous P := continuous_finsetSum S fun _ _ =>
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_int : IntervalIntegrable (conv D.h) volume (-1 / 2 : ℝ) (1 / 2) :=
    (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
  have hg2_int : IntervalIntegrable (fun t => conv D.h t ^ 2) volume (-1 / 2 : ℝ) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have h1 : IntegrableOn (conv D.h) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (conv_integrable D.hh_meas D.hh0 D.hh_int).integrableOn
    refine (h1.const_mul D.Ω).mono ((conv_measurable D.hh_meas).pow_const 2).aestronglyMeasurable ?_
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
      have hgC := clm_ii Complex.ofRealCLM hg_int
      exact hgC.continuousOn_mul (Complex.continuous_conj.comp hP_cont).continuousOn
    exact clm_ii Complex.reCLM hC
  have h0_le : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖(conv D.h t : ℂ) - P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hexp : (fun t : ℝ => ‖(conv D.h t : ℂ) - P t‖ ^ 2) =
      fun t : ℝ => conv D.h t ^ 2 - 2 * (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re + ‖P t‖ ^ 2 := by
    ext t; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]; ring
  rw [hexp, intervalIntegral.integral_add (hg2_int.sub (hcross_int.const_mul 2)) hP2_int,
      intervalIntegral.integral_sub hg2_int (hcross_int.const_mul 2),
      intervalIntegral.integral_const_mul] at h0_le
  have hS_odd : ∀ m ∈ S, m % 2 = 1 := by
    intro m hm
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
    rcases hm with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
  have hP2_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖P t‖ ^ 2) = ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have hpt : (fun t : ℝ => ((‖P t‖ ^ 2 : ℝ) : ℂ)) =
        fun t : ℝ => ∑ m ∈ S, ∑ n ∈ S, (starRingEnd ℂ (c m) * c n) *
          Complex.exp (-Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [P, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have hconj : starRingEnd ℂ (E m t) = Complex.exp (-Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
        simp only [E, ← Complex.exp_conj, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, hconj]
      calc (starRingEnd ℂ (c m) * Complex.exp (-Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * (c n * E n t)
          = (starRingEnd ℂ (c m) * c n) * (Complex.exp (-Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * E n t) := by ring
        _ = (starRingEnd ℂ (c m) * c n) * Complex.exp (-Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
            congr 1; simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
    have hC := congrArg Complex.re <| by
      calc ((∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖P t‖ ^ 2 : ℝ) : ℂ)
          = ∫ t in (-1 / 2 : ℝ)..(1 / 2), ((‖P t‖ ^ 2 : ℝ) : ℂ) := by
              simpa [Complex.ofRealCLM_apply] using
                (Complex.ofRealCLM.intervalIntegral_comp_comm hP2_int).symm
        _ = ∑ m ∈ S, ∑ n ∈ S, (starRingEnd ℂ (c m) * c n) *
              ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)) := by
              rw [hpt, intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun m _ => ?_
                rw [intervalIntegral.integral_finsetSum]
                · refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
                · intro n _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
              · intro m _; exact (continuous_finsetSum S fun _ _ => by fun_prop).intervalIntegrable _ _
        _ = ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hinner : ∀ n ∈ S,
                  (∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (-Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ))) =
                    if m = n then 1 else 0 := by
                intro n hn
                have hm1 := hS_odd m hm; have hn1 := hS_odd n hn
                set r : ℤ := (m - n) / 2
                have hr : m - n = 2 * r := by omega
                have harg : (fun t : ℝ => Complex.exp (-Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ))) =
                    fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (t : ℂ)) := by
                  ext t; rw [hr]; push_cast; ring_nf
                rw [harg, NormDensity.integral_exp_int r]
                by_cases hmn : m = n
                · have hr0 : r = 0 := by omega
                  simp [hmn, hr0]
                · have hr0 : r ≠ 0 := by omega
                  simp [hmn, hr0]
              rw [Finset.sum_congr rfl fun n hn => by rw [hinner n hn], Finset.sum_eq_single m]
              · simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
              · intro n _ hnm; simp [Ne.symm hnm]
              · intro hm'; exact absurd hm hm'
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hC
  have hcross_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re) =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have hC : IntervalIntegrable (fun t => starRingEnd ℂ (P t) * (conv D.h t : ℂ))
        volume (-1 / 2 : ℝ) (1 / 2) := by
      have hgC := clm_ii Complex.ofRealCLM hg_int
      exact hgC.continuousOn_mul (Complex.continuous_conj.comp hP_cont).continuousOn
    rw [show (∫ t in (-1 / 2 : ℝ)..(1 / 2), (starRingEnd ℂ (P t) * (conv D.h t : ℂ)).re) =
        Complex.reCLM (∫ t in (-1 / 2 : ℝ)..(1 / 2), starRingEnd ℂ (P t) * (conv D.h t : ℂ)) from
        Complex.reCLM.intervalIntegral_comp_comm hC]
    have hsum : (∫ t in (-1 / 2 : ℝ)..(1 / 2), starRingEnd ℂ (P t) * (conv D.h t : ℂ)) =
        ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      have hpt : (fun t : ℝ => starRingEnd ℂ (P t) * (conv D.h t : ℂ)) =
          fun t : ℝ => ∑ m ∈ S, starRingEnd ℂ (c m) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ)) * (conv D.h t : ℂ)) := by
        ext t; simp only [P, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hconj : starRingEnd ℂ (E m t) = Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ)) := by
          simp only [E, ← Complex.exp_conj, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        rw [map_mul, hconj]; ring
      rw [hpt, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul,
            integral_conv_exp_eq_F_sq D.hh_meas D.hh0 D.hh_supp D.hh_l2 D.hh_int ((m : ℂ) / 2)]
        change starRingEnd ℂ (c m) * c m = _
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · intro m _
        have hgC := clm_ii Complex.ofRealCLM hg_int
        have h1 := hgC.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / 2) * (t : ℂ)))).continuousOn
        simpa [mul_comm] using h1.const_mul (starRingEnd ℂ (c m))
    rw [hsum, Complex.reCLM_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => Complex.ofReal_re _
  have hg2_le : (∫ t in (-1 / 2 : ℝ)..(1 / 2), conv D.h t ^ 2) ≤ D.Ω := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hg2_int (hg_int.const_mul D.Ω)
      (fun t ht => by nlinarith [conv_nonneg D.hh0 t, D.hΩ_bdd t ht])
    rw [intervalIntegral.integral_const_mul, D.integral_conv_Icc_eq_one, mul_one] at hmono
    exact hmono
  have hS_eq : (∑ m ∈ S, ‖c m‖ ^ 2) = 2 * ∑ j ∈ Finset.range N, VHalf D (2 * (j : ℤ) + 1) := by
    have hnorm : ∀ m : ℤ, ‖c m‖ ^ 2 = VHalf D m := by
      intro m
      simp only [c, norm_pow]
      have h2 : ‖F_fun D.h ((m : ℂ) / 2)‖ ^ 2 = AHalf D m := by
        rw [F_fun_half_eq, ← Complex.normSq_eq_norm_sq]; simp [AHalf, Complex.normSq_apply]; ring
      unfold VHalf; rw [← h2]
    simp_rw [hnorm]
    rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · simp_rw [VHalf_neg]; ring
    · intro a _ b _ h; dsimp only at h; omega
    · intro a _ b _ h; dsimp only at h; omega
    · rw [Finset.disjoint_left]; intro m h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
      omega
  linarith [h0_le, hP2_eq, hcross_eq, hg2_le, hS_eq]

theorem half_bessel_10_le_Omega (D : NormDensity) :
    2 * ∑ j ∈ Finset.range 10, VHalf D (2 * (j : ℤ) + 1) ≤ D.Ω :=
  half_bessel_le_Omega D 10

theorem outer2_AHalf_VHalf_nonneg (D : NormDensity) (m : ℤ) (u v : ℝ) :
    0 ≤ u ^ 2 + 2 * u * v * AHalf D m + v ^ 2 * VHalf D m := by
  unfold VHalf; nlinarith [sq_nonneg (u + v * AHalf D m)]

/-! ### 3 Paired Toeplitz PSD Blocks (`R`, `2 cos(πt) R`, `R * R̃`, sizes 20, 19, 20) -/

noncomputable def evalR_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then -SHalf D m else (144 / 100 : ℝ) * sincExact m - CHalf D m

noncomputable def evalCosine_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  evalR_exact D (m + 1) imag + evalR_exact D (m - 1) imag

noncomputable def evalAuto_exact (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then 0
  else VHalf D m + ((144 / 100 : ℝ) * sincExact m) ^ 2 - 2 * ((144 / 100 : ℝ) * sincExact m) * CHalf D m

noncomputable def evalR_round (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then -(LSCALE : ℝ) * SHalf D m else (sincM m : ℝ) - (LSCALE : ℝ) * CHalf D m

noncomputable def evalCosine_round (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  evalR_round D (m + 1) imag + evalR_round D (m - 1) imag

noncomputable def evalAuto_round (D : NormDensity) (m : ℤ) (imag : Bool) : ℝ :=
  if imag then 0
  else (LSCALE : ℝ) * VHalf D m + (sincMSq m : ℝ) + (sincM2Neg m : ℝ) * CHalf D m

noncomputable def evalPairedLoop (func : ℤ → Bool → ℝ) (l1 l2 : List (ℕ × ℤ × ℤ)) : ℝ :=
  (l1.map fun (r, x, y) =>
    (l2.map fun (s, a, b) =>
      ((x * a + y * b : ℤ) : ℝ) * func ((s : ℤ) - (r : ℤ)) false +
      ((x * b - y * a : ℤ) : ℝ) * func ((s : ℤ) - (r : ℤ)) true).sum).sum

noncomputable def evalPairedRaw (func : ℤ → Bool → ℝ) (n i j : ℕ) : ℝ :=
  evalPairedLoop func (pair i (n - 1)) (pair j (n - 1))

noncomputable def evalPairedEntry (func : ℤ → Bool → ℝ) (n i j : ℕ) : ℝ :=
  (if i = j then (1000000 : ℝ) else 0) + evalPairedRaw func n i j

private lemma abs_sincExact_le_one (m : ℤ) : |sincExact m| ≤ 1 := by
  rw [← integral_cos_half_eq_sincExact m]
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rw [intervalIntegral.integral_of_le hle]
  calc |∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), Real.cos (Real.pi * (m : ℝ) * t)|
      ≤ ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), |Real.cos (Real.pi * (m : ℝ) * t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) := by
        refine setIntegral_mono_on
          ((by fun_prop : Continuous fun t : ℝ => |Real.cos (Real.pi * (m : ℝ) * t)|).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          measurableSet_Ioc fun t _ => Real.abs_cos_le_one _
    _ = 1 := by simp; norm_num

private lemma sincRat_spec (m : ℤ) :
    0 < (sincRat m).2 ∧
    |((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m| ≤ 1 / (3 * 10 ^ 20) := by
  unfold sincRat sincExact
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm0b : (m == 0) = false := beq_false_of_ne hm0
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte, hm0]
    by_cases hev : m.natAbs % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]
      have hk : ∃ r : ℤ, m = 2 * r := ⟨m / 2, by omega⟩
      rcases hk with ⟨r, rfl⟩
      have hsin : Real.sin (Real.pi * ((2 * r : ℤ) : ℝ) / 2) = 0 := by
        rw [show Real.pi * ((2 * r : ℤ) : ℝ) / 2 = (r : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi r
      rw [hsin, zero_div]; norm_num
    · have hodd : (m.natAbs % 2 == 0) = false := beq_false_of_ne hev
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hkpos : 0 < m.natAbs := by omega
      have hpiN : (0 : ℤ) < PI_NUM := by decide
      have hpiN_R : (0 : ℝ) < (PI_NUM : ℝ) := Int.cast_pos.mpr hpiN
      have hpiD_R : (0 : ℝ) < (PI_DEN : ℝ) := by norm_num [PI_DEN]
      have hkR : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr hkpos
      refine ⟨mul_pos (Int.natCast_pos.mpr hkpos) hpiN, ?_⟩
      -- Relate sin(π * m / 2) / (π * m / 2) = 2 * sgn / (m.natAbs * π)
      have hsinc_eq : Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ) / 2) =
          (2 * ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℝ)) / ((m.natAbs : ℝ) * Real.pi) := by
        set r : ℕ := m.natAbs / 2
        have hodd_m : m.natAbs = 2 * r + 1 := by omega
        have hsin_abs : Real.sin (Real.pi * (m.natAbs : ℝ) / 2) =
            ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℝ) := by
          have hs := (sin_odd_pi_div_two (r : ℤ)).1
          have harg : Real.pi * (m.natAbs : ℝ) / 2 = Real.pi * ((2 * (r : ℤ) + 1 : ℤ) : ℝ) / 2 := by
            rw [hodd_m]; push_cast; ring
          rw [harg, hs, Int.natAbs_natCast]
          by_cases hr2 : r % 2 = 0
          · have h4 : m.natAbs % 4 = 1 := by omega
            simp only [h4, beq_self_eq_true, ↓reduceIte, Int.cast_one]
            rw [show r = 2 * (r / 2) by omega, pow_mul]; norm_num
          · have h4 : m.natAbs % 4 = 3 := by omega
            simp only [h4, beq_iff_eq, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one]
            rw [show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        rcases Int.natAbs_eq m with hm | hm
        · conv_lhs => rw [hm]
          simp only [Int.cast_natCast, hsin_abs]
          field_simp [Real.pi_ne_zero, hkR.ne']
        · conv_lhs => rw [hm]
          simp only [Int.cast_neg, Int.cast_natCast]
          rw [show Real.pi * -(m.natAbs : ℝ) / 2 = -(Real.pi * (m.natAbs : ℝ) / 2) by ring,
              Real.sin_neg, hsin_abs]
          field_simp [Real.pi_ne_zero, hkR.ne']
      rw [hsinc_eq]
      have hfac : ((2 * PI_DEN * (if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1) : ℤ) : ℝ) /
            (((m.natAbs : ℤ) * PI_NUM : ℤ) : ℝ) -
          (2 * ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℝ)) / ((m.natAbs : ℝ) * Real.pi) =
          sincExact m * (Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1) := by
        unfold sincExact; simp only [hm0, ↓reduceIte, hsinc_eq]
        have hmabs : |(m : ℝ)| = (m.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        push_cast; rw [hmabs]; field_simp [Real.pi_ne_zero, hpiN_R.ne', hpiD_R.ne', hkR.ne']
      rw [hfac, abs_mul]
      calc |sincExact m| * |Real.pi / ((PI_NUM : ℝ) / (PI_DEN : ℝ)) - 1|
          ≤ 1 * (1 / (3 * 10 ^ 20)) := mul_le_mul (abs_sincExact_le_one m) pi_ratio_err (abs_nonneg _) zero_le_one
        _ = 1 / (3 * 10 ^ 20) := one_mul _

private lemma sincM_err (m : ℤ) :
    |(sincM m : ℝ) - (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m)| ≤ 1 := by
  unfold sincM
  have ⟨hden, herr⟩ := sincRat_spec m
  have h100 : (0 : ℤ) < M144_DEN := by decide
  have hrm := abs_roundDiv_sub_le_half (LSCALE * M144_NUM * (sincRat m).1) (mul_pos h100 hden)
  have hqeq : ((LSCALE * M144_NUM * (sincRat m).1 : ℤ) : ℝ) / ((M144_DEN * (sincRat m).2 : ℤ) : ℝ) =
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) := by
    have hdenR : ((sincRat m).2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hden).ne'
    push_cast [M144_NUM, M144_DEN]; field_simp [hdenR]
  rw [hqeq] at hrm
  have hL : (LSCALE : ℝ) = 10 ^ 16 := by norm_num [LSCALE]
  have hdiff : |(LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m)| ≤ 1 / 2 := by
    rw [show (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) -
        (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) =
        ((LSCALE : ℝ) * (144 / 100 : ℝ)) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m) by ring,
        abs_mul, abs_of_pos (by rw [hL]; positivity), hL]
    nlinarith only [herr]
  have htri := abs_add_le
    ((roundDiv (LSCALE * M144_NUM * (sincRat m).1) (M144_DEN * (sincRat m).2) : ℝ) -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))))
    ((LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hrm, hdiff]

private lemma sincMSq_err (m : ℤ) :
    |(sincMSq m : ℝ) - (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2| ≤ 1 := by
  unfold sincMSq
  have ⟨hden, herr⟩ := sincRat_spec m
  have h100 : (0 : ℤ) < M144_DEN := by decide
  have hrm := abs_roundDiv_sub_le_half
    (LSCALE * M144_NUM * M144_NUM * (sincRat m).1 * (sincRat m).1)
    (mul_pos (mul_pos h100 h100) (mul_pos hden hden))
  have hqeq : ((LSCALE * M144_NUM * M144_NUM * (sincRat m).1 * (sincRat m).1 : ℤ) : ℝ) /
      ((M144_DEN * M144_DEN * (sincRat m).2 * (sincRat m).2 : ℤ) : ℝ) =
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) ^ 2 := by
    have hdenR : ((sincRat m).2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hden).ne'
    push_cast [M144_NUM, M144_DEN]; field_simp [hdenR]; ring
  have hden_assoc : M144_DEN * M144_DEN * (sincRat m).2 * (sincRat m).2 =
      M144_DEN * M144_DEN * ((sincRat m).2 * (sincRat m).2) := by ring
  rw [← hden_assoc] at hrm
  rw [hqeq] at hrm
  have hL : (LSCALE : ℝ) = 10 ^ 16 := by norm_num [LSCALE]
  have hs1 : |sincExact m| ≤ 1 := abs_sincExact_le_one m
  have hs2 : |((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ)| ≤ 2 := by
    have h1 := abs_add_le (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m) (sincExact m)
    rw [sub_add_cancel] at h1; linarith only [h1, herr, hs1]
  have hsum3 : |((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) + sincExact m| ≤ 3 :=
    le_trans (abs_add_le _ _) (by linarith only [hs1, hs2])
  have hdiff : |(LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) ^ 2 -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2| ≤ 1 / 2 := by
    rw [show (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) ^ 2 -
        (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2 =
        ((LSCALE : ℝ) * (144 / 100 : ℝ) ^ 2) *
          ((((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m) *
           (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) + sincExact m)) by ring,
        abs_mul, abs_of_pos (by rw [hL]; positivity), abs_mul, hL]
    have hprod : |((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m| *
        |((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) + sincExact m| ≤ (1 / (3 * 10 ^ 20)) * 3 :=
      mul_le_mul herr hsum3 (abs_nonneg _) (by positivity)
    nlinarith only [hprod]
  have htri := abs_add_le
    ((roundDiv (LSCALE * M144_NUM * M144_NUM * (sincRat m).1 * (sincRat m).1)
        (M144_DEN * M144_DEN * (sincRat m).2 * (sincRat m).2) : ℝ) -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) ^ 2)
    ((LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) ^ 2 -
      (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hrm, hdiff]

private lemma sincM2Neg_err (m : ℤ) :
    |(sincM2Neg m : ℝ) - (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))| ≤ 1 := by
  unfold sincM2Neg
  have ⟨hden, herr⟩ := sincRat_spec m
  have h100 : (0 : ℤ) < M144_DEN := by decide
  have hrm := abs_roundDiv_sub_le_half (-2 * LSCALE * M144_NUM * (sincRat m).1) (mul_pos h100 hden)
  have hqeq : ((-2 * LSCALE * M144_NUM * (sincRat m).1 : ℤ) : ℝ) / ((M144_DEN * (sincRat m).2 : ℤ) : ℝ) =
      -2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) := by
    have hdenR : ((sincRat m).2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hden).ne'
    push_cast [M144_NUM, M144_DEN]; field_simp [hdenR]
  rw [hqeq] at hrm
  have hL : (LSCALE : ℝ) = 10 ^ 16 := by norm_num [LSCALE]
  have hdiff : |-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) -
      (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))| ≤ 1 / 2 := by
    rw [show -2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ))) -
        (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m)) =
        (-(2 * (LSCALE : ℝ) * (144 / 100 : ℝ))) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ) - sincExact m) by ring,
        abs_mul, abs_neg, abs_of_pos (by rw [hL]; positivity), hL]
    nlinarith only [herr]
  have htri := abs_add_le
    ((roundDiv (-2 * LSCALE * M144_NUM * (sincRat m).1) (M144_DEN * (sincRat m).2) : ℝ) -
      (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ)))))
    ((-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * (((sincRat m).1 : ℝ) / ((sincRat m).2 : ℝ)))) -
      (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m)))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hrm, hdiff]

private lemma evalPairedLoop_complex_form (F : ℤ → ℂ) (l1 l2 : List (ℕ × ℤ × ℤ)) :
    evalPairedLoop (fun m im => if im then (F m).im else (F m).re) l1 l2 =
      ((l1.map fun ((r, x, y) : ℕ × ℤ × ℤ) =>
        (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
          starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) *
            starRingEnd ℂ (F ((s : ℤ) - (r : ℤ)))).sum).sum).re := by
  have hre_sum : ∀ (l : List ℂ), (l.sum).re = (l.map Complex.re).sum := by
    intro l; induction l with
    | nil => simp
    | cons c cs ih => simp [ih]
  unfold evalPairedLoop
  rw [hre_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p1 _ => ?_
  rcases p1 with ⟨r, x, y⟩
  simp only [Function.comp_apply, hre_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p2 _ => ?_
  rcases p2 with ⟨s, a, b⟩
  simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte,
    map_add, map_mul, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Complex.intCast_re, Complex.intCast_im]
  ring

private noncomputable def pairPolyC (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range n, (u i : ℂ) *
    ((pair i (n - 1)).map fun (r, x, y) =>
      ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.exp (-Real.pi * Complex.I * (r : ℂ) * (t : ℂ))).sum

private lemma pairPolyC_normSq (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    Complex.normSq (pairPolyC n u t) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j *
        evalPairedRaw (fun m im =>
          let e := Complex.exp (Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
          if im then e.im else e.re) n i j := by
  let F : ℤ → ℂ := fun m => Complex.exp (Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
  have hconj_F : ∀ (r s : ℕ),
      Complex.exp (Real.pi * Complex.I * (r : ℂ) * (t : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) =
      starRingEnd ℂ (F ((s : ℤ) - (r : ℤ))) := by
    intro r s
    simp only [F, ← Complex.exp_add, ← Complex.exp_conj, map_mul, map_intCast,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hC : ((Complex.normSq (pairPolyC n u t) : ℝ) : ℂ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((u i * u j : ℝ) : ℂ) *
        ((pair i (n - 1)).map fun (r, x, y) =>
          ((pair j (n - 1)).map fun (s, a, b) =>
            starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) *
              starRingEnd ℂ (F ((s : ℤ) - (r : ℤ)))).sum).sum := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [pairPolyC, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hconj_list : ∀ l : List (ℕ × ℤ × ℤ),
        starRingEnd ℂ (l.map fun (r, x, y) =>
          ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.exp (-Real.pi * Complex.I * (r : ℂ) * (t : ℂ))).sum =
        (l.map fun (r, x, y) =>
          starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.exp (Real.pi * Complex.I * (r : ℂ) * (t : ℂ))).sum := by
      intro l; induction l with
      | nil => simp
      | cons p ps ih =>
          rcases p with ⟨r, x, y⟩
          simp only [List.map_cons, List.sum_cons, map_add, ih, map_mul, ← Complex.exp_conj,
            map_neg, map_natCast, Complex.conj_ofReal, Complex.conj_I]
          congr 2; congr 1; ring
    have hlist_mul_row : ∀ (r : ℕ) (x y : ℤ) (l2 : List (ℕ × ℤ × ℤ)),
        starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.exp (Real.pi * Complex.I * (r : ℂ) * (t : ℂ)) *
        (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) => ((a : ℂ) + Complex.I * (b : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (s : ℂ) * (t : ℂ))).sum =
        (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
          starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) *
            starRingEnd ℂ (F ((s : ℤ) - (r : ℤ)))).sum := by
      intro r x y l2
      induction l2 with
      | nil => simp
      | cons p2 ps2 ih2 =>
          rcases p2 with ⟨s, a, b⟩
          simp only [List.map_cons, List.sum_cons]
          rw [mul_add, ih2]; congr 1
          rw [← hconj_F r s]; ring
    have hlist_mul : ∀ (l1 l2 : List (ℕ × ℤ × ℤ)),
        (l1.map fun ((r, x, y) : ℕ × ℤ × ℤ) => starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (r : ℂ) * (t : ℂ))).sum *
        (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) => ((a : ℂ) + Complex.I * (b : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (s : ℂ) * (t : ℂ))).sum =
        (l1.map fun ((r, x, y) : ℕ × ℤ × ℤ) => (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
          starRingEnd ℂ ((x : ℂ) + Complex.I * (y : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) *
            starRingEnd ℂ (F ((s : ℤ) - (r : ℤ)))).sum).sum := by
      intro l1 l2
      induction l1 with
      | nil => simp
      | cons p1 ps1 ih1 =>
          rcases p1 with ⟨r, x, y⟩
          simp only [List.map_cons, List.sum_cons]
          rw [add_mul, ih1, hlist_mul_row]
    rw [map_mul, Complex.conj_ofReal, hconj_list]
    calc (u i : ℂ) * (List.map _ (pair i (n - 1))).sum * ((u j : ℂ) * (List.map _ (pair j (n - 1))).sum)
        = ((u i * u j : ℝ) : ℂ) * ((List.map _ (pair i (n - 1))).sum * (List.map _ (pair j (n - 1))).sum) := by
            push_cast; ring
      _ = _ := by rw [hlist_mul]
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold evalPairedRaw
  rw [evalPairedLoop_complex_form F]

private lemma continuous_evalPairedLoop (F : ℝ → ℤ → Bool → ℝ)
    (hF : ∀ m im, Continuous (fun t => F t m im)) (l1 l2 : List (ℕ × ℤ × ℤ)) :
    Continuous (fun t => evalPairedLoop (F t) l1 l2) := by
  have hrow : ∀ (r : ℕ) (x y : ℤ) (l : List (ℕ × ℤ × ℤ)),
      Continuous (fun t => (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true).sum) := by
    intro r x y l
    induction l with
    | nil => exact continuous_const
    | cons p2 ps2 ih2 =>
        rcases p2 with ⟨s, a, b⟩
        simp only [List.map_cons, List.sum_cons]
        exact ((continuous_const.mul (hF _ false)).add (continuous_const.mul (hF _ true))).add ih2
  unfold evalPairedLoop
  induction l1 with
  | nil => exact continuous_const
  | cons p1 ps1 ih1 =>
      rcases p1 with ⟨r, x, y⟩
      simp only [List.map_cons, List.sum_cons]
      exact (hrow r x y l2).add ih1

private lemma integral_mul_evalPairedLoop {μ : ℝ → ℝ}
    (hμ_int : IntervalIntegrable μ volume (-1 / 2 : ℝ) (1 / 2))
    (F : ℝ → ℤ → Bool → ℝ) (G : ℤ → Bool → ℝ)
    (hF : ∀ m im, Continuous (fun t => F t m im))
    (hFG : ∀ m im, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * F t m im) = G m im)
    (l1 l2 : List (ℕ × ℤ × ℤ)) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * evalPairedLoop (F t) l1 l2) = evalPairedLoop G l1 l2 := by
  have hrow_cont : ∀ (r : ℕ) (x y : ℤ) (l : List (ℕ × ℤ × ℤ)),
      Continuous (fun t => (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true).sum) := by
    intro r x y l
    have hc := continuous_evalPairedLoop F hF [(r, x, y)] l
    simpa [evalPairedLoop] using hc
  have hrow_int : ∀ (r : ℕ) (x y : ℤ) (l : List (ℕ × ℤ × ℤ)),
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true).sum) =
      (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * G ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * G ((s : ℤ) - (r : ℤ)) true).sum := by
    intro r x y l
    induction l with
    | nil => simp
    | cons p2 ps2 ih2 =>
        rcases p2 with ⟨s, a, b⟩
        have hc_hd : Continuous (fun t =>
            ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
            ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true) :=
          (continuous_const.mul (hF _ false)).add (continuous_const.mul (hF _ true))
        have hsplit : (fun t => μ t * (((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
              ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true +
              (ps2.map fun ((s', a', b') : ℕ × ℤ × ℤ) =>
                ((x * a' + y * b' : ℤ) : ℝ) * F t ((s' : ℤ) - (r : ℤ)) false +
                ((x * b' - y * a' : ℤ) : ℝ) * F t ((s' : ℤ) - (r : ℤ)) true).sum)) =
            fun t => μ t * (((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
              ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true) +
              μ t * (ps2.map fun ((s', a', b') : ℕ × ℤ × ℤ) =>
                ((x * a' + y * b' : ℤ) : ℝ) * F t ((s' : ℤ) - (r : ℤ)) false +
                ((x * b' - y * a' : ℤ) : ℝ) * F t ((s' : ℤ) - (r : ℤ)) true).sum := by
          ext t; ring
        simp only [List.map_cons, List.sum_cons]
        rw [hsplit, intervalIntegral.integral_add (hμ_int.mul_continuousOn hc_hd.continuousOn)
              (hμ_int.mul_continuousOn (hrow_cont r x y ps2).continuousOn), ih2]
        congr 1
        have hpt : (fun t => μ t * (((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
            ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true)) =
            fun t => ((x * a + y * b : ℤ) : ℝ) * (μ t * F t ((s : ℤ) - (r : ℤ)) false) +
                     ((x * b - y * a : ℤ) : ℝ) * (μ t * F t ((s : ℤ) - (r : ℤ)) true) := by
          ext t; ring
        rw [hpt, intervalIntegral.integral_add
              ((hμ_int.mul_continuousOn (hF _ false).continuousOn).const_mul _)
              ((hμ_int.mul_continuousOn (hF _ true).continuousOn).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFG, hFG]
  unfold evalPairedLoop
  induction l1 with
  | nil => simp
  | cons p1 ps1 ih1 =>
      rcases p1 with ⟨r, x, y⟩
      have hc2 : Continuous (fun t => (ps1.map fun ((r', x', y') : ℕ × ℤ × ℤ) =>
          (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
            ((x' * a + y' * b : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) false +
            ((x' * b - y' * a : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) true).sum).sum) :=
        continuous_evalPairedLoop F hF ps1 l2
      simp only [List.map_cons, List.sum_cons]
      have hsplit : (fun t => μ t *
          ((l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
            ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
            ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true).sum +
          (ps1.map fun ((r', x', y') : ℕ × ℤ × ℤ) =>
            (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
              ((x' * a + y' * b : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) false +
              ((x' * b - y' * a : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) true).sum).sum)) =
        fun t => μ t * (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
            ((x * a + y * b : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) false +
            ((x * b - y * a : ℤ) : ℝ) * F t ((s : ℤ) - (r : ℤ)) true).sum +
          μ t * (ps1.map fun ((r', x', y') : ℕ × ℤ × ℤ) =>
            (l2.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
              ((x' * a + y' * b : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) false +
              ((x' * b - y' * a : ℤ) : ℝ) * F t ((s : ℤ) - (r' : ℤ)) true).sum).sum := by
        ext t; ring
      rw [hsplit, intervalIntegral.integral_add (hμ_int.mul_continuousOn (hrow_cont r x y l2).continuousOn)
            (hμ_int.mul_continuousOn hc2.continuousOn), ih1, hrow_int]

private lemma pairedRaw_nonneg_of_density {μ : ℝ → ℝ}
    (hμ0 : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ μ t)
    (hμ_int : IntervalIntegrable μ volume (-1 / 2 : ℝ) (1 / 2))
    (f : ℤ → Bool → ℝ)
    (hf_re : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Real.cos (Real.pi * (m : ℝ) * t)) = f m false)
    (hf_im : ∀ m : ℤ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Real.sin (Real.pi * (m : ℝ) * t)) = f m true)
    (n : ℕ) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f n i j := by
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
  have hE_cont : ∀ m im, Continuous (fun t => E t m im) := by
    intro m im; simp_rw [hE_eq]; cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hE_int : ∀ m im, (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * E t m im) = f m im := by
    intro m im; simp_rw [hE_eq]; cases im
    · simpa using hf_re m
    · simpa using hf_im m
  have h0 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Complex.normSq (pairPolyC n u t) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (hμ0 t ht) (Complex.normSq_nonneg _)
  have heq : (∫ t in (-1 / 2 : ℝ)..(1 / 2), μ t * Complex.normSq (pairPolyC n u t)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f n i j := by
    simp_rw [pairPolyC_normSq, Finset.mul_sum]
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
  linarith

private lemma evalPairedLoop_add (f g : ℤ → Bool → ℝ) (l1 l2 : List (ℕ × ℤ × ℤ)) :
    evalPairedLoop (fun m im => f m im + g m im) l1 l2 =
      evalPairedLoop f l1 l2 + evalPairedLoop g l1 l2 := by
  have hrow : ∀ (r : ℕ) (x y : ℤ) (l : List (ℕ × ℤ × ℤ)),
      (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * (f ((s : ℤ) - (r : ℤ)) false + g ((s : ℤ) - (r : ℤ)) false) +
        ((x * b - y * a : ℤ) : ℝ) * (f ((s : ℤ) - (r : ℤ)) true + g ((s : ℤ) - (r : ℤ)) true)).sum =
      (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true).sum +
      (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * g ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * g ((s : ℤ) - (r : ℤ)) true).sum := by
    intro r x y l
    induction l with
    | nil => simp
    | cons p2 ps2 ih2 =>
        rcases p2 with ⟨s, a, b⟩
        simp only [List.map_cons, List.sum_cons]
        linarith
  unfold evalPairedLoop
  induction l1 with
  | nil => simp
  | cons p1 ps1 ih1 =>
      rcases p1 with ⟨r, x, y⟩
      simp only [List.map_cons, List.sum_cons]
      have hr := hrow r x y l2
      linarith

private lemma evalPairedLoop_const_mul (c : ℝ) (f : ℤ → Bool → ℝ) (l1 l2 : List (ℕ × ℤ × ℤ)) :
    evalPairedLoop (fun m im => c * f m im) l1 l2 = c * evalPairedLoop f l1 l2 := by
  have hrow : ∀ (r : ℕ) (x y : ℤ) (l : List (ℕ × ℤ × ℤ)),
      (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * (c * f ((s : ℤ) - (r : ℤ)) false) +
        ((x * b - y * a : ℤ) : ℝ) * (c * f ((s : ℤ) - (r : ℤ)) true)).sum =
      c * (l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true).sum := by
    intro r x y l
    induction l with
    | nil => simp
    | cons p2 ps2 ih2 =>
        rcases p2 with ⟨s, a, b⟩
        simp only [List.map_cons, List.sum_cons, ih2]; ring
  unfold evalPairedLoop
  induction l1 with
  | nil => simp
  | cons p1 ps1 ih1 =>
      rcases p1 with ⟨r, x, y⟩
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih1, hrow]

private lemma pair_len_le_two (i m : ℕ) : (pair i m).length ≤ 2 := by
  unfold pair; dsimp only; split_ifs <;> simp

private lemma pair_mem_norm_le_one (i m : ℕ) {p : ℕ × ℤ × ℤ} (hp : p ∈ pair i m) :
    |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| ≤ 1 := by
  unfold pair at hp; dsimp only at hp
  split_ifs at hp <;> simp at hp
  · subst hp; norm_num
  · rcases hp with rfl | rfl <;> norm_num
  · rcases hp with rfl | rfl <;> norm_num

private lemma abs_evalPairedLoop_le (f : ℤ → Bool → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ m im, |f m im| ≤ ε) (l1 l2 : List (ℕ × ℤ × ℤ))
    (h1 : ∀ p ∈ l1, |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| ≤ 1)
    (h2 : ∀ p ∈ l2, |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| ≤ 1) :
    |evalPairedLoop f l1 l2| ≤ (l1.length : ℝ) * (l2.length : ℝ) * ε := by
  have hrow : ∀ (r : ℕ) (x y : ℤ) (_hxy : |(x : ℝ)| + |(y : ℝ)| ≤ 1) (l : List (ℕ × ℤ × ℤ)),
      (∀ p ∈ l, |(p.2.1 : ℝ)| + |(p.2.2 : ℝ)| ≤ 1) →
      |(l.map fun ((s, a, b) : ℕ × ℤ × ℤ) =>
        ((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false +
        ((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true).sum| ≤ (l.length : ℝ) * ε := by
    intro r x y hxy l
    induction l with
    | nil => intro _; simp
    | cons p2 ps2 ih2 =>
        intro hl
        rcases p2 with ⟨s, a, b⟩
        have hab : |(a : ℝ)| + |(b : ℝ)| ≤ 1 := hl (s, a, b) (by simp)
        have hih2 := ih2 (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        have hc1 : |((x * a + y * b : ℤ) : ℝ)| ≤ |(x : ℝ)| * |(a : ℝ)| + |(y : ℝ)| * |(b : ℝ)| := by
          push_cast; simpa [abs_mul] using abs_add_le ((x : ℝ) * a) ((y : ℝ) * b)
        have hc2 : |((x * b - y * a : ℤ) : ℝ)| ≤ |(x : ℝ)| * |(b : ℝ)| + |(y : ℝ)| * |(a : ℝ)| := by
          push_cast; simpa [abs_mul] using abs_sub ((x : ℝ) * b) ((y : ℝ) * a)
        have hcsum : |((x * a + y * b : ℤ) : ℝ)| + |((x * b - y * a : ℤ) : ℝ)| ≤ 1 := by
          have hprod : (|(x : ℝ)| + |(y : ℝ)|) * (|(a : ℝ)| + |(b : ℝ)|) ≤ 1 * 1 :=
            mul_le_mul hxy hab (by positivity) zero_le_one
          linarith
        have hterm : |((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false +
            ((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true| ≤ ε := by
          calc |((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false +
                ((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true|
              ≤ |((x * a + y * b : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) false| +
                |((x * b - y * a : ℤ) : ℝ) * f ((s : ℤ) - (r : ℤ)) true| := abs_add_le _ _
            _ = |((x * a + y * b : ℤ) : ℝ)| * |f ((s : ℤ) - (r : ℤ)) false| +
                |((x * b - y * a : ℤ) : ℝ)| * |f ((s : ℤ) - (r : ℤ)) true| := by rw [abs_mul, abs_mul]
            _ ≤ |((x * a + y * b : ℤ) : ℝ)| * ε + |((x * b - y * a : ℤ) : ℝ)| * ε := by
                gcongr; exact hf _ _; exact hf _ _
            _ = (|((x * a + y * b : ℤ) : ℝ)| + |((x * b - y * a : ℤ) : ℝ)|) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hcsum hε
            _ = ε := one_mul ε
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ ε + (ps2.length : ℝ) * ε := add_le_add hterm hih2
          _ = ((ps2.length : ℝ) + 1) * ε := by ring
  unfold evalPairedLoop
  induction l1 with
  | nil => simp
  | cons p1 ps1 ih1 =>
      rcases p1 with ⟨r, x, y⟩
      have hxy : |(x : ℝ)| + |(y : ℝ)| ≤ 1 := h1 (r, x, y) (by simp)
      have hih := ih1 (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ (l2.length : ℝ) * ε + (ps1.length : ℝ) * (l2.length : ℝ) * ε :=
            add_le_add (hrow r x y hxy l2 h2) hih
        _ = ((ps1.length : ℝ) + 1) * (l2.length : ℝ) * ε := by ring

private lemma abs_evalPairedRaw_le (f : ℤ → Bool → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ m im, |f m im| ≤ ε) (n i j : ℕ) :
    |evalPairedRaw f n i j| ≤ 4 * ε := by
  unfold evalPairedRaw
  have h1 : ((pair i (n - 1)).length : ℝ) ≤ 2 := by exact_mod_cast pair_len_le_two i (n - 1)
  have h2 : ((pair j (n - 1)).length : ℝ) ≤ 2 := by exact_mod_cast pair_len_le_two j (n - 1)
  have hprod : ((pair i (n - 1)).length : ℝ) * ((pair j (n - 1)).length : ℝ) ≤ 2 * 2 :=
    mul_le_mul h1 h2 (by positivity) zero_le_two
  calc |evalPairedLoop f (pair i (n - 1)) (pair j (n - 1))|
      ≤ ((pair i (n - 1)).length : ℝ) * ((pair j (n - 1)).length : ℝ) * ε :=
        abs_evalPairedLoop_le f hε hf _ _ (fun _ hp => pair_mem_norm_le_one i (n - 1) hp)
          (fun _ hp => pair_mem_norm_le_one j (n - 1) hp)
    _ ≤ (2 * 2 : ℝ) * ε := mul_le_mul_of_nonneg_right hprod hε
    _ = 4 * ε := by ring

lemma sum_evalPairedEntry (func : ℤ → Bool → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedEntry func n i j) =
      (∑ i ∈ Finset.range n, u i ^ 2 * (1000000 : ℝ)) +
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw func n i j := by
  simp only [evalPairedEntry, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi'; exact absurd hi hi'

private lemma pairedEntry_nonneg_of_approx {f_exact f_round : ℤ → Bool → ℝ} {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε_bound : 4 * (n : ℝ) * ε ≤ 1000000)
    (hf_err : ∀ m im, |f_round m im - (LSCALE : ℝ) * f_exact m im| ≤ ε)
    (u : ℕ → ℝ)
    (hpsd : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f_exact n i j) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedEntry f_round n i j := by
  rw [sum_evalPairedEntry]
  let err : ℤ → Bool → ℝ := fun m im => f_round m im - (LSCALE : ℝ) * f_exact m im
  have hdecomp : ∀ i j, evalPairedRaw f_round n i j =
      (LSCALE : ℝ) * evalPairedRaw f_exact n i j + evalPairedRaw err n i j := by
    intro i j
    unfold evalPairedRaw
    have hfun : f_round = fun m im => (LSCALE : ℝ) * f_exact m im + err m im := by
      ext m im; simp [err]
    conv_lhs => rw [hfun]
    rw [evalPairedLoop_add, evalPairedLoop_const_mul]
  have hsum_eq : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f_round n i j) =
      (LSCALE : ℝ) * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f_exact n i j) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw err n i j) := by
    simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  have hL0 : (0 : ℝ) ≤ (LSCALE : ℝ) := by norm_num [LSCALE]
  have hmain : 0 ≤ (LSCALE : ℝ) *
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw f_exact n i j :=
    mul_nonneg hL0 hpsd
  have herr_abs : |∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw err n i j| ≤
      ∑ i ∈ Finset.range n, u i ^ 2 * (1000000 : ℝ) := by
    calc |∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * u j * evalPairedRaw err n i j|
        ≤ ∑ i ∈ Finset.range n, |∑ j ∈ Finset.range n, u i * u j * evalPairedRaw err n i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |u i * u j * evalPairedRaw err n i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((u i ^ 2 + u j ^ 2) / 2) * (4 * ε) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |u i| * |u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
            have := sq_nonneg (|u i| - |u j|)
            rw [sub_sq, sq_abs, sq_abs] at this; linarith
          have h2 : |evalPairedRaw err n i j| ≤ 4 * ε := abs_evalPairedRaw_le err hε hf_err n i j
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * (n : ℝ) * ε) * ∑ i ∈ Finset.range n, u i ^ 2 := by
          have hsplit : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((u i ^ 2 + u j ^ 2) / 2) * (4 * ε)) =
              (2 * ε) * ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i ^ 2) +
                         (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u j ^ 2)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsplit]
          have hA : (∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range n, u i ^ 2) =
              (n : ℝ) * ∑ i ∈ Finset.range n, u i ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          have hB : (∑ _i ∈ Finset.range n, ∑ j ∈ Finset.range n, u j ^ 2) =
              (n : ℝ) * ∑ j ∈ Finset.range n, u j ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hA, hB]; ring
      _ ≤ (1000000 : ℝ) * ∑ i ∈ Finset.range n, u i ^ 2 :=
          mul_le_mul_of_nonneg_right hε_bound (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ i ∈ Finset.range n, u i ^ 2 * (1000000 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  linarith [(abs_le.mp herr_abs).1, hmain]

private lemma integral_sin_half_eq_zero (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.sin (Real.pi * (m : ℝ) * t)) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun t => Real.sin (Real.pi * (m : ℝ) * t))
  have hneg' : (∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.sin (Real.pi * (m : ℝ) * (-t))) =
      -(∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.sin (Real.pi * (m : ℝ) * t)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext t; rw [mul_neg, Real.sin_neg]
  norm_num at hneg
  linarith

private noncomputable def remDensity (D : NormDensity) (t : ℝ) : ℝ :=
  (144 / 100 : ℝ) - conv D.h t

private lemma remDensity_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : 0 ≤ remDensity D t := by
  unfold remDensity; linarith [D.hΩ_bdd t ht, hΩ]

private lemma remDensity_intervalIntegrable (D : NormDensity) :
    IntervalIntegrable (remDensity D) volume (-1 / 2 : ℝ) (1 / 2) :=
  intervalIntegrable_const.sub (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable

private lemma integral_remDensity_cos_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), remDensity D t * Real.cos (Real.pi * (m : ℝ) * t)) =
      evalR_exact D m false := by
  have hpt : (fun t => remDensity D t * Real.cos (Real.pi * (m : ℝ) * t)) =
      fun t => (144 / 100 : ℝ) * Real.cos (Real.pi * (m : ℝ) * t) -
        conv D.h t * Real.cos (Real.pi * (m : ℝ) * t) := by
    ext t; unfold remDensity; ring
  rw [hpt, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable.mul_continuousOn
          (by fun_prop : Continuous _).continuousOn),
      intervalIntegral.integral_const_mul, integral_cos_half_eq_sincExact, integral_conv_cos_half]
  rfl

private lemma integral_remDensity_sin_half (D : NormDensity) (m : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), remDensity D t * Real.sin (Real.pi * (m : ℝ) * t)) =
      evalR_exact D m true := by
  have hpt : (fun t => remDensity D t * Real.sin (Real.pi * (m : ℝ) * t)) =
      fun t => (144 / 100 : ℝ) * Real.sin (Real.pi * (m : ℝ) * t) -
        conv D.h t * Real.sin (Real.pi * (m : ℝ) * t) := by
    ext t; unfold remDensity; ring
  rw [hpt, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable.mul_continuousOn
          (by fun_prop : Continuous _).continuousOn),
      intervalIntegral.integral_const_mul, integral_sin_half_eq_zero, integral_conv_sin_half]
  simp [evalR_exact]

private lemma evalR_round_err (D : NormDensity) (m : ℤ) (im : Bool) :
    |evalR_round D m im - (LSCALE : ℝ) * evalR_exact D m im| ≤ 1 := by
  cases im
  · simp only [evalR_round, evalR_exact, Bool.false_eq_true, ↓reduceIte]
    have hsub : (sincM m : ℝ) - (LSCALE : ℝ) * CHalf D m -
        (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m - CHalf D m) =
        (sincM m : ℝ) - (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) := by ring
    rw [hsub]; exact sincM_err m
  · simp only [evalR_round, evalR_exact, ↓reduceIte]
    have h0 : -(LSCALE : ℝ) * SHalf D m - (LSCALE : ℝ) * -SHalf D m = 0 := by ring
    rw [h0, abs_zero]; norm_num

theorem pairedEntry_R_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
      u i * u j * evalPairedEntry (evalR_round D) 20 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 1) (by norm_num) (by norm_num) (evalR_round_err D) u ?_
  exact pairedRaw_nonneg_of_density (fun _ ht => remDensity_nonneg D hΩ ht)
    (remDensity_intervalIntegrable D) (evalR_exact D)
    (integral_remDensity_cos_half D) (integral_remDensity_sin_half D) 20 u

theorem pairedToepR_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, u i ^ 2 * (1000000 : ℝ) +
      ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20, u i * u j *
        evalPairedRaw (fun m im =>
          if im then -(LSCALE : ℝ) * SHalf D m else (sincM m : ℝ) - (LSCALE : ℝ) * CHalf D m) 20 i j := by
  have hfun : (fun m im =>
      if im then -(LSCALE : ℝ) * SHalf D m else (sincM m : ℝ) - (LSCALE : ℝ) * CHalf D m) = evalR_round D := by
    ext m im; rfl
  rw [hfun, ← sum_evalPairedEntry]
  exact pairedEntry_R_nonneg D hΩ u

private lemma evalCosine_round_err (D : NormDensity) (m : ℤ) (im : Bool) :
    |evalCosine_round D m im - (LSCALE : ℝ) * evalCosine_exact D m im| ≤ 2 := by
  unfold evalCosine_round evalCosine_exact
  have hsub : evalR_round D (m + 1) im + evalR_round D (m - 1) im -
      (LSCALE : ℝ) * (evalR_exact D (m + 1) im + evalR_exact D (m - 1) im) =
      (evalR_round D (m + 1) im - (LSCALE : ℝ) * evalR_exact D (m + 1) im) +
      (evalR_round D (m - 1) im - (LSCALE : ℝ) * evalR_exact D (m - 1) im) := by ring
  rw [hsub]
  linarith [abs_add_le
    (evalR_round D (m + 1) im - (LSCALE : ℝ) * evalR_exact D (m + 1) im)
    (evalR_round D (m - 1) im - (LSCALE : ℝ) * evalR_exact D (m - 1) im),
    evalR_round_err D (m + 1) im, evalR_round_err D (m - 1) im]

theorem pairedEntry_Cos_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
      u i * u j * evalPairedEntry (evalCosine_round D) 19 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 2) (by norm_num) (by norm_num) (evalCosine_round_err D) u ?_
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

theorem pairedToepCos_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 19, u i ^ 2 * (1000000 : ℝ) +
      ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, u i * u j *
        evalPairedRaw (fun m im =>
          if im then -(LSCALE : ℝ) * (SHalf D (m + 1) + SHalf D (m - 1))
          else ((sincM (m + 1) + sincM (m - 1) : ℤ) : ℝ) -
            (LSCALE : ℝ) * (CHalf D (m + 1) + CHalf D (m - 1))) 19 i j := by
  have hfun : (fun m im =>
      if im then -(LSCALE : ℝ) * (SHalf D (m + 1) + SHalf D (m - 1))
      else ((sincM (m + 1) + sincM (m - 1) : ℤ) : ℝ) -
        (LSCALE : ℝ) * (CHalf D (m + 1) + CHalf D (m - 1))) = evalCosine_round D := by
    ext m im; cases im <;> simp [evalCosine_round, evalR_round] <;> ring
  rw [hfun, ← sum_evalPairedEntry]
  exact pairedEntry_Cos_nonneg D hΩ u

private lemma evalAuto_round_err (D : NormDensity) (m : ℤ) (im : Bool) :
    |evalAuto_round D m im - (LSCALE : ℝ) * evalAuto_exact D m im| ≤ 2 := by
  cases im
  · simp only [evalAuto_round, evalAuto_exact, Bool.false_eq_true, ↓reduceIte]
    have hsub : (LSCALE : ℝ) * VHalf D m + (sincMSq m : ℝ) + (sincM2Neg m : ℝ) * CHalf D m -
        (LSCALE : ℝ) * (VHalf D m + ((144 / 100 : ℝ) * sincExact m) ^ 2 -
          2 * ((144 / 100 : ℝ) * sincExact m) * CHalf D m) =
        ((sincMSq m : ℝ) - (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2) +
        ((sincM2Neg m : ℝ) - (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))) * CHalf D m := by ring
    rw [hsub]
    have h2 : |((sincM2Neg m : ℝ) - (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))) * CHalf D m| ≤ 1 := by
      rw [abs_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (sincM2Neg_err m) (abs_CHalf_le_one D m) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith [abs_add_le
      ((sincMSq m : ℝ) - (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m) ^ 2)
      (((sincM2Neg m : ℝ) - (-2 * (LSCALE : ℝ) * ((144 / 100 : ℝ) * sincExact m))) * CHalf D m),
      sincMSq_err m, h2]
  · simp only [evalAuto_round, evalAuto_exact, ↓reduceIte, mul_zero, sub_self, abs_zero]
    norm_num

theorem pairedEntry_Auto_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
      u i * u j * evalPairedEntry (evalAuto_round D) 20 i j := by
  refine pairedEntry_nonneg_of_approx (ε := 2) (by norm_num) (by norm_num) (evalAuto_round_err D) u ?_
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

theorem pairedToepAuto_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range 20, u i ^ 2 * (1000000 : ℝ) +
      ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20, u i * u j *
        evalPairedRaw (fun m im =>
          if im then 0
          else (LSCALE : ℝ) * VHalf D m + (sincMSq m : ℝ) + (sincM2Neg m : ℝ) * CHalf D m) 20 i j := by
  have hfun : (fun m im =>
      if im then 0
      else (LSCALE : ℝ) * VHalf D m + (sincMSq m : ℝ) + (sincM2Neg m : ℝ) * CHalf D m) = evalAuto_round D := by
    ext m im; rfl
  rw [hfun, ← sum_evalPairedEntry]
  exact pairedEntry_Auto_nonneg D hΩ u

end C1aLower.A1.M345
