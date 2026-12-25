module
public import C1aLowerBound.Extension.Clip

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Real MeasureTheory C1aLower.A1.SineSDPMath
lemma phase_bound (D : NormDensity) (hΩ : D.Ω ≤ 72000817/50000000)
    (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    (aMom D.h k ^ 2 - bMom D.h k ^ 2) * cos t +
    (2 * aMom D.h k * bMom D.h k) * sin t ≤ 3844/10000 := by
  let f := fun x : ℝ => 2*π*k*x
  let g := conv D.h
  have hc : Continuous (fun x => clip (f x - t)) := clip_cont.comp (by unfold f; fun_prop)
  have hg : IntervalIntegrable g volume (-1/2:ℝ) (1/2) :=
    (conv_integrable D.hh_meas D.hh0 D.hh_int).intervalIntegrable
  have hi := D.conv_mul_cont_intervalIntegrable (φ := fun x => cos (f x)) (by unfold f; fun_prop)
  have hj := D.conv_mul_cont_intervalIntegrable (φ := fun x => sin (f x)) (by unfold f; fun_prop)
  have hb : (∫ x in (-1/2:ℝ)..1/2, g x * cos (f x) * cos t +
      g x * sin (f x) * sin t + g x * (1/2)) ≤
      ∫ x in (-1/2:ℝ)..1/2, (72000817/50000000:ℝ)*clip (f x-t) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hi.mul_const _).add (hj.mul_const _)).add (hg.mul_const _))
      ((hc.intervalIntegrable _ _).const_mul _) ?_
    intro x hx
    have h₀ : 0 ≤ g x := conv_nonneg D.hh0 x
    have h₁ : g x ≤ 72000817/50000000 := (D.hΩ_bdd x hx).trans hΩ
    have ha := mul_le_mul_of_nonneg_left (le_max_left (cos (f x-t)+1/2) (0:ℝ)) h₀
    have he := ha.trans (mul_le_mul_of_nonneg_right h₁ (le_max_right _ _))
    rw [cos_sub] at he
    unfold clip
    rw [cos_sub]
    linarith only [he]
  unfold f g at hb
  rw [intervalIntegral.integral_add ((hi.mul_const _).add (hj.mul_const _)) (hg.mul_const _),
      intervalIntegral.integral_add (hi.mul_const _) (hj.mul_const _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      D.integral_conv_cos_eq,D.integral_conv_sin_eq,D.integral_conv_Icc_eq_one,
      intervalIntegral.integral_const_mul,clip_scale k hk] at hb
  have hz : (Real.sqrt 3 + 2*π/3)/(2*π) ≤ 613/1000 := by
    rw [div_le_iff₀ (by positivity)]
    have hs : Real.sqrt 3 ≤ 174/100 := by
      rw [Real.sqrt_le_iff]; norm_num
    linarith [pi_gt_machin]
  linarith only [hb,hz]
lemma amplitude (D : NormDensity) (hΩ : D.Ω ≤ 72000817/50000000) (k : ℕ) (hk : 1 ≤ k) :
    aMom D.h k ^ 2 + bMom D.h k ^ 2 ≤ 3844/10000 := by
  let a := aMom D.h k
  let b := bMom D.h k
  let z : ℂ := ⟨a^2-b^2,2*a*b⟩
  have hn : ‖z‖ = a^2+b^2 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt ((a^2-b^2)*(a^2-b^2)+2*a*b*(2*a*b)) = _
    rw [show (a^2-b^2)*(a^2-b^2)+2*a*b*(2*a*b)=(a^2+b^2)^2 by ring,
        Real.sqrt_sq (by positivity)]
  change a^2+b^2 ≤ _
  by_cases h : z = 0
  · rw [← hn,h,norm_zero]; norm_num
  have hp : 0 < a^2+b^2 := hn ▸ norm_pos_iff.mpr h
  have ht := phase_bound D hΩ k hk z.arg
  rw [Complex.cos_arg h,Complex.sin_arg,hn] at ht
  change (a^2-b^2)*((a^2-b^2)/(a^2+b^2)) + 2*a*b*(2*a*b/(a^2+b^2)) ≤ _ at ht
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,show (a^2-b^2)*(a^2-b^2)+2*a*b*(2*a*b)=(a^2+b^2)^2 by ring,
      pow_two (a^2+b^2),mul_div_cancel_right₀ _ hp.ne'] at ht
  exact ht
#print axioms amplitude
end C1aLower.A1.M345.Loss
