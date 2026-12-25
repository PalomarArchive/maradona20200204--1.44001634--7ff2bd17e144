module
public import C1aLowerBound.Extension.P2Bound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Real MeasureTheory C1aLower.A1.SineSDPMath
noncomputable section
def clip (x : ℝ) := max (cos x + 1/2) 0
lemma clip_cont : Continuous clip := by unfold clip; fun_prop
lemma clip_integral :
    (∫ x in -(2*π/3)..-(2*π/3)+2*π, clip x) = Real.sqrt 3 + 2*π/3 := by
  have hp := Real.pi_pos
  have hc : cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
  have hs : sin (2*π/3) = Real.sqrt 3/2 := by
    rw [show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin_pi_div_three]
  have h₁ : (∫ x in -(2*π/3)..2*π/3, clip x) =
      ∫ x in -(2*π/3)..2*π/3, cos x + 1/2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith)]
    intro x hx
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith : 2*π/3 ≤ π)
      (abs_le.mpr hx)
    rw [cos_abs,hc] at h
    exact max_eq_left (by linarith)
  have h₂ : (∫ x in 2*π/3..-(2*π/3)+2*π, clip x) =
      ∫ _x in 2*π/3..-(2*π/3)+2*π, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith)]
    intro x hx
    obtain ⟨hl,hr⟩ := hx
    apply max_eq_right
    by_cases h : x ≤ π
    · linarith [cos_le_cos_of_nonneg_of_le_pi (by positivity) h hl]
    · have ha := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2*π/3)
        (by linarith : 2*π-x ≤ π) (by linarith)
      rw [cos_two_pi_sub] at ha
      linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (clip_cont.intervalIntegrable _ (2*π/3)) (clip_cont.intervalIntegrable _ _),h₁,h₂,
    intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _) intervalIntegrable_const,
    integral_cos,sin_neg,hs,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring
lemma clip_scale (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    (∫ x in (-1/2:ℝ)..1/2, clip (2*π*k*x-t)) = (Real.sqrt 3 + 2*π/3)/(2*π) := by
  have hp : Function.Periodic clip (2*π) := by
    intro x; simp [clip,cos_add_two_pi]
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let a := 2*π*k*(-1/2)-t
  rw [intervalIntegral.integral_comp_mul_left (fun x => clip (x-t)) (show 2*π*k ≠ 0 by positivity),
    intervalIntegral.integral_comp_sub_right,
    show 2*π*k*(1/2)-t = a + (k:ℤ) • (2*π) by unfold a; simp [zsmul_eq_mul]; ring,
    hp.intervalIntegral_add_zsmul_eq _ a (fun _ _ => clip_cont.intervalIntegrable _ _),
    hp.intervalIntegral_add_eq a (-(2*π/3)),clip_integral,smul_eq_mul,zsmul_eq_mul]
  push_cast
  field_simp
#print axioms clip_scale
end
end C1aLower.A1.M345.Loss
