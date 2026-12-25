module
public import C1aLowerBound.Extension.RealRay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace C1aLower.A1.M345.Edge
open Real Set
lemma decay {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    1 - sin t ≤ exp (-(t+t^2/2)) := by
  let g := fun u : ℝ => exp (u+u^2/2)*(1-sin u)
  have hd (u : ℝ) : HasDerivAt g (exp (u+u^2/2)*((1+u)*(1-sin u)-cos u)) u := by
    have a := ((hasDerivAt_id' u).add (((hasDerivAt_id' u).pow 2).div_const 2)).exp
    convert a.mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_sin u)) using 1 <;> simp [g] <;> ring
  have ha : AntitoneOn g (Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold g; fun_prop)
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have hc := cos_pos_of_mem_Ioo (x := u) ⟨by linarith [hu.1,pi_pos],hu.2⟩
    have he := le_tan hu.1.le hu.2
    rw [tan_eq_sin_div_cos,le_div_iff₀ hc] at he
    have hh := mul_le_mul_of_nonneg_right (show (1+u)*cos u ≤ 1+sin u by linarith [cos_le_one u])
      (sub_nonneg.mpr (sin_le_one u))
    apply le_of_mul_le_mul_right _ hc
    nlinarith [sin_sq_add_cos_sq u]
  have h := ha (show (0:ℝ) ∈ Icc 0 (π/2) from ⟨le_rfl,by positivity⟩) ⟨ht,ht'⟩ ht
  simp only [g] at h
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  simpa using h
lemma pade {z : ℝ} (hz : 0 ≤ z) :
    (1-z)/(1+z) ≤ exp (-2*z) := by
  let f := fun x : ℝ => exp (2*x)*(1-x)-(1+x)
  have hd (x : ℝ) : HasDerivAt f (exp (2*x)*(1-2*x)-1) x := by
    have a := ((hasDerivAt_id' x).const_mul 2).exp
    convert (a.mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))).sub
      ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)) using 1 <;> simp [f] <;> ring
  have ha : AntitoneOn f (Icc 0 z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold f; fun_prop)
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    intro x _
    rw [(hd x).deriv]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*x))) (exp_pos (2*x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    linarith
  have h := ha (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  simp [f] at h
  rw [neg_mul,exp_neg,← one_div,div_le_div_iff₀ (by positivity) (exp_pos _)]
  linarith
lemma near_angle {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) (hx : sin t ≤ 1/8) :
    t ≤ sin t + sin t^3/4 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have h1 : t ≤ 1/4 := by
    by_contra! h
    have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht' h.le
    linarith [sin_ge_sub_cube (show (0:ℝ) ≤ 1/4 by norm_num)]
  have h2 : t ≤ 11/10*sin t := by
    nlinarith [sin_ge_sub_cube ht,mul_nonneg ht (show 0 ≤ 1/16-t^2 by nlinarith)]
  have h3 := pow_le_pow_left₀ ht h2 3
  linarith [sin_ge_sub_cube ht,pow_nonneg hs 3]
lemma base_decay {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) {m : Nat} (hm : 1 ≤ m) :
    (1-sin t)^m ≤ exp (1/(8*(m:ℝ))) * exp (-((m:ℝ)+1/2)*t) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (sin_le_one _)) (decay ht ht') m).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (2*(m:ℝ)*t-1)]
lemma far_decay {t : ℝ} (ht : 1/8 ≤ sin t) (ht' : t ≤ π/2) (h0 : 0 ≤ t)
    {m r : ℝ} (hm : 0 ≤ m) (hr : r ≤ 1062/1000*m) :
    m * (-(t+t^2/2)) ≤ -r*t := by
  have hl : 1/8 ≤ t := ht.trans (sin_le h0)
  nlinarith [mul_le_mul_of_nonneg_right hr h0,
    mul_nonneg (mul_nonneg hm h0) (sub_nonneg.mpr hl)]
#print axioms base_decay
#print axioms pade
end C1aLower.A1.M345.Edge

