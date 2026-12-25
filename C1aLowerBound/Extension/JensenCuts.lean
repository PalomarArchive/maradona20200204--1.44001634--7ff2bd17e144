module
public import C1aLowerBound.Extension.Diagonal

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Real MeasureTheory C1aLower.A1.SineSDPMath
variable (D : NormDensity)
lemma affine_pos (k : ℕ) (f : ℝ → ℝ) (h : Integrable (fun x => D.h x * f x)) (c d e : ℝ)
    (hp : ∀ x, |x| ≤ 1/4 → 0 ≤ c + d * cos (2*π*(2*k:ℕ)*x) + e * f x) :
    0 ≤ c + d*aMom D.h (2*k) + e * (∫ x, D.h x * f x) := by
  have ht : 0 ≤ ∫ x, c*D.h x + d*(D.h x*cos (2*π*(2*k:ℕ)*x)) + e*(D.h x*f x) := by
    refine integral_nonneg (fun x => ?_)
    change (0:ℝ) ≤ _
    by_cases hx : |x| ≤ 1/4
    · linarith only [mul_nonneg (D.hh0 x) (hp x hx)]
    · simp [D.hh_supp x (lt_of_not_ge hx)]
  have hi : Integrable (fun x => c*D.h x + d*(D.h x*cos (2*π*(2*k:ℕ)*x))) :=
    (D.hh_int.const_mul _).add ((D.h_mul_cos_integrable _).const_mul _)
  rw [integral_add hi (h.const_mul _),
      integral_add (D.hh_int.const_mul _) ((D.h_mul_cos_integrable _).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,D.hh_one,mul_one] at ht
  exact ht
lemma cos_cut (k : ℕ) : 0 ≤ 1 + aMom D.h (2*k) - 2*aMom D.h k ^ 2 := by
  have h := affine_pos D k _ (D.h_mul_cos_integrable k) (1+2*aMom D.h k^2) 1 (-4*aMom D.h k) (by
    intro x _
    rw [show 2*π*(2*k:ℕ)*x = 2*(2*π*k*x) by push_cast; ring,cos_two_mul]
    nlinarith [sq_nonneg (cos (2*π*k*x)-aMom D.h k)])
  unfold aMom at *
  linarith
lemma sin_cut (k : ℕ) : 0 ≤ 1 - aMom D.h (2*k) - 2*bMom D.h k ^ 2 := by
  have h := affine_pos D k _ (D.h_mul_sin_integrable k) (1+2*bMom D.h k^2) (-1) (-4*bMom D.h k) (by
    intro x _
    rw [show 2*π*(2*k:ℕ)*x = 2*(2*π*k*x) by push_cast; ring,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (2*π*k*x),sq_nonneg (sin (2*π*k*x)-bMom D.h k)])
  unfold aMom bMom at *
  linarith
lemma first_cut : 0 ≤ 2*aMom D.h 1 - 1 - aMom D.h 2 := by
  have h := affine_pos D 1 _ (D.h_mul_cos_integrable 1) (-1) (-1) 2 (by
    intro x hx
    have hc : 0 ≤ cos (2*π*x) := by
      apply cos_nonneg_of_mem_Icc
      obtain ⟨hl,hr⟩ := abs_le.mp hx
      constructor <;> nlinarith [pi_pos]
    rw [show 2*π*(2*1:ℕ)*x = 2*(2*π*x) by push_cast; ring,cos_two_mul]
    simp only [Nat.cast_one,mul_one]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr (cos_le_one (2*π*x)))])
  change 0 ≤ -1 + -1 * aMom D.h 2 + 2 * aMom D.h 1 at h
  unfold aMom at *
  linarith
#print axioms first_cut
#print axioms cos_cut
#print axioms sin_cut
end C1aLower.A1.M345.Loss


