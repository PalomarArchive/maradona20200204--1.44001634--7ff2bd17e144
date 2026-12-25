module
public import C1aLowerBound.Extension.EdgePoly

@[expose] public section

namespace C1aLower.A1.M345.Edge
open Real Finset
lemma near_decay (p : P) (v a : Nat) (hv : v*33 < 64*1000*256)
    (cert : ∀ x : ℝ, 0 ≤ x → x < 1/8 → 0 ≤ ev x (diff p v a))
    (θ t : ℝ) (ht : 0 ≤ t) (hu : t ≤ π/2) (he : cos θ = sin t) (hl : sin t < 1/8) :
    signal p 0 θ ≤ (1000:ℝ)*a*exp (-((v:ℝ)/1000)*t) := by
  have hx := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have h := cert (cos θ) (by rw [he]; exact hx) (by rw [he]; exact hl)
  have hc := cheb_eq θ p 0 [1] [0,1] (by simp [ev]) (by simp [ev])
  rw [diff,eva,evs,evs,evp,hc,ev32,ev32] at h
  simp only [ev,he,Int.cast_zero,Int.cast_one,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat] at h
  let z := (v:ℝ)*(sin t+(sin t)^3/4)/64000
  have hz : 0 ≤ z := by unfold z; positivity
  have hp : 0 < 256000*(1+z) := by positivity
  have hn : signal p 0 θ ≤ 1000*(a:ℝ)*((1-z)/(1+z))^32 := by
    rw [show (1-z)/(1+z) = (256000*(1-z))/(256000*(1+z)) by field_simp,
        div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _)]
    rw [show 256000*(1+z) = 256000+sin t*(4*(v:ℝ)+sin t*(0+sin t*((v:ℝ)+sin t*0))) by unfold z;ring,
        show 256000*(1-z) = 256000+sin t*(-(4*(v:ℝ))+sin t*(0+sin t*(-(v:ℝ)+sin t*0))) by unfold z;ring]
    -- Keep both 32nd powers intact: the certificate is already RHS - LHS ≥ 0.
    simp only [neg_mul, one_mul, ← sub_eq_add_neg] at h
    exact sub_nonneg.mp h
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : z ≤ 1 := by
    have hh : sin t + sin t^3/4 ≤ 33/256 := by
      linarith only [hl, pow_le_pow_left₀ hx hl.le 3]
    have hb : (v:ℝ)*33 < 64*1000*256 := by exact_mod_cast hv
    unfold z
    linarith only [hb, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) v)]
  · apply (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h1) (by positivity)) (pade hz) 32).trans
    rw [← exp_nat_mul,exp_le_exp]
    unfold z
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (near_angle ht hu hl.le) (Nat.cast_nonneg (α := ℝ) v)]
end C1aLower.A1.M345.Edge
