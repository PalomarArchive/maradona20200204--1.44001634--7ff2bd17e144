module
public import C1aLowerBound.Extension.EdgeMinor
public import C1aLowerBound.Extension.EdgeIneq
public import C1aLowerBound.Extension.P2Bound

@[expose] public section

namespace C1aLower.A1.M345.Edge
open Real MeasureTheory C1aLower.A1.SineSDPMath
def Cap (ep : EndpointSpec) (r : Int) : Prop :=
  ∀ D : NormDensity, D.Ω ≤ 72000817/50000000 →
  (BSCALE2:ℝ)*(∑ i ∈ Finset.range ep.coeffs.length,
    ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i) ≤ r
lemma edge_signal (ep : EndpointSpec) (x : ℝ) :
    edgeValue ep x = signal ep.coeffs 0 (2*π*x) := by
  unfold edgeValue signal
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.zero_add,show 2*π*(i:ℝ)*x = i*(2*π*x) by ring]
lemma ray_cap (ep : EndpointSpec) (r : Int) (ρ A K : ℝ)
    (hr : 0 ≤ r) (hρ : 1 ≤ ρ) (ha : 0 < A) (hh : A^2 ≤ K)
    (hnum : (100000000:ℝ)^2*K*(158558/100000)^2*(72000817/50000000) ≤
      (r:ℝ)^2*(2*(31415926535/10^10)*ρ))
    (hp : ∀ x : ℝ, |x| ≤ 1/4 → ∀ t : ℝ, 0 ≤ t → t ≤ π/2 → cos (2*π*x) = sin t →
      edgeValue ep x ≤ A*exp (-ρ*t)) : Cap ep r := by
  intro D hΩ
  obtain ⟨hi,he⟩ := edge_integral D ep
  let F := fun x => edgeValue ep x / A
  have hi' : Integrable (fun x => F x * D.h x) := by
    simpa only [F,div_mul_eq_mul_div] using hi.div_const A
  have hpt (x : ℝ) (hx : |x| ≤ 1/4) : F x ≤ exp (-(2*π*ρ)*(1/4-|x|)) := by
    let t := π/2-2*π*|x|
    have ht : 0 ≤ t := by unfold t; nlinarith [pi_pos]
    have hu : t ≤ π/2 := by unfold t; nlinarith [mul_nonneg pi_pos.le (abs_nonneg x)]
    have hc : cos (2*π*x) = sin t := by
      unfold t
      rw [sin_pi_div_two_sub,← show |2*π*x| = 2*π*|x| by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)],cos_abs]
    unfold F
    rw [div_le_iff₀ ha,show -(2*π*ρ)*(1/4-|x|) = -ρ*t by unfold t;ring,mul_comm _ A]
    exact hp x hx t ht hu hc
  obtain ⟨b,hb,hb2,hle⟩ := real_ray D hρ F hi' hpt
  simp only [F,div_mul_eq_mul_div,integral_div,he] at hle
  have hle' := (div_le_iff₀ ha).mp hle
  have hrho : 0 < ρ := by linarith
  have hπ : (31415926535:ℝ)/10^10 ≤ π := by linarith [pi_gt_machin]
  have hK := (sq_nonneg A).trans hh
  have hsq : ((100000000:ℝ)*(b*A))^2 ≤ (r:ℝ)^2 := by
    rw [mul_pow,mul_pow,hb2]
    have hc : (100000000:ℝ)^2*(b^2*A^2) =
        ((100000000:ℝ)^2*A^2*(158558/100000)^2*D.Ω)/(2*π*ρ) := by rw [hb2]; ring
    rw [hb2] at hc
    rw [hc,div_le_iff₀ (by positivity)]
    have ho := D.Omega_ge_one
    calc
      _ ≤ (100000000:ℝ)^2*K*(158558/100000)^2*(72000817/50000000) := by gcongr <;> linarith
      _ ≤ _ := hnum.trans (by gcongr)
  have hr0 : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hbnd : (100000000:ℝ)*(b*A) ≤ r := by nlinarith only [hsq,hr0]
  norm_num only [BSCALE2,Int.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hle' (by norm_num : (0:ℝ) ≤ 100000000)).trans hbnd

lemma plain_cap (ep : EndpointSpec) (r : Int) (hchk : checkEndpointSpec ep = true)
    (hm : 1 ≤ ep.m) (hr : 0 ≤ r)
    (hn : (100000000:ℝ)^2*(100000000^2*(4*ep.m/(4*(ep.m:ℝ)-1)))*(158558/100000)^2*
      (72000817/50000000) ≤ (r:ℝ)^2*(2*(31415926535/10^10)*((ep.m:ℝ)+1/2))) :
    Cap ep r := by
  have h : (1:ℝ) ≤ ep.m := by exact_mod_cast hm
  have hpos : (0:ℝ) < ep.m := by linarith
  refine ray_cap ep r ((ep.m:ℝ)+1/2) (100000000*exp (1/(8*(ep.m:ℝ)))) _ hr
    (by linarith) (by positivity) ?_ hn ?_
  · rw [mul_pow,← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (↑(2:Nat):ℝ)*(1/(8*(ep.m:ℝ))) = 1/(4*(ep.m:ℝ)) by push_cast;ring]
    have hs := add_one_le_exp (-(1/(4*(ep.m:ℝ))))
    rw [exp_neg] at hs
    have hd : 0 < 4*(ep.m:ℝ)-1 := by linarith
    rw [le_div_iff₀ hd]
    have ha := mul_le_mul_of_nonneg_right hs (exp_pos (1/(4*(ep.m:ℝ)))).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at ha
    field_simp at ha
    linarith
  · intro x hx t ht hu hc
    apply (edge_minor hchk hx).trans
    rw [hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (base_decay ht hu hm) (by norm_num)
lemma special_cap (ep : EndpointSpec) (r : Int) (v a : Nat)
    (hchk : checkEndpointSpec ep = true) (hr : 0 ≤ r) (ha : 100000 ≤ a)
    (hv : v*33 < 64*1000*256) (hρ : 1 ≤ (v:ℝ)/1000)
    (hs : (v:ℝ)/1000 ≤ 1062/1000*ep.m)
    (hn : (100000000:ℝ)^2*(1000*(a:ℝ))^2*(158558/100000)^2*(72000817/50000000) ≤
      (r:ℝ)^2*(2*(31415926535/10^10)*((v:ℝ)/1000)))
    (cert : ∀ x : ℝ, 0 ≤ x → x < 1/8 → 0 ≤ ev x (diff ep.coeffs v a)) : Cap ep r := by
  have hA : (100000:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (0:ℝ) < a := by linarith
  refine ray_cap ep r ((v:ℝ)/1000) (1000*(a:ℝ)) _ hr hρ (by positivity) le_rfl hn ?_
  intro x hx t ht hu hc
  by_cases h : sin t < 1/8
  · rw [edge_signal]
    exact near_decay _ v a hv cert _ t ht hu hc h
  apply (edge_minor hchk hx).trans
  rw [hc]
  apply mul_le_mul (by linarith : (100000000:ℝ) ≤ 1000*a) _ (pow_nonneg (sub_nonneg.mpr (sin_le_one _)) _) (by positivity)
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (sin_le_one _)) (decay ht hu) ep.m).trans
  rw [← exp_nat_mul,exp_le_exp]
  exact far_decay (le_of_not_gt h) hu ht (by positivity) hs
end C1aLower.A1.M345.Edge
