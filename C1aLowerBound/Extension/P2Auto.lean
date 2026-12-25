module
public import C1aLowerBound.Extension.P2Positive
@[expose] public section
namespace C1aLower.A1.M345.Perturbed
open Finset C1aLower.A1.SineSDPMath
noncomputable section
lemma delta_pair (i j : ℕ) (hi : i < 20) (hj : j < 20) :
    evalPairedRaw (realK spike) 20 i j = if i = j then 2 else 0 := by
  simp only [evalPairedRaw,pair,show 20-1 = (19 : ℕ) by decide,beq_iff_eq]
  split_ifs <;> try omega
  all_goals
    norm_num [evalPairedLoop,realK,spike,sub_eq_zero]
    <;> split_ifs <;> first | omega | norm_num
lemma delta_form (u : ℕ → ℝ) : rawF u (realK spike) = 2 * ∑ i ∈ range 20, u i ^ 2 := by
  rw [rawF,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [delta_pair _ _ (mem_range.mp hi) (mem_range.mp hi),ite_eq_left rfl]; ring
  · intro j hj hji
    rw [delta_pair _ _ (mem_range.mp hi) (mem_range.mp hj),ite_eq_right (Ne.symm hji),mul_zero]
def unitCost : ℝ := (LSCALE : ℝ) * (817/50000000)
lemma auto_bound (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (u : ℕ → ℝ) :
    form (shifted D 2) 20 u - form (toepFunc D 2) 20 u ≤
      unitCost * (4 * ∑ i ∈ range 20, u i ^ 2) := by
  let A := realK fun m => evalR_exact D m false * (2 * spike m - sincExact m)
  let B := realK fun m => sincExact m * sincExact m
  have hA : 0 ≤ rawF u A := comp_pos u D hΩ
  have hB : 0 ≤ rawF u B := sinc_sq u
  have he : shifted D 2 = fun m b => toepFunc D 2 m b +
      unitCost * ((4*(72000817/50000000-1)) * realK spike m b +
        ((-2) * A m b + (-(817/50000000)) * B m b)) := by
    funext m b
    cases b <;> by_cases h : m = 0 <;>
      simp [h,shifted,newAuto,evalAuto_exact,C1aLower.A1.M345.evalAuto_exact,toepFunc,
        A,B,evalR_exact,realK,spike,unitCost,CHalf_zero] <;>
      (try simp only [show sincExact 0 = 1 by simp [sincExact]]) <;> ring
  unfold form
  rw [sum_evalPairedEntry,sum_evalPairedEntry]
  change _ + rawF u (shifted D 2) - (_ + rawF u (toepFunc D 2)) ≤ _
  rw [he,plusF,timesF,plusF,timesF,plusF,timesF,timesF,delta_form]
  have hu : 0 ≤ ∑ i ∈ range 20, u i ^ 2 := by positivity
  norm_num [unitCost,LSCALE]
  linarith only [hu,hA,hB]
#print axioms auto_bound
end
end C1aLower.A1.M345.Perturbed
