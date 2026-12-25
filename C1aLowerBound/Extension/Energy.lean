/- Adapted from Pavel Akhtyamov, M345SoundToep.lean (484d092), Apache-2.0.
   Generalized to real coefficients for matrix factors. -/
module
public import C1aLowerBound.Extension.ToepLoss

@[expose] public section

namespace C1aLower.A1.M345
open MeasureTheory Set Real Finset C1aLower.A1.SineSDPMath
open C1aLower.A1.SineSDPMath.NormDensity
noncomputable section

def reS (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (a j * Real.cos (2 * Real.pi * j * x) - b j * Real.sin (2 * Real.pi * j * x))
def imS (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (a j * Real.sin (2 * Real.pi * j * x) + b j * Real.cos (2 * Real.pi * j * x))

lemma orth (p q : ℕ) (A B : ℝ) :
    (∫ x in (-1/2 : ℝ)..(1/2), A * Real.cos (2 * Real.pi * ((q : ℝ) - p) * x) +
      B * (-Real.sin (2 * Real.pi * ((q : ℝ) - p) * x))) = if q = p then A else 0 := by
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous _).intervalIntegrable _ _)
    (by exact (by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
  rcases lt_trichotomy p q with h|h|h
  · rw [← Nat.cast_sub h.le, integral_cos_Icc_zero (Nat.sub_pos_of_lt h), integral_sin_Icc_zero]
    simp [h.ne']
  · subst q; simp; norm_num
  · rw [show (q : ℝ) - p = -((p-q : ℕ) : ℝ) by rw [Nat.cast_sub h.le]; ring]
    simp only [mul_neg,neg_mul,Real.cos_neg,Real.sin_neg,intervalIntegral.integral_neg,
      integral_cos_Icc_zero (Nat.sub_pos_of_lt h),integral_sin_Icc_zero]
    simp [h.ne]

theorem energy (a b : ℕ → ℝ) (n : ℕ) :
    (∫ x in (-1/2 : ℝ)..(1/2), reS a b n x ^ 2 + imS a b n x ^ 2) =
      ∑ i ∈ range n, (a i ^ 2 + b i ^ 2) := by
  let F := fun (p q : ℕ) (x : ℝ) =>
    (a p*a q+b p*b q)*Real.cos (2*Real.pi*((q : ℝ)-p)*x) +
    (a p*b q-b p*a q)*(-Real.sin (2*Real.pi*((q : ℝ)-p)*x))
  have expan : ∀ x, reS a b n x ^ 2 + imS a b n x ^ 2 =
      ∑ p ∈ range n, ∑ q ∈ range n, F p q x := by
    intro x
    simp only [pow_two,reS,imS,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    unfold F
    rw [show 2*Real.pi*((q : ℝ)-p)*x = 2*Real.pi*q*x-2*Real.pi*p*x by ring,
        Real.cos_sub,Real.sin_sub]
    ring
  simp_rw [expan]
  have hc (p q : ℕ) : Continuous (F p q) := by unfold F; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun p _ => (continuous_finsetSum _ fun q _ => hc p q).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hc p q).intervalIntegrable _ _)]
  unfold F
  simp only [orth]
  simp [hp,pow_two]

abbrev Rows := List (Nat × List Int × List Int)
def coeff (D : NormDensity) (im : Bool) (j : ℕ) : Rows → ℝ
  | [] => 0
  | (f,r,i)::zs => facVal D f * ((if im then i else r).getD j 0 : ℝ) + coeff D im j zs

lemma matrix_series (D : NormDensity) (n : ℕ) (x : ℝ) (z : Rows) :
    matPolyRe D n x z = reS (fun j => coeff D false j z) (fun j => coeff D true j z) n x ∧
    matPolyIm D n x z = imS (fun j => coeff D false j z) (fun j => coeff D true j z) n x := by
  induction z with
  | nil => simp [matPolyRe,matPolyIm,reS,imS,coeff]
  | cons row zs ih =>
    rcases row with ⟨f,r,i⟩
    rw [matPolyRe,matPolyIm,ih.1,ih.2]
    simp only [reS,imS,coeff,poly1DRe,poly1DIm,Bool.false_eq_true,↓reduceIte,
      Finset.mul_sum,← Finset.sum_add_distrib]
    constructor <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring

theorem matrix_energy (D : NormDensity) (n : ℕ) (z : Rows) :
    (∫ x in (-1/2 : ℝ)..(1/2), matPolyRe D n x z ^ 2 + matPolyIm D n x z ^ 2) =
      ∑ j ∈ range n, (coeff D false j z ^ 2 + coeff D true j z ^ 2) := by
  simp_rw [fun x => (matrix_series D n x z).1, fun x => (matrix_series D n x z).2]
  exact energy _ _ _

theorem vector_energy (r i : List Int) (n : ℕ) :
    (∫ x in (-1/2 : ℝ)..(1/2), poly1DRe r i n x ^ 2 + poly1DIm r i n x ^ 2) =
      ∑ j ∈ range n, ((r.getD j 0 : ℝ)^2 + (i.getD j 0 : ℝ)^2) :=
  energy (fun j => (r.getD j 0 : ℝ)) (fun j => (i.getD j 0 : ℝ)) n

#print axioms vector_energy
#print axioms matrix_energy
lemma emitToepWeighted_autocorr_finite {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {blk : Nat} (hblk : blk ≤ 2) {wTerms : List (Nat × Nat × Int)} {mult : Int}
    (hwNN : 0 ≤ (mult : ℝ) * evalWTerms D wTerms)
    {reV imV : List Int} (hEq : reV.length = imV.length)
    (hbd : if blk == 1 then reV.length ≤ 208 else reV.length ≤ 209)
    (hwValid : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
      ((if blk == 1 then reV.length ≤ 21 else reV.length ≤ 22) ∧
       ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true))
    {st : Acc} (hwf : st.WF) :
    (emitToepWeighted st blk (autocorr reV imV) wTerms mult).WF ∧
    evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitToepWeighted st blk (autocorr reV imV) wTerms mult) +
      (mult : ℝ) * evalWTerms D wTerms * (charge blk * (∑ j ∈ range reV.length, ((reV.getD j 0 : ℝ)^2 + (imV.getD j 0 : ℝ)^2))) := by
  have h := emitToepWeighted_autocorr_loss hΩ hblk hwNN hEq hbd hwValid hwf
  rw [vector_energy] at h
  exact h
#print axioms emitToepWeighted_autocorr_finite
lemma emitMatToepOne_finite {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) {mult : Int} (hmult : 0 ≤ mult)
    {z : List (Nat × List Int × List Int)}
    (hz : ∀ t ∈ z, smallFac t.1 = true ∧ t.2.1.length = n ∧ t.2.2.length = n)
    {st : Acc} (hwf : st.WF) :
    (emitMatToepOne blk mult z st).WF ∧
    evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitMatToepOne blk mult z st) +
      (mult : ℝ) * (charge blk * (∑ j ∈ range n, (coeff D false j z ^ 2 + coeff D true j z ^ 2))) := by
  have h := emitMatToepOne_loss hΩ hblk hn hmult hz hwf
  rw [matrix_energy] at h
  exact h
#print axioms emitMatToepOne_finite
end
end C1aLower.A1.M345
namespace C1aLower.A1.M345
open C1aLower.A1.SineSDPMath
noncomputable section
abbrev FactorRow := Nat × List Int × List Int

def pairCost (D : NormDensity) (j : ℕ) (a b : FactorRow) : ℝ :=
  facVal D a.1 * facVal D b.1 *
    ((a.2.1.getD j 0 : ℝ) * (b.2.1.getD j 0 : ℝ) +
     (a.2.2.getD j 0 : ℝ) * (b.2.2.getD j 0 : ℝ))

lemma row_sum (D : NormDensity) (j : ℕ) (a : FactorRow) (z : Rows) :
    (z.map (pairCost D j a)).sum =
      facVal D a.1 * ((a.2.1.getD j 0 : ℝ) * coeff D false j z +
        (a.2.2.getD j 0 : ℝ) * coeff D true j z) := by
  induction z with
  | nil => simp [coeff]
  | cons b bs ih =>
    rcases b with ⟨f,r,i⟩
    rw [List.map_cons,List.sum_cons,ih]
    simp [pairCost,coeff]
    ring

lemma ordered_pairs (D : NormDensity) (j : ℕ) (y z : Rows) :
    (y.map fun a => (z.map (pairCost D j a)).sum).sum =
      coeff D false j y * coeff D false j z + coeff D true j y * coeff D true j z := by
  induction y with
  | nil => simp [coeff]
  | cons a ys ih =>
    rcases a with ⟨f,r,i⟩
    rw [List.map_cons,List.sum_cons,ih,row_sum]
    simp [coeff]
    ring

theorem matrix_energy_pairs (D : NormDensity) (n : ℕ) (z : Rows) :
    (∫ x in (-1/2 : ℝ)..(1/2), matPolyRe D n x z ^ 2 + matPolyIm D n x z ^ 2) =
      ∑ j ∈ Finset.range n, (z.map fun a => (z.map (pairCost D j a)).sum).sum := by
  rw [matrix_energy]
  simp only [ordered_pairs,pow_two]
#print axioms matrix_energy_pairs
end
end C1aLower.A1.M345
