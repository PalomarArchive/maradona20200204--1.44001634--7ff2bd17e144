module
public import C1aLowerBound.Extension.GramExact
public import C1aLowerBound.A1.Cert1440.Leaf006_P0

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
noncomputable section

def increment : ℝ := 817 / 50000000
def regScale : ℝ := 200 * 10^26

-- The numerator of the correction at scale 10^26.
def rowCorr (q : ℝ) (u : Int) : ℝ :=
  1634 * (u : ℝ)^2 - 2 * 10^8 * u * q

lemma rowPaid (q : ℝ) (u : Int) :
    -(M200S2 : ℝ) * q^2 ≤ 200 * increment * rowCorr q u := by
  have h := sq_nonneg (q - increment * (u : ℝ))
  norm_num [M200S2, BSCALE2, rowCorr, increment] at h ⊢
  linarith only [h]

def blockCorr (D : NormDensity) (x : GCols) (us : List Int) : ℝ :=
  ∑ r ∈ range (x.headD (0,0,[])).2.2.length, rowCorr (gramRowSum D r x) (us.getD r 0)

lemma blockPaid (D : NormDensity) (x : GCols) (us : List Int) :
    -gramValue D x ≤ 200 * increment * blockCorr D x us := by
  unfold gramValue blockCorr
  rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
  exact sum_le_sum fun r _ => rowPaid _ _

def shardCorr (D : NormDensity) : List GCols → List (List Int) → ℝ
  | [], _ => 0
  | x::xs, us => blockCorr D x (us.headD []) + shardCorr D xs us.tail

lemma shardPaid (D : NormDensity) (xs : List GCols) (us : List (List Int)) :
    -(xs.map (gramValue D)).sum ≤ 200 * increment * shardCorr D xs us := by
  induction xs generalizing us with
  | nil => simp [shardCorr]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,shardCorr,mul_add,neg_add]
    exact add_le_add (blockPaid D x _) (ih _)

theorem checkPartEqB_witness {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hb : bb.holdsB D) {c : M345Cert} {neg : BucketsAcc}
    (chk : checkPartEqB bb c neg = true) (us : List (List Int)) :
    evalBucketsAcc (varVal D) neg / regScale ≤
      regularLoss D bb c / regScale + increment * (shardCorr D c.gramCols us / 10^26) := by
  have h := checkPartEqB_gram hΩ hb chk
  have hp := shardPaid D c.gramCols us
  unfold regScale
  linarith only [h,hp]

open C1aLower.A1.Cert1440.Leaf006_P0 in
theorem leaf006_p0_gram {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    (hb : bb.holdsB D) :
    evalBucketsAcc (varVal D) (unpackBuckets160 neg) +
      ((unpackCert raw).gramCols.map (gramValue D)).sum ≤ regularLoss D bb (unpackCert raw) :=
  checkPartEqB_gram hΩ hb chk
#check @checkPartEqB_witness
#print axioms checkPartEqB_witness
#print axioms leaf006_p0_gram
end
end C1aLower.A1.M345.Loss
