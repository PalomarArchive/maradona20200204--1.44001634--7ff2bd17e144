module
public import C1aLowerBound.Extension.MatrixQ
public import C1aLowerBound.Extension.Cuts

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
structure Ticket where
  shift : Int
  lam : Nat
  penalty : Int
  cs : List Nat
  cols : Columns
def remainder (bb : Box15) (q : Poly) (w : Ticket) : Poly :=
  compact (q ++ weighted (allCuts bb) w.cs ++ atom 0 0 (-(w.shift*10^17+1634*w.penalty)) ++
    smulQ (-((w.lam : ℤ)*10^17)) diag43 ++ smulQ (10^8) (matrix 43 w.cols w.cols))
def bill (bb : Box15) (q : Poly) (w : Ticket) : ℤ :=
  w.shift*10^17 + 1634*w.penalty + (w.lam : ℤ)*3155*10^14 + massQ (remainder bb q w)
variable {D : NormDensity} {bb : Box15}
theorem ticket_upper (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D) (q : Poly) (w : Ticket) :
    evalWTerms D q ≤ (bill bb q w : ℝ) := by
  have h := mass_bound D (remainder bb q w)
  conv_lhs at h =>
    unfold remainder
    rw [compact_eq]
    simp only [ev_app,ev_atom,facVal_zero,ev_scale]
  unfold bill
  push_cast at h ⊢
  have hd := mul_le_mul_of_nonneg_left (diagonal D hΩ) (Nat.cast_nonneg (α := ℝ) w.lam)
  linarith only [h,hd,all88 hΩ hb w.cs,m_positive D 43 w.cols]
def Bound (D : NormDensity) (b : BucketsAcc) (q : Poly) : Prop :=
  evalBucketsAcc (varVal D) b ≤ 200 * increment * evalWTerms D q
theorem checked {raw : List Nat} {b : BucketsAcc}
    (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D)
    (chk : checkPartEqB bb (unpackCert raw) b = true) {us : List (List Int)} {q : Poly}
    (he : clean (quick bb (unpackCert raw) us) = q) : Bound D b q := by
  unfold Bound
  rw [← he,clean_eq,quick_eq]
  exact packed_bound hΩ hb chk us
theorem join_bounds {q : Poly} {b : BucketsAcc} {bs : List BucketsAcc} {r : Poly}
    (h : Bound D b q)
    (hr : (bs.map (evalBucketsAcc (varVal D))).sum ≤ 200*increment*evalWTerms D r) :
    ((b::bs).map (evalBucketsAcc (varVal D))).sum ≤ 200*increment*evalWTerms D (q ++ r) := by
  rw [List.map_cons,List.sum_cons,ev_app,mul_add]
  exact add_le_add h hr
theorem empty_bound (D : NormDensity) :
    (([] : List BucketsAcc).map (evalBucketsAcc (varVal D))).sum ≤
      200*increment*evalWTerms D [] := by simp [evalWTerms]
theorem certified_upper (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D)
    {bs : List BucketsAcc} {q : Poly} (w : Ticket) (u : ℤ)
    (he : bill bb q w = u)
    (hr : (bs.map (evalBucketsAcc (varVal D))).sum ≤ 200*increment*evalWTerms D q) :
    (bs.map (evalBucketsAcc (varVal D))).sum ≤ 200*increment*(u : ℝ) := by
  rw [← he]
  exact hr.trans (mul_le_mul_of_nonneg_left (ticket_upper hΩ hb q w) (by norm_num [increment]))
#print axioms certified_upper
#print axioms checked
end C1aLower.A1.M345.Loss
