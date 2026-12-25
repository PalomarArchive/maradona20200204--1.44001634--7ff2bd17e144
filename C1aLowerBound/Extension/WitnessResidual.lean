module
public import C1aLowerBound.Extension.PackedLoss

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
def facIndex (j : ℕ) := if j ≤ 21 then j else j+187
def witnessRow (y : List Int) : Vec :=
  (List.range 43).map fun j => (facIndex j,y.getD j 0)
def diag43 := series 43 fun j => atom (facIndex j) (facIndex j) 1
def squaresQ (Y : List (List Int)) := Y.flatMap fun y => sqQ (witnessRow y)
def residualQ (p cuts : Poly) (shift lam penalty : Int) (Y : List (List Int)) :=
  compressQ (p ++ cuts ++ atom 0 0 (-(shift*10^17+1634*penalty)) ++
    smulQ (-(lam*10^17)) diag43 ++ smulQ (10^8) (squaresQ Y))
def massQ : Poly → ℤ
  | [] => 0
  | (_,_,v)::xs => |v| + massQ xs
variable (D : NormDensity)
lemma mass_bound (p : Poly) : evalWTerms D p ≤ (massQ p : ℝ) := by
  induction p with
  | nil => simp [evalWTerms,massQ]
  | cons x xs ih =>
    rcases x with ⟨i,j,v⟩
    rw [evalWTerms,massQ,Int.cast_add,Int.cast_abs]
    refine add_le_add ((le_abs_self _).trans ?_) ih
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀
      (abs_facVal_le_one D i) (abs_nonneg _) (abs_facVal_le_one D j))
lemma squares_pos (Y : List (List Int)) : 0 ≤ evalWTerms D (squaresQ Y) := by
  unfold squaresQ
  rw [ev_flat]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
  rw [sqQ,ev_outer]
  exact mul_self_nonneg _
theorem witness_identity (p cuts : Poly) (shift lam penalty : Int) (Y : List (List Int)) :
    evalWTerms D (residualQ p cuts shift lam penalty Y) =
      evalWTerms D p + evalWTerms D cuts - ((shift : ℝ)*10^17+1634*penalty)
      - (lam : ℝ)*10^17 * evalWTerms D diag43 + 10^8 * evalWTerms D (squaresQ Y) := by
  unfold residualQ
  rw [compress_eq]
  simp only [ev_app,ev_atom,facVal_zero,ev_scale]
  push_cast
  ring
theorem witness_bound (p cuts : Poly) (shift lam penalty : Int) (Y : List (List Int)) :
    evalWTerms D p ≤ (shift : ℝ)*10^17 + 1634*penalty +
      (lam : ℝ)*10^17 * evalWTerms D diag43 +
      (massQ (residualQ p cuts shift lam penalty Y) : ℝ) - evalWTerms D cuts := by
  have h := mass_bound D (residualQ p cuts shift lam penalty Y)
  rw [witness_identity] at h
  linarith only [h,squares_pos D Y]
#check @witness_bound
#print axioms witness_identity
#print axioms witness_bound
end C1aLower.A1.M345.Loss
