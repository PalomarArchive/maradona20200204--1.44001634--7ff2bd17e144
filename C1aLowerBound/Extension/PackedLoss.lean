module
public import C1aLowerBound.Extension.Regular
public import C1aLowerBound.Extension.P2Bound

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath Perturbed
abbrev Term := Nat × Nat × Int
def orient (x : Term) : Term :=
  if x.1 ≤ x.2.1 then x else (x.2.1,x.1,x.2.2)
def pushTerm (x : Term) : Poly → Poly
  | [] => [x]
  | y::ys => if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      (y.1,y.2.1,x.2.2+y.2.2)::ys else x::y::ys
def compressQ (p : Poly) : Poly :=
  ((p.map orient).mergeSort (fun x y => decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 ≤ y.2.1)))).foldr pushTerm []
variable (D : NormDensity)
lemma perm_eq {x y : Poly} (h : x.Perm y) : evalWTerms D x = evalWTerms D y := by
  induction h with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨i,j,v⟩; simp only [evalWTerms,ih]
  | swap a b l =>
    rcases a with ⟨i,j,v⟩
    rcases b with ⟨r,s,w⟩
    simp only [evalWTerms]; ring
  | trans _ _ h g => exact h.trans g
lemma push_eq (x : Term) (p : Poly) :
    evalWTerms D (pushTerm x p) = evalWTerms D (x::p) := by
  rcases x with ⟨i,j,v⟩
  match p with
  | [] => rfl
  | (r,s,w)::ys =>
    simp only [pushTerm]
    split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      simp only [evalWTerms,Int.cast_add]; ring
    · rfl
lemma compress_eq (p : Poly) : evalWTerms D (compressQ p) = evalWTerms D p := by
  have h (l : Poly) : evalWTerms D (l.foldr pushTerm []) = evalWTerms D l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rcases a with ⟨i,j,v⟩
      rw [List.foldr_cons,push_eq,evalWTerms,ih,evalWTerms]
  unfold compressQ
  rw [h,perm_eq D (List.mergeSort_perm _ _)]
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,j,v⟩
    simp only [List.map_cons,orient]
    split <;> simp only [evalWTerms,ih] <;> ring
def packedQ (bb : Box15) (raw : List Nat) (us : List (List Int)) :=
  let c := unpackCert raw
  compressQ (regularQ bb c ++ shardQ c.gramCols us)
theorem packed_bound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hb : bb.holdsB D) {raw : List Nat} {neg : BucketsAcc}
    (chk : checkPartEqB bb (unpackCert raw) neg = true) (us : List (List Int)) :
    evalBucketsAcc (varVal D) neg ≤
      200 * increment * evalWTerms D (packedQ bb raw us) := by
  unfold packedQ
  rw [compress_eq]
  have h := checkPart_integer hΩ hb chk us
  unfold regScale at h
  linarith only [h]
theorem period_bound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {p : P2Cert} {neg : BucketsAcc} (chk : checkP2EqB p neg = true) :
    evalBucketsAcc (varVal D) neg ≤
      200 * increment * evalWTerms D (atom 0 0 (LSCALE * periodFee p)) := by
  apply (checkP2_integer hΩ chk).trans
  rw [ev_atom,facVal_zero,Int.cast_mul]
  unfold unitCost increment
  exact le_of_eq (by ring)
#check @packed_bound
#print axioms packed_bound
#check @period_bound
#print axioms period_bound
end C1aLower.A1.M345.Loss
