module
public import C1aLowerBound.Extension.Quadratic

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
variable (D : NormDensity)
def scalarQ : ScalarTerm → Poly
  | .parseval _ w => atom 0 0 (BSCALE2*w)
  | .parsevalZ r _ w => atom (fc true r) (fc true r) (BSCALE2*w)
  | .parsevalU r _ w => atom (fc false r) (fc false r) (BSCALE2*w)
  | _ => []
lemma scalar_eq (x : ScalarTerm) : scalarLoss D x = 200*increment*evalWTerms D (scalarQ x) := by
  cases x <;> simp [scalarLoss,scalarQ,facVal_zero,M2S2,increment,evalWTerms] <;> ring
def active : Nat → Int | 0 => 0 | 1 => 0 | _ => 1
lemma price (b : Nat) : (blkMult b : ℝ)*charge b = 200*increment*(active b : ℝ) := by
  match b with
  | 0 | 1 | _+2 => norm_num [blkMult,charge,active,increment]
def vnorm (n : Nat) (v : List Int × List Int) : Int :=
  ∑ j ∈ range n, ((v.1.getD j 0)^2 + (v.2.getD j 0)^2)
lemma vec_eq (b n : Nat) (vs : List (List Int × List Int)) :
    (vs.map (vecCost b n)).sum = charge b * ((vs.map (vnorm n)).sum : Int) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
    simp [vecCost,vnorm,mul_add]
def wQ (bb : Box15) (x : Nat × WPoly × List (List Int × List Int)) : Poly :=
  match wPolyDecode bb x.2.1, x.2.2 with
  | some (ws,m,_), (r,i)::vs =>
    smulQ (active x.1*m*(((r,i)::vs).map (vnorm r.length)).sum) ws
  | _,_ => []
lemma w_eq (bb : Box15) (x : Nat × WPoly × List (List Int × List Int)) :
    wLoss D bb x = 200*increment*evalWTerms D (wQ bb x) := by
  unfold wLoss wQ
  generalize wPolyDecode bb x.2.1 = opt, x.2.2 = vs
  split <;> simp_all only
  · rw [vec_eq,ev_scale]
    push_cast
    rw [← mul_assoc (200*increment) _ _, ← mul_assoc (200*increment) _ _, ← mul_assoc (200*increment) _ _, ← price]
    ring
  · simp [evalWTerms]
def atRow (im : Bool) (j : Nat) (z : Rows) : Vec :=
  z.map fun (f,r,i) => (f,(if im then i else r).getD j 0)
lemma row_eq (im : Bool) (j : Nat) (z : Rows) : lin D (atRow im j z) = coeff D im j z := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f,r,i⟩
    unfold lin atRow at *
    simp only [List.map_cons,List.sum_cons,coeff,ih,mul_comm]
def sqQ (v : Vec) := outer v v
def mQ (x : Nat × List Nat × List (List (List Int × List Int))) : Poly :=
  match x.2.2 with
  | ((r,i)::fs)::vs =>
    smulQ (active x.1*BSCALE2) (series x.2.2.length fun t =>
      let z := sliceMode t (x.2.1.zip (transposeModes x.2.1.length x.2.2))
      series r.length fun j => sqQ (atRow false j z) ++ sqQ (atRow true j z))
  | _ => []
lemma m_eq (x : Nat × List Nat × List (List (List Int × List Int))) :
    mLoss D x = 200*increment*evalWTerms D (mQ x) := by
  unfold mLoss mQ
  generalize x.2.2 = vs
  split <;> simp_all only
  · simp only [ev_scale,ev_series,ev_app,sqQ,ev_outer,row_eq,matCost,← Finset.mul_sum,Int.cast_mul,pow_two]
    rw [← mul_assoc (200*increment) _ _, ← mul_assoc (200*increment) _ _, ← price]
    ring
  · simp [evalWTerms]
def pbVec (r : Nat) (xs : List (Nat × List Int)) : Vec := xs.map fun (i,v) => (i,v.getD r 0)
lemma pb_eq (r : Nat) (xs : List (Nat × List Int)) : lin D (pbVec r xs) = pbRowSum D r xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,v⟩
    unfold lin pbVec at *
    simp only [List.map_cons,List.sum_cons,pbRowSum,ih]
def pbQ : Option (Nat × List (Nat × List Int)) → Poly
  | some (_, (f,c)::cs) => smulQ BSCALE2 (series c.length fun r => sqQ (pbVec r ((f,c)::cs)))
  | _ => []
lemma pb_loss (x : Option (Nat × List (Nat × List Int))) :
    pbLoss D x = 200*increment*evalWTerms D (pbQ x) := by
  match x with
  | some (_, (f,c)::cs) =>
    simp only [pbLoss,pbQ,ev_scale,ev_series,sqQ,ev_outer,pb_eq,M2S2,increment,pow_two]
    push_cast
    ring
  | some (_,[]) | none => simp [pbLoss,pbQ,evalWTerms]
def regularQ (bb : Box15) (c : M345Cert) : Poly :=
  c.scalars.flatMap scalarQ ++ (c.wToep.flatMap (wQ bb) ++ c.matToep.flatMap mQ) ++ pbQ c.matPBound
lemma collectQ {α : Type} (xs : List α) (f : α → ℝ) (g : α → Poly)
    (h : ∀ x, f x = 200*increment*evalWTerms D (g x)) :
    (xs.map f).sum = 200*increment*evalWTerms D (xs.flatMap g) := by
  induction xs with
  | nil => simp [evalWTerms]
  | cons x xs ih => rw [List.map_cons,List.sum_cons,h,ih,List.flatMap_cons,ev_app,mul_add]
lemma regular_eq (bb : Box15) (c : M345Cert) :
    regularLoss D bb c = 200*increment*evalWTerms D (regularQ bb c) := by
  unfold regularLoss regularQ
  rw [collectQ D _ _ _ (scalar_eq D),collectQ D _ _ _ (w_eq D bb),collectQ D _ _ _ (m_eq D),pb_loss]
  simp only [ev_app,mul_add]
theorem checkPart_integer {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hb : bb.holdsB D) {c : M345Cert} {neg : BucketsAcc}
    (chk : checkPartEqB bb c neg = true) (us : List (List Int)) :
    evalBucketsAcc (varVal D) neg / regScale ≤
      increment * (evalWTerms D (regularQ bb c ++ shardQ c.gramCols us) / 10^26) := by
  apply (checkPartEqB_witness hΩ hb chk us).trans
  rw [regular_eq,ev_app,shardQ_eval,regScale]
  exact le_of_eq (by ring)
#check @checkPart_integer
#print axioms checkPart_integer
end C1aLower.A1.M345.Loss
