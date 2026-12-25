module
public import C1aLowerBound.Extension.WitnessResidual

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath Perturbed
structure Piece where
  raw : List Nat
  neg : BucketsAcc
  us : List (List Int)
def Piece.ok (bb : Box15) (x : Piece) := checkPartEqB bb (unpackCert x.raw) x.neg
def ordinary (bb : Box15) (xs : List Piece) :=
  xs.flatMap fun x => packedQ bb x.raw x.us
noncomputable def lhs (D : NormDensity) (xs : List Piece) :=
  (xs.map fun x => evalBucketsAcc (varVal D) x.neg).sum
lemma parts_bound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hb : bb.holdsB D) (xs : List Piece) (hc : xs.all (Piece.ok bb) = true) :
    lhs D xs ≤ 200 * increment * evalWTerms D (ordinary bb xs) := by
  unfold lhs ordinary
  induction xs with
  | nil => simp [evalWTerms]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,ev_app,mul_add]
    exact add_le_add (packed_bound hΩ hb hc.1 x.us) (ih hc.2)
abbrev Wide := Option (P2Cert × BucketsAcc)
def wideOK : Wide → Bool
  | none => true
  | some (p,b) => checkP2EqB p b
def wideCost : Wide → Int
  | none => 0
  | some (p,_) => periodFee p
noncomputable def wideVal (D : NormDensity) : Wide → ℝ
  | none => 0
  | some (_,b) => evalBucketsAcc (varVal D) b
theorem witness_parts {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hb : bb.holdsB D) (xs : List Piece) (hc : xs.all (Piece.ok bb) = true)
    (w : Wide) (hw : wideOK w = true)
    (cuts : Poly) (shift lam penalty : Int) (Y : List (List Int)) :
    10^8 * lhs D xs + wideVal D w ≤ 200 * increment *
      (10^8 * ((shift : ℝ)*10^17 + 1634*penalty +
        (lam : ℝ)*10^17 * evalWTerms D diag43 +
        (massQ (residualQ (ordinary bb xs) cuts shift lam penalty Y) : ℝ) -
        evalWTerms D cuts) + (LSCALE : ℝ) * wideCost w) := by
  have ho := parts_bound hΩ hb xs hc
  have hz := witness_bound D (ordinary bb xs) cuts shift lam penalty Y
  have hp : wideVal D w ≤ 200 * increment * ((LSCALE : ℝ) * wideCost w) := by
    match w with
    | none => simp [wideVal,wideCost]
    | some (p,b) =>
      have h := period_bound (p := p) (neg := b) hΩ hw
      simpa only [wideVal,wideCost,ev_atom,facVal_zero,Int.cast_mul,one_mul,mul_one] using h
  unfold increment at *
  linarith only [ho,hz,hp]
#check @witness_parts
#print axioms witness_parts
end C1aLower.A1.M345.Loss
