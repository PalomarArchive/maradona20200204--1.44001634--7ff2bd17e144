module
public import C1aLowerBound.Extension.GramWitness

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
abbrev Poly := List (Nat × Nat × Int)
abbrev Vec := List (Nat × Int)
def atom (i j : Nat) (c : Int) : Poly := [(i,j,c)]
def smulQ (c : Int) (p : Poly) : Poly := p.map fun (i,j,v) => (i,j,c*v)
def outer (x y : Vec) : Poly := x.flatMap fun (i,a) => y.map fun (j,b) => (i,j,a*b)
def series (n : Nat) (p : Nat → Poly) : Poly := (List.range n).flatMap p

noncomputable section
variable (D : NormDensity)
def lin (x : Vec) : ℝ := (x.map fun a => (a.2 : ℝ) * facVal D a.1).sum
@[simp] lemma ev_atom (i j : Nat) (c : Int) :
    evalWTerms D (atom i j c) = c * (facVal D i * facVal D j) := by simp [atom,evalWTerms]
@[simp] lemma ev_app (x y : Poly) :
    evalWTerms D (x ++ y) = evalWTerms D x + evalWTerms D y := evalWTerms_append D x y
@[simp] lemma ev_scale (c : Int) (p : Poly) :
    evalWTerms D (smulQ c p) = c * evalWTerms D p := by
  induction p with
  | nil => simp [smulQ,evalWTerms]
  | cons hd tl ih =>
    rcases hd with ⟨i,j,v⟩
    unfold smulQ at *
    simp only [List.map_cons,evalWTerms,ih,Int.cast_mul]
    ring
lemma ev_flat {α : Type} (xs : List α) (f : α → Poly) :
    evalWTerms D (xs.flatMap f) = (xs.map fun x => evalWTerms D (f x)).sum := by
  induction xs with
  | nil => simp [evalWTerms]
  | cons x xs ih => simp only [List.flatMap_cons,ev_app,ih,List.map_cons,List.sum_cons]
lemma ev_series (n : Nat) (f : Nat → Poly) :
    evalWTerms D (series n f) = ∑ j ∈ range n, evalWTerms D (f j) := by
  unfold series
  rw [ev_flat]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

lemma ev_outer (x y : Vec) : evalWTerms D (outer x y) = lin D x * lin D y := by
  have single (i : Nat) (a : Int) :
      evalWTerms D (y.map fun (j,b) => (i,j,a*b)) = (a : ℝ) * facVal D i * lin D y := by
    induction y with
    | nil => simp [lin,evalWTerms]
    | cons hd tl ih =>
      rcases hd with ⟨j,b⟩
      simp only [List.map_cons,evalWTerms,ih,Int.cast_mul,lin,List.sum_cons]
      ring
  induction x with
  | nil => simp [outer,lin,evalWTerms]
  | cons hd tl ih =>
    rcases hd with ⟨i,a⟩
    unfold outer at *
    rw [List.flatMap_cons,ev_app,ih]
    simp only [single,lin,List.map_cons,List.sum_cons]
    ring
end

def gramQ (x : GCols) (r : Nat) : Poly := x.map fun (i,j,v) => (i,j,v.getD r 0)
def corrQ (x : GCols) (us : List Int) := series (x.headD (0,0,[])).2.2.length fun r =>
  let u := us.getD r 0
  atom 0 0 (1634*u^2) ++ smulQ (-2*10^8*u) (gramQ x r)
def shardQ : List GCols → List (List Int) → Poly
  | [],_ => []
  | x::xs,us => corrQ x (us.headD []) ++ shardQ xs us.tail

variable (D : NormDensity)
lemma gramQ_eval (x : GCols) (r : Nat) : evalWTerms D (gramQ x r) = gramRowSum D r x := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,j,v⟩
    unfold gramQ at *
    simp only [List.map_cons,evalWTerms,gramRowSum,ih]

lemma corrQ_eval (x : GCols) (us : List Int) : evalWTerms D (corrQ x us) = blockCorr D x us := by
  unfold corrQ blockCorr
  rw [ev_series]
  refine sum_congr rfl fun r _ => ?_
  simp only [ev_app,ev_atom,ev_scale,gramQ_eval,facVal_zero,rowCorr]
  push_cast
  ring

lemma shardQ_eval (xs : List GCols) (us : List (List Int)) :
    evalWTerms D (shardQ xs us) = shardCorr D xs us := by
  induction xs generalizing us with
  | nil => rfl
  | cons x xs ih => rw [shardQ,ev_app,corrQ_eval,ih,shardCorr]

end C1aLower.A1.M345.Loss

