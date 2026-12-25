module
public import C1aLowerBound.Extension.MatrixQ

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath Finset
def channels (im : Bool) (z : Rows) : Columns :=
  z.map fun (f,r,i) => (f, if im then i else r)
def project (j : Nat) (x : Columns) : Vec := x.map fun (i,v) => (i,v.getD j 0)
variable (D : NormDensity)
lemma project_zero (x : Columns) : project 0 x = heads x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rcases a with ⟨i,v⟩
    unfold project heads at *
    rw [List.map_cons,List.map_cons,ih]
    cases v <;> rfl
lemma project_succ (j : ℕ) (x : Columns) : project (j+1) x = project j (tails x) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rcases a with ⟨i,v⟩
    unfold project tails at *
    rw [List.map_cons,List.map_cons,List.map_cons,ih]
    cases v <;> simp [List.getD]
lemma m_series (n : ℕ) (x : Columns) :
    evalWTerms D (matrix n x x) = ∑ j ∈ range n, evalWTerms D (sqQ (project j x)) := by
  induction n generalizing x with
  | zero => rw [m_zero,sum_range_zero]
  | succ n ih => rw [m_step,ih,sum_range_succ',project_zero,add_comm]; simp only [sqQ,project_succ]
def channelQ (im : Bool) (z : Rows) (n : Nat) :=
  matrix n (channels im z) (channels im z)
lemma fast_energy (im : Bool) (z : Rows) (n : Nat) :
    evalWTerms D (channelQ im z n) = ∑ j ∈ range n, evalWTerms D (sqQ (atRow im j z)) := by
  rw [channelQ,m_series]
  simp [project,channels,atRow,Function.comp_def]
def fastM (x : Nat × List Nat × List (List (List Int × List Int))) : Poly :=
  match x.2.2 with
  | ((r,_)::_)::_ =>
    smulQ (active x.1*BSCALE2) (series x.2.2.length fun t =>
      let z := sliceMode t (x.2.1.zip (transposeModes x.2.1.length x.2.2))
      channelQ false z r.length ++ channelQ true z r.length)
  | _ => []
lemma fastM_eq (x : Nat × List Nat × List (List (List Int × List Int))) :
    evalWTerms D (skip fastM x) = evalWTerms D (skip mQ x) := by
  unfold skip
  split
  · rfl
  unfold fastM mQ
  generalize x.2.2 = vs
  split <;> simp_all only [ev_scale,ev_series,ev_app,fast_energy,sum_add_distrib]
def rapid (bb : Box15) (c : M345Cert) (us : List (List Int)) : Poly :=
  c.scalars.flatMap scalarQ ++ (c.wToep.flatMap (skip (wQ bb)) ++ c.matToep.flatMap (skip fastM)) ++
  pbQ c.matPBound ++ shardQ c.gramCols us
lemma rapid_eq (bb : Box15) (c : M345Cert) (us : List (List Int)) :
    evalWTerms D (rapid bb c us) = evalWTerms D (quick bb c us) := by
  simp only [rapid,quick,ev_app,ev_flat,fastM_eq]
#print axioms rapid_eq
end C1aLower.A1.M345.Loss
