module
public import C1aLowerBound.Extension.FastQ

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
abbrev Columns := List (ℕ × List Int)
def ip : Nat → List Int → List Int → Int
  | 0,_,_ => 0
  | n+1,x,y => x.headD 0 * y.headD 0 + ip n x.tail y.tail
def matrix (n : Nat) (x y : Columns) : Poly :=
  x.flatMap fun (i,v) => y.map fun (j,w) => (i,j,ip n v w)
def heads (x : Columns) : Vec := x.map fun (i,v) => (i,v.headD 0)
def tails (x : Columns) : Columns := x.map fun (i,v) => (i,v.tail)
variable (D : NormDensity)
lemma m_zero (x y : Columns) : evalWTerms D (matrix 0 x y) = 0 := by
  have h (i : ℕ) (v : List Int) :
      evalWTerms D (y.map fun (j,w) => (i,j,ip 0 v w)) = 0 := by
    induction y with
    | nil => rfl
    | cons a y ih =>
      rcases a with ⟨j,w⟩
      rw [List.map_cons,evalWTerms,ih]; simp [ip]
  unfold matrix
  rw [ev_flat]
  simp [h]
lemma m_step (n : Nat) (x y : Columns) :
    evalWTerms D (matrix (n+1) x y) =
    evalWTerms D (outer (heads x) (heads y)) + evalWTerms D (matrix n (tails x) (tails y)) := by
  have h (i : ℕ) (v : List Int) :
      evalWTerms D (y.map fun (j,w) => (i,j,ip (n+1) v w)) =
      evalWTerms D ((heads y).map fun (j,w) => (i,j,v.headD 0*w)) +
      evalWTerms D ((tails y).map fun (j,w) => (i,j,ip n v.tail w)) := by
    induction y with
    | nil => simp [heads,tails,evalWTerms]
    | cons a y ih =>
      rcases a with ⟨j,w⟩
      unfold heads tails at *
      simp only [List.map_cons,evalWTerms,ih]
      rw [ip,Int.cast_add]
      ring
  induction x with
  | nil => simp [matrix,outer,heads,tails,evalWTerms]
  | cons a x ih =>
    rcases a with ⟨i,v⟩
    unfold matrix outer at *
    rw [List.flatMap_cons,ev_app,h,ih]
    simp only [heads,tails,List.map_cons,List.flatMap_cons,ev_app]
    ring
lemma m_positive (n : Nat) (x : Columns) :
    0 ≤ evalWTerms D (matrix n x x) := by
  induction n generalizing x with
  | zero => rw [m_zero]
  | succ n ih =>
    rw [m_step,ev_outer]
    exact add_nonneg (mul_self_nonneg _) (ih _)
def clean (p : Poly) := (compact p).filter fun t => t.2.2 != 0
lemma clean_eq (p : Poly) : evalWTerms D (clean p) = evalWTerms D p := by
  have h (l : Poly) : evalWTerms D (l.filter fun t => t.2.2 != 0) = evalWTerms D l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rcases a with ⟨i,j,v⟩
      by_cases hv : v = 0 <;> simp [List.filter_cons,hv,evalWTerms,ih]
  rw [clean,h,compact_eq]
#print axioms m_positive
#print axioms clean_eq
end C1aLower.A1.M345.Loss
