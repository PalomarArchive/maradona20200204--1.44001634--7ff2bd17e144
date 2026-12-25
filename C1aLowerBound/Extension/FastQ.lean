module
public import C1aLowerBound.Extension.WitnessParts

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
def skip {α : Type} (f : (Nat × α) → Poly) (x : Nat × α) : Poly :=
  if active x.1 = 0 then [] else f x
def quick (bb : Box15) (c : M345Cert) (us : List (List Int)) : Poly :=
  c.scalars.flatMap scalarQ ++ (c.wToep.flatMap (skip (wQ bb)) ++ c.matToep.flatMap (skip mQ)) ++
  pbQ c.matPBound ++ shardQ c.gramCols us
variable (D : NormDensity)
lemma skip_w (bb : Box15) (x : Nat × WPoly × List (List Int × List Int)) :
    evalWTerms D (skip (wQ bb) x) = evalWTerms D (wQ bb x) := by
  unfold skip
  split
  · rename_i h
    unfold wQ
    split
    · rw [ev_scale,h]; simp [evalWTerms]
    · rfl
  · rfl
lemma skip_m (x : Nat × List Nat × List (List (List Int × List Int))) :
    evalWTerms D (skip mQ x) = evalWTerms D (mQ x) := by
  unfold skip
  split
  · rename_i h
    unfold mQ
    split
    · rw [ev_scale,h]; simp [evalWTerms]
    · rfl
  · rfl
lemma quick_eq (bb : Box15) (raw : List Nat) (us : List (List Int)) :
    evalWTerms D (quick bb (unpackCert raw) us) = evalWTerms D (packedQ bb raw us) := by
  unfold packedQ
  rw [compress_eq]
  simp only [quick,regularQ,ev_app,ev_flat,skip_w,skip_m]
inductive Bin where
  | empty
  | node (p : Poly) (l r : Bin)
def emit : Bin → Poly
  | .empty => []
  | .node p l r => p ++ (emit l ++ emit r)
def nodeParts : Bin → Poly × Bin × Bin
  | .empty => ([],.empty,.empty)
  | .node p l r => (p,l,r)
def place (x : Term) : ℕ → ℕ → Bin → Bin
  | 0,_,b => let (p,l,r) := nodeParts b; .node (pushTerm x p) l r
  | d+1,i,b =>
    let (p,l,r) := nodeParts b
    if i%2 == 0 then .node p (place x d (i/2) l) r
    else .node p l (place x d (i/2) r)
def put (b : Bin) (x : Term) :=
  if x.2.2 == 0 then b else
  let y := orient x
  place y 16 (y.1*256+y.2.1) b
def compact (p : Poly) := emit (p.foldl put .empty)
lemma place_eq (x : Term) (d i : ℕ) (b : Bin) :
    evalWTerms D (emit (place x d i b)) = evalWTerms D [x] + evalWTerms D (emit b) := by
  rcases x with ⟨j,k,z⟩
  induction d generalizing i b with
  | zero =>
    cases b <;> simp only [place,nodeParts,emit,ev_app,push_eq,evalWTerms] <;> ring
  | succ d ih =>
    cases b <;> simp only [place,nodeParts] <;> split <;>
      simp only [emit,ev_app,ih,evalWTerms] <;> ring
lemma put_eq (x : Term) (b : Bin) :
    evalWTerms D (emit (put b x)) = evalWTerms D [x] + evalWTerms D (emit b) := by
  rcases x with ⟨i,j,v⟩
  unfold put
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    simp [h,evalWTerms]
  · rw [place_eq]
    simp only [orient]
    split <;> simp only [evalWTerms] <;> ring
lemma compact_eq (p : Poly) : evalWTerms D (compact p) = evalWTerms D p := by
  have h (b : Bin) : evalWTerms D (emit (p.foldl put b)) =
      evalWTerms D p + evalWTerms D (emit b) := by
    induction p generalizing b with
    | nil => simp [evalWTerms]
    | cons x p ih =>
      rcases x with ⟨i,j,z⟩
      rw [List.foldl_cons,ih,put_eq]
      simp only [evalWTerms]; ring
  rw [compact,h,emit]; simp [evalWTerms]
example : compact [(1,0,4),(0,1,5)] = [(0,1,9)] := by decide +kernel
#print axioms quick_eq
#print axioms compact_eq
end C1aLower.A1.M345.Loss
