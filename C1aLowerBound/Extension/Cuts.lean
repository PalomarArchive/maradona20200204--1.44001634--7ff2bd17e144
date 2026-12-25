module
public import C1aLowerBound.Extension.JensenCuts
public import C1aLowerBound.Extension.Amplitude

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
def boxCuts (bb : Box15) (k : ℕ) : List Poly :=
  let (l,h) := bb.get k
  let b := facIndex (21+k)
  [atom 0 b 100000000 ++ atom 0 0 (-10000*l),
   atom 0 b (-100000000) ++ atom 0 0 (10000*h),
   atom 0 0 (-l*h) ++ atom 0 b (10000*(l+h)) ++ atom b b (-100000000)]
def disk (k : ℕ) : Poly :=
  atom 0 0 38440000 ++ atom (facIndex k) (facIndex k) (-100000000) ++
    atom (facIndex (21+k)) (facIndex (21+k)) (-100000000)
def jPair (k : ℕ) : List Poly :=
  [atom 0 0 100000000 ++ atom 0 (facIndex (2*k)) 100000000 ++
    atom (facIndex k) (facIndex k) (-200000000),
   atom 0 0 100000000 ++ atom 0 (facIndex (2*k)) (-100000000) ++
    atom (facIndex (21+k)) (facIndex (21+k)) (-200000000)]
def edge : Poly := atom 0 (facIndex 1) 200000000 ++ atom 0 0 (-100000000) ++
  atom 0 (facIndex 2) (-100000000)
def allCuts (bb : Box15) : List Poly :=
  (List.range 15).flatMap (fun i => boxCuts bb (i+1)) ++
  (List.range 21).map (fun i => disk (i+1)) ++
  [edge,(jPair 1).getD 1 []] ++ (List.range 10).flatMap (fun i => jPair (i+1))
def weighted : List Poly → List Nat → Poly
  | p::ps,c::cs => smulQ (c * (10^9 : Int)) p ++ weighted ps cs
  | _,_ => []
variable {D : NormDensity} {bb : Box15}
lemma box_ok (hb : bb.holdsB D) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 15) :
    ∀ p ∈ boxCuts bb k, 0 ≤ evalWTerms D p := by
  obtain ⟨h1,h2⟩ := hb k hk hl
  intro p hp
  simp only [boxCuts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;>
    simp only [ev_app,ev_atom,facVal_zero,idx_b D k hk] <;> push_cast
  · linarith
  · linarith
  · linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
lemma disk_ok (hΩ : D.Ω ≤ 72000817/50000000) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 21) :
    0 ≤ evalWTerms D (disk k) := by
  simp only [disk,ev_app,ev_atom,facVal_zero,idx_b D k hk,idx_a D k hk hl]
  push_cast
  linarith only [amplitude D hΩ k hk]
lemma pair_ok (D : NormDensity) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 10) :
    ∀ p ∈ jPair k, 0 ≤ evalWTerms D p := by
  intro p hp
  simp only [jPair,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;>
    simp only [ev_app,ev_atom,facVal_zero,idx_b D k hk,idx_a D k hk (by omega),
      idx_a D (2*k) (by omega) (by omega)] <;> push_cast
  · linarith only [cos_cut D k]
  · linarith only [sin_cut D k]
theorem cuts_ok (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D) :
    ∀ p ∈ allCuts bb, 0 ≤ evalWTerms D p := by
  intro p hp
  simp only [allCuts,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with (((⟨i,hi,h⟩|⟨i,hi,rfl⟩)|(rfl|rfl))|⟨i,hi,h⟩)
  · exact box_ok hb (i+1) (by omega) (by omega) p h
  · exact disk_ok hΩ (i+1) (by omega) (by omega)
  · simp only [edge,ev_app,ev_atom,facVal_zero,idx_a D 1 (by decide) (by decide),
      idx_a D 2 (by decide) (by decide)]
    push_cast
    linarith only [first_cut D]
  · exact pair_ok D 1 (by decide) (by decide) _ (by decide)
  · exact pair_ok D (i+1) (by omega) (by omega) p h
lemma weighted_ok (ps : List Poly) (cs : List Nat) (hp : ∀ p ∈ ps, 0 ≤ evalWTerms D p) :
    0 ≤ evalWTerms D (weighted ps cs) := by
  induction ps generalizing cs with
  | nil => simp [weighted,evalWTerms]
  | cons p ps ih =>
    cases cs with
    | nil => simp [weighted,evalWTerms]
    | cons c cs =>
      rw [weighted,ev_app,ev_scale]
      exact add_nonneg (mul_nonneg (by positivity) (hp _ (by simp)))
        (ih cs (fun x hx => hp x (by simp [hx])))
theorem all88 (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D) (cs : List Nat) :
    0 ≤ evalWTerms D (weighted (allCuts bb) cs) :=
  weighted_ok _ _ (cuts_ok hΩ hb)
#print axioms all88
end C1aLower.A1.M345.Loss
