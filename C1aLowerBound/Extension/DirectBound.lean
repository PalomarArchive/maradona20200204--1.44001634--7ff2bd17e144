module
public import C1aLowerBound.Extension.DirectEnergy

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
def slackQ (ps : List (Nat × Vec)) : Poly :=
  ps.flatMap fun (w,v) => smulQ w (sqQ v)
def linearQ (t : Direct) := series 21 fun j =>
  smulQ (t.b j) (outer (sx t j) [(0,1)]) ++ smulQ (t.f j) (outer (sy j) [(0,1)])
def diagonalQ (t : Direct) := series 21 fun j =>
  smulQ (t.a j) (sqQ (sx t j) ++ sqQ (sy j))
def testQ (p : Poly) (t : Direct) := clean (smulQ 200000000 p ++ slackQ t.slack ++
  atom 0 0 (-20000*t.c) ++ smulQ (-200) (linearQ t) ++ smulQ (-1) (diagonalQ t))
variable (D : NormDensity) (t : Direct)
lemma slack_pos (ps : List (Nat × Vec)) : 0 ≤ evalWTerms D (slackQ ps) := by
  unfold slackQ
  rw [ev_flat]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨⟨w,v⟩,_,rfl⟩ := List.mem_map.mp ha
  rw [ev_scale,sqQ,ev_outer]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)
lemma linear_eq : evalWTerms D (linearQ t) =
    ∑ j ∈ range 21, ((t.b j:ℝ)*X D t j + (t.f j:ℝ)*Y D j) := by
  have h : lin D [(0,1)] = 1 := by simp [lin,facVal_zero]
  simp only [linearQ,ev_series,ev_app,ev_scale,ev_outer,h,mul_one,X,Y]
lemma diagonal_eq : evalWTerms D (diagonalQ t) = ∑ j ∈ range 21, (t.a j:ℝ)*mass D t j := by
  simp only [diagonalQ,ev_series,ev_app,ev_scale,sqQ,ev_outer,Int.cast_natCast,mass,X,Y,pow_two]
theorem direct_upper (hΩ : D.Ω ≤ 72000817/50000000) {u : Int} {p : Poly}
    (hv : t.valid u) (he : testQ p t = []) : evalWTerms D p ≤ (u:ℝ) := by
  have h : evalWTerms D (testQ p t) = 0 := by rw [he]; rfl
  unfold testQ at h
  rw [clean_eq] at h
  simp only [ev_app,ev_scale,ev_atom,facVal_zero,linear_eq,diagonal_eq] at h
  push_cast at h
  have hb : 20000*(t.c:ℝ) + 10000*(t.da:ℝ) + (t.a 0:ℝ)*t.e + 200*t.db ≤ 200000000*(u:ℝ) :=
    by exact_mod_cast hv.2.2.2
  linarith only [h,hb,slack_pos D t.slack,diag_direct D t hv hΩ,lin_direct D t hv hΩ]
#print axioms direct_upper
end C1aLower.A1.M345.Loss
