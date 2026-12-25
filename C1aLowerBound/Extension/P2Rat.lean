module
public import C1aLowerBound.Extension.P2Lag
public import C1aLowerBound.Extension.P2Auto
import all C1aLowerBound.A1.M345Period2Math
@[expose] public section
namespace C1aLower.A1.M345.Perturbed
open Finset C1aLower.A1.SineSDPMath
def spikeQ (m : ℤ) : ℚ := if m = 0 then 1 else 0
def modQ (k : ℕ) (q : ℤ → ℚ) (m : ℤ) := if k = 0 then q m else q (m+1) + q (m-1)
def entryQ (q : ℤ → ℚ) (n i j : ℕ) : ℚ :=
  ((pair i (n-1)).map fun (r,x,y) =>
    ((pair j (n-1)).map fun (s,a,b) =>
      ((x*a+y*b : ℤ) : ℚ) * q ((s : ℤ) - (r : ℤ))).sum).sum
def idxU (rows : List (List Int)) (c i : ℕ) := (rows.getD i []).getD c 0
def colQ (q : ℤ → ℚ) (n : ℕ) (v : ℕ → ℤ) : ℚ :=
  ∑ i ∈ range n, ∑ j ∈ range n, (v i : ℚ) * v j * entryQ q n i j
def totalQ (q : ℤ → ℚ) (n : ℕ) (rows : List (List Int)) : ℚ :=
  ∑ c ∈ range (rows.headD []).length, colQ q n (idxU rows c)
noncomputable def liftQ (q : ℤ → ℚ) := realK fun m => (q m : ℝ)
lemma entry_eq (q : ℤ → ℚ) (n i j : ℕ) :
    evalPairedRaw (liftQ q) n i j = (entryQ q n i j : ℝ) := by
  simp [evalPairedRaw,evalPairedLoop,entryQ,liftQ,realK,Rat.cast_list_sum,List.map_map,Function.comp_def]
lemma shift_eq (D : NormDensity) (k : ℕ) (hk : k ≤ 1) :
    shifted D k = fun m b => toepFunc D k m b + unitCost *
      (liftQ (modQ k spikeQ) m b + Real.pi⁻¹ * liftQ (modQ k lagQ) m b) := by
  funext m b
  interval_cases k <;> cases b <;>
    simp [shifted,toepFunc,newR,newCosine,evalCosine_exact,C1aLower.A1.M345.evalCosine_exact,
      evalR_exact,C1aLower.A1.M345.evalR_exact,unitCost,liftQ,realK,modQ,lag_eq,spike,spikeQ,
      apply_ite (fun q : ℚ => (q : ℝ))] <;> ring
lemma form_eq (D : NormDensity) (k n : ℕ) (hk : k ≤ 1) (v : ℕ → ℤ) :
    form (shifted D k) n (fun i => v i) - form (toepFunc D k) n (fun i => v i) =
      unitCost * ((colQ (modQ k spikeQ) n v : ℝ) + Real.pi⁻¹ * (colQ (modQ k lagQ) n v : ℝ)) := by
  rw [shift_eq D k hk]
  simp only [form,colQ,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [evalPairedEntry,evalPairedRaw,evalPairedLoop_add,evalPairedLoop_const_mul,
    ← entry_eq]
  ring
lemma change_eq (D : NormDensity) (k n : ℕ) (hk : k ≤ 1) (rows : List (List Int)) :
    changeQ D k n rows = 200 * unitCost *
      ((totalQ (modQ k spikeQ) n rows : ℝ) + Real.pi⁻¹ * (totalQ (modQ k lagQ) n rows : ℝ)) := by
  simp only [changeQ,totalQ,Rat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc (200:ℝ)]
  exact congrArg (fun z : ℝ => 200*z) (form_eq D k n hk (idxU rows c))
#print axioms change_eq
end C1aLower.A1.M345.Perturbed
