module
public import C1aLowerBound.Extension.EdgeBound
public import C1aLowerBound.Extension.Cell04_00
public import C1aLowerBound.Extension.Cell04_01
public import C1aLowerBound.Extension.Cell04_02
public import C1aLowerBound.Extension.Cell04_03
public import C1aLowerBound.Extension.Cell04_04

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate4 : Cap epSpec4 1210204204046356 := by
  refine special_cap _ _ 40326 101244 epSpec4_ok (by decide) (by decide) (by decide) (by norm_num) ?_ (by norm_num) ?_
  · change (40326:ℝ)/1000 ≤ 1062/1000*(39:ℝ); norm_num
  intro x hx hu
  by_cases h0 : (128:ℝ)*x < 1
  · exact cell x _ 0 1 128 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h0) cell4_0
  by_cases h1 : (128:ℝ)*x < 2
  · exact cell x _ 1 2 128 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h1) cell4_1
  by_cases h2 : (64:ℝ)*x < 2
  · exact cell x _ 1 2 64 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h2) cell4_2
  by_cases h3 : (32:ℝ)*x < 2
  · exact cell x _ 1 2 32 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h3) cell4_3
  by_cases h4 : (16:ℝ)*x < 2
  · exact cell x _ 1 2 16 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h4) cell4_4
  exfalso; linarith
#print axioms rate4
end C1aLower.A1.M345.Edge
