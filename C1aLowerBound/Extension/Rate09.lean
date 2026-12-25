module
public import C1aLowerBound.Extension.EdgeBound
public import C1aLowerBound.Extension.Cell09_00
public import C1aLowerBound.Extension.Cell09_01
public import C1aLowerBound.Extension.Cell09_02
public import C1aLowerBound.Extension.Cell09_03
public import C1aLowerBound.Extension.Cell09_04
public import C1aLowerBound.Extension.Cell09_05

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate9 : Cap epSpec9 601630443632646 := by
  refine special_cap _ _ 162424 101012 epSpec9_ok (by decide) (by decide) (by decide) (by norm_num) ?_ (by norm_num) ?_
  · change (162424:ℝ)/1000 ≤ 1062/1000*(158:ℝ); norm_num
  intro x hx hu
  by_cases h0 : (256:ℝ)*x < 1
  · exact cell x _ 0 1 256 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h0) cell9_0
  by_cases h1 : (256:ℝ)*x < 2
  · exact cell x _ 1 2 256 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h1) cell9_1
  by_cases h2 : (128:ℝ)*x < 2
  · exact cell x _ 1 2 128 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h2) cell9_2
  by_cases h3 : (64:ℝ)*x < 2
  · exact cell x _ 1 2 64 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h3) cell9_3
  by_cases h4 : (32:ℝ)*x < 2
  · exact cell x _ 1 2 32 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h4) cell9_4
  by_cases h5 : (16:ℝ)*x < 2
  · exact cell x _ 1 2 16 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h5) cell9_5
  exfalso; linarith
#print axioms rate9
end C1aLower.A1.M345.Edge
