module
public import C1aLowerBound.Extension.EdgeBound
public import C1aLowerBound.Extension.Cell00_00
public import C1aLowerBound.Extension.Cell00_01
public import C1aLowerBound.Extension.Cell00_02
public import C1aLowerBound.Extension.Cell00_03
public import C1aLowerBound.Extension.Cell00_04
public import C1aLowerBound.Extension.Cell00_05

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate0 : Cap epSpec0 903725708761257 := by
  refine special_cap _ _ 72730 101534 epSpec0_ok (by decide) (by decide) (by decide) (by norm_num) ?_ (by norm_num) ?_
  · change (72730:ℝ)/1000 ≤ 1062/1000*(70:ℝ); norm_num
  intro x hx hu
  by_cases h0 : (128:ℝ)*x < 1
  · exact cell x _ 0 1 128 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h0) cell0_0
  by_cases h1 : (128:ℝ)*x < 2
  · exact cell x _ 1 2 128 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h1) cell0_1
  by_cases h2 : (64:ℝ)*x < 2
  · exact cell x _ 1 2 64 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h2) cell0_2
  by_cases h3 : (32:ℝ)*x < 2
  · exact cell x _ 1 2 32 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h3) cell0_3
  by_cases h4 : (32:ℝ)*x < 3
  · exact cell x _ 2 3 32 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h4) cell0_4
  by_cases h5 : (32:ℝ)*x < 4
  · exact cell x _ 3 4 32 (by decide) (by (try push_cast); linarith) (by (try push_cast); exact h5) cell0_5
  exfalso; linarith
#print axioms rate0
end C1aLower.A1.M345.Edge
