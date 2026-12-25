module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate5 : Cap epSpec5 986155775371290 := by
  apply plain_cap _ _ epSpec5_ok (by decide) (by decide)
  rw [show epSpec5.m = 59 by rfl]
  norm_num
#print axioms rate5
end C1aLower.A1.M345.Edge
