module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate6 : Cap epSpec6 817346190004283 := by
  apply plain_cap _ _ epSpec6_ok (by decide) (by decide)
  rw [show epSpec6.m = 86 by rfl]
  norm_num
#print axioms rate6
end C1aLower.A1.M345.Edge
