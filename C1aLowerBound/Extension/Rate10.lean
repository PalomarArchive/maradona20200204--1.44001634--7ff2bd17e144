module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate10 : Cap epSpec10 492809767751970 := by
  apply plain_cap _ _ epSpec10_ok (by decide) (by decide)
  rw [show epSpec10.m = 237 by rfl]
  norm_num
#print axioms rate10
end C1aLower.A1.M345.Edge
