module
public import C1aLowerBound.Extension.EdgeBound

@[expose] public section

open C1aLower.A1.M345
namespace C1aLower.A1.M345.Edge
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
theorem rate7 : Cap epSpec7 707071798777752 := by
  apply plain_cap _ _ epSpec7_ok (by decide) (by decide)
  rw [show epSpec7.m = 115 by rfl]
  norm_num
#print axioms rate7
end C1aLower.A1.M345.Edge
